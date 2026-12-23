/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import Erdos539
import RankCNF539

open Finset Erdos539Small Erdos539CNF
namespace Erdos539Exact
noncomputable section
open Classical

lemma rank_lt_iff (f : Fin 5 → ℤ) (a b : Fin 5) :
    let S := (Finset.univ : Finset (Fin 5)).image f
    ((S.filter fun z => z < f a).card < (S.filter fun z => z < f b).card) ↔ f a < f b := by
  dsimp only
  let S := (Finset.univ : Finset (Fin 5)).image f
  change (S.filter (fun z => z < f a)).card < (S.filter (fun z => z < f b)).card ↔ f a < f b
  have mono : ∀ a b : Fin 5, f a ≤ f b →
      (S.filter fun z => z < f a).card ≤ (S.filter fun z => z < f b).card := by
    intro x y h
    exact card_le_card (by intro z hz; exact mem_filter.mpr ⟨(mem_filter.mp hz).1,
      (mem_filter.mp hz).2.trans_le h⟩)
  constructor
  · intro h
    by_contra hn
    have hh := mono b a (by omega)
    omega
  · intro h
    apply card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨?_,?_⟩
    · intro z hz
      exact mem_filter.mpr ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2.trans h⟩
    · intro hh
      have hm : f a ∈ S.filter (fun z => z < f b) :=
        mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),h⟩
      rw [← hh] at hm
      exact (lt_irrefl _) (mem_filter.mp hm).2

def rankOf (f : Fin 5 → ℤ) (a : Fin 5) : Fin 5 :=
  ⟨(((Finset.univ : Finset (Fin 5)).image f).filter fun z => z < f a).card, by
    let S := (Finset.univ : Finset (Fin 5)).image f
    have hlt : (S.filter fun z => z < f a).card < S.card := by
      apply card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _,?_⟩
      intro h
      have hm : f a ∈ S := mem_image_of_mem _ (mem_univ _)
      rw [← h] at hm
      exact (lt_irrefl _) (mem_filter.mp hm).2
    exact hlt.trans_le (card_image_le.trans (by simp))⟩

lemma rankOf_lt (f : Fin 5 → ℤ) (a b : Fin 5) :
    rankOf f a < rankOf f b ↔ f a < f b := rank_lt_iff f a b

lemma rankOf_eq (f : Fin 5 → ℤ) (a b : Fin 5) :
    rankOf f a = rankOf f b ↔ f a = f b := by
  constructor
  · intro h
    by_contra hn
    rcases lt_or_gt_of_ne hn with h'|h'
    · have hh := (rankOf_lt f a b).mpr h'
      rw [h] at hh
      exact (lt_irrefl _) hh
    · have hh := (rankOf_lt f b a).mpr h'
      rw [h] at hh
      exact (lt_irrefl _) hh
  · intro h
    apply Fin.ext
    simp [rankOf,h]

lemma rankOf_zero (f : Fin 5 → ℤ) (hpos : ∀ a, 0 ≤ f a) (hzero : f 0 = 0) :
    rankOf f 0 = 0 := by
  apply Fin.ext
  change (((Finset.univ : Finset (Fin 5)).image f).filter fun z => z < f 0).card = 0
  rw [card_eq_zero]
  ext z
  simp only [mem_filter,mem_image,mem_univ,true_and,notMem_empty,iff_false]
  intro ⟨⟨a,he⟩,hz⟩
  rw [← he] at hz
  have := hpos a
  omega

lemma cofactor_mem {A : Finset ℕ} {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) :
    a/a.gcd b ∈ cofactorSet A :=
  mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩

lemma cofactor_pos {A : Finset ℕ} (ha : ∀ a ∈ A, 0 < a) {q : ℕ} (hq : q ∈ cofactorSet A) :
    0 < q := by
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hq
  have h := ha a (mem_product.mp hab).1
  exact Nat.div_pos (Nat.le_of_dvd h (Nat.gcd_dvd_left a b)) (Nat.gcd_pos_of_pos_left b h)

theorem actual_model (A : Finset ℕ) (ha : ∀ a ∈ A, 0 < a)
    (hn : A.card = 6) (hq : (cofactorSet A).card = 5) : Nonempty Model := by
  let ao := A.orderIsoOfFin hn
  let qo := (cofactorSet A).orderIsoOfFin hq
  let a : Fin 6 → ℕ := fun i => (ao i).val
  let q : Fin 5 → ℕ := fun i => (qo i).val
  have haA : ∀ i, a i ∈ A := fun i => (ao i).property
  have hqQ : ∀ i, q i ∈ cofactorSet A := fun i => (qo i).property
  have hap : ∀ i, 0 < a i := fun i => ha _ (haA i)
  have hqp : ∀ i, 0 < q i := fun i => cofactor_pos ha (hqQ i)
  have hqa : StrictMono q := fun i j hij => qo.strictMono hij
  have haa : StrictMono a := fun i j hij => ao.strictMono hij
  have h1 : (1 : ℕ) ∈ cofactorSet A := by
    have h := cofactor_mem (haA 0) (haA 0)
    simpa [Nat.gcd_self,Nat.div_self (hap 0)] using h
  have hz : q 0 = 1 := by
    let t := qo.symm ⟨1,h1⟩
    have ht : q t = 1 := congrArg Subtype.val (qo.apply_symm_apply ⟨1,h1⟩)
    have hle := hqa.monotone (show 0 ≤ t by omega)
    rw [ht] at hle
    have := hqp 0
    omega
  let lab : Fin 6 → Fin 6 → Fin 5 := fun i j =>
    qo.symm ⟨a i / (a i).gcd (a j),cofactor_mem (haA i) (haA j)⟩
  have hlab : ∀ i j, q (lab i j) = a i / (a i).gcd (a j) := by
    intro i j
    exact congrArg Subtype.val (qo.apply_symm_apply _)
  have hord : ∀ i j : Fin 6, j < i → lab j i < lab i j := by
    intro i j hij
    apply hqa.lt_iff_lt.mp
    rw [hlab,hlab,Nat.gcd_comm (a j) (a i)]
    have h1 := Nat.div_mul_cancel (Nat.gcd_dvd_left (a i) (a j))
    have h2 := Nat.div_mul_cancel (Nat.gcd_dvd_right (a i) (a j))
    have hlt := haa hij
    by_contra h
    have hle := Nat.mul_le_mul_right ((a i).gcd (a j)) (Nat.le_of_not_gt h)
    omega
  have hp : ∀ c : Fin 4, ∃ p : ℕ, 0 < (q c.succ).factorization p := by
    intro c
    by_contra h
    have he : valuations (q c.succ) = valuations 1 := by
      funext p
      have hn : ¬ 0 < (q c.succ).factorization p := fun hh => h ⟨p,hh⟩
      simp [valuations,show (q c.succ).factorization p = 0 by omega]
    have hq1 := valuations_inj (hqp c.succ).ne' (by decide) he
    have hlt := hqa (Fin.succ_pos c)
    omega
  choose pi hpi using hp
  let f : Fin 4 → Fin 5 → ℤ := fun c l => valuations (q l) (pi c)
  let x : Fin 4 → Fin 6 → ℤ := fun c i => valuations (a i) (pi c)
  have f0 : ∀ c, f c 0 = 0 := by intro c; simp [f,hz,valuations]
  have fpos : ∀ c l, 0 ≤ f c l := by intro c l; exact Int.natCast_nonneg _
  have feval : ∀ c i j, f c (lab i j) = max (x c i-x c j) 0 := by
    intro c i j
    dsimp only [f,x]
    rw [hlab,valuation_cofactor (hap i).ne' (hap j).ne']
    rfl
  let r := fun c => rankOf (f c)
  let d := fun c i j => r c (lab i j)
  have rzero : ∀ c, r c 0 = 0 := fun c => rankOf_zero (f c) (fpos c) (f0 c)
  have dz : ∀ c i j, d c i j = 0 ↔ x c i ≤ x c j := by
    intro c i j
    change rankOf (f c) (lab i j) = 0 ↔ _
    rw [← rzero c,rankOf_eq,feval,f0]
    omega
  have dlt : ∀ c i j u v, d c i j < d c u v ↔
      max (x c i-x c j) 0 < max (x c u-x c v) 0 := by
    intro c i j u v
    exact ((rankOf_lt (f c) (lab i j) (lab u v)).trans (by rw [feval,feval]))
  have deq : ∀ c i j u v, d c i j = d c u v ↔
      max (x c i-x c j) 0 = max (x c u-x c v) 0 := by
    intro c i j u v
    exact ((rankOf_eq (f c) (lab i j) (lab u v)).trans (by rw [feval,feval]))
  refine ⟨⟨lab,r,d,hord,rzero,fun _ _ _ => rfl,?_,?_,?_,?_,?_⟩⟩
  · intro c i j
    rw [dz,dz]
    omega
  · intro c i j k h1 h2
    exact (dz c i k).mpr ((dz c i j).mp h1 |>.trans ((dz c j k).mp h2))
  · intro c i j k h1 h2
    have h1' : x c j < x c i := by
      by_contra h
      have h' := (dz c i j).mpr (by omega)
      omega
    have h2' : x c k < x c j := by
      by_contra h
      have h' := (dz c j k).mpr (by omega)
      omega
    rw [dlt,dlt]
    omega
  · intro c i j k h1 h2
    have h := le_antisymm ((dz c i j).mp h1) ((dz c j i).mp h2)
    rw [deq,deq,h]
    simp
  · intro c
    rw [← rzero c]
    change rankOf (f c) 0 < rankOf (f c) c.succ
    rw [rankOf_lt,f0]
    change 0 < ((q c.succ).factorization (pi c) : ℤ)
    exact_mod_cast hpi c

#print axioms actual_model
end
end Erdos539Exact
