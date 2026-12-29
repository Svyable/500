/- Copyright 2026 Sven Hardy Benson. AI-assisted. SPDX-License-Identifier: Apache-2.0 -/
module
public import SharpOrthant
@[expose] public section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000
namespace Erdos539Sharp
noncomputable section
open scoped Classical
variable {ι α β : Type}
local instance (priority := 10000) pointEq (I:Type) : DecidableEq (I→ℝ) := Classical.decEq _
local instance (priority := 10000) pairEq (I J:Type) : DecidableEq ((I→ℝ)×(J→ℝ)) := Classical.decEq _

lemma stars (E : Finset α) (hE : E.Nonempty) (r : α → α → Prop)
    [DecidableRel r] (k : ℕ)
    (h : E.card*E.card ≤ k*((E ×ˢ E).filter (fun z => r z.1 z.2)).card) :
    ∃ x∈E, ∃ D : Finset α, D.Nonempty ∧ D ⊆ E ∧ E.card ≤ k*D.card ∧ ∀ y∈D, r x y := by
  obtain ⟨x,hx,hmax⟩ := E.exists_max_image (fun x => (E.filter (r x)).card) hE
  let D := E.filter (r x)
  let T := (E ×ˢ E).filter (fun z => r z.1 z.2)
  have hb : T.card ≤ E.card * D.card := by
    calc
      _ = ∑ u∈E,(T.filter (fun z => z.1=u)).card :=
        Finset.card_eq_sum_card_fiberwise (f:=Prod.fst)
          (fun z hz => (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1)
      _ ≤ ∑ _u∈E, D.card := by
        apply Finset.sum_le_sum
        intro u hu
        refine le_trans ?_ (hmax u hu)
        apply Finset.card_le_card_of_injOn Prod.snd
        · intro z hz
          obtain ⟨hzT,he⟩ := Finset.mem_filter.mp hz
          obtain ⟨hzE,hr⟩ := Finset.mem_filter.mp hzT
          exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hzE).2,he ▸ hr⟩
        · intro a ha b hb he
          exact Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) he
      _ = _ := by simp
  have hd : E.card ≤ k * D.card := by
    apply Nat.le_of_mul_le_mul_left _ hE.card_pos
    simpa only [Nat.mul_left_comm k E.card] using h.trans (Nat.mul_le_mul_left k hb)
  have hp : D.Nonempty := Finset.card_pos.mp (Nat.pos_of_mul_pos_left (hE.card_pos.trans_le hd))
  exact ⟨x,hx,D,hp,Finset.filter_subset _ _,hd,fun _ hy => (Finset.mem_filter.mp hy).2⟩

lemma two_stars [Fintype ι] (E : Finset (ι→ℝ)) (hE : E.Nonempty) :
    ∃ P : Finset ι, (∃ x∈E, ∃ D : Finset (ι→ℝ), D.Nonempty ∧ D ⊆ E ∧
       E.card ≤ 2^Fintype.card ι * D.card ∧ ∀ y∈D, signType x y = P) ∧
       (∃ y∈E, ∃ D : Finset (ι→ℝ), D.Nonempty ∧ D ⊆ E ∧
       E.card ≤ 2^Fintype.card ι * D.card ∧ ∀ x∈D, signType x y = P) := by
  obtain ⟨P,_,_,hs⟩ := large_fiber (E ×ˢ E) (Finset.univ : Finset (Finset ι))
    (hE.product hE) (fun p => signType p.1 p.2) (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_product,Finset.card_univ,Fintype.card_finset] at hs
  let r := fun x y => signType x y = P
  let _ : DecidableRel r := fun _ _ => Classical.propDecidable _
  let _ : DecidableRel (fun x y => r y x) := fun _ _ => Classical.propDecidable _
  refine ⟨P,stars E hE r _ hs,stars E hE (fun x y => r y x) _ ?_⟩
  refine le_trans hs (Nat.mul_le_mul_left _ ?_)
  apply Finset.card_le_card_of_injOn Prod.swap
  · intro z hz
    obtain ⟨hzE,hr⟩ := Finset.mem_filter.mp hz
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hzE
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb,ha⟩,hr⟩
  · exact Prod.swap_injective.injOn

def fullFiber (F : Finset α) (f : α → β) (c : ℕ) (u : α) : Prop :=
  F.card ≤ c*(F.filter fun x => f x = f u).card

lemma same_profile [DecidableEq β] (F E D : Finset α) (f : α → β) (k Q : ℕ)
    (hF:F.Nonempty) (hD:D.Nonempty) (hDE:D⊆E) (hEF:E⊆F)
    (hsize:F.card≤k*D.card) (hQ:(D.image f).card≤Q)
    (hmono:∀ u∈E,∀ v∈E,fullFiber F f (k*Q) u → fullFiber F f (k*Q) v) :
    (E.image f).card ≤ k*Q := by
  obtain ⟨b,_,hB,hb⟩ := large_fiber D (D.image f) hD f (fun x hx => Finset.mem_image_of_mem _ hx)
  obtain ⟨u,hu⟩ := hB
  obtain ⟨huD,he⟩ := @Finset.mem_filter _ (fun x => f x=b) (fun _ => Classical.propDecidable _) D u |>.mp hu
  subst b
  have hgood : fullFiber F f (k*Q) u := by
    unfold fullFiber
    rw [Nat.mul_assoc]
    refine hsize.trans (Nat.mul_le_mul_left k (hb.trans (Nat.mul_le_mul hQ ?_)))
    apply Finset.card_le_card
    let _ : DecidablePred (fun a => f a = f u) := fun _ => Classical.propDecidable _
    intro w hw
    obtain ⟨hwD,hfw⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨hEF (hDE hwD),hfw⟩
  apply large_fibers_card_le F _ hF f
  intro y hy
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
  exact hmono u (hDE huD) v hv hgood

def colours (d : ℕ) := 4^(2^d)
def tax (d : ℕ) := colours d * 2^d

lemma paired_split [Fintype ι] (F : Finset (ι→ℝ)) (hF:F.Nonempty)
    (Q : ℕ) (hQ:∀ x∈F,(plusLabels F x).card≤Q) :
    ∃ (P : Finset ι) (E : Finset (ι→ℝ)), E.Nonempty ∧ E⊆F ∧
      F.card≤colours (Fintype.card ι)*E.card ∧
      (rows (splitSet P E)).card≤tax (Fintype.card ι)*Q ∧
      (cols (splitSet P E)).card≤tax (Fintype.card ι)*Q := by
  let d := Fintype.card ι
  let k := tax d
  let l := fun (P:Finset ι) x => (splitPair P x).1
  let r := fun (P:Finset ι) x => (splitPair P x).2
  let f : (ι→ℝ) → (Finset ι → Bool × Bool) := fun x P =>
    (decide (fullFiber F (l P) (k*Q) x),decide (fullFiber F (r P) (k*Q) x))
  obtain ⟨c,_,hne,hs⟩ := large_fiber F Finset.univ hF f (fun _ _ => Finset.mem_univ _)
  let _ : DecidablePred (fun a => f a = c) := fun _ => Classical.propDecidable _
  let E := @Finset.filter _ (fun x => f x=c) (fun _ => Classical.propDecidable _) F
  have hE : E.Nonempty := hne
  have hEF : E⊆F := Finset.filter_subset _ _
  have hsz : F.card ≤ colours d * E.card := by
    have hcc : (Finset.univ : Finset (Finset ι → Bool × Bool)).card = colours d := by
      simp [colours,d]
    rw [hcc] at hs
    exact hs
  have hcol : ∀ x∈E,f x=c := fun _ hx => (Finset.mem_filter.mp hx).2
  have hbig : ∀ D : Finset (ι→ℝ), E.card ≤ 2^d*D.card → F.card ≤ k*D.card := by
    intro D hd
    unfold k tax
    rw [Nat.mul_assoc]
    exact hsz.trans (Nat.mul_le_mul_left _ hd)
  obtain ⟨P,⟨x,hx,D,hD,hDE,hd,hxy⟩,⟨y,hy,T,hT,hTE,ht,hyx⟩⟩ := two_stars E hE
  have hr (S : Finset (ι→ℝ)) : rows (splitSet P S) = S.image (l P) := by
    unfold rows splitSet
    ext u
    constructor
    · intro hu
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hw
      exact Finset.mem_image.mpr ⟨z,hz,rfl⟩
    · intro hu
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hu
      exact Finset.mem_image.mpr ⟨splitPair P z,Finset.mem_image.mpr ⟨z,hz,rfl⟩,rfl⟩
  have hc (S : Finset (ι→ℝ)) : cols (splitSet P S) = S.image (r P) := by
    unfold cols splitSet
    ext u
    constructor
    · intro hu
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hw
      exact Finset.mem_image.mpr ⟨z,hz,rfl⟩
    · intro hu
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hu
      exact Finset.mem_image.mpr ⟨splitPair P z,Finset.mem_image.mpr ⟨z,hz,rfl⟩,rfl⟩
  have he : ∀ u∈E, ∀ v∈E, f u P = f v P :=
    fun u hu v hv => congrFun ((hcol u hu).trans (hcol v hv).symm) P
  refine ⟨P,E,hE,hEF,hsz,?_,?_⟩
  · rw [hr]
    apply same_profile F E D (l P) k Q hF hD hDE hEF (hbig _ hd)
    · rw [←hr]
      refine (row_split_bound_plus (hDE.trans hEF) P x ?_).trans (hQ x (hEF hx))
      intro z hz i hi
      rw [← hxy z hz] at hi
      exact (Finset.mem_filter.mp hi).2
    · intro u hu v hv hu'
      have eq := congrArg Prod.fst (he u hu v hv)
      simpa [f,hu'] using eq
  · rw [hc]
    apply same_profile F E T (r P) k Q hF hT hTE hEF (hbig _ ht)
    · rw [←hc]
      refine (col_split_bound_plus (hTE.trans hEF) P y ?_).trans (hQ y (hEF hy))
      intro z hz i hi
      rw [← hyx z hz] at hi
      exact le_of_not_ge (fun h => hi (by simp [signType,h]))
    · intro u hu v hv hu'
      have eq := congrArg Prod.snd (he u hu v hv)
      simpa [f,hu'] using eq
end
end Erdos539Sharp
