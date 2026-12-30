import GreenLemma16
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Signed residue occupancy for finite B₃ sets

Independent implementation using the existing GreenB3 permutation API.
Inspired by the mathematical pair-window argument of Ignacio Rosales,
Iro007/erdos-41-b3-density at 84d74edf9a5ae7a871f933b6c8da5f3a0d9ba220,
and the B_h deficit method of An-Ping Li, arXiv:1102.1836.
No donor source code is copied. The signed and residue capacity ledger includes
negative labels and repeated first/second summands.

This is a finite counting certificate, not an infinite #41 resolution or a
new asymptotic B₃ coefficient.
-/

open Finset
open GreenB3

namespace SignedResidue241

abbrev Triple := ℤ × ℤ × ℤ

/-- One positive and two negative summands. -/
def label (p : Triple) : ℤ := p.2.2 - p.1 - p.2.1

def residue {m : ℕ} (p : Triple) : ZMod m := (label p : ZMod m)

def residueClass {m : ℕ} (A : Finset ℤ) (s : ZMod m) : Finset ℤ :=
  A.filter fun a => (a : ZMod m) = s

def nClass {m : ℕ} (A : Finset ℤ) (s : ZMod m) : ℕ :=
  (residueClass A s).card

def ordered {m : ℕ} (A : Finset ℤ) (r : ZMod m) : Finset Triple :=
  (A ×ˢ A ×ˢ A).filter fun p => residue p = r

def sorted {m : ℕ} (A : Finset ℤ) (r : ZMod m) : Finset Triple :=
  (ordered A r).filter fun p => p.1 ≤ p.2.1

def diagonal {m : ℕ} (A : Finset ℤ) (r : ZMod m) : Finset Triple :=
  (ordered A r).filter fun p => p.1 = p.2.1

def genuine {m : ℕ} (A : Finset ℤ) (r : ZMod m) : Finset Triple :=
  (sorted A r).filter fun p => p.2.2 ≠ p.1 ∧ p.2.2 ≠ p.2.1

def degenerate {m : ℕ} (A : Finset ℤ) (r : ZMod m) : Finset Triple :=
  (sorted A r).filter fun p => p.2.2 = p.1 ∨ p.2.2 = p.2.1

theorem mem_ordered {m : ℕ} {A : Finset ℤ} {r : ZMod m} {p : Triple} :
    p ∈ ordered A r ↔ p.1 ∈ A ∧ p.2.1 ∈ A ∧ p.2.2 ∈ A ∧ residue p = r := by
  simp [ordered, and_assoc]

theorem mem_sorted {m : ℕ} {A : Finset ℤ} {r : ZMod m} {p : Triple} :
    p ∈ sorted A r ↔ p ∈ ordered A r ∧ p.1 ≤ p.2.1 := by simp [sorted]

theorem mem_diagonal {m : ℕ} {A : Finset ℤ} {r : ZMod m} {p : Triple} :
    p ∈ diagonal A r ↔ p ∈ ordered A r ∧ p.1 = p.2.1 := by simp [diagonal]

theorem mem_genuine {m : ℕ} {A : Finset ℤ} {r : ZMod m} {p : Triple} :
    p ∈ genuine A r ↔ p ∈ sorted A r ∧ p.2.2 ≠ p.1 ∧ p.2.2 ≠ p.2.1 := by
  simp [genuine]

theorem mem_degenerate {m : ℕ} {A : Finset ℤ} {r : ZMod m} {p : Triple} :
    p ∈ degenerate A r ↔ p ∈ sorted A r ∧ (p.2.2 = p.1 ∨ p.2.2 = p.2.1) := by
  simp [degenerate]

/-- Distinct canonical genuine triples have distinct actual signed integer labels. -/
theorem genuine_injective {m : ℕ} {A : Finset ℤ} {r : ZMod m} (hA : IsB3 A) :
    Set.InjOn label ↑(genuine A r) := by
  rintro ⟨a,b,c⟩ hp ⟨x,y,z⟩ hq he
  simp only [mem_coe, mem_genuine, mem_sorted, mem_ordered] at hp hq
  obtain ⟨⟨⟨ha,hb,hc,_⟩,hab⟩,hca,hcb⟩ := hp
  obtain ⟨⟨⟨hx,hy,hz,_⟩,hxy⟩,hzy,hzx⟩ := hq
  change c-a-b = z-x-y at he
  have hperm := hA.perm ha hb hz hx hy hc (by omega)
  have hax : a=x := by rcases hperm with h|h|h|h|h|h <;> omega
  have hby : b=y := by rcases hperm with h|h|h|h|h|h <;> omega
  have hcz : c=z := by omega
  exact Prod.ext hax (Prod.ext hby hcz)

/-- A genuine signed label cannot lie in the negative of the original set:
padding the apparent two-sum equality gives a forbidden B₃ collision. -/
theorem genuine_avoids_negative {m : ℕ} {A : Finset ℤ} {r : ZMod m}
    (hA : IsB3 A) {p : Triple} (hp : p ∈ genuine A r) {d : ℤ} (hd : d ∈ A) :
    label p ≠ -d := by
  rcases p with ⟨a,b,c⟩
  simp only [mem_genuine, mem_sorted, mem_ordered] at hp
  obtain ⟨⟨⟨ha,hb,hc,_⟩,_⟩,hca,hcb⟩ := hp
  intro he
  change c-a-b = -d at he
  have hperm := hA.perm ha hb hc hc hd hc (by omega)
  rcases hperm with h|h|h|h|h|h <;> omega

private def sortPair (a b c : ℤ) : Triple := (min a b,max a b,c)

private theorem sortPair_label (a b c : ℤ) : label (sortPair a b c)=c-a-b := by
  by_cases h : a≤b
  · simp [sortPair,label,min_eq_left h,max_eq_right h]
  · have h' : b≤a := by omega
    simp [sortPair,label,min_eq_right h',max_eq_left h'] <;> omega

private theorem sortPair_genuine_unit {A : Finset ℤ} {a b c : ℤ}
    (ha : a∈A) (hb : b∈A) (hc : c∈A) (hca : c≠a) (hcb : c≠b) :
    sortPair a b c∈genuine A (0 : ZMod 1) := by
  letI : Subsingleton (ZMod 1) := ZMod.subsingleton_iff.mpr rfl
  have hres : residue (sortPair a b c) = (0 : ZMod 1) := Subsingleton.elim _ _
  by_cases h : a≤b
  · have he : sortPair a b c=(a,b,c) := by simp [sortPair,min_eq_left h,max_eq_right h]
    rw [he] at hres ⊢
    exact mem_genuine.mpr ⟨mem_sorted.mpr ⟨mem_ordered.mpr ⟨ha,hb,hc,hres⟩,h⟩,hca,hcb⟩
  · have h' : b≤a := by omega
    have he : sortPair a b c=(b,a,c) := by simp [sortPair,min_eq_right h',max_eq_left h']
    rw [he] at hres ⊢
    exact mem_genuine.mpr ⟨mem_sorted.mpr ⟨mem_ordered.mpr ⟨hb,ha,hc,hres⟩,h'⟩,hcb,hca⟩

/-- Exact finite converse: the unrefined signed image is injective and
omits −A precisely for B₃. Negative-label exclusion handles overlapping
triple sums, not just disjoint ones. -/
theorem b3_iff_signed_certificate (A : Finset ℤ) :
    IsB3 A ↔ Set.InjOn label ↑(genuine A (0 : ZMod 1)) ∧
      ∀ p∈genuine A (0 : ZMod 1), ∀ d∈A, label p ≠ -d := by
  constructor
  · intro h
    exact ⟨genuine_injective h,fun p hp d hd => genuine_avoids_negative h hp hd⟩
  · rintro ⟨hinj,havoid⟩
    have hB2 : ∀ a∈A, ∀ b∈A, ∀ c∈A, ∀ d∈A, a+b=c+d →
        (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
      intro a ha b hb c hc d hd he
      by_cases hca : c=a
      · exact Or.inl ⟨hca.symm,by omega⟩
      · by_cases hcb : c=b
        · exact Or.inr ⟨by omega,hcb.symm⟩
        · exact False.elim (havoid _ (sortPair_genuine_unit ha hb hc hca hcb) d hd
            (by rw [sortPair_label]; omega))
    apply (isB3_iff_isB3Perm A).mpr
    intro a ha b hb c hc d hd e he f hf hsum
    by_cases hcd : c=d
    · have h := hB2 a ha b hb e he f hf (by omega)
      rcases h with h|h <;> omega
    · by_cases hce : c=e
      · have h := hB2 a ha b hb d hd f hf (by omega)
        rcases h with h|h <;> omega
      · by_cases hfa : f=a
        · have h := hB2 b hb c hc d hd e he (by omega)
          rcases h with h|h <;> omega
        · by_cases hfb : f=b
          · have h := hB2 a ha c hc d hd e he (by omega)
            rcases h with h|h <;> omega
          · have h1 := sortPair_genuine_unit ha hb hf hfa hfb
            have h2 := sortPair_genuine_unit hd he hc hcd hce
            have heq : label (sortPair a b f)=label (sortPair d e c) := by
              rw [sortPair_label,sortPair_label]
              omega
            have hp := hinj h1 h2 heq
            have hfc : f=c := congrArg (fun p : Triple => p.2.2) hp
            have h := hB2 a ha b hb d hd e he (by omega)
            rcases h with h|h <;> omega

section Counting

variable {m : ℕ} [NeZero m]

private theorem class_eq {a b c : ℤ} {r s t : ZMod m}
    (ha : (a : ZMod m) = s) (hb : (b : ZMod m) = t) :
    residue (a,b,c) = r ↔ (c : ZMod m) = r+s+t := by
  change ((c-a-b : ℤ) : ZMod m) = r ↔ (c : ZMod m) = r+s+t
  simp only [Int.cast_sub,ha,hb]
  constructor
  · intro h
    calc
      (c : ZMod m) = (c : ZMod m)-s-t+s+t := by abel
      _ = _ := by rw [h]
  · intro h
    rw [h]
    abel

/-- Ordered residue triples: group the first two summands by their
actual residue classes, with the third residue determined. -/
theorem ordered_count (A : Finset ℤ) (r : ZMod m) :
    (ordered A r).card =
      ∑ s : ZMod m, ∑ t : ZMod m, nClass A s * nClass A t * nClass A (r+s+t) := by
  classical
  let key : Triple → ZMod m × ZMod m := fun p => ((p.1 : ZMod m),(p.2.1 : ZMod m))
  have hmaps : Set.MapsTo key ↑(ordered A r) ↑(univ : Finset (ZMod m × ZMod m)) := by
    intro p hp
    simp
  have hf (u : ZMod m × ZMod m) :
      ((ordered A r).filter fun p => key p = u) =
        residueClass A u.1 ×ˢ residueClass A u.2 ×ˢ residueClass A (r+u.1+u.2) := by
    rcases u with ⟨s,t⟩
    ext p
    rcases p with ⟨a,b,c⟩
    simp only [mem_filter, mem_ordered, key, Prod.mk.injEq, mem_product, residueClass]
    constructor
    · rintro ⟨⟨ha,hb,hc,hr⟩,hs,ht⟩
      exact ⟨⟨ha,hs⟩,⟨hb,ht⟩,⟨hc,(class_eq hs ht).mp hr⟩⟩
    · rintro ⟨⟨ha,hs⟩,⟨hb,ht⟩,⟨hc,hr⟩⟩
      exact ⟨⟨ha,hb,hc,(class_eq hs ht).mpr hr⟩,hs,ht⟩
  rw [card_eq_sum_card_fiberwise hmaps]
  simp only [hf, card_product, Fintype.sum_prod_type, nClass, Nat.mul_assoc]

/-- Equal first-two summands contribute one diagonal correction, not two. -/
theorem diagonal_count (A : Finset ℤ) (r : ZMod m) :
    (diagonal A r).card =
      ∑ s : ZMod m, nClass A s * nClass A (r+s+s) := by
  classical
  let key : Triple → ZMod m := fun p => (p.1 : ZMod m)
  have hmaps : Set.MapsTo key ↑(diagonal A r) ↑(univ : Finset (ZMod m)) := by
    intro p hp
    simp
  rw [card_eq_sum_card_fiberwise hmaps]
  apply sum_congr rfl
  intro s hs
  rw [nClass,nClass,←card_product]
  refine card_nbij' (fun p : Triple => (p.1,p.2.2))
    (fun p : ℤ × ℤ => (p.1,p.1,p.2)) ?_ ?_ ?_ ?_
  · rintro ⟨a,b,c⟩ hp
    simp only [mem_coe,mem_filter,mem_diagonal,mem_ordered,key,mem_product,residueClass] at hp ⊢
    obtain ⟨⟨⟨ha,hb,hc,hr⟩,hab⟩,has⟩ := hp
    subst b
    exact ⟨⟨ha,has⟩,⟨hc,(class_eq has has).mp hr⟩⟩
  · rintro ⟨a,c⟩ hp
    simp only [mem_coe,mem_product,residueClass,mem_filter,mem_diagonal,mem_ordered,key] at hp ⊢
    exact ⟨⟨⟨hp.1.1,hp.1.1,hp.2.1,(class_eq hp.1.2 hp.1.2).mpr hp.2.2⟩,rfl⟩,hp.1.2⟩
  · rintro ⟨a,b,c⟩ hp
    simp only [mem_coe,mem_filter,mem_diagonal] at hp
    subst b
    rfl
  · rintro ⟨a,c⟩ _
    rfl

end Counting

private def lower {m : ℕ} (A : Finset ℤ) (r : ZMod m) : Finset Triple :=
  (ordered A r).filter fun p => p.1 < p.2.1

private def upper {m : ℕ} (A : Finset ℤ) (r : ZMod m) : Finset Triple :=
  (ordered A r).filter fun p => p.2.1 < p.1

private theorem lower_upper_card {m : ℕ} (A : Finset ℤ) (r : ZMod m) :
    (lower A r).card = (upper A r).card := by
  refine card_nbij' (fun p : Triple => (p.2.1,p.1,p.2.2))
    (fun p : Triple => (p.2.1,p.1,p.2.2)) ?_ ?_ ?_ ?_
  · rintro ⟨a,b,c⟩ hp
    simp only [mem_coe,lower,upper,mem_filter,mem_ordered] at hp ⊢
    obtain ⟨⟨ha,hb,hc,hr⟩,hab⟩ := hp
    refine ⟨⟨hb,ha,hc,?_⟩,hab⟩
    change ((c-b-a : ℤ) : ZMod m)=r
    rw [show c-b-a=c-a-b by omega]
    exact hr
  · rintro ⟨a,b,c⟩ hp
    simp only [mem_coe,lower,upper,mem_filter,mem_ordered] at hp ⊢
    obtain ⟨⟨ha,hb,hc,hr⟩,hab⟩ := hp
    refine ⟨⟨hb,ha,hc,?_⟩,hab⟩
    change ((c-b-a : ℤ) : ZMod m)=r
    rw [show c-b-a=c-a-b by omega]
    exact hr
  · rintro ⟨a,b,c⟩ _
    rfl
  · rintro ⟨a,b,c⟩ _
    rfl

/-- Symmetric orders and the diagonal give the exact two-to-one identity. -/
theorem ordered_diagonal_eq_twice_sorted {m : ℕ} (A : Finset ℤ) (r : ZMod m) :
    (ordered A r).card+(diagonal A r).card=2*(sorted A r).card := by
  classical
  have hs : sorted A r = lower A r ∪ diagonal A r := by
    ext p
    simp only [mem_sorted,mem_union,lower,mem_filter,mem_diagonal]
    constructor
    · rintro ⟨hp,hle⟩
      rcases lt_or_eq_of_le hle with h|h
      · exact Or.inl ⟨hp,h⟩
      · exact Or.inr ⟨hp,h⟩
    · rintro (⟨hp,h⟩|⟨hp,h⟩)
      · exact ⟨hp,h.le⟩
      · exact ⟨hp,h.le⟩
  have hd : Disjoint (lower A r) (diagonal A r) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    simp only [lower,mem_filter,mem_diagonal] at hp hq
    omega
  have ho : ordered A r = sorted A r ∪ upper A r := by
    ext p
    simp only [mem_union,mem_sorted,upper,mem_filter]
    constructor
    · intro hp
      rcases le_or_gt p.1 p.2.1 with h|h
      · exact Or.inl ⟨hp,h⟩
      · exact Or.inr ⟨hp,h⟩
    · rintro (⟨hp,_⟩|⟨hp,_⟩) <;> exact hp
  have hu : Disjoint (sorted A r) (upper A r) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    simp only [mem_sorted,upper,mem_filter] at hp hq
    omega
  have h1 := congrArg Finset.card hs
  rw [card_union_of_disjoint hd] at h1
  have h2 := congrArg Finset.card ho
  rw [card_union_of_disjoint hu,←lower_upper_card A r] at h2
  omega

private def badMap (p : Triple) : ℤ × ℤ :=
  (if p.2.2 = p.1 then p.2.1 else p.1,p.2.2)

private def badInv (p : ℤ × ℤ) : Triple :=
  (min p.1 p.2,max p.1 p.2,p.2)

private theorem badMap_residue {m : ℕ} {a b c : ℤ} {r : ZMod m}
    (hr : residue (a,b,c) = r) (hc : c=a ∨ c=b) :
    ((badMap (a,b,c)).1 : ZMod m) = -r := by
  by_cases hca : c=a
  · have he : -(b : ZMod m)=r := by
      subst c
      simpa [residue,label] using hr
    simpa [badMap,hca] using congrArg Neg.neg he
  · have hcb : c=b := hc.resolve_left hca
    have he : -(a : ZMod m)=r := by
      subst c
      change ((b-a-b : ℤ) : ZMod m)=r at hr
      rw [show b-a-b = -a by omega,Int.cast_neg] at hr
      exact hr
    simpa [badMap,hca] using congrArg Neg.neg he

/-- Each degenerate sorted triple has a unique canceled copy and a remaining
summand of residue −r; this bijection includes the all-equal case once. -/
theorem degenerate_count {m : ℕ} (A : Finset ℤ) (r : ZMod m) :
    (degenerate A r).card=A.card*nClass A (-r) := by
  classical
  rw [Nat.mul_comm,nClass,←card_product]
  refine card_nbij' badMap badInv ?_ ?_ ?_ ?_
  · rintro ⟨a,b,c⟩ hp
    simp only [mem_coe,mem_degenerate,mem_sorted,mem_ordered,mem_product,
      residueClass,mem_filter] at hp ⊢
    obtain ⟨⟨⟨ha,hb,hc,hr⟩,hab⟩,hcab⟩ := hp
    exact ⟨⟨by by_cases h : c=a <;> simp [badMap,h,ha,hb],
      badMap_residue hr hcab⟩,hc⟩
  · rintro ⟨x,y⟩ hp
    simp only [mem_coe,mem_product,residueClass,mem_filter] at hp
    obtain ⟨⟨hx,hr⟩,hy⟩ := hp
    simp only [mem_coe,mem_degenerate,mem_sorted,mem_ordered,badInv]
    by_cases hxy : x≤y
    · simp only [min_eq_left hxy,max_eq_right hxy]
      refine ⟨⟨⟨hx,hy,hy,?_⟩,hxy⟩,Or.inr rfl⟩
      change ((y-x-y : ℤ) : ZMod m)=r
      rw [show y-x-y = -x by omega,Int.cast_neg,hr,neg_neg]
    · have hyx : y≤x := by omega
      simp only [min_eq_right hyx,max_eq_left hyx]
      refine ⟨⟨⟨hy,hx,hy,?_⟩,hyx⟩,Or.inl rfl⟩
      change ((y-y-x : ℤ) : ZMod m)=r
      rw [show y-y-x = -x by omega,Int.cast_neg,hr,neg_neg]
  · rintro ⟨a,b,c⟩ hp
    simp only [mem_coe,mem_degenerate,mem_sorted] at hp
    obtain ⟨⟨_,hab⟩,hc⟩ := hp
    by_cases he : c=a
    · subst c
      simp [badMap,badInv,min_eq_right hab,max_eq_left hab]
    · have hcb := hc.resolve_left he
      subst c
      simp [badMap,badInv,he,min_eq_left hab,max_eq_right hab]
  · rintro ⟨x,y⟩ _
    by_cases hxy : x≤y
    · by_cases he : y=x
      · subst y
        simp [badMap,badInv]
      · simp [badMap,badInv,min_eq_left hxy,max_eq_right hxy,he]
    · have hyx : y≤x := by omega
      simp [badMap,badInv,min_eq_right hyx,max_eq_left hyx]

/-- Exact genuine occupancy, prior to any B₃ assumption. Expressed doubled,
so the equality never performs truncated natural subtraction. -/
theorem genuine_count_doubled {m : ℕ} [NeZero m] (A : Finset ℤ) (r : ZMod m) :
    2*(genuine A r).card+2*A.card*nClass A (-r) =
      (∑ s : ZMod m, ∑ t : ZMod m, nClass A s*nClass A t*nClass A (r+s+t))+
      ∑ s : ZMod m, nClass A s*nClass A (r+s+s) := by
  classical
  have he : sorted A r = genuine A r ∪ degenerate A r := by
    ext p
    simp only [mem_union,mem_genuine,mem_degenerate]
    tauto
  have hd : Disjoint (genuine A r) (degenerate A r) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    simp only [mem_genuine,mem_degenerate] at hp hq
    tauto
  have h := congrArg Finset.card he
  rw [card_union_of_disjoint hd,degenerate_count] at h
  rw [←ordered_count,←diagonal_count,ordered_diagonal_eq_twice_sorted,h]
  ring

/-- The actual integer window of signed labels restricted to one residue. -/
def residueWindow {m : ℕ} (lo hi : ℤ) (r : ZMod m) : Finset ℤ :=
  (Icc lo hi).filter fun a => (a : ZMod m) = r

/-- Non-recycled signed capacity: the genuine image and negative original
labels are disjoint in the same residue and same endpoint interval. -/
theorem signed_residue_capacity {m : ℕ} {A : Finset ℤ} {L U : ℤ} (hLU : L≤U)
    (hA : IsB3 A) (hwindow : ∀ a∈A,L≤a ∧ a≤U) (r : ZMod m) :
    (genuine A r).card+nClass A (-r) ≤
      (residueWindow (L-2*U) (U-2*L) r).card := by
  classical
  let G := (genuine A r).image label
  let N := (residueClass A (-r)).image (fun a => -a)
  have hd : Disjoint G N := by
    rw [Finset.disjoint_left]
    intro x hx hn
    obtain ⟨p,hp,he⟩ := mem_image.mp hx
    obtain ⟨a,ha,he'⟩ := mem_image.mp hn
    exact genuine_avoids_negative hA hp (mem_filter.mp ha).1 (he.trans he'.symm)
  have hG : G ⊆ residueWindow (L-2*U) (U-2*L) r := by
    intro x hx
    obtain ⟨⟨a,b,c⟩,hp,rfl⟩ := mem_image.mp hx
    simp only [mem_genuine,mem_sorted,mem_ordered] at hp
    obtain ⟨⟨⟨ha,hb,hc,hr⟩,_⟩,_,_⟩ := hp
    have h1 := hwindow a ha
    have h2 := hwindow b hb
    have h3 := hwindow c hc
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by unfold label; omega,by unfold label; omega⟩,hr⟩
  have hN : N ⊆ residueWindow (L-2*U) (U-2*L) r := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨ha,hr⟩ := mem_filter.mp ha
    have h1 := hwindow a ha
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
    change (a : ZMod m) = -r at hr
    simp [hr]
  have hc := card_le_card (show G∪N ⊆ residueWindow (L-2*U) (U-2*L) r from
    union_subset hG hN)
  rw [card_union_of_disjoint hd] at hc
  change ((genuine A r).image label).card+
    ((residueClass A (-r)).image fun a => -a).card ≤ _ at hc
  rw [card_image_of_injOn (genuine_injective hA),card_image_of_injective _
    (fun a b h => by omega)] at hc
  exact hc

/-- The shifted cubic residue ledger cannot exceed the actual same-residue
capacity after charging all negative original labels. -/
theorem cubic_residue_capacity {m : ℕ} [NeZero m] {A : Finset ℤ} {L U : ℤ} (hLU : L≤U)
    (hA : IsB3 A) (hwindow : ∀ a∈A,L≤a ∧ a≤U) (r : ZMod m) :
    (∑ s : ZMod m, ∑ t : ZMod m, nClass A s*nClass A t*nClass A (r+s+t))+
      (∑ s : ZMod m, nClass A s*nClass A (r+s+s))+2*nClass A (-r) ≤
      2*(residueWindow (L-2*U) (U-2*L) r).card+2*A.card*nClass A (-r) := by
  rw [←genuine_count_doubled]
  have h := signed_residue_capacity hLU hA hwindow r
  omega

/-- A positive half-open pair window, with arbitrary signed-residue filter. -/
def positiveWindow {m : ℕ} (A : Finset ℤ) (h : ℤ) (r : ZMod m) : Finset Triple :=
  (sorted A r).filter fun p => 0<p.1 ∧ 0≤label p ∧ label p<h

/-- Rosales's positive pair window sharpened by residue capacity. -/
theorem positive_window_capacity {m : ℕ} {A : Finset ℤ} (hA : IsB3 A)
    (h : ℤ) (r : ZMod m) :
    (positiveWindow A h r).card ≤ ((Ico 0 h).filter fun a => (a : ZMod m)=r).card := by
  have hg : positiveWindow A h r ⊆ genuine A r := by
    intro p hp
    simp only [positiveWindow,mem_filter] at hp
    have hs := (mem_sorted.mp hp.1).2
    have hl := hp.2.2.1
    unfold label at hl
    exact mem_genuine.mpr ⟨hp.1,by omega,by omega⟩
  refine card_le_card_of_injOn label ?_ ((genuine_injective hA).mono (fun _ hp => hg hp))
  intro p hp
  simp only [mem_coe,positiveWindow,mem_filter] at hp
  have hr := (mem_ordered.mp (mem_sorted.mp hp.1).1).2.2.2
  exact mem_filter.mpr ⟨mem_Ico.mpr hp.2.2,hr⟩

/-- Residue classes partition a finite set. -/
theorem nClass_sum {m : ℕ} [NeZero m] (A : Finset ℤ) :
    ∑ r : ZMod m, nClass A r = A.card := by
  classical
  have hmaps : Set.MapsTo (fun a : ℤ => (a : ZMod m)) ↑A ↑(univ : Finset (ZMod m)) := by
    intro a ha
    simp
  exact (card_eq_sum_card_fiberwise hmaps).symm

private theorem parity_univ : (univ : Finset (ZMod 2)) = {0,1} := by decide

private theorem parity_total (A : Finset ℤ) :
    nClass A (0 : ZMod 2)+nClass A (1 : ZMod 2)=A.card := by
  have h := nClass_sum (m:=2) A
  simpa [parity_univ] using h

/-- Even-minus-odd signed occupancy, in an exact doubled integer form.
Delta is the even-minus-odd population of A. -/
theorem parity_charge_doubled (A : Finset ℤ) :
    2*((genuine A (0 : ZMod 2)).card : ℤ)-2*((genuine A (1 : ZMod 2)).card : ℤ) =
      ((nClass A (0 : ZMod 2) : ℤ) - nClass A (1 : ZMod 2))^3 -
        (A.card : ℤ)*((nClass A (0 : ZMod 2) : ℤ)-nClass A (1 : ZMod 2)) := by
  have h0 := genuine_count_doubled A (0 : ZMod 2)
  have h1 := genuine_count_doubled A (1 : ZMod 2)
  have hneg : -(1 : ZMod 2)=1 := by decide
  have hadd : (1 : ZMod 2)+1=0 := by decide
  simp [hneg,parity_univ,hadd] at h0 h1
  have htotal := parity_total A
  let e : ℤ := nClass A (0 : ZMod 2)
  let o : ℤ := nClass A (1 : ZMod 2)
  let G0 : ℤ := (genuine A (0 : ZMod 2)).card
  let G1 : ℤ := (genuine A (1 : ZMod 2)).card
  have ht : e+o=(A.card : ℤ) := by exact_mod_cast htotal
  have h0z := congrArg (fun n : ℕ => (n : ℤ)) h0
  have h1z := congrArg (fun n : ℕ => (n : ℤ)) h1
  push_cast at h0z h1z
  have h0' : 2*G0 + 2*(A.card : ℤ)*e =
      e*e*e+e*o*o+(o*e*o+o*o*e) + (e*e+o*e) := by
    dsimp [G0,e,o]
    nlinarith only [h0z]
  have h1' : 2*G1 + 2*(A.card : ℤ)*o =
      e*e*o+e*o*e+(o*e*e+o*o*o) + (e*o+o*o) := by
    dsimp [G1,e,o]
    nlinarith only [h1z]
  change 2*G0-2*G1=(e-o)^3-(A.card : ℤ)*(e-o)
  rw [←ht] at h0' h1' ⊢
  linear_combination h0'-h1'

/-- The unrefined positive window is the modulus-one instance. -/
theorem unrefined_positive_window {A : Finset ℤ} (hA : IsB3 A) (h : ℤ) :
    (positiveWindow A h (0 : ZMod 1)).card ≤ (Ico (0 : ℤ) h).card := by
  refine (positive_window_capacity hA h (0 : ZMod 1)).trans ?_
  exact card_le_card (filter_subset _ _)

/-- All three nonnegative labels of the falsifier (retaining multiplicity). -/
def controlA : Finset ℤ := {1,3,5}

theorem control_not_b3 : ¬ IsB3 controlA := by
  intro hA
  have h := hA.perm (a:=1) (b:=1) (c:=5) (d:=1) (e:=3) (f:=3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  norm_num at h

/-- The positive window contains exactly the triples of deficits 1,1,3
when the corresponding label is below its upper endpoint. -/
theorem control_prefix_exact (h : ℤ) :
    positiveWindow controlA h (0 : ZMod 1) =
      ({(1,1,3),(1,3,5),(1,1,5)} : Finset Triple).filter (fun p => label p < h) := by
  have he : ∀ (p : Triple), p ∈ sorted controlA (0 : ZMod 1) ∧
      0<p.1 ∧ 0≤label p ↔ p ∈ ({(1,1,3),(1,3,5),(1,1,5)} : Finset Triple) := by
    rintro ⟨a,b,c⟩
    simp only [mem_sorted,mem_ordered,controlA,mem_insert,mem_singleton,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨ha,hb,hc,_⟩,hab⟩,ha0,hl⟩
      rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
        rcases hc with rfl|rfl|rfl <;> norm_num [label] at * <;> tauto
    · rintro (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩) <;>
        norm_num [residue,label]
  ext p
  simp only [positiveWindow,mem_filter]
  rw [←he]
  tauto

/-- Every uncolored prefix budget passes although B₃ fails. -/
theorem control_all_prefixes (h : ℤ) (hh : 0≤h) :
    (positiveWindow controlA h (0 : ZMod 1)).card ≤ h.toNat := by
  rw [control_prefix_exact]
  by_cases h1 : 1<h
  · by_cases h3 : 3<h
    · norm_num [label,h1,h3] <;> omega
    · norm_num [label,h1,h3] <;> omega
  · have h3 : ¬ (3<h) := by omega
    norm_num [label,h1,h3]

/-- The odd residue of [0,2) has capacity one but two genuine triples.
This detects the collision missed by every uncolored prefix bound. -/
theorem control_odd_collision :
    (positiveWindow controlA 2 (1 : ZMod 2)).card=2 ∧
      ((Ico (0 : ℤ) 2).filter (fun a => (a : ZMod 2)=1)).card=1 := by
  decide

end SignedResidue241
