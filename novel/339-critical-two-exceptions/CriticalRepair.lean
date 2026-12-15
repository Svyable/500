/- SPDX-License-Identifier: Apache-2.0
Exact critical-size repair graph for two distinct outside edges.
The abstract result applies to any two involutions with separating overlap.
-/
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Card

namespace CriticalRepair

open Finset Function

variable {α : Type*} [DecidableEq α]

def satellites (A B : Finset α) (f : α → α) : Finset α :=
  (A ∩ B).image f

def residual (A B : Finset α) (f : α → α) : Finset α :=
  A \ ((A ∩ B) ∪ satellites A B f)

def Graph (A B : Finset α) (f g : α → α) (x y : α) : Prop :=
  (x ∈ A ∧ y = f x) ∨ (x ∈ B ∧ y = g x)

def Cover (A B : Finset α) (f g : α → α) (X Y : Finset α) : Prop :=
  ∀ x y, Graph A B f g x y → x ∈ X ∨ y ∈ Y

omit [DecidableEq α] in
theorem involution_inj {f : α → α} {x y : α}
    (hx : f (f x) = x) (hy : f (f y) = y) (h : f x = f y) :
    x = y := by
  have h' := congrArg f h
  rw [hx,hy] at h'
  exact h'

theorem satellite_properties (A B : Finset α) (f : α → α)
    (hf : ∀ x ∈ A, f x ∈ A) (hinv : ∀ x ∈ A, f (f x) = x)
    (hsep : ∀ x ∈ A, x ∈ B → f x ∉ B) :
    satellites A B f ⊆ A ∧
      (satellites A B f).card = (A ∩ B).card ∧
      Disjoint (A ∩ B) (satellites A B f) := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    exact hf z (Finset.mem_inter.mp hz).1
  · apply Finset.card_image_of_injOn
    intro x hx y hy h
    exact involution_inj (hinv x (Finset.mem_inter.mp hx).1)
      (hinv y (Finset.mem_inter.mp hy).1) h
  · apply Finset.disjoint_left.mpr
    intro x hx hxJ
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hxJ
    exact hsep z (Finset.mem_inter.mp hz).1 (Finset.mem_inter.mp hz).2
      (Finset.mem_inter.mp hx).2

theorem residual_properties (A B : Finset α) (f : α → α)
    (hf : ∀ x ∈ A, f x ∈ A) (hinv : ∀ x ∈ A, f (f x) = x)
    (hsep : ∀ x ∈ A, x ∈ B → f x ∉ B) :
    (residual A B f).card + 2*(A ∩ B).card = A.card ∧
      ∀ x ∈ residual A B f, x ∈ A ∧ x ∉ B ∧ f x ∈ residual A B f := by
  have hJ := satellite_properties A B f hf hinv hsep
  refine ⟨?_,?_⟩
  · have hsub : (A ∩ B) ∪ satellites A B f ⊆ A := by
      intro x hx
      rcases Finset.mem_union.mp hx with h|h
      · exact (Finset.mem_inter.mp h).1
      · exact hJ.1 h
    have h := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_union_of_disjoint hJ.2.2,hJ.2.1] at h
    change (residual A B f).card + ((A ∩ B).card + (A ∩ B).card) = A.card at h
    omega
  · intro x hx
    have h := Finset.mem_sdiff.mp hx
    have hxA := h.1
    have hxI : x ∉ A ∩ B := fun hi => h.2 (Finset.mem_union.mpr (Or.inl hi))
    have hxJ : x ∉ satellites A B f := fun hj => h.2 (Finset.mem_union.mpr (Or.inr hj))
    refine ⟨hxA,fun hb => hxI (Finset.mem_inter.mpr ⟨hxA,hb⟩),?_⟩
    apply Finset.mem_sdiff.mpr
    refine ⟨hf x hxA,?_⟩
    intro hbad
    rcases Finset.mem_union.mp hbad with hi|hj
    · exact hxJ (Finset.mem_image.mpr ⟨f x,hi,hinv x hxA⟩)
    · obtain ⟨z,hz,he⟩ := Finset.mem_image.mp hj
      have hzA := (Finset.mem_inter.mp hz).1
      have hz' := involution_inj (hinv z hzA) (hinv x hxA) he
      exact hxI (hz' ▸ hz)

/-- An injection of disjoint pair obligations into the cover. -/
theorem pay_matching (A B M X Y : Finset α) (f g p : α → α)
    (hinj : Set.InjOn p (M : Set α))
    (hm : ∀ x ∈ M, Graph A B f g x (p x))
    (hc : Cover A B f g X Y) :
    M.card ≤ X.card+Y.card := by
  let pay : α → α ⊕ α := fun x => if x ∈ X then Sum.inl x else Sum.inr (p x)
  have hp : Set.MapsTo pay (M : Set α) (X.disjSum Y : Set (α ⊕ α)) := by
    intro x hx
    by_cases h : x ∈ X
    · simp [pay,h]
    · have hy := (hc x (p x) (hm x hx)).resolve_left h
      simpa [pay,h] using hy
  have hi : Set.InjOn pay (M : Set α) := by
    intro x hx y hy h
    by_cases hX : x ∈ X <;> by_cases hY : y ∈ X
    · simpa [pay,hX,hY] using h
    · simp [pay,hX,hY] at h
    · simp [pay,hX,hY] at h
    · exact hinj hx hy (by simpa [pay,hX,hY] using h)
  have h := Finset.card_le_card_of_injOn pay hp hi
  rwa [Finset.card_disjSum] at h

/-- Exact repair for the union of two partial involutions. On their common
domain each involution sends the input outside the other domain. -/
theorem sharp_two_involutions (A B : Finset α) (f g : α → α)
    (hf : ∀ x ∈ A, f x ∈ A) (hfi : ∀ x ∈ A, f (f x) = x)
    (hg : ∀ x ∈ B, g x ∈ B) (hgi : ∀ x ∈ B, g (g x) = x)
    (hfs : ∀ x ∈ A, x ∈ B → f x ∉ B)
    (hgs : ∀ x ∈ B, x ∈ A → g x ∉ A) :
    (∀ X Y, Cover A B f g X Y →
      A.card+B.card-2*(A∩B).card ≤ X.card+Y.card) ∧
    (∃ X Y, X ⊆ A∪B ∧ Y ⊆ A∪B ∧ Cover A B f g X Y ∧
      X.card+Y.card = A.card+B.card-2*(A∩B).card) := by
  let I := A∩B
  let J := satellites A B f
  let L := satellites B A g
  let R := residual B A g
  have hJ := satellite_properties A B f hf hfi hfs
  have hL := satellite_properties B A g hg hgi hgs
  have hR := residual_properties B A g hg hgi hgs
  have hRcard : R.card+2*I.card=B.card := by
    simpa only [R,I,Finset.inter_comm B A] using hR.1
  refine ⟨?_,?_⟩
  · intro X Y hcov
    let M := A∪R
    let p : α → α := fun x => if x ∈ A then f x else g x
    have hd : Disjoint A R := by
      apply Finset.disjoint_left.mpr
      intro x hxA hxR
      exact (hR.2 x hxR).2.1 hxA
    have hmc : M.card = A.card+B.card-2*I.card := by
      change (A∪R).card = _
      rw [Finset.card_union_of_disjoint hd]
      omega
    have hmatch : ∀ x ∈ M, Graph A B f g x (p x) := by
      intro x hx
      by_cases hxA : x ∈ A
      · exact Or.inl ⟨hxA,by simp [p,hxA]⟩
      · have hxR := (Finset.mem_union.mp hx).resolve_left hxA
        exact Or.inr ⟨(hR.2 x hxR).1,by simp [p,hxA]⟩
    have hinj : Set.InjOn p (M : Set α) := by
      intro x hx y hy he
      change x ∈ A∪R at hx
      change y ∈ A∪R at hy
      by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A
      · exact involution_inj (hfi x hxA) (hfi y hyA) (by simpa [p,hxA,hyA] using he)
      · have hyR := (Finset.mem_union.mp hy).resolve_left hyA
        have hey : f x = g y := by simpa [p,hxA,hyA] using he
        exact False.elim ((hR.2 (g y) (hR.2 y hyR).2.2).2.1 (hey ▸ hf x hxA))
      · have hxR := (Finset.mem_union.mp hx).resolve_left hxA
        have hex : g x = f y := by simpa [p,hxA,hyA] using he
        exact False.elim ((hR.2 (g x) (hR.2 x hxR).2.2).2.1 (hex.symm ▸ hf y hyA))
      · have hxR := (Finset.mem_union.mp hx).resolve_left hxA
        have hyR := (Finset.mem_union.mp hy).resolve_left hyA
        exact involution_inj (hgi x (hR.2 x hxR).1) (hgi y (hR.2 y hyR).1)
          (by simpa [p,hxA,hyA] using he)
    have h := pay_matching A B M X Y f g p hinj hmatch hcov
    rw [hmc] at h
    exact h
  · let X₁ := A\J
    let X₂ := B\L
    let X := X₁∪X₂
    have hJcard : J.card=I.card := hJ.2.1
    have hLcard : L.card=I.card := by simpa only [L,I,Finset.inter_comm B A] using hL.2.1
    have hX₁ : X₁.card+I.card=A.card := by
      have h := Finset.card_sdiff_add_card_eq_card hJ.1
      change X₁.card+J.card=A.card at h
      omega
    have hX₂ : X₂.card+I.card=B.card := by
      have h := Finset.card_sdiff_add_card_eq_card hL.1
      change X₂.card+L.card=B.card at h
      omega
    have hInter : X₁∩X₂=I := by
      ext x
      constructor
      · intro hx
        have hh := Finset.mem_inter.mp hx
        exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hh.1).1,(Finset.mem_sdiff.mp hh.2).1⟩
      · intro hx
        have hi := Finset.mem_inter.mp hx
        have hxJ : x ∉ J := fun hj => Finset.disjoint_left.mp hJ.2.2 hx hj
        have hxL : x ∉ L := fun hl =>
          Finset.disjoint_left.mp hL.2.2 (Finset.mem_inter.mpr ⟨hi.2,hi.1⟩) hl
        exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hi.1,hxJ⟩,
          Finset.mem_sdiff.mpr ⟨hi.2,hxL⟩⟩
    refine ⟨X,I,?_,?_,?_,?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with h|h
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mp h).1)
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mp h).1)
    · intro x hx
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mp hx).1)
    · intro x y he
      rcases he with ⟨hx,rfl⟩|⟨hx,rfl⟩
      · by_cases h : x ∈ J
        · obtain ⟨z,hz,hez⟩ := Finset.mem_image.mp h
          right
          rw [← hez,hfi z (Finset.mem_inter.mp hz).1]
          exact hz
        · exact Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hx,h⟩)))
      · by_cases h : x ∈ L
        · obtain ⟨z,hz,hez⟩ := Finset.mem_image.mp h
          right
          rw [← hez,hgi z (Finset.mem_inter.mp hz).1]
          exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).2,(Finset.mem_inter.mp hz).1⟩
        · exact Or.inl (Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hx,h⟩)))
    · have h := Finset.card_union_add_card_inter X₁ X₂
      rw [hInter] at h
      change X.card+I.card=X₁.card+X₂.card at h
      change X.card+I.card=A.card+B.card-2*I.card
      rw [h, ← hX₁, ← hX₂]
      omega

section Domains

variable {γ : Type*} [DecidableEq γ]

theorem complement_mem (P : Finset γ) (k : Nat) (hP : P.card=2*k)
    {s : Finset γ} (hs : s ∈ P.powersetCard k) :
    P\s ∈ P.powersetCard k := by
  have hh := Finset.mem_powersetCard.mp hs
  refine Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset,?_⟩
  rw [Finset.card_sdiff_of_subset hh.1,hP,hh.2]
  omega

theorem complement_involution (P : Finset γ) (k : Nat)
    {s : Finset γ} (hs : s ∈ P.powersetCard k) :
    P\(P\s)=s :=
  Finset.sdiff_sdiff_eq_self (Finset.mem_powersetCard.mp hs).1

theorem complement_separation (P Q : Finset γ) (k : Nat)
    (hP : P.card=2*k) (hQ : Q.card=2*k) (hne : P≠Q)
    {s : Finset γ} (_hsP : s ∈ P.powersetCard k) (hsQ : s ∈ Q.powersetCard k) :
    P\s ∉ Q.powersetCard k := by
  intro h
  have hsub : P ⊆ Q := by
    intro x hx
    by_cases hxs : x ∈ s
    · exact (Finset.mem_powersetCard.mp hsQ).1 hxs
    · exact (Finset.mem_powersetCard.mp h).1 (Finset.mem_sdiff.mpr ⟨hx,hxs⟩)
  exact hne (Finset.eq_of_subset_of_card_le hsub (by omega))

def Conflict (P Q : Finset γ) (k : Nat) (s t : Finset γ) : Prop :=
  Disjoint s t ∧ ((s ∈ P.powersetCard k ∧ t ∈ P.powersetCard k) ∨
    (s ∈ Q.powersetCard k ∧ t ∈ Q.powersetCard k))

def TailCover (P Q : Finset γ) (k : Nat) (X Y : Finset (Finset γ)) : Prop :=
  ∀ s t, Conflict P Q k s t → s ∈ X ∨ t ∈ Y

theorem complement_unique (P : Finset γ) (k : Nat) (hP : P.card=2*k)
    {s t : Finset γ} (hs : s ∈ P.powersetCard k)
    (ht : t ∈ P.powersetCard k) (hd : Disjoint s t) : t=P\s := by
  have ht' := Finset.mem_powersetCard.mp ht
  have hsub := Finset.subset_sdiff.mpr ⟨ht'.1,hd.symm⟩
  apply Finset.eq_of_subset_of_card_le hsub
  rw [(Finset.mem_powersetCard.mp (complement_mem P k hP hs)).2,ht'.2]

theorem conflict_iff_graph (P Q : Finset γ) (k : Nat)
    (hP : P.card=2*k) (hQ : Q.card=2*k) (s t : Finset γ) :
    Conflict P Q k s t ↔
      Graph (P.powersetCard k) (Q.powersetCard k) (fun s => P\s) (fun s => Q\s) s t := by
  constructor
  · rintro ⟨hd,h⟩
    rcases h with ⟨hs,ht⟩|⟨hs,ht⟩
    · exact Or.inl ⟨hs,complement_unique P k hP hs ht hd⟩
    · exact Or.inr ⟨hs,complement_unique Q k hQ hs ht hd⟩
  · intro h
    rcases h with ⟨hs,rfl⟩|⟨hs,rfl⟩
    · exact ⟨Finset.disjoint_sdiff,Or.inl ⟨hs,complement_mem P k hP hs⟩⟩
    · exact ⟨Finset.disjoint_sdiff,Or.inr ⟨hs,complement_mem Q k hQ hs⟩⟩

theorem shared_layer (P Q : Finset γ) (k : Nat) :
    P.powersetCard k ∩ Q.powersetCard k = (P∩Q).powersetCard k := by
  ext s
  simp only [Finset.mem_inter,Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨hP,hc⟩,hQ,_⟩
    exact ⟨fun x hx => Finset.mem_inter.mpr ⟨hP hx,hQ hx⟩,hc⟩
  · rintro ⟨h,hc⟩
    exact ⟨⟨fun x hx => (Finset.mem_inter.mp (h hx)).1,hc⟩,
      ⟨fun x hx => (Finset.mem_inter.mp (h hx)).2,hc⟩⟩

/-- Critical n=3r case, in the exact tail-conflict graph model: both
avoidance domains have 2(r−1) vertices. Their intersection need not have
codimension one. No common-top assumption. -/
theorem sharp_critical_domains (P Q : Finset γ) (k : Nat)
    (hP : P.card=2*k) (hQ : Q.card=2*k) (hne : P≠Q) :
    (∀ X Y, TailCover P Q k X Y →
      2*((2*k).choose k-(P∩Q).card.choose k) ≤ X.card+Y.card) ∧
    (∃ X Y, X ⊆ P.powersetCard k ∪ Q.powersetCard k ∧
      Y ⊆ P.powersetCard k ∪ Q.powersetCard k ∧ TailCover P Q k X Y ∧
      X.card+Y.card=2*((2*k).choose k-(P∩Q).card.choose k)) := by
  let A := P.powersetCard k
  let B := Q.powersetCard k
  let f := fun s : Finset γ => P\s
  let g := fun s : Finset γ => Q\s
  have h := sharp_two_involutions A B f g
    (fun _ hs => complement_mem P k hP hs)
    (fun _ hs => complement_involution P k hs)
    (fun _ hs => complement_mem Q k hQ hs)
    (fun _ hs => complement_involution Q k hs)
    (fun _ hs ht => complement_separation P Q k hP hQ hne hs ht)
    (fun _ hs ht => complement_separation Q P k hQ hP hne.symm hs ht)
  have hcard : A.card+B.card-2*(A∩B).card =
      2*((2*k).choose k-(P∩Q).card.choose k) := by
    have hA : A.card=(2*k).choose k := by simp [A,Finset.card_powersetCard,hP]
    have hB : B.card=(2*k).choose k := by simp [B,Finset.card_powersetCard,hQ]
    have hI : (A∩B).card=(P∩Q).card.choose k := by
      change (P.powersetCard k ∩ Q.powersetCard k).card=_
      rw [shared_layer,Finset.card_powersetCard]
    omega
  refine ⟨?_,?_⟩
  · intro X Y hc
    rw [← hcard]
    apply h.1 X Y
    intro s t he
    exact hc s t ((conflict_iff_graph P Q k hP hQ s t).mpr he)
  · obtain ⟨X,Y,hX,hY,hcov,hc⟩ := h.2
    refine ⟨X,Y,hX,hY,?_,hc.trans hcard⟩
    intro s t he
    exact hcov s t ((conflict_iff_graph P Q k hP hQ s t).mp he)

end Domains

#print axioms satellite_properties
#print axioms residual_properties
#print axioms pay_matching
#print axioms sharp_two_involutions
#print axioms conflict_iff_graph
#print axioms sharp_critical_domains

end CriticalRepair
