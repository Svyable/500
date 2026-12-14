/- SPDX-License-Identifier: Apache-2.0
Atlas 339: exact all-range repair for an intersecting common top.
The second regime uses an unweighted block-neighborhood argument, not
a numerical matching or optimization certificate.
-/
import UniformTopRepair
import Mathlib.Data.Finset.Sum

namespace AllRangeTopRepair

open Finset Function UniformTopRepair

/-- Double counting in two induced blocks, when every neighbor of S in
the full right block lies in T. -/
theorem neighbor_count {ι γ : Type*} [DecidableEq ι] [DecidableEq γ]
    (A S : Finset ι) (B T : Finset γ) (r : ι → γ → Prop)
    [DecidableRel r] (d e : Nat)
    (hS : S ⊆ A) (hT : T ⊆ B)
    (hclose : ∀ x ∈ S, ∀ y ∈ B, r x y → y ∈ T)
    (hL : ∀ x ∈ A, (B.filter (fun y => r x y)).card = d)
    (hR : ∀ y ∈ B, (A.filter (fun x => r x y)).card = e) :
    S.card*d ≤ T.card*e := by
  apply Finset.card_mul_le_card_mul r
  · intro x hx
    change d ≤ (T.filter (fun y => r x y)).card
    have he : T.filter (fun y => r x y) = B.filter (fun y => r x y) := by
      ext y
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨hT h.1,h.2⟩,
        fun h => ⟨hclose x hx y h.1 h.2,h.2⟩⟩
    rw [he,hL x (hS hx)]
  · intro y hy
    change (S.filter (fun x => r x y)).card ≤ e
    rw [← hR y (hT hy)]
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hxS,hxy⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hS hxS,hxy⟩

/-- A block Hall inequality. Here x,y count kept common and tagged
vertices on one center; c,t count omitted vertices on the other.
No equality of the global block sizes is required. -/
theorem block_balance (x y c t D d : Nat) (hd : 0 < d) (hD : D ≤ d)
    (hcc : x ≤ c) (hct : x*D ≤ t*d) (htc : y*d ≤ c*D) :
    x+y ≤ c+t := by
  have hx : x*d = x*D+x*(d-D) := by
    rw [← Nat.mul_add, show D+(d-D)=d by omega]
  have hc : c*d = c*D+c*(d-D) := by
    rw [← Nat.mul_add, show D+(d-D)=d by omega]
  have he := Nat.mul_le_mul_right (d-D) hcc
  apply Nat.le_of_mul_le_mul_right _ hd
  rw [Nat.add_mul,Nat.add_mul]
  omega

/-- Both the global block-size comparison and the local degree comparison
change at the same threshold. -/
theorem capacity_balance (m k q : Nat) (hk : 1 ≤ k) :
    (m-k+1 ≤ q*k → m.choose k ≤ q*m.choose (k-1)) ∧
    (k ≤ m → q*k ≤ m-k+1 → q*m.choose (k-1) ≤ m.choose k) := by
  by_cases hm : k ≤ m
  · have h := Nat.choose_succ_right_eq m (k-1)
    rw [show k-1+1=k by omega, show m-(k-1)=m-k+1 by omega] at h
    constructor
    · intro hw
      apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < k)
      calc
        m.choose k*k = m.choose (k-1)*(m-k+1) := h
        _ ≤ m.choose (k-1)*(q*k) := Nat.mul_le_mul_left _ hw
        _ = (q*m.choose (k-1))*k := by ac_rfl
    · intro _ hw
      apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < k)
      calc
        (q*m.choose (k-1))*k = m.choose (k-1)*(q*k) := by ac_rfl
        _ ≤ m.choose (k-1)*(m-k+1) := Nat.mul_le_mul_left _ hw
        _ = m.choose k*k := h.symm
  · constructor
    · intro _
      rw [Nat.choose_eq_zero_of_lt (by omega : m < k)]
      exact Nat.zero_le _
    · omega

theorem reverse_degree (m k q : Nat) (hk : 1 ≤ k)
    (hwide : q*k ≤ m-k+1) :
    q*(m-k).choose (k-1) ≤ (m-k+1).choose k := by
  have h := Nat.choose_mul (n := m-k+1) (k := k) (s := 1) hk
  rw [Nat.choose_one_right,Nat.choose_one_right,Nat.add_sub_cancel] at h
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < k)
  calc
    (q*(m-k).choose (k-1))*k = (q*k)*(m-k).choose (k-1) := by ac_rfl
    _ ≤ (m-k+1)*(m-k).choose (k-1) := Nat.mul_le_mul_right _ hwide
    _ = (m-k+1).choose k*k := h.symm

section Degrees

variable {α : Type*} [DecidableEq α]

theorem common_degree (U a : Finset α) (k l : Nat)
    (ha : a ∈ U.powersetCard k) :
    ((U.powersetCard l).filter (fun b => Disjoint a b)).card =
      (U.card-k).choose l := by
  have he : (U.powersetCard l).filter (fun b => Disjoint a b) =
      (U \ a).powersetCard l := by
    ext b
    simp only [Finset.mem_filter,Finset.mem_powersetCard,Finset.subset_sdiff]
    exact ⟨fun h => ⟨⟨h.1.1,h.2.symm⟩,h.1.2⟩,
      fun h => ⟨⟨h.1.1,h.2⟩,h.1.2.symm⟩⟩
  rw [he,Finset.card_powersetCard,
    Finset.card_sdiff_of_subset (Finset.mem_powersetCard.mp ha).1,
    (Finset.mem_powersetCard.mp ha).2]

theorem common_degree_rev (U b : Finset α) (k l : Nat)
    (hb : b ∈ U.powersetCard l) :
    ((U.powersetCard k).filter (fun a => Disjoint a b)).card =
      (U.card-l).choose k := by
  have he : (U.powersetCard k).filter (fun a => Disjoint a b) =
      (U.powersetCard k).filter (fun a => Disjoint b a) := by
    ext a
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.symm⟩,fun h => ⟨h.1,h.2.symm⟩⟩
  rw [he,common_degree U b l k hb]

variable {β : Type*} [DecidableEq β]

omit [DecidableEq β] in
theorem tagged_degree (U a : Finset α) (W : Finset β) (k l : Nat)
    (ha : a ∈ U.powersetCard k) :
    ((W ×ˢ U.powersetCard l).filter (fun p => Disjoint a p.2)).card =
      W.card*(U.card-k).choose l := by
  have he : (W ×ˢ U.powersetCard l).filter (fun p => Disjoint a p.2) =
      W ×ˢ (U \ a).powersetCard l := by
    ext p
    simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_powersetCard,
      Finset.subset_sdiff]
    exact ⟨fun h => ⟨h.1.1,⟨h.1.2.1,h.2.symm⟩,h.1.2.2⟩,
      fun h => ⟨⟨h.1,h.2.1.1,h.2.2⟩,h.2.1.2.symm⟩⟩
  rw [he,Finset.card_product,Finset.card_powersetCard,
    Finset.card_sdiff_of_subset (Finset.mem_powersetCard.mp ha).1,
    (Finset.mem_powersetCard.mp ha).2]

omit [DecidableEq β] in
theorem tagged_degree_rev (U a : Finset α) (W : Finset β) (k l : Nat)
    (ha : a ∈ U.powersetCard k) :
    ((W ×ˢ U.powersetCard l).filter (fun p => Disjoint p.2 a)).card =
      W.card*(U.card-k).choose l := by
  have he : (W ×ˢ U.powersetCard l).filter (fun p => Disjoint p.2 a) =
      (W ×ˢ U.powersetCard l).filter (fun p => Disjoint a p.2) := by
    ext p
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.symm⟩,fun h => ⟨h.1,h.2.symm⟩⟩
  rw [he,tagged_degree U a W k l ha]

end Degrees

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

abbrev Vertex (α β : Type*) := Finset α ⊕ (β × Finset α)

def vulnerable (U : Finset α) (W : Finset β) (k : Nat) : Finset (Vertex α β) :=
  (U.powersetCard k).disjSum (W ×ˢ U.powersetCard (k-1))

def clash : Vertex α β → Vertex α β → Prop
  | .inl a,.inl b => Disjoint a b
  | .inl a,.inr b => Disjoint a b.2
  | .inr a,.inl b => Disjoint a.2 b
  | .inr _,.inr _ => False

def edgeAt (c : Bool) : Vertex α β → Edge α β
  | .inl a => commonEdge c a
  | .inr p => taggedEdge c p.1 p.2

def encode : Vertex α β ⊕ Vertex α β → Edge α β
  | .inl a => edgeAt false a
  | .inr b => edgeAt true b

omit [DecidableEq α] [DecidableEq β] in
theorem edgeAt_inj (c d : Bool) (a b : Vertex α β)
    (h : edgeAt c a = edgeAt d b) : c = d ∧ a = b := by
  rcases a with a|⟨z,a⟩ <;> rcases b with b|⟨w,b⟩ <;>
    simp_all [edgeAt,commonEdge,taggedEdge]

omit [DecidableEq α] [DecidableEq β] in
theorem encode_injective : Injective (encode : Vertex α β ⊕ Vertex α β → Edge α β) := by
  intro a b h
  rcases a with a|a <;> rcases b with b|b
  · exact congrArg Sum.inl (edgeAt_inj false false a b h).2
  · exact False.elim (by have hh := (edgeAt_inj false true a b h).1; contradiction)
  · exact False.elim (by have hh := (edgeAt_inj true false a b h).1; contradiction)
  · exact congrArg Sum.inr (edgeAt_inj true true a b h).2

omit [DecidableEq α] [DecidableEq β] in
theorem edgeAt_star (U : Finset α) (H W : Finset β) (k : Nat)
    (hk : 1 ≤ k) (hW : W ⊆ H) (c : Bool)
    (a : Vertex α β) (ha : a ∈ vulnerable U W k) :
    Star U H k (edgeAt c a) := by
  rcases a with a|⟨z,b⟩
  · exact common_star U H k c (Finset.inl_mem_disjSum.mp ha)
  · have hp := Finset.mem_product.mp (Finset.inr_mem_disjSum.mp ha)
    have hb := Finset.mem_powersetCard.mp hp.2
    exact tagged_star U H k hk c (hW hp.1) hb.1 hb.2

omit [DecidableEq α] in
theorem common_obligation (H : Finset β) (F : Edge α β → Prop)
    (hn : NoThree F) (a b : Finset α) (z : β)
    (hab : Disjoint a b) (hz : F (outsideEdge H z)) :
    ¬ (F (commonEdge false a) ∧ F (commonEdge true b)) := by
  rintro ⟨ha,hb⟩
  apply hn (commonEdge false a) (commonEdge true b) (outsideEdge H z) ha hb hz
  · simp [Disj,commonEdge,hab]
  · simp [Disj,commonEdge,outsideEdge]
  · simp [Disj,commonEdge,outsideEdge]

/-- Any pair of conflicting vulnerable vertices cannot both survive on
opposite centers. For a common/common conflict use any prescribed tag. -/
omit [DecidableEq α] in
theorem clash_obligation (U : Finset α) (H W : Finset β) (k : Nat)
    (hW : W.Nonempty) (F : Edge α β → Prop) (hn : NoThree F)
    (hout : ∀ z ∈ W, F (outsideEdge H z))
    (a b : Vertex α β) (ha : a ∈ vulnerable U W k)
    (hb : b ∈ vulnerable U W k) (hab : clash a b) :
    ¬ (F (edgeAt false a) ∧ F (edgeAt true b)) := by
  rcases a with a|⟨z,a⟩ <;> rcases b with b|⟨w,b⟩
  · obtain ⟨t,ht⟩ := hW
    exact common_obligation H F hn a b t hab (hout t ht)
  · have hw := (Finset.mem_product.mp (Finset.inr_mem_disjSum.mp hb)).1
    exact cross_obligation H F hn false a b w hab (hout w hw)
  · have hz := (Finset.mem_product.mp (Finset.inr_mem_disjSum.mp ha)).1
    intro h
    exact cross_obligation H F hn true b a z (show Disjoint a b from hab).symm
      (hout z hz) ⟨h.2,h.1⟩
  · exact False.elim hab

/-- The large-ground-set block Hall condition, proved by three degree
counts on the actual common and tagged layers. -/
theorem wide_neighbor_bound (U : Finset α) (W : Finset β) (k : Nat)
    (hk : 1 ≤ k) (hm : 2*k ≤ U.card) (hw : W.card*k ≤ U.card-k+1)
    (S T : Finset (Vertex α β)) (hS : S ⊆ vulnerable U W k)
    (hT : T ⊆ vulnerable U W k)
    (hclose : ∀ a ∈ S, ∀ b ∈ vulnerable U W k, clash a b → b ∈ T) :
    S.card ≤ T.card := by
  let A := U.powersetCard k
  let B := W ×ˢ U.powersetCard (k-1)
  let C := (U.card-k).choose k
  let D := W.card*(U.card-k).choose (k-1)
  let d := (U.card-k+1).choose k
  have hSC : S.toLeft ⊆ A := (Finset.subset_disjSum.mp hS).1
  have hST : S.toRight ⊆ B := (Finset.subset_disjSum.mp hS).2
  have hTC : T.toLeft ⊆ A := (Finset.subset_disjSum.mp hT).1
  have hTT : T.toRight ⊆ B := (Finset.subset_disjSum.mp hT).2
  have hcc : S.toLeft.card*C ≤ T.toLeft.card*C := by
    apply neighbor_count A S.toLeft A T.toLeft (fun a b => Disjoint a b) C C hSC hTC
    · intro a ha b hb hab
      exact Finset.mem_toLeft.mpr (hclose (Sum.inl a) (Finset.mem_toLeft.mp ha)
        (Sum.inl b) (Finset.inl_mem_disjSum.mpr hb) hab)
    · intro a ha
      exact common_degree U a k k ha
    · intro b hb
      exact common_degree_rev U b k k hb
  have hct : S.toLeft.card*D ≤ T.toRight.card*d := by
    apply neighbor_count A S.toLeft B T.toRight
      (fun a (b : β × Finset α) => Disjoint a b.2) D d hSC hTT
    · intro a ha b hb hab
      exact Finset.mem_toRight.mpr (hclose (Sum.inl a) (Finset.mem_toLeft.mp ha)
        (Sum.inr b) (Finset.inr_mem_disjSum.mpr hb) hab)
    · intro a ha
      exact tagged_degree U a W k (k-1) ha
    · intro b hb
      have h := common_degree_rev U b.2 k (k-1) (Finset.mem_product.mp hb).2
      have he : U.card-(k-1)=U.card-k+1 := by omega
      rw [he] at h
      exact h
  have htc : S.toRight.card*d ≤ T.toLeft.card*D := by
    apply neighbor_count B S.toRight A T.toLeft
      (fun (a : β × Finset α) b => Disjoint a.2 b) d D hST hTC
    · intro a ha b hb hab
      exact Finset.mem_toLeft.mpr (hclose (Sum.inr a) (Finset.mem_toRight.mp ha)
        (Sum.inl b) (Finset.inl_mem_disjSum.mpr hb) hab)
    · intro a ha
      have h := common_degree U a.2 (k-1) k (Finset.mem_product.mp ha).2
      have he : U.card-(k-1)=U.card-k+1 := by omega
      rw [he] at h
      exact h
    · intro b hb
      exact tagged_degree_rev U b W k (k-1) hb
  have hC : 0 < C := Nat.choose_pos (by omega)
  have hd : 0 < d := Nat.choose_pos (by omega)
  have hD : D ≤ d := reverse_degree U.card k W.card hk hw
  have h := block_balance _ _ _ _ D d hd hD
    (Nat.le_of_mul_le_mul_right hcc hC) hct htc
  rw [Finset.card_toLeft_add_card_toRight,Finset.card_toLeft_add_card_toRight] at h
  exact h

omit [DecidableEq α] [DecidableEq β] in
theorem vulnerable_card (U : Finset α) (W : Finset β) (k : Nat) :
    (vulnerable U W k).card = U.card.choose k + W.card*U.card.choose (k-1) := by
  simp [vulnerable,Finset.card_powersetCard]

/-- One entire vulnerable center is a necessary deletion budget in the
wide regime. The statement counts distinct actual star edges. -/
theorem wide_lower (U : Finset α) (H W : Finset β) (k : Nat)
    (hk : 1 ≤ k) (hW : W ⊆ H) (hWn : W.Nonempty)
    (hm : 2*k ≤ U.card) (hw : W.card*k ≤ U.card-k+1)
    (F : Edge α β → Prop) (hn : NoThree F)
    (hout : ∀ z ∈ W, F (outsideEdge H z)) :
    ∃ D : Finset (Edge α β), D.card = U.card.choose k+W.card*U.card.choose (k-1) ∧
      ∀ e ∈ D, Star U H k e ∧ ¬ F e := by
  classical
  let V := vulnerable U W k
  let S := V.filter (fun a => F (edgeAt false a))
  let T := V.filter (fun a => ¬ F (edgeAt true a))
  have hS : S ⊆ V := Finset.filter_subset _ _
  have hT : T ⊆ V := Finset.filter_subset _ _
  have hc : S.card ≤ T.card := by
    apply wide_neighbor_bound U W k hk hm hw S T hS hT
    intro a ha b hb hab
    exact Finset.mem_filter.mpr ⟨hb,fun hf =>
      clash_obligation U H W k hWn F hn hout a b (hS ha) hb hab
        ⟨(Finset.mem_filter.mp ha).2,hf⟩⟩
  let D := ((V \ S).disjSum T).image encode
  have hcard : U.card.choose k+W.card*U.card.choose (k-1) ≤ D.card := by
    change _ ≤ (((V \ S).disjSum T).image encode).card
    rw [Finset.card_image_of_injective _ encode_injective,Finset.card_disjSum,
      Finset.card_sdiff_of_subset hS]
    have hle := Finset.card_le_card hS
    have hV := vulnerable_card U W k
    change V.card = _ at hV
    omega
  obtain ⟨D',hsub,hD'⟩ := Finset.exists_subset_card_eq hcard
  refine ⟨D',hD',?_⟩
  intro e he
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp (hsub he)
  rcases v with v|v
  · have h := Finset.mem_sdiff.mp (Finset.inl_mem_disjSum.mp hv)
    exact ⟨edgeAt_star U H W k hk hW false v h.1,
      fun hf => h.2 (Finset.mem_filter.mpr ⟨h.1,hf⟩)⟩
  · have h := Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp hv)
    exact ⟨edgeAt_star U H W k hk hW true v h.1,h.2⟩

/-- The wide construction removes every vulnerable vertex on center false. -/
def wideRemoved (U : Finset α) (W : Finset β) (k : Nat) : Finset (Edge α β) :=
  (vulnerable U W k).image (edgeAt false)

def wideFamily (U : Finset α) (H W : Finset β) (k : Nat) (e : Edge α β) : Prop :=
  Top H W e ∨ (Star U H k e ∧ e ∉ wideRemoved U W k)

theorem wide_removed_card (U : Finset α) (W : Finset β) (k : Nat) :
    (wideRemoved U W k).card = U.card.choose k+W.card*U.card.choose (k-1) := by
  unfold wideRemoved
  rw [Finset.card_image_of_injective _ (fun a b h => (edgeAt_inj false false a b h).2)]
  exact vulnerable_card U W k

theorem wide_removed_exact (U : Finset α) (H W : Finset β) (k : Nat)
    (hk : 1 ≤ k) (hW : W ⊆ H) (e : Edge α β) :
    e ∈ wideRemoved U W k ↔ Star U H k e ∧ ¬ wideFamily U H W k e := by
  constructor
  · intro he
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp he
    refine ⟨edgeAt_star U H W k hk hW false v hv,?_⟩
    intro h
    rcases h with h|h
    · obtain ⟨z,_,hz⟩ := h
      have hh := congrArg Edge.center hz
      rcases v with a|⟨z',b⟩ <;> simp [edgeAt,commonEdge,taggedEdge,outsideEdge] at hh
    · exact h.2 he
  · rintro ⟨hs,hn⟩
    by_contra he
    exact hn (Or.inr ⟨hs,he⟩)

/-- Any singleton-center star disjoint from a prescribed outside edge
has either an empty exceptional part or the singleton missing tag. -/
theorem must_be_vulnerable (U : Finset α) (H W : Finset β) (k : Nat)
    (e : Edge α β) (z : β) (hz : z ∈ W) (hs : Star U H k e)
    (hc : e.center = {false}) (hd : Disj e (outsideEdge H z)) :
    e ∈ wideRemoved U W k := by
  have hpart : ∀ x ∈ e.exc, x = z := by
    intro x hx
    by_contra hn
    exact Finset.disjoint_left.mp hd.2.1 hx (Finset.mem_erase.mpr ⟨hn,hs.2.1 hx⟩)
  by_cases he : e.exc = ∅
  · have hcard := hs.2.2.2
    rw [hc,he,Finset.card_singleton,Finset.card_empty] at hcard
    have ht : e.tail ∈ U.powersetCard k :=
      Finset.mem_powersetCard.mpr ⟨hs.2.2.1,by omega⟩
    apply Finset.mem_image.mpr
    refine ⟨Sum.inl e.tail,Finset.inl_mem_disjSum.mpr ht,?_⟩
    cases e
    simp_all [edgeAt,commonEdge]
  · obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr he
    have he' : e.exc = {z} := by
      ext y
      constructor
      · intro hy
        exact Finset.mem_singleton.mpr (hpart y hy)
      · intro hy
        have h := Finset.mem_singleton.mp hy
        rw [h,← hpart x hx]
        exact hx
    have hcard := hs.2.2.2
    rw [hc,he',Finset.card_singleton,Finset.card_singleton] at hcard
    have ht : e.tail ∈ U.powersetCard (k-1) :=
      Finset.mem_powersetCard.mpr ⟨hs.2.2.1,by omega⟩
    apply Finset.mem_image.mpr
    refine ⟨Sum.inr (z,e.tail),
      Finset.inr_mem_disjSum.mpr (Finset.mem_product.mpr ⟨hz,ht⟩),?_⟩
    cases e
    simp_all [edgeAt,taggedEdge]

omit [DecidableEq α] [DecidableEq β] in
theorem false_center {a b : Edge α β}
    (ha : a.center.Nonempty) (hb : b.center.Nonempty)
    (hab : Disjoint a.center b.center) :
    a.center = {false} ∨ b.center = {false} := by
  have hau : a.center ≠ univ := by
    intro h
    obtain ⟨x,hx⟩ := hb
    exact Finset.disjoint_left.mp hab (by rw [h]; simp) hx
  have hbu : b.center ≠ univ := by
    intro h
    obtain ⟨x,hx⟩ := ha
    exact Finset.disjoint_left.mp hab hx (by rw [h]; simp)
  obtain ⟨c,hc⟩ := center_singleton a.center ha hau
  obtain ⟨d,hd⟩ := center_singleton b.center hb hbu
  have hne : c ≠ d := by
    intro h
    subst d
    have ha' : c ∈ a.center := by rw [hc]; simp
    have hb' : c ∈ b.center := by rw [hd]; simp
    exact Finset.disjoint_left.mp hab ha' hb'
  cases c <;> cases d <;> simp_all

theorem wide_two_kept (U : Finset α) (H W : Finset β) (k : Nat)
    {z a b : Edge α β} (hz : Top H W z)
    (ha : Star U H k a ∧ a ∉ wideRemoved U W k)
    (hb : Star U H k b ∧ b ∉ wideRemoved U W k)
    (hza : Disj z a) (hzb : Disj z b) (hab : Disj a b) : False := by
  obtain ⟨t,ht,rfl⟩ := hz
  rcases false_center ha.1.1 hb.1.1 hab.1 with h|h
  · exact ha.2 (must_be_vulnerable U H W k a t ht ha.1 h (disj_sym hza))
  · exact hb.2 (must_be_vulnerable U H W k b t ht hb.1 h (disj_sym hzb))

theorem wide_no_three (U : Finset α) (H W : Finset β) (k : Nat)
    (hH : 3 ≤ H.card) : NoThree (wideFamily U H W k) := by
  intro a b c ha hb hc hab hac hbc
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> rcases hc with hc|hc
  · exact top_top_conflict H W hH ha hb hab
  · exact top_top_conflict H W hH ha hb hab
  · exact top_top_conflict H W hH ha hc hac
  · exact wide_two_kept U H W k ha hb hc hab hac hbc
  · exact top_top_conflict H W hH hb hc hbc
  · exact wide_two_kept U H W k hb ha hc (disj_sym hab) hbc hac
  · exact wide_two_kept U H W k hc ha hb (disj_sym hac) (disj_sym hbc) hab
  · exact three_star U H k ha.1 hb.1 hc.1 hab hac hbc

def cost (m k q : Nat) : Nat :=
  min (2*m.choose k) (m.choose k+q*m.choose (k-1))

/-- Sharp all-range top repair: the exact minimum is the smaller of the
two explicit budgets, with a lower bound on actual distinct omissions
and an attaining family in the normalized split-set model. -/
theorem sharp_all_range (U : Finset α) (H W : Finset β) (k : Nat)
    (hH : H.card = k+2) (hk : 1 ≤ k) (hW : W ⊆ H)
    (hWn : W.Nonempty) (hm : 2*k-1 ≤ U.card) :
    (∀ F : Edge α β → Prop, NoThree F → (∀ z ∈ W, F (outsideEdge H z)) →
      ∃ D : Finset (Edge α β), D.card = cost U.card k W.card ∧
        ∀ e ∈ D, Star U H k e ∧ ¬ F e) ∧
    (∃ G : Edge α β → Prop, ∃ D : Finset (Edge α β),
      NoThree G ∧ (∀ z ∈ W, G (outsideEdge H z)) ∧
      D.card = cost U.card k W.card ∧
      ∀ e : Edge α β, e ∈ D ↔ Star U H k e ∧ ¬ G e) := by
  by_cases hw : U.card-k+1 ≤ W.card*k
  · have hcap := (capacity_balance U.card k W.card hk).1 hw
    have hcost : cost U.card k W.card = 2*U.card.choose k := by
      unfold cost
      exact min_eq_left (by omega)
    rw [hcost]
    have h := sharp_uniform_repair U H W k hH hk hW hm hw
    exact ⟨h.1,sharpFamily U H W k,removed U k,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩
  · have hq : 0 < W.card := Finset.card_pos.mpr hWn
    have hkq : k ≤ W.card*k := by
      simpa using Nat.mul_le_mul_right k (show 1 ≤ W.card by omega)
    have hm' : 2*k ≤ U.card := by omega
    have hwide : W.card*k ≤ U.card-k+1 := by omega
    have hcap := (capacity_balance U.card k W.card hk).2 (by omega) hwide
    have hcost : cost U.card k W.card = U.card.choose k+W.card*U.card.choose (k-1) := by
      unfold cost
      exact min_eq_right (by omega)
    rw [hcost]
    refine ⟨wide_lower U H W k hk hW hWn hm' hwide,
      wideFamily U H W k,wideRemoved U W k,wide_no_three U H W k (by omega),
      ?_,wide_removed_card U W k,wide_removed_exact U H W k hk hW⟩
    intro z hz
    exact Or.inl ⟨z,hz,rfl⟩

/-- Concrete strict transition beyond the old n=31 cutoff for rank 8. -/
theorem rank_eight_transition :
    cost 20 7 2 = 155040 ∧ cost 21 7 2 = 224808 ∧
      cost 21 7 2 < 2*(21 : Nat).choose 7 := by decide

#print axioms neighbor_count
#print axioms block_balance
#print axioms capacity_balance
#print axioms reverse_degree
#print axioms common_degree
#print axioms tagged_degree
#print axioms wide_neighbor_bound
#print axioms wide_lower
#print axioms wide_removed_exact
#print axioms wide_no_three
#print axioms sharp_all_range
#print axioms rank_eight_transition

end AllRangeTopRepair
