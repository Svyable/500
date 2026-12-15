module

public import TwoBoards

@[expose] public section

namespace RotaTwo
open scoped BigOperators
open Matrix

variable {n : ℕ} {K : Type*} [Field K]

noncomputable def mask {T : Type*} (X : Matrix (Fin n) (Fin n) K)
    (a b : Fin n → T) : Matrix (Fin n) (Fin n) K :=
  fun i j => by classical exact if a i = b j then X i j else 0

theorem exists_placement_of_unit (X : Matrix (Fin n) (Fin n) K) (h : IsUnit X) :
    ∃ σ, Placement X σ := by
  classical
  by_contra! hh
  have hd := ((Matrix.isUnit_iff_isUnit_det X).mp h).ne_zero
  apply hd
  rw [Matrix.det_apply']
  refine Finset.sum_eq_zero fun π _ => ?_
  obtain ⟨i, hi⟩ : ∃ i, X i (π.symm i) = 0 := by
    simpa only [Placement, not_forall, not_not] using hh π.symm
  have hp : (∏ j, X (π j) j) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ (π.symm i)) (by simpa using hi)
  simp [hp]

theorem unique_mask_det {T : Type*} (X : Matrix (Fin n) (Fin n) K)
    (a : Fin n → T) (σ : Equiv.Perm (Fin n)) (h : ∃! q, Placement X q)
    (hs : Placement X σ) :
    (mask X (a ∘ σ) a).det = X.det := by
  classical
  rw [Matrix.det_apply', Matrix.det_apply']
  refine Finset.sum_congr rfl fun π _ => ?_
  by_cases b : Placement X π.symm
  · have e : π.symm = σ := h.unique b hs
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    have t : a (σ (π i)) = a i := by rw [← e]; simp
    simp [mask, Function.comp_apply, t]
  · obtain ⟨i, hi⟩ : ∃ i, X i (π.symm i) = 0 := by
      simpa only [Placement, not_forall, not_not] using b
    have hp : (∏ j, X (π j) j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (π.symm i)) (by simpa using hi)
    have hq : (∏ j, mask X (a ∘ σ) a (π j) j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (π.symm i)) (by simp [mask, hi])
    simp [hp,hq]

theorem mask_mul {T : Type*} (X M : Matrix (Fin n) (Fin n) K)
    (r a b : Fin n → T) (h : ∀ j k, M j k ≠ 0 → a j = b k) :
    mask (X * M) r b = mask X r a * M := by
  classical
  ext i k
  rw [Matrix.mul_apply]
  by_cases e : r i = b k
  · simp only [mask, ite_eq_left e, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases z : M j k = 0
    · simp [z]
    · simp [e.trans (h j k z).symm]
  · simp only [mask, ite_eq_right e]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases z : M j k = 0
    · simp [z]
    · have ne : r i ≠ a j := fun q => e (q.trans (h j k z))
      simp [ne]

theorem unique_placements_respect_support_cut {T : Type*}
    (X M : Matrix (Fin n) (Fin n) K) (a b : Fin n → T)
    (hM : IsUnit M) (hX : IsUnit X)
    (cut : ∀ j k, M j k ≠ 0 → a j = b k)
    (σ τ : Equiv.Perm (Fin n)) (hs : Placement X σ) (ht : Placement (X * M) τ)
    (uX : ∃! q, Placement X q) (uY : ∃! q, Placement (X * M) q) :
    ∀ i, a (σ i) = b (τ i) := by
  classical
  have h1 : IsUnit (mask X (a ∘ σ) a) := by
    rw [Matrix.isUnit_iff_isUnit_det, unique_mask_det X a σ uX hs]
    exact (Matrix.isUnit_iff_isUnit_det X).mp hX
  have h2 : IsUnit (mask (X * M) (a ∘ σ) b) := by
    rw [mask_mul X M (a ∘ σ) a b cut]
    exact h1.mul hM
  obtain ⟨q,hq⟩ := exists_placement_of_unit _ h2
  have ok (i : Fin n) : a (σ i) = b (q i) := by
    by_contra ne
    exact hq i (by simp [mask, Function.comp_apply, ne])
  have hq' : Placement (X * M) q := fun i => by
    simpa [mask, Function.comp_apply, ok i] using hq i
  have he : q = τ := uY.unique hq' ht
  simpa [he] using ok

end RotaTwo
#print axioms RotaTwo.unique_placements_respect_support_cut


namespace RotaTwo
open Matrix
variable {n : ℕ} {K : Type*} [Field K]

def supportEdge (M : Matrix (Fin n) (Fin n) K) :
    Sum (Fin n) (Fin n) → Sum (Fin n) (Fin n) → Prop :=
  fun x y => ∃ j k, x = Sum.inl j ∧ y = Sum.inr k ∧ M j k ≠ 0

theorem unique_placements_force_connected_labels
    (X M : Matrix (Fin n) (Fin n) K) (hM : IsUnit M) (hX : IsUnit X)
    (σ τ : Equiv.Perm (Fin n)) (hs : Placement X σ) (ht : Placement (X * M) τ)
    (uX : ∃! q, Placement X q) (uY : ∃! q, Placement (X * M) q) (i : Fin n) :
    Relation.EqvGen (supportEdge M) (Sum.inl (σ i)) (Sum.inr (τ i)) := by
  let a : Fin n → Prop := fun j => Relation.EqvGen (supportEdge M) (Sum.inl (σ i)) (Sum.inl j)
  let b : Fin n → Prop := fun k => Relation.EqvGen (supportEdge M) (Sum.inl (σ i)) (Sum.inr k)
  have cut (j k : Fin n) (h : M j k ≠ 0) : a j = b k := by
    apply propext
    have e := Relation.EqvGen.rel _ _ (show supportEdge M (Sum.inl j) (Sum.inr k) from
      ⟨j,k,rfl,rfl,h⟩)
    exact ⟨fun p => Relation.EqvGen.trans _ _ _ p e,
      fun p => Relation.EqvGen.trans _ _ _ p (Relation.EqvGen.symm _ _ e)⟩
  have h := unique_placements_respect_support_cut X M a b hM hX cut σ τ hs ht uX uY i
  change b (τ i)
  rw [← h]
  exact Relation.EqvGen.refl _

/-- Connectivity necessity for two original invertible normal frames evaluated on the same basis. -/
theorem board_pair_connectivity_necessary
    (A B C : Matrix (Fin n) (Fin n) K) (ha : IsUnit A) (hb : IsUnit B) (hc : IsUnit C)
    (σ τ : Equiv.Perm (Fin n)) (hs : Placement (C*A) σ) (ht : Placement (C*B) τ)
    (uX : ∃! q, Placement (C*A) q) (uY : ∃! q, Placement (C*B) q) (i : Fin n) :
    Relation.EqvGen (supportEdge (A⁻¹*B)) (Sum.inl (σ i)) (Sum.inr (τ i)) := by
  have he : (C*A)*(A⁻¹*B) = C*B := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc A A⁻¹ B,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).mp ha), Matrix.one_mul]
  exact unique_placements_force_connected_labels (C*A) (A⁻¹*B)
    ((Matrix.isUnit_nonsing_inv_iff.mpr ha).mul hb) (hc.mul ha) σ τ hs
    (he.symm ▸ ht) uX (he.symm ▸ uY) i

end RotaTwo
#print axioms RotaTwo.board_pair_connectivity_necessary

namespace RotaTwo
open scoped BigOperators
open Matrix
variable {n : ℕ} {K : Type*} [Field K]

/-- Partition the determinant by the tag pattern of its selected entries. -/
theorem det_eq_sum_mask_det {T : Type*} [Fintype T]
    (X : Matrix (Fin n) (Fin n) K) (a : Fin n → T) :
    X.det = ∑ r : Fin n → T, (mask X r a).det := by
  classical
  simp only [Matrix.det_apply']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ => ?_
  let f : Fin n → T := a ∘ π.symm
  rw [Finset.sum_eq_single f]
  · congr 1
    apply Finset.prod_congr rfl
    intro j _
    simp [mask, f]
  · intro g _ ne
    have bad : ∃ i, g (π i) ≠ a i := by
      by_contra! h
      exact ne (funext fun i => by simpa [f] using h (π.symm i))
    obtain ⟨i,hi⟩ := bad
    have hz : (∏ j, mask X g a (π j) j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [mask,hi])
    simp [hz]
  · simp

theorem forced_placements_respect_support_cut {T : Type*} [Fintype T]
    (X M : Matrix (Fin n) (Fin n) K) (a b : Fin n → T)
    (hM : IsUnit M) (hX : IsUnit X)
    (cut : ∀ j k, M j k ≠ 0 → a j = b k)
    (i j k : Fin n) (hj : ∀ σ, Placement X σ → σ i = j)
    (hk : ∀ τ, Placement (X * M) τ → τ i = k) : a j = b k := by
  classical
  have hdet := ((Matrix.isUnit_iff_isUnit_det X).mp hX).ne_zero
  obtain ⟨r,hr⟩ : ∃ r : Fin n → T, (mask X r a).det ≠ 0 := by
    by_contra! h
    apply hdet
    rw [det_eq_sum_mask_det X a]
    exact Finset.sum_eq_zero fun r _ => h r
  have h1 : IsUnit (mask X r a) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hr)
  have h2 : IsUnit (mask (X*M) r b) := by
    rw [mask_mul X M r a b cut]
    exact h1.mul hM
  obtain ⟨σ,hs⟩ := exists_placement_of_unit _ h1
  obtain ⟨τ,ht⟩ := exists_placement_of_unit _ h2
  have htag1 (v : Fin n) : r v = a (σ v) := by
    by_contra h
    exact hs v (by simp [mask,h])
  have htag2 (v : Fin n) : r v = b (τ v) := by
    by_contra h
    exact ht v (by simp [mask,h])
  have hs' : Placement X σ := fun v => by simpa [mask,htag1 v] using hs v
  have ht' : Placement (X*M) τ := fun v => by simpa [mask,htag2 v] using ht v
  rw [← hj σ hs', ← hk τ ht', ← htag1 i, ← htag2 i]

theorem forced_placements_connected
    (X M : Matrix (Fin n) (Fin n) K) (hM : IsUnit M) (hX : IsUnit X)
    (i j k : Fin n) (hj : ∀ σ, Placement X σ → σ i = j)
    (hk : ∀ τ, Placement (X * M) τ → τ i = k) :
    Relation.EqvGen (supportEdge M) (Sum.inl j) (Sum.inr k) := by
  classical
  let f : Sum (Fin n) (Fin n) → Bool := fun v =>
    decide (Relation.EqvGen (supportEdge M) (Sum.inl j) v)
  let a : Fin n → Bool := fun s => f (Sum.inl s)
  let b : Fin n → Bool := fun t => f (Sum.inr t)
  have cut (s t : Fin n) (h : M s t ≠ 0) : a s = b t := by
    have e := Relation.EqvGen.rel _ _ (show supportEdge M (Sum.inl s) (Sum.inr t) from
      ⟨s,t,rfl,rfl,h⟩)
    have eq : Relation.EqvGen (supportEdge M) (Sum.inl j) (Sum.inl s) =
        Relation.EqvGen (supportEdge M) (Sum.inl j) (Sum.inr t) := by
      apply propext
      exact ⟨fun p => Relation.EqvGen.trans _ _ _ p e,
        fun p => Relation.EqvGen.trans _ _ _ p (Relation.EqvGen.symm _ _ e)⟩
    simp [a,b,f,eq]
  have hn := forced_placements_respect_support_cut X M a b hM hX cut i j k hj hk
  have h₀ : a j = true := by simp [a,f,Relation.EqvGen.refl]
  rw [h₀] at hn
  exact of_decide_eq_true hn.symm

end RotaTwo
#print axioms RotaTwo.det_eq_sum_mask_det
#print axioms RotaTwo.forced_placements_connected

namespace RotaTwo
open Matrix
variable {n : ℕ} {K : Type*} [Field K]

/-- Even if either board has multiple legal placements, one forced cell cannot cross a support component. -/
theorem board_pair_forced_connectivity_necessary
    (A B C : Matrix (Fin n) (Fin n) K) (ha : IsUnit A) (hb : IsUnit B) (hc : IsUnit C)
    (i j k : Fin n) (hj : ∀ σ, Placement (C*A) σ → σ i = j)
    (hk : ∀ τ, Placement (C*B) τ → τ i = k) :
    Relation.EqvGen (supportEdge (A⁻¹*B)) (Sum.inl j) (Sum.inr k) := by
  have he : (C*A)*(A⁻¹*B) = C*B := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc A A⁻¹ B,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).mp ha), Matrix.one_mul]
  exact forced_placements_connected (C*A) (A⁻¹*B)
    ((Matrix.isUnit_nonsing_inv_iff.mpr ha).mul hb) (hc.mul ha) i j k hj
    (fun τ h => hk τ (he ▸ h))

end RotaTwo
#print axioms RotaTwo.board_pair_forced_connectivity_necessary
