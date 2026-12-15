module

public import Freeze

@[expose] public section
/-! Polarization without division, including when the characteristic divides the
factorial of the number of free slots. -/

namespace Branching
open Finset Equiv Function

/-- For an additive form, if the diagonal on the slots of U vanishes, no
nonzero ordering of the inputs can be isolated on U. -/
theorem polar {I : Type} [Fintype I] [dI : DecidableEq I] {K : Type*} [Field K]
    (F : (I → I → K) → K)
    (add : ∀ (g : I → I → K) (i : I) (x y : I → K),
      F (update g i (x+y)) = F (update g i x) + F (update g i y))
    (v : I → I → K) (U : Finset I) (nz : F v ≠ 0)
    (van : ∀ x : I → K, F (fun j => if j ∈ U then x else v j) = 0) :
    ∃ t : Perm I, t ≠ 1 ∧ (∀ j ∉ U, t j = j) ∧ F (fun j => v (t j)) ≠ 0 := by
  classical
  let L : MultilinearMap (RingHom.id ℕ) (fun _ : I => I → K) K := {
    toFun := F
    map_update_add' := by
      intro d
      obtain rfl := Subsingleton.elim dI d
      exact add
    map_update_smul' := by
      intro d g i c x
      obtain rfl := Subsingleton.elim dI d
      change F (update g i (c • x)) = c • F (update g i x)
      induction c with
      | zero =>
        have h := add g i 0 0
        rw [add_zero] at h
        rw [zero_smul, zero_smul]
        exact add_left_cancel (h.symm.trans (add_zero _).symm)
      | succ c ih => rw [succ_nsmul, succ_nsmul, add, ih]
  }
  let A (T : Finset I) (j : I) := if j ∈ U then T else {j}
  let R (T : Finset I) := Fintype.piFinset (A T)
  let w (r : I → I) := F (fun j => v (r j))
  have mem (r : I → I) (T : Finset I) :
      r ∈ R T ↔ U.image r ⊆ T ∧ ∀ j ∉ U, r j = j := by
    rw [show R T = Fintype.piFinset (A T) from rfl, Fintype.mem_piFinset,
      image_subset_iff]
    constructor
    · intro h
      exact ⟨fun j hj => by simpa [A,hj] using h j,
        fun j hj => by simpa [A,hj] using h j⟩
    · intro h j
      by_cases hj : j ∈ U
      · simpa [A,hj] using h.1 j hj
      · simpa [A,hj] using h.2 j hj
  have total (T : Finset I) : ∑ r ∈ R T, w r = 0 := by
    have e := L.map_sum_finset (α := fun _ => I) (fun _ => v) (A T)
    refine e.symm.trans ?_
    change F (fun i => ∑ j ∈ A T i, v j) = 0
    refine Eq.trans (congrArg F ?_) (van (∑ j ∈ T, v j))
    funext i
    by_cases hi : i ∈ U <;> simp [A,hi]
  -- Partition assignments by the exact set of labels used in the free slots.
  have exactSum (T : Finset I) : ∑ r ∈ R T with U.image r = T, w r = 0 := by
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      have h := total T
      have hmaps : ∀ r ∈ R T, U.image r ∈ T.powerset :=
        fun r hr => mem_powerset.mpr ((mem r T).mp hr).1
      rw [← sum_fiberwise_of_maps_to (g := fun r => U.image r) hmaps w,
        sum_eq_single_of_mem T (mem_powerset.mpr (Subset.refl T))] at h
      · exact h
      · intro S hS ne
        have sub := mem_powerset.mp hS
        have aux : (R T).filter (fun r => U.image r = S) =
            (R S).filter (fun r => U.image r = S) := by
          ext r
          simp only [mem_filter,mem]
          by_cases hr : U.image r = S
          · simp [hr,sub]
          · simp [hr]
        rw [aux]
        exact ih S (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩)
  by_contra bad
  have hID : id ∈ (R U).filter (fun r => U.image r = U) := by
    simp [mem]
  have h := exactSum U
  rw [sum_eq_single_of_mem id hID] at h
  · exact nz h
  · intro r hr ne
    obtain ⟨hr,eq⟩ := mem_filter.mp hr
    have fix := ((mem r U).mp hr).2
    have sur : Surjective r := by
      intro j
      by_cases hj : j ∈ U
      · obtain ⟨a,_,e⟩ := mem_image.mp (show j ∈ U.image r by rwa [eq])
        exact ⟨a,e⟩
      · exact ⟨j,fix j hj⟩
    let t := Equiv.ofBijective r ⟨Finite.injective_iff_surjective.mpr sur,sur⟩
    by_contra hv
    exact bad ⟨t,fun h => ne (funext fun j => congrArg (fun u : Perm I => u j) h),
      fix,hv⟩

end Branching
