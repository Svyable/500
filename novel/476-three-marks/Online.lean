import Orbits
import Freeze
import Reduction

namespace ThreeMarks
open Equiv Matrix Finset Function
variable {K : Type*} [Field K] [CharP K 5]

/-- Only entries 0,1,2 are read from B. -/
def first (B : D → M K) : D → M K := fun i => if i < 3 then B i else 1

theorem opening (counts : Sixteen) (B : D → M K) (hB : ∀ i < (3 : D), (B i).det ≠ 0) :
    ∃ p, ready {0,1,2} (first B) p := by
  have h (i : D) : (first B i).det ≠ 0 := by
    by_cases hi : i < 3
    · simpa [first, hi] using hB i hi
    · simp [first, hi]
  obtain ⟨a,ha⟩ := nonzero (to_count counts) (first B) h
  let W := fun i => (first B i)⁻¹
  have bw (i : D) : first B i * W i = 1 := mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (h i))
  refine freeze_mask _ _ _ (mask (first B) W bw a) ?_ ?_
  · intro i hi j
    have hge : ¬ i < 3 := (show ∀ t : D, t ∉ ({0,1,2} : Finset D) → ¬ t < 3 by decide) i hi
    simp [first, mark, hole, hge]
  · rw [transfer]
    exact mul_ne_zero (prod_ne_zero_iff.mpr (fun i _ => h i)) ha

/-- The first three bases arrive together. Each subsequent placement is
irrevocable and precedes disclosure of the next basis. -/
theorem online (counts : Sixteen) (B : D → M K) (hB : ∀ i < (3 : D), (B i).det ≠ 0) :
    ∃ p : Board D,
    ∀ U : M K, U.det ≠ 0 → ∃ u : Perm D,
    ∀ V : M K, V.det ≠ 0 → ∃ v : Perm D,
    ∀ W : M K, W.det ≠ 0 → ∃ w : Perm D,
    let R := update (update (update (first B) 3 U) 4 V) 5 W
    let q := update (update (update p 3 u) 4 v) 5 w
    ∀ j, (Matrix.of fun x i => R i (q i j) x).det ≠ 0 := by
  obtain ⟨p,hp⟩ := opening counts B hB
  refine ⟨p, fun U hU => ?_⟩
  obtain ⟨u,hu⟩ := hp.step 3 (by decide) U hU
  refine ⟨u, fun V hV => ?_⟩
  obtain ⟨v,hv⟩ := hu.step 4 (by decide) V hV
  refine ⟨v, fun W hW => ?_⟩
  obtain ⟨w,hw⟩ := hv.step 5 (by decide) W hW
  have full : ({5,4,3,0,1,2} : Finset D) = univ := by decide
  rw [full] at hw
  exact ⟨w,hw.finish⟩

end ThreeMarks
#print axioms ThreeMarks.online
