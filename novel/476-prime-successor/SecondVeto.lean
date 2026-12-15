import EveryOdd
import Cancellation

/-! A zero-total signed score admits a backup second placement. -/

namespace PrimeRota.Two

open Finset Matrix Equiv ThreeMarks
open scoped Classical

lemma sum_couple {I : Type} [Fintype I] [DecidableEq I] {K : Type*} [Field K]
    (a b i j : I) (ab : a ≠ b) (B : Matrix I I K) :
    (∑ r : Perm I, placed (couple a b 1 B r)) =
      (∏ k, (if k = b then B else 1).det) *
        placed (grid a b i j (1 : Matrix I I K) 1) := by
  let U : I → Matrix I I K := fun k => if k = b then B else 1
  let G : Cells I K := fun k l => U k * grid a b i j (1 : Matrix I I K) 1 k l
  change _ = (∏ k, (U k).det) * _
  rw [← transfer]
  change _ = placed G
  have part (r : Perm I) :
      couple a b 1 B r = freeze {b} G (reset {b} (fun _ => r)) := by
    funext k l
    by_cases ka : k = a
    · subst k; simp [couple, freeze, G, U, ab, grid]
    by_cases kb : k = b
    · subst k
      simp [couple, freeze, reset, G, U, ab.symm, grid]
    · simp [couple, freeze, G, U, ka, kb, grid]
  have restr (r : Perm I) (q : Board I) :
      reset ({b} : Finset I) (fun _ => r) = reset {b} q ↔ r = q b := by
    constructor
    · intro h
      simpa [reset] using congrFun h b
    · intro h
      funext k
      by_cases kb : k = b
      · subst k; simp [reset, h]
      · simp [reset, kb]
  simp only [placed]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  calc
    _ = ∑ r : Perm I, sg K q * (if r = q b then ∏ l, (col G q l).det else 0) := by
      refine sum_congr rfl fun r _ => ?_
      rw [part r, cols]
      simp only [restr]
    _ = _ := by rw [← mul_sum]; simp

lemma grid_unmarked_zero {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharP K p]
    (h : 2 < p) (a b i j : Option (ZMod p)) (ab : a ≠ b) (ij : i ≠ j) :
    placed (grid a b i j (1 : Matrix (Option (ZMod p)) (Option (ZMod p)) K) 1) = 0 := by
  rw [split_W a b i j ab ij]
  have e (r t : Option (ZMod p)) :
      (W a b i j r t : K) * wedge 1 1 r t = (W a b i j r t : K) := by
    by_cases rt : r = t
    · rw [W_zero a b i j r t ab ij (.inr (.inr rt)), Int.cast_zero, zero_mul]
    · simp [wedge, Matrix.one_apply_ne rt]
  simp only [e, ← Int.cast_sum, row_sum]
  have z : M a b i i = 0 := by
    rw [← row_sum a b i j i]
    simp [fun t => W_zero a b i j i t ab ij (.inl rfl)]
  rw [total1 i j ij _ (fun k ne => M_eq (even_size h) a b i j k ij ne.symm), z]
  simp [ZMod.card]

theorem choose_second_avoiding {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharP K p]
    (h : 2 < p) (a b : Option (ZMod p)) (ab : a ≠ b)
    (A B : Matrix (Option (ZMod p)) (Option (ZMod p)) K)
    (ha : A.det ≠ 0) (hb : B.det ≠ 0) (ban : Perm (Option (ZMod p))) :
    ∃ r, r ≠ ban ∧ placed (couple a b A B r) ≠ 0 := by
  have ne : (B * A⁻¹).det ≠ 0 := by
    rw [det_mul]
    refine mul_ne_zero hb (right_ne_zero_of_mul (a := A.det) ?_)
    rw [← det_mul,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha),det_one]
    exact one_ne_zero
  have total : ∑ r : Perm (Option (ZMod p)), placed (couple a b 1 (B * A⁻¹) r) = 0 := by
    rw [sum_couple a b a b ab, grid_unmarked_zero h a b a b ab ab, mul_zero]
  obtain ⟨r, hr, hw⟩ := Cancellation.exists_nonzero_avoiding _ total (pair h a b ab _ ne) ban
  exact ⟨r, hr, transport _ _ ab _ _ _ ha hw⟩

/-- The online game still has a winning strategy if the opponent can veto
one permutation after revealing the second basis. -/
theorem no_lookahead_after_second_veto {p : ℕ} [Fact p.Prime]
    (K : Type*) [Field K] [CharP K p] (h : 2 < p) :
    ∀ (a : Option (ZMod p)) (A : Matrix (Option (ZMod p)) (Option (ZMod p)) K),
      A.det ≠ 0 →
      ∀ b : Option (ZMod p), b ≠ a →
      ∀ B : Matrix (Option (ZMod p)) (Option (ZMod p)) K, B.det ≠ 0 →
      ∀ ban : Perm (Option (ZMod p)), ∃ r : Perm (Option (ZMod p)),
        r ≠ ban ∧ Wins (p - 1) {a, b}
          (Function.update (Function.update (fun _ => 1) a A) b B)
          (Function.update (fun _ => 1) b r) := by
  intro a A ha b ba B hb ban
  obtain ⟨r, hr, q⟩ := choose_second_avoiding h a b ba.symm A B ha hb ban
  refine ⟨r, hr, play (p - 1) ?_ ?_⟩
  · simp [ba.symm, ZMod.card]
    omega
  · unfold ready
    convert q using 2
    funext i j
    by_cases ia : i = a
    · subst i; simp [couple, ba.symm]
    by_cases ib : i = b
    · subst i; simp [couple, ba]
    simp [couple, ia, ib]

end PrimeRota.Two

#print axioms PrimeRota.Two.sum_couple
#print axioms PrimeRota.Two.grid_unmarked_zero
#print axioms PrimeRota.Two.choose_second_avoiding
#print axioms PrimeRota.Two.no_lookahead_after_second_veto
