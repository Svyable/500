import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Nat.Find

namespace Atlas426.Newman

/-- The periods of a periodic integer set are the multiples of a unique
positive generator. Existence follows by reducing any period modulo the
least positive period. -/
theorem period_generator {C : Set ℤ} {t : ℤ} (ht : t ≠ 0)
    (h : ∀ x, x + t ∈ C ↔ x ∈ C) :
    ∃ P : ℤ, 0 < P ∧ ∀ s : ℤ, (∀ x, x + s ∈ C ↔ x ∈ C) ↔ P ∣ s := by
  classical
  let per (s : ℤ) := ∀ x : ℤ, x + s ∈ C ↔ x ∈ C
  have hneg {u : ℤ} (hu : per u) : per (-u) := by
    intro x
    exact (hu (x + -u)).symm.trans (by rw [show x + -u + u = x by omega])
  have hadd {u v : ℤ} (hu : per u) (hv : per v) : per (u + v) := by
    intro x
    rw [← Int.add_assoc]
    exact (hv _).trans (hu _)
  have hmul {u : ℤ} (hu : per u) (q : ℤ) : per (u * q) := by
    induction q using Int.induction_on with
    | zero => intro x; simp
    | succ i ih =>
      rw [Int.mul_add, Int.mul_one]
      exact hadd ih hu
    | pred i ih =>
      rw [Int.mul_sub, Int.mul_one, Int.sub_eq_add_neg]
      exact hadd ih (hneg hu)
  have hex : ∃ n : ℕ, 0 < n ∧ per n := by
    refine ⟨t.natAbs, Int.natAbs_pos.mpr ht, ?_⟩
    rcases Int.natAbs_eq t with he | he
    · exact he ▸ (show per t from h)
    · have hn : -t = (t.natAbs : ℤ) := by omega
      rw [← hn]
      exact hneg h
  let P : ℤ := Nat.find hex
  have hp : 0 < P := by
    have hp' := (Nat.find_spec hex).1
    dsimp [P]
    omega
  have hP : per P := (Nat.find_spec hex).2
  refine ⟨P, hp, ?_⟩
  intro s
  constructor
  · intro hs
    apply Int.dvd_iff_emod_eq_zero.mpr
    have hlo := Int.emod_nonneg s (show P ≠ 0 by omega)
    have hhi := Int.emod_lt_of_pos s hp
    by_contra hn
    have hr : per (s % P) := by
      have he := Int.emod_add_mul_ediv s P
      rw [show s % P = s + -(P * (s / P)) by omega]
      exact hadd hs (hneg (hmul hP _))
    have hle := Nat.find_min' hex (m := (s % P).toNat) ⟨by omega, by
      rw [Int.toNat_of_nonneg hlo]
      exact hr⟩
    have he : P = (Nat.find hex : ℤ) := rfl
    omega
  · rintro ⟨q, rfl⟩
    exact hmul hP q

end Atlas426.Newman

#print axioms Atlas426.Newman.period_generator
