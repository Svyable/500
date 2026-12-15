import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Int

namespace Atlas426.Newman

private theorem power_avoids_lcm {q e : ℕ} (hq : q.Prime) {a b : ℤ}
    (ha : ¬ (q : ℤ) ^ e ∣ a) (hb : ¬ (q : ℤ) ^ e ∣ b) :
    ¬ (q : ℤ) ^ e ∣ (Int.lcm a b : ℤ) := by
  rw [← Int.natCast_pow, Int.ofNat_dvd_left] at ha hb ⊢
  have ha' : a.natAbs ≠ 0 := fun h => ha (h ▸ dvd_zero _)
  have hb' : b.natAbs ≠ 0 := fun h => hb (h ▸ dvd_zero _)
  rw [hq.pow_dvd_iff_le_factorization ha'] at ha
  rw [hq.pow_dvd_iff_le_factorization hb'] at hb
  rw [Int.natAbs_natCast, Int.lcm_eq_natAbs_lcm_natAbs,
    hq.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero ha' hb'), Nat.factorization_lcm ha' hb']
  change ¬ e ≤ max (a.natAbs.factorization q) (b.natAbs.factorization q)
  exact fun h => (le_max_iff.mp h).elim ha hb

/-- One stride suffices for the selected witnesses. The least common
multiple retains avoidance of a specified prime power even when the
individual witnesses are not pairwise coprime. -/
theorem choose_stride {p : ℕ} (hp : p.Prime) {S : Finset ℕ} {q : ℕ} (hq : q.Prime)
    {e : ℕ} (he : 0 < e) (W : ℕ → ℤ → Prop)
    (hw : ∀ j ∈ S, ∃ u : ℤ, W j u ∧ ¬ (p : ℤ) ∣ u ∧ ¬ (q : ℤ) ^ e ∣ u) :
    ∃ M : ℤ, ¬ (p : ℤ) ∣ M ∧ ¬ (q : ℤ) ^ e ∣ M ∧
      ∀ j ∈ S, ∃ u : ℤ, W j u ∧ u ∣ M := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨1, (Nat.prime_iff_prime_int.mp hp).not_dvd_one, ?_, by simp⟩
    exact fun h => (Nat.prime_iff_prime_int.mp hq).not_dvd_one
      (dvd_trans (dvd_pow_self _ he.ne') h)
  | @insert j S _ ih =>
    obtain ⟨a, hwa, hpa, hqa⟩ := hw j (Finset.mem_insert_self _ _)
    obtain ⟨b, hpb, hqb, hwb⟩ := ih (fun i hi => hw i (Finset.mem_insert_of_mem hi))
    refine ⟨Int.lcm a b, ?_, power_avoids_lcm hq hqa hqb, ?_⟩
    · exact fun h => ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd
        (dvd_trans h (Int.lcm_dvd_mul a b))).elim hpa hpb
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | h
      · exact ⟨a, hwa, Int.dvd_lcm_left _ _⟩
      obtain ⟨u, hu, hub⟩ := hwb i h
      exact ⟨u, hu, hub.trans (Int.dvd_lcm_right _ _)⟩

end Atlas426.Newman

#print axioms Atlas426.Newman.choose_stride
