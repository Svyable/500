module
public import Mathlib
@[expose] public section

/-!
# Joint modular-test budget for finite cyclic approximants
Motivated by OpenAI, Synthetic arithmetic cohomology II (Dec 25, 2026),
Invisible cokernels and Mahler measure. The ordinary finite residue model
does not formalize the synthetic category or its rank-limit cokernel.
-/

namespace JointModularBudget

/-- Each reading of a cyclic residue of order N uses gcd(N,m). The joint
observable has modulus the lcm of those effective readings. -/
def combined (N : ℕ) : List ℕ → ℕ
  | [] => 1
  | m::ms => Nat.lcm (Nat.gcd N m) (combined N ms)

theorem combined_dvd_order (N : ℕ) (ms : List ℕ) : combined N ms ∣ N := by
  induction ms with
  | nil => simp [combined]
  | cons m ms ih =>
    exact Nat.lcm_dvd (Nat.gcd_dvd_left N m) ih

theorem combined_dvd_product (N : ℕ) (ms : List ℕ) : combined N ms ∣ ms.prod := by
  induction ms with
  | nil => simp [combined]
  | cons m ms ih =>
    simp only [combined,List.prod_cons]
    exact Nat.lcm_dvd ((Nat.gcd_dvd_right N m).trans (dvd_mul_right _ _))
      (ih.trans (dvd_mul_left _ _))

/-- Every finite joint observation is equivalent to a single effective reading.
Noncoprime tests cannot be counted as independent information. -/
theorem readings_iff (N x y : ℕ) (ms : List ℕ) :
    (∀ m ∈ ms, x ≡ y [MOD Nat.gcd N m]) ↔ x ≡ y [MOD combined N ms] := by
  induction ms with
  | nil =>
    constructor
    · intro _
      exact Nat.modEq_one
    · intro _ m hm
      simp at hm
  | cons m ms ih =>
    constructor
    · intro h
      apply Nat.modEq_and_modEq_iff_modEq_lcm.mp
      exact ⟨h m (by simp),ih.mp (fun k hk => h k (by simp [hk]))⟩
    · intro h k hk
      have h' := Nat.modEq_and_modEq_iff_modEq_lcm.mpr h
      simp only [List.mem_cons] at hk
      rcases hk with rfl|hk
      · exact h'.1
      · exact ih.mpr h'.2 k hk

/-- Exactly the effective modulus many readings occur among the N genuine residues. -/
theorem image_eq_range {N : ℕ} (hN : 0 < N) (ms : List ℕ) :
    (Finset.range N).image (fun x => x % combined N ms) = Finset.range (combined N ms) := by
  have hd := combined_dvd_order N ms
  have hp : 0 < combined N ms := Nat.pos_of_dvd_of_pos hd hN
  have hle : combined N ms ≤ N := Nat.le_of_dvd hN hd
  ext x
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_range.mpr (Nat.mod_lt _ hp)
  · intro h
    have hx := Finset.mem_range.mp h
    exact Finset.mem_image.mpr ⟨x,Finset.mem_range.mpr (hx.trans_le hle),Nat.mod_eq_of_lt hx⟩

theorem image_card {N : ℕ} (hN : 0 < N) (ms : List ℕ) :
    ((Finset.range N).image (fun x => x % combined N ms)).card = combined N ms := by
  rw [image_eq_range hN, Finset.card_range]

/-- A multiplicative observation budget bounds the cardinality of the
joint signal, not just the cardinality of any one reading. -/
theorem budget_bound {N B : ℕ} (hN : 0 < N) (ms : List ℕ)
    (hp : 0 < ms.prod) (hB : ms.prod ≤ B) :
    ((Finset.range N).image (fun x => x % combined N ms)).card ≤ B := by
  rw [image_card hN]
  exact (Nat.le_of_dvd hp (combined_dvd_product N ms)).trans hB

/-- Exact achievable-information frontier: the possible numbers of joint
readings under product budget B are precisely the positive divisors of N
not exceeding B. Every such divisor is achieved by a single test. -/
theorem achievable_iff {N B d : ℕ} (hN : 0 < N) :
    (∃ ms : List ℕ, 0 < ms.prod ∧ ms.prod ≤ B ∧ combined N ms = d) ↔
      d ∣ N ∧ 0 < d ∧ d ≤ B := by
  constructor
  · rintro ⟨ms,hp,hb,rfl⟩
    exact ⟨combined_dvd_order _ _,Nat.pos_of_dvd_of_pos (combined_dvd_order _ _) hN,
      (Nat.le_of_dvd hp (combined_dvd_product _ _)).trans hb⟩
  · rintro ⟨hd,hp,hb⟩
    refine ⟨[d],by simpa,by simpa,?_⟩
    simp [combined,Nat.gcd_eq_right hd]

/-- For positive cyclic order, the exact multiplicative budget for total
distinguishability is the full order itself. -/
theorem full_budget_iff {N B : ℕ} (hN : 0 < N) :
    (∃ ms : List ℕ, 0 < ms.prod ∧ ms.prod ≤ B ∧ combined N ms = N) ↔ N ≤ B := by
  rw [achievable_iff hN]
  simp [hN]

/-- Repeating or overlapping moduli gives no spurious independent bits. -/
theorem overlap_regression :
    combined 72 [6,12,6] = 12 ∧ (6:ℕ)*12*6 = 432 := by decide

end JointModularBudget

#print axioms JointModularBudget.combined_dvd_order
#print axioms JointModularBudget.combined_dvd_product
#print axioms JointModularBudget.readings_iff
#print axioms JointModularBudget.image_eq_range
#print axioms JointModularBudget.image_card
#print axioms JointModularBudget.budget_bound
#print axioms JointModularBudget.achievable_iff
#print axioms JointModularBudget.full_budget_iff
#print axioms JointModularBudget.overlap_regression
