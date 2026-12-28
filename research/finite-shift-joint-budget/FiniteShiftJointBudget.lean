module
public import FiniteShiftQuotient
public import GhostEscape

@[expose] public section

/-!
# Joint modular information on the actual finite shift cokernel

Integration of the exact finite integer matrix quotient with the arbitrary joint
modular information budget and its normalized logarithmic escape. Motivated
by OpenAI, *Synthetic arithmetic cohomology II: Comparison to Galois
cohomology* (25 December 2026), finite invisible-cokernel approximants.

This is a theorem of ordinary finite integer matrices and their native
additive quotients. No synthetic rank-limit or category identification is claimed.
-/

namespace FiniteShiftJointBudget

open FiniteShiftQuotient JointModularBudget

noncomputable section

/-- The actual additive cokernel of the native shift matrix. -/
abbrev Coker (a n : ℕ) :=
  (Fin n → ℤ) ⧸ shiftImage (a : ℤ) n

/-- The first-isomorphism map is exactly the weighted signal residue on a matrix quotient class. -/
theorem cokerEquiv_mk (a n : ℕ) (x : Fin n → ℤ) :
    cokerEquivZMod a n (QuotientAddGroup.mk x) = residue a n x := by
  rw [cokerEquivZMod, AddEquiv.trans_apply, QuotientAddGroup.quotientAddEquivOfEq_mk]
  rfl

/-- The canonical natural representative of a cokernel coset. -/
def canonical (a n : ℕ) (c : Coker a n) : ℕ :=
  (cokerEquivZMod a n c).val

theorem canonical_lt {a n : ℕ} (ha : 0 < a) (c : Coker a n) :
    canonical a n c < a ^ n := by
  have : NeZero (a ^ n) := ⟨(pow_pos ha n).ne'⟩
  exact ZMod.val_lt _

theorem canonical_of_nat {a n k : ℕ} (hk : k < a ^ n) :
    canonical a n ((cokerEquivZMod a n).symm (k : ZMod (a ^ n))) = k := by
  simp [canonical, ZMod.val_natCast_of_lt hk]

/-- Each modular test reads the genuine effective divisor `gcd(a^n,m)`. -/
def individualRead (a n m : ℕ) (c : Coker a n) : ℕ :=
  canonical a n c % Nat.gcd (a ^ n) m

/-- The joint observation uses the lcm of all effective readings. -/
def jointRead (a n : ℕ) (ms : List ℕ) (c : Coker a n) : ℕ :=
  canonical a n c % combined (a ^ n) ms

/-- All actual tests agree on two cosets iff their single effective joint observation agrees. -/
theorem jointRead_iff_all (a n : ℕ) (ms : List ℕ) (c d : Coker a n) :
    (∀ m ∈ ms, individualRead a n m c = individualRead a n m d) ↔
      jointRead a n ms c = jointRead a n ms d :=
  readings_iff (a ^ n) (canonical a n c) (canonical a n d) ms

/-- Every admissible joint reading has a witness in the actual integer matrix quotient,
even at depth zero (where the quotient has one coset). -/
theorem jointRead_range {a n : ℕ} (ha : 0 < a) (ms : List ℕ) :
    Set.range (jointRead a n ms) = Set.Iio (combined (a ^ n) ms) := by
  have hN : 0 < a ^ n := pow_pos ha n
  have hM : 0 < combined (a ^ n) ms :=
    Nat.pos_of_dvd_of_pos (combined_dvd_order _ _) hN
  have hle := Nat.le_of_dvd hN (combined_dvd_order (a ^ n) ms)
  ext k
  constructor
  · rintro ⟨c, rfl⟩
    exact Nat.mod_lt _ hM
  · intro hk
    have hk' : k < combined (a ^ n) ms := hk
    have hkN : k < a ^ n := hk'.trans_le hle
    refine ⟨(cokerEquivZMod a n).symm (k : ZMod (a ^ n)), ?_⟩
    rw [jointRead, canonical_of_nat hkN, Nat.mod_eq_of_lt hk']

/-- Explicit integer signal witness: at positive depth put the desired reading in
coordinate zero and zeros elsewhere. No oracle or abstract cardinality witness is used. -/
theorem jointRead_signal_witness {a n k : ℕ} (ha : 0 < a) (hn : 0 < n)
    (ms : List ℕ) (hk : k < combined (a ^ n) ms) :
    jointRead a n ms
      (QuotientAddGroup.mk (fun i : Fin n => if i = ⟨0, hn⟩ then (k : ℤ) else 0)) = k := by
  have hN : 0 < a ^ n := pow_pos ha n
  have hkN : k < a ^ n := hk.trans_le (Nat.le_of_dvd hN (combined_dvd_order _ _))
  have hw : weighted (a : ℤ) (fun i : Fin n => if i = ⟨0, hn⟩ then (k : ℤ) else 0) = k := by
    simp [weighted, mul_ite]
  rw [jointRead, canonical, cokerEquiv_mk, residue, hw]
  rw [Int.cast_natCast, ZMod.val_natCast_of_lt hkN, Nat.mod_eq_of_lt hk]

/-- The exact number of distinguishable observations of actual matrix cosets is the joint modulus. -/
theorem image_card {a n : ℕ} (ha : 0 < a) (ms : List ℕ) :
    Nat.card (Set.range (jointRead a n ms)) = combined (a ^ n) ms := by
  rw [jointRead_range ha ms]
  let e : ↥(Set.Iio (combined (a ^ n) ms)) ≃ Fin (combined (a ^ n) ms) :=
    { toFun := fun k => ⟨k.val, k.property⟩
      invFun := fun k => ⟨k.val, k.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Nat.card_congr e).trans (Nat.card_fin _)

/-- A joint observation is injective on the actual quotient iff its effective modulus is
the full determinant order. -/
theorem jointRead_injective_iff {a n : ℕ} (ha : 0 < a) (ms : List ℕ) :
    Function.Injective (jointRead a n ms) ↔ combined (a ^ n) ms = a ^ n := by
  have hN : 0 < a ^ n := pow_pos ha n
  have hM : 0 < combined (a ^ n) ms :=
    Nat.pos_of_dvd_of_pos (combined_dvd_order _ _) hN
  have hle := Nat.le_of_dvd hN (combined_dvd_order (a ^ n) ms)
  constructor
  · intro h
    by_contra hne
    have hlt := lt_of_le_of_ne hle hne
    let c := (cokerEquivZMod a n).symm ((0 : ℕ) : ZMod (a ^ n))
    let d := (cokerEquivZMod a n).symm (combined (a ^ n) ms : ZMod (a ^ n))
    have hc : canonical a n c = 0 := canonical_of_nat hN
    have hd : canonical a n d = combined (a ^ n) ms := canonical_of_nat hlt
    have heq : jointRead a n ms c = jointRead a n ms d := by
      simp [jointRead, hc, hd]
    have hv := congrArg (canonical a n) (h heq)
    rw [hc, hd] at hv
    exact hM.ne' hv.symm
  · intro h x y heq
    have hx := canonical_lt ha x
    have hy := canonical_lt ha y
    rw [jointRead, jointRead, h, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at heq
    have : NeZero (a ^ n) := ⟨hN.ne'⟩
    apply (cokerEquivZMod a n).injective
    have he := congrArg (fun k : ℕ => (k : ZMod (a ^ n))) heq
    simpa [canonical, ZMod.natCast_zmod_val] using he

/-- The exact achievable information frontier on the native matrix quotient is the
positive divisors of its determinant order at most the budget. -/
theorem achievable_image_iff {a n B d : ℕ} (ha : 0 < a) :
    (∃ ms : List ℕ, 0 < ms.prod ∧ ms.prod ≤ B ∧
      Nat.card (Set.range (jointRead a n ms)) = d) ↔
      d ∣ a ^ n ∧ 0 < d ∧ d ≤ B := by
  simp only [image_card ha]
  exact achievable_iff (pow_pos ha n)

/-- Total identification of the finite matrix quotient requires and attains the full
determinant-order product budget. -/
theorem full_budget_iff {a n B : ℕ} (ha : 0 < a) :
    (∃ ms : List ℕ, 0 < ms.prod ∧ ms.prod ≤ B ∧
      Function.Injective (jointRead a n ms)) ↔ a ^ n ≤ B := by
  simp only [jointRead_injective_iff ha]
  exact JointModularBudget.full_budget_iff (pow_pos ha n)

/-- Normalized information in an actual matrix quotient. -/
def normalizedFull (a n : ℕ) : ℝ :=
  Real.log (Nat.card (Coker a n) : ℝ) / (n : ℝ)

/-- Normalized information in the actual observed image. -/
def normalizedObserved (a n : ℕ) (ms : List ℕ) : ℝ :=
  Real.log (Nat.card (Set.range (jointRead a n ms)) : ℝ) / (n : ℝ)

theorem normalized_full_eq {a n : ℕ} (hn : 0 < n) :
    normalizedFull a n = Real.log (a : ℝ) := by
  rw [normalizedFull, coker_card]
  exact normalized_full hn

theorem normalized_observed_bound {a n B : ℕ} (ha : 0 < a) (hn : 0 < n)
    (ms : List ℕ) (hp : 0 < ms.prod) (hB : ms.prod ≤ B) :
    0 ≤ normalizedObserved a n ms ∧
      normalizedObserved a n ms ≤ Real.log (B : ℝ) / (n : ℝ) := by
  rw [normalizedObserved, image_card ha]
  exact normalized_log_bound (pow_pos ha n) hn ms hp hB

theorem normalized_unseen_lower {a n B : ℕ} (ha : 0 < a) (hn : 0 < n)
    (ms : List ℕ) (hp : 0 < ms.prod) (hB : ms.prod ≤ B) :
    Real.log (a : ℝ) - Real.log (B : ℝ) / (n : ℝ) ≤
      normalizedFull a n - normalizedObserved a n ms := by
  rw [normalizedFull, coker_card, normalizedObserved, image_card ha]
  exact unseen_lower ha hn ms hp hB

/-- One threshold uniformly controls every finite schedule on the actual matrix quotients. -/
theorem actual_fixed_budget_uniform {a B : ℕ} (ha : 0 < a) (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ ms : List ℕ, 0 < ms.prod → ms.prod ≤ B →
      normalizedObserved a n ms < ε := by
  obtain ⟨n₀, h⟩ := fixed_budget_uniform (B := B) ha ε hε
  refine ⟨n₀, ?_⟩
  intro n hn ms hp hB
  rw [normalizedObserved, image_card ha]
  exact h n hn ms hp hB

/-- The hidden normalized information approaches the full `log a` from below
uniformly over all bounded observation budgets, not just one selected schedule. -/
theorem actual_unseen_uniform {a B : ℕ} (ha : 0 < a) (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ ms : List ℕ, 0 < ms.prod → ms.prod ≤ B →
      Real.log (a : ℝ) - ε < normalizedFull a n - normalizedObserved a n ms := by
  obtain ⟨n₀, h⟩ := actual_fixed_budget_uniform (B := B) ha ε hε
  refine ⟨max n₀ 1, ?_⟩
  intro n hn ms hp hB
  have hn' : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_max_right n₀ 1 |>.trans hn)
  rw [normalized_full_eq hn']
  have hb := h n ((le_max_left n₀ 1).trans hn) ms hp hB
  linarith

/-- Concrete regression on the native matrix quotient of order eight: overlapping tests
of moduli 2,4,2 distinguish only four classes, not the sixteen budget product. -/
theorem actual_radix_overlap :
    Nat.card (Set.range (jointRead 2 3 [2,4,2])) = 4 ∧
      ¬ Function.Injective (jointRead 2 3 [2,4,2]) := by
  constructor
  · rw [image_card (by decide : 0 < (2 : ℕ))]
    decide
  · rw [jointRead_injective_iff (by decide : 0 < (2 : ℕ))]
    decide

/-- A concrete coordinate-zero integer signal realizes a nonzero effective reading. -/
theorem actual_radix_witness :
    jointRead 2 3 [2,4,2] (QuotientAddGroup.mk
      (fun i : Fin 3 => if i = 0 then (3 : ℤ) else 0)) = 3 := by
  exact jointRead_signal_witness (a := 2) (n := 3) (k := 3) (by decide)
    (by decide) [2,4,2] (by decide)

end
end FiniteShiftJointBudget

#print axioms FiniteShiftJointBudget.Coker
#print axioms FiniteShiftJointBudget.cokerEquiv_mk
#print axioms FiniteShiftJointBudget.canonical
#print axioms FiniteShiftJointBudget.canonical_lt
#print axioms FiniteShiftJointBudget.canonical_of_nat
#print axioms FiniteShiftJointBudget.individualRead
#print axioms FiniteShiftJointBudget.jointRead
#print axioms FiniteShiftJointBudget.jointRead_iff_all
#print axioms FiniteShiftJointBudget.jointRead_range
#print axioms FiniteShiftJointBudget.jointRead_signal_witness
#print axioms FiniteShiftJointBudget.image_card
#print axioms FiniteShiftJointBudget.jointRead_injective_iff
#print axioms FiniteShiftJointBudget.achievable_image_iff
#print axioms FiniteShiftJointBudget.full_budget_iff
#print axioms FiniteShiftJointBudget.normalizedFull
#print axioms FiniteShiftJointBudget.normalizedObserved
#print axioms FiniteShiftJointBudget.normalized_full_eq
#print axioms FiniteShiftJointBudget.normalized_observed_bound
#print axioms FiniteShiftJointBudget.normalized_unseen_lower
#print axioms FiniteShiftJointBudget.actual_fixed_budget_uniform
#print axioms FiniteShiftJointBudget.actual_unseen_uniform
#print axioms FiniteShiftJointBudget.actual_radix_overlap
#print axioms FiniteShiftJointBudget.actual_radix_witness
