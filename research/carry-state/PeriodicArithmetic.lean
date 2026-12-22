/-
Arithmetic audit of the proposed mirror-period and binary-decay model.
This file makes NO claim about physical nuclei, atomic spectra, or a maximum Z.
-/
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.NormNum

namespace PeriodicAudit

def capacity (n : ℕ) : ℕ := 2 * ((n+3)/2)^2

def mirrorFloors : List ℕ :=
  (List.range 6).map capacity ++ ((List.range 6).map capacity).reverse

theorem first_six : (List.range 6).map capacity = [2,8,8,18,18,32] := by decide
theorem mirror_sum : mirrorFloors.sum = 172 := by decide
theorem mirror_palindrome : mirrorFloors.reverse = mirrorFloors := by decide
theorem formula_does_not_continue_mirror : capacity 7 = 50 ∧ mirrorFloors[7]? = some 18 := by decide
theorem continued_formula_exceeds : capacity 12 = 98 := by decide
theorem field_discriminant_product :
    (8*12*5*24*40*60*120 : ℕ) = 57600^2 ∧
    57600 = 240^2 ∧ 172 = 43*4 := by decide

/-- Only an arithmetic Hamming weight, not a decay probability. -/
def weight (n : ℕ) : ℕ :=
  if h : n = 0 then 0 else n % 2 + weight (n/2)
termination_by n
decreasing_by omega

theorem weight_zero : weight 0 = 0 := by rw [weight]; simp

theorem weight_bit (b : Bool) (n : ℕ) :
    weight (Nat.bit b n) = b.toNat + weight n := by
  cases b
  · by_cases hn : n = 0
    · subst n; simp [weight_zero]
    · rw [weight]
      have h : Nat.bit false n ≠ 0 := by simp [hn]
      rw [dite_eq_right h]
      simp
  · rw [weight]
    have h : Nat.bit true n ≠ 0 := by simp
    rw [dite_eq_right h]
    simp only [Nat.bit_true, Bool.toNat_true]
    have hd : (2*n+1)/2 = n := by omega
    have hm : (2*n+1)%2 = 1 := by omega
    rw [hd, hm]

def flip (k : ℕ) : ℕ := weight (k ^^^ (k-1))

def tfi (z : ℕ) : ℕ := weight (z ^^^ (z-2))

theorem flip_even {k : ℕ} (hk : 0 < k) :
    flip (2*k) = 1 + flip k := by
  unfold flip
  have h₀ : 2*k = Nat.bit false k := by rfl
  have h₁ : 2*k-1 = Nat.bit true (k-1) := by change 2*k-1 = 2*(k-1)+1; omega
  calc
    weight ((2*k) ^^^ (2*k-1)) =
        weight (Nat.bit false k ^^^ Nat.bit true (k-1)) :=
      congrArg weight (congrArg₂ Nat.xor h₀ h₁)
    _ = 1 + weight (k ^^^ (k-1)) := by rw [Nat.xor_bit, weight_bit]; rfl

theorem flip_odd (k : ℕ) : flip (2*k+1) = 1 := by
  unfold flip
  have h₀ : 2*k+1 = Nat.bit true k := by rfl
  have h₁ : 2*k+1-1 = Nat.bit false k := by change 2*k+1-1=2*k; omega
  calc
    weight ((2*k+1) ^^^ (2*k+1-1)) =
        weight (Nat.bit true k ^^^ Nat.bit false k) :=
      congrArg weight (congrArg₂ Nat.xor h₀ h₁)
    _ = 1 := by rw [Nat.xor_bit, Nat.xor_self, weight_bit, weight_zero]; decide

/-- Adjacent even/odd rails have identical scores at every positive paired index. -/
theorem rail_pair {k : ℕ} (hk : 0 < k) :
    tfi (2*k) = flip k ∧ tfi (2*k+1) = flip k := by
  unfold tfi flip
  have he : 2*k = Nat.bit false k := by rfl
  have hep : 2*k-2 = Nat.bit false (k-1) := by change 2*k-2=2*(k-1); omega
  have ho : 2*k+1 = Nat.bit true k := by rfl
  have hop : 2*k+1-2 = Nat.bit true (k-1) := by change 2*k+1-2=2*(k-1)+1; omega
  constructor
  · calc
      weight ((2*k) ^^^ (2*k-2)) =
          weight (Nat.bit false k ^^^ Nat.bit false (k-1)) :=
        congrArg weight (congrArg₂ Nat.xor he hep)
      _ = weight (k ^^^ (k-1)) := by rw [Nat.xor_bit, weight_bit]; simp
  · calc
      weight ((2*k+1) ^^^ (2*k+1-2)) =
          weight (Nat.bit true k ^^^ Nat.bit true (k-1)) :=
        congrArg weight (congrArg₂ Nat.xor ho hop)
      _ = weight (k ^^^ (k-1)) := by rw [Nat.xor_bit, weight_bit]; simp

theorem exact_rails :
    tfi 112 = 4 ∧ tfi 104 = 3 ∧ tfi 88 = 3 ∧ tfi 87 = 1 ∧
    tfi 113 = 4 ∧ tfi 105 = 3 ∧ tfi 89 = 3 := by decide +kernel

theorem flip_pow_two (r : ℕ) : flip (2^r) = r+1 := by
  induction r with
  | zero => decide +kernel
  | succ r ih =>
    rw [pow_succ', flip_even (by positivity), ih]
    omega

/-- Every magnitude of binary friction recurs at arbitrarily large atomic-number labels;
the arithmetic alone carries no ceiling. -/
theorem scores_unbounded : ∀ M : ℕ, ∃ z : ℕ, M < tfi z := by
  intro M
  refine ⟨2*2^M, ?_⟩
  rw [(rail_pair (by positivity : 0 < (2:ℕ)^M)).1, flip_pow_two]
  omega

#print axioms mirror_sum
#print axioms formula_does_not_continue_mirror
#print axioms rail_pair
#print axioms scores_unbounded

end PeriodicAudit

