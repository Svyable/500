import ProbePadding
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The number of bits left after measuring all quadratic line reports

Every adaptive decision tree may be chosen after the exact report is known.
Count the candidates separately within each report fibre and sum over all
possible reports. This bounds the savings achievable even with unlimited
computation between readings. The report count is an upper bound, since
row reports and column reports need not be jointly realizable.
-/

namespace MomentTomography

open Finset

variable {m n d : ℕ}

/-- A coarse count of possible zeroth, first and second moments of one line. -/
def lineCapacity (n : ℕ) : ℕ := (n + 1) * ((n^2 + 1) * (n^3 + 1))

private def lineSum (x : Fin n → Bool) (k : ℕ) : ℕ :=
  ∑ i, if x i then i.val ^ k else 0

private theorem lineSum_bound (x : Fin n → Bool) (k : ℕ) : lineSum x k ≤ n^(k+1) := by
  calc
    _ ≤ ∑ _i : Fin n, n^k := by
      apply sum_le_sum
      intro i _
      split
      · exact Nat.pow_le_pow_left i.isLt.le k
      · exact Nat.zero_le _
    _ = _ := by simp [pow_succ, Nat.mul_comm]

private theorem lineSum_cast (x : Fin n → Bool) (k : ℕ) :
    moment (fun i => bit (x i)) k = (lineSum x k : ℤ) := by
  unfold moment lineSum
  rw [Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  cases e : x i <;> simp [bit, e]

private abbrev LineReport (n : ℕ) := Fin (n+1) × Fin (n^2+1) × Fin (n^3+1)

private def readLine (x : Fin n → Bool) : LineReport n :=
  (⟨lineSum x 0, Nat.lt_succ_of_le (by simpa using lineSum_bound x 0)⟩,
   ⟨lineSum x 1, Nat.lt_succ_of_le (lineSum_bound x 1)⟩,
   ⟨lineSum x 2, Nat.lt_succ_of_le (lineSum_bound x 2)⟩)

private theorem readLine_eq {x y : Fin n → Bool} (e : readLine x = readLine y)
    (k : ℕ) (hk : k ≤ 2) :
    moment (fun i => bit (x i)) k = moment (fun i => bit (y i)) k := by
  rw [lineSum_cast, lineSum_cast]
  apply congrArg (fun a : ℕ => (a : ℤ))
  have casesK : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases casesK with rfl | rfl | rfl
  · exact congrArg (fun t => t.1.val) e
  · exact congrArg (fun t => t.2.1.val) e
  · exact congrArg (fun t => t.2.2.val) e

/-- A finite report alphabet multiplies the number of available leaves.
Different reports can use entirely different decision trees. -/
theorem report_leaf_bound {β : Type} [Fintype β] (report : Grid m n → β)
    (hs : ∀ P Q, report P = report Q → SameReports P Q)
    (h : ∀ P : Grid m n, Resolves d (SameReports P)) :
    2^(m*n) ≤ Fintype.card β * 2^d := by
  classical
  have fibre (b : β) : Fintype.card {P // report P = b} ≤ 2^d := by
    by_cases live : ∃ P, report P = b
    · obtain ⟨P,hp⟩ := live
      exact card_le_of_resolves (h P) Subtype.val Subtype.val_injective
        (fun Q => hs P Q.val (hp.trans Q.property.symm))
    · have empty : IsEmpty {P // report P = b} := ⟨fun P => live ⟨P.val,P.property⟩⟩
      rw [Fintype.card_eq_zero_iff.mpr empty]
      exact Nat.zero_le _
  calc
    2^(m*n) = Fintype.card (Grid m n) := by
      simp only [Grid, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        ← pow_mul, Nat.mul_comm m n]
    _ = ∑ b : β, Fintype.card {P // report P = b} := by
      rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv report), Fintype.card_sigma]
    _ ≤ ∑ _b : β, 2^d := sum_le_sum fun b _ => fibre b
    _ = _ := by simp

/-- All 2^(mn) images must fit into the report alphabet times the leaf
budget. This applies to every rectangle, including empty dimensions. -/
theorem quadratic_probe_capacity (h : ∀ P : Grid m n, Resolves d (SameReports P)) :
    2^(m*n) ≤ lineCapacity n ^ m * lineCapacity m ^ n * 2^d := by
  let report (P : Grid m n) :=
    (fun i => readLine (P i), fun j => readLine (fun i => P i j))
  have hs : ∀ P Q, report P = report Q → SameReports P Q := by
    intro P Q e
    apply (sameReports_iff P Q).mpr
    exact ⟨fun i => readLine_eq (congrFun (congrArg Prod.fst e) i),
      fun j => readLine_eq (congrFun (congrArg Prod.snd e) j)⟩
  simpa only [LineReport, lineCapacity, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin] using report_leaf_bound report hs h

private theorem line_bits {k : ℕ} (hn : n < 2^k) : lineCapacity n ≤ 2^(6*k) := by
  have h2 : n^2 + 1 ≤ (2^k)^2 := Nat.pow_lt_pow_left hn (by decide)
  have h3 : n^3 + 1 ≤ (2^k)^3 := Nat.pow_lt_pow_left hn (by decide)
  calc
    _ ≤ 2^k * ((2^k)^2 * (2^k)^3) :=
      Nat.mul_le_mul hn (Nat.mul_le_mul h2 h3)
    _ = 2^(k + (k*2 + k*3)) := by rw [pow_add, pow_add, pow_mul, pow_mul]
    _ = _ := by rw [show k + (k*2 + k*3) = 6*k by omega]

/-- If the two side lengths fit in a and b bits, respectively, the
maximum possible saving relative to reading the entire grid is at most
6bm + 6an readings, even with fully adaptive choices after the report. -/
theorem quadratic_probe_bits {a b : ℕ} (hm : m < 2^a) (hn : n < 2^b)
    (h : ∀ P : Grid m n, Resolves d (SameReports P)) :
    m*n ≤ 6*b*m + 6*a*n + d := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    _ ≤ _ := quadratic_probe_capacity h
    _ ≤ (2^(6*b))^m * (2^(6*a))^n * 2^d :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (line_bits hn) m)
        (Nat.pow_le_pow_left (line_bits hm) n)) (Nat.le_refl _)
    _ = _ := by rw [pow_add, pow_add, ← pow_mul, ← pow_mul]

#print axioms report_leaf_bound
#print axioms quadratic_probe_capacity
#print axioms quadratic_probe_bits

end MomentTomography
