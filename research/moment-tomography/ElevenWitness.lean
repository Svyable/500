import ProbePadding
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

/-!
# Cartesian switches sharing one binary background

One axis supplies a base word and a family of alternatives with the same
first three moments. On the other axis take a second such family. Starting
from the XOR of the two base words, switch the Cartesian product of the two
disagreement sets. The two projections recover the alternatives, and the
signed difference is a product of two vanishing-moment vectors.
-/

namespace MomentTomography

/-- Distinct binary alternatives sharing the exact line report of a base word. -/
structure LineChoices (n : ℕ) (α : Type) where
  base : Fin n → Bool
  alt : α → Fin n → Bool
  distinct : ∀ p, ∃ i, alt p i ≠ base i
  injective : Function.Injective alt
  vanish : ∀ p, ZeroMoments (fun i => bit (base i) - bit (alt p i))

variable {m n : ℕ} {α β : Type}

/-- The background is indexed by `none`. Every pair of alternatives gives
a different rectangular flip of this same background. -/
def switchGrid (A : LineChoices m α) (B : LineChoices n β) :
    Option (α × β) → Grid m n
  | none => fun i j => A.base i ^^ B.base j
  | some (p,q) => fun i j => (A.base i ^^ B.base j) ^^
      ((A.base i ^^ A.alt p i) && (B.base j ^^ B.alt q j))

private theorem changed (A : LineChoices m α) (B : LineChoices n β)
    (p : α) (q : β) (i : Fin m) (j : Fin n) :
    switchGrid A B (some (p,q)) i j ≠ switchGrid A B none i j ↔
      A.alt p i ≠ A.base i ∧ B.alt q j ≠ B.base j := by
  simp only [switchGrid]
  cases A.base i <;> cases B.base j <;> cases A.alt p i <;> cases B.alt q j <;> decide

theorem switchGrid_injective (A : LineChoices m α) (B : LineChoices n β) :
    Function.Injective (switchGrid A B) := by
  have nonempty (p : α) (q : β) : switchGrid A B (some (p,q)) ≠ switchGrid A B none := by
    obtain ⟨i, hi⟩ := A.distinct p
    obtain ⟨j, hj⟩ := B.distinct q
    exact fun he => (changed A B p q i j).mpr ⟨hi, hj⟩ (congrFun (congrFun he i) j)
  have recover : ∀ a b c : Bool, (a ≠ c → b ≠ c) → (b ≠ c → a ≠ c) → a = b := by decide
  rintro (_ | ⟨p,q⟩) (_ | ⟨r,s⟩) he
  · rfl
  · exact (nonempty r s he.symm).elim
  · exact (nonempty p q he).elim
  have equiv (i : Fin m) (j : Fin n) :
      (A.alt p i ≠ A.base i ∧ B.alt q j ≠ B.base j) ↔
      (A.alt r i ≠ A.base i ∧ B.alt s j ≠ B.base j) := by
    rw [← changed, ← changed, he]
  obtain ⟨i, hi⟩ := A.distinct p
  obtain ⟨j, hj⟩ := B.distinct q
  obtain ⟨hi', hj'⟩ := (equiv i j).mp ⟨hi, hj⟩
  have ep : p = r := A.injective (funext fun k =>
    recover _ _ (A.base k) (fun h => ((equiv k j).mp ⟨h, hj⟩).1)
      (fun h => ((equiv k j).mpr ⟨h, hj'⟩).1))
  have eq : q = s := B.injective (funext fun k =>
    recover _ _ (B.base k) (fun h => ((equiv i k).mp ⟨hi, h⟩).2)
      (fun h => ((equiv i k).mpr ⟨hi', h⟩).2))
  rw [ep, eq]

theorem switchGrid_reports (A : LineChoices m α) (B : LineChoices n β)
    (p : Option (α × β)) : SameReports (switchGrid A B none) (switchGrid A B p) := by
  rcases p with _ | ⟨u,v⟩
  · exact (sameReports_iff _ _).mpr ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  have fact (i : Fin m) (j : Fin n) :
      diff (switchGrid A B none) (switchGrid A B (some (u,v))) i j =
        (bit (A.alt u i) - bit (A.base i)) * (bit (B.base j) - bit (B.alt v j)) := by
    simp only [diff, switchGrid]
    cases A.base i <;> cases B.base j <;> cases A.alt u i <;> cases B.alt v j <;> decide
  constructor
  · intro i
    rw [show diff _ _ i = _ from funext (fact i)]
    exact moments_scale _ _ (B.vanish v)
  · intro j
    have col (i : Fin m) :
        diff (switchGrid A B none) (switchGrid A B (some (u,v))) i j =
          (bit (B.alt v j) - bit (B.base j)) * (bit (A.base i) - bit (A.alt u i)) := by
      rw [fact, ← neg_sub (bit (B.base j)), ← neg_sub (bit (A.alt u i)), neg_mul_neg, mul_comm]
    rw [funext col]
    exact moments_scale _ _ (A.vanish u)

/-- Binary word masks are read least significant bit first. Only actual
word bits are used, including in the injectivity check. -/
private def words {k : ℕ} (n a : ℕ) (b : Fin k → ℕ)
    (differs : ∀ p, ∃ i : Fin n, (b p).testBit i.val ≠ a.testBit i.val)
    (inj : ∀ p q, (∀ i : Fin n, (b p).testBit i.val = (b q).testBit i.val) → p = q)
    (hz : ∀ p, ZeroMoments (fun i : Fin n => bit (a.testBit i.val) -
      bit ((b p).testBit i.val))) : LineChoices n (Fin k) where
  base i := a.testBit i.val
  alt p i := (b p).testBit i.val
  distinct := differs
  injective := fun {p q} h => inj p q (congrFun h)
  vanish := hz

/-- Four words with moment triple (5,25,171), yielding 10 images. -/
def choices11 : LineChoices 11 (Fin 3) :=
  words 11 689 (fun i => [710, 794, 1130][i.val]'(i.isLt))
    (by decide +kernel) (by decide +kernel) (by unfold ZeroMoments; decide +kernel)

/-- Five words with moment triple (6,30,220), yielding 17 images. -/
def choices12 : LineChoices 12 (Fin 4) :=
  words 12 931 (fun i => [1365, 1582, 2233, 2254][i.val]'(i.isLt))
    (by decide +kernel) (by decide +kernel) (by unfold ZeroMoments; decide +kernel)

/-- Seven words with moment triple (6,33,271), yielding 37 images. -/
def choices13 : LineChoices 13 (Fin 6) :=
  words 13 1827 (fun i => [2499, 2709, 3129, 3150, 4494, 4662][i.val]'(i.isLt))
    (by decide +kernel) (by decide +kernel) (by unfold ZeroMoments; decide +kernel)

/-- Eleven words with moment triple (7,42,364), yielding 101 images. -/
def choices14 : LineChoices 14 (Fin 10) :=
  words 14 3683 (fun i => [3725, 5027, 5461, 5678, 6329, 6350, 8933, 9017, 9038, 9398][i.val]'(i.isLt))
    (by decide +kernel) (by decide +kernel) (by unfold ZeroMoments; decide +kernel)

/-- Fifteen words with moment triple (7,49,455), yielding 197 images. -/
def choices15 : LineChoices 15 (Fin 14) :=
  words 15 6985 (fun i => [7345, 7366, 7450, 10033, 10054, 10705, 10922, 11356, 12658,
    12700, 17866, 18034, 18076, 18796][i.val]'(i.isLt))
    (by decide +kernel) (by decide +kernel) (by unfold ZeroMoments; decide +kernel)

/-- Twenty-two words with moment triple (8,56,560), yielding 442 images. -/
def choices16 : LineChoices 16 (Fin 21) :=
  words 16 13971 (fun i => [14691, 14733, 14901, 20067, 20109, 21411, 21845, 22062,
    22713, 22734, 25317, 25401, 25422, 25782, 35733, 36069, 36153, 36174, 37593,
    37686, 49404][i.val]'(i.isLt))
    (by decide +kernel) (by decide +kernel) (by unfold ZeroMoments; decide +kernel)

/-- Any adaptive tree resolving this report needs one leaf for the
background and one for each pair of alternatives, also after zero extension. -/
theorem switchGrid_capacity {u v d : ℕ} [Fintype α] [Fintype β]
    (A : LineChoices u α) (B : LineChoices v β) (hm : u ≤ m) (hn : v ≤ n)
    (h : Resolves d (SameReports (padGrid (switchGrid A B none) : Grid m n))) :
    Fintype.card α * Fintype.card β + 1 ≤ 2^d := by
  have hcard := card_le_of_resolves h
    (fun p => padGrid (switchGrid A B p))
    ((padGrid_injective hm hn).comp (switchGrid_injective A B))
    (fun p => sameReports_padGrid hm hn (switchGrid_reports A B p))
  rw [Fintype.card_option, Fintype.card_prod] at hcard
  exact hcard

private theorem obstruct {u k d : ℕ} (A : LineChoices u (Fin k))
    (hm : u ≤ m) (hn : u ≤ n) (bad : 2^d < k*k+1) :
    ¬ Resolves d (SameReports (padGrid (switchGrid A A none) : Grid m n)) := by
  intro h
  have bound := switchGrid_capacity A A hm hn h
  rw [Fintype.card_fin] at bound
  exact Nat.not_lt_of_ge bound bad

theorem three_adaptive_fail_ge_eleven (hm : 11 ≤ m) (hn : 11 ≤ n) :
    ¬ Resolves 3 (SameReports (padGrid (switchGrid choices11 choices11 none) : Grid m n)) :=
  obstruct choices11 hm hn (by decide)

theorem four_adaptive_fail_ge_twelve (hm : 12 ≤ m) (hn : 12 ≤ n) :
    ¬ Resolves 4 (SameReports (padGrid (switchGrid choices12 choices12 none) : Grid m n)) :=
  obstruct choices12 hm hn (by decide)

theorem five_adaptive_fail_ge_thirteen (hm : 13 ≤ m) (hn : 13 ≤ n) :
    ¬ Resolves 5 (SameReports (padGrid (switchGrid choices13 choices13 none) : Grid m n)) :=
  obstruct choices13 hm hn (by decide)

theorem six_adaptive_fail_ge_fourteen (hm : 14 ≤ m) (hn : 14 ≤ n) :
    ¬ Resolves 6 (SameReports (padGrid (switchGrid choices14 choices14 none) : Grid m n)) :=
  obstruct choices14 hm hn (by decide)

theorem seven_adaptive_fail_ge_fifteen (hm : 15 ≤ m) (hn : 15 ≤ n) :
    ¬ Resolves 7 (SameReports (padGrid (switchGrid choices15 choices15 none) : Grid m n)) :=
  obstruct choices15 hm hn (by decide)

theorem eight_adaptive_fail_ge_sixteen (hm : 16 ≤ m) (hn : 16 ≤ n) :
    ¬ Resolves 8 (SameReports (padGrid (switchGrid choices16 choices16 none) : Grid m n)) :=
  obstruct choices16 hm hn (by decide)

#print axioms switchGrid_injective
#print axioms switchGrid_reports
#print axioms switchGrid_capacity
#print axioms three_adaptive_fail_ge_eleven
#print axioms four_adaptive_fail_ge_twelve
#print axioms five_adaptive_fail_ge_thirteen
#print axioms six_adaptive_fail_ge_fourteen
#print axioms seven_adaptive_fail_ge_fifteen
#print axioms eight_adaptive_fail_ge_sixteen

end MomentTomography
