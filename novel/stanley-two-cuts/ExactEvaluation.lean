import Book

namespace PathTwins.Book

set_option maxHeartbeats 4000000

def firstCut (n : Nat) : Nat := PathTwins.depth n + 1

theorem firstCut_succ (n : Nat) : firstCut (n+1) = 2*firstCut n+1 := by
  simp only [firstCut, PathTwins.depth]
  omega

theorem gap_recurrence (t : Int) (n : Nat) :
    gap t (n+1) =
      t * (gap t n * gap t n) *
        ((t+2)*(jet t (tower (n+1) true)).a -
          t*(t+3)*(jet t (tower (n+1) true)).b) := by
  let x := jet t (tower (n+1) false)
  let y := jet t (tower (n+1) true)
  have h := towerStep t n
  change x.b-y.b = t*(t+2)*(-(gap t n * gap t n)) ∧
    x.a-y.a = t*t*(-(gap t n * gap t n))+t*(x.b-y.b) at h
  change x.a*y.b-x.b*y.a =
    t*(gap t n * gap t n)*((t+2)*y.a-t*(t+3)*y.b)
  have e : x.a*y.b-x.b*y.a = (x.a-y.a)*y.b-(x.b-y.b)*y.a := by
    rw [Int.sub_mul, Int.sub_mul, Int.mul_comm y.a y.b]
    omega
  rw [e, h.2, h.1, show (3:Int) = 1+2 by decide]
  simp only [Int.mul_sub, Int.mul_add, Int.add_mul, Int.mul_neg, Int.neg_mul,
    Int.mul_one, Int.mul_assoc, Int.mul_left_comm]
  omega

theorem jet_a_mod5 (x : Tree) : (jet 5 x).a % 5 = 1 := by
  induction x with
  | empty => decide
  | node l r il ir =>
    change ((jet 5 l).a * (jet 5 r).a + 5*q (jet 5 l) (jet 5 r)) % 5 = 1
    have h := Int.mul_emod (jet 5 l).a (jet 5 r).a 5
    rw [il, ir] at h
    omega

private theorem mod5_square_mul {a b : Int} (ha : a % 5 ≠ 0) (hb : b % 5 ≠ 0) :
    (a*a*b) % 5 ≠ 0 := by
  rw [Int.mul_emod (a*a) b 5, Int.mul_emod a a 5]
  have h0 : a%5=1 ∨ a%5=2 ∨ a%5=3 ∨ a%5=4 := by omega
  have h1 : b%5=1 ∨ b%5=2 ∨ b%5=3 ∨ b%5=4 := by omega
  rcases h0 with h|h|h|h <;> rcases h1 with j|j|j|j <;> simp [h,j] <;> decide

private theorem pow_split (r : Nat) : (5:Int)^(2*r+1) = 5 * (5^r * 5^r) := by
  rw [show 2*r+1 = r+r+1 by omega, Int.pow_add, Int.pow_add, Int.pow_one]
  ac_rfl

/-- The active determinant has exactly `firstCut n` factors of 5 at t = 5. -/
theorem gap_factor5 (n : Nat) :
    ∃ q : Int, q%5 ≠ 0 ∧ gap 5 n = 5^firstCut n*q := by
  induction n with
  | zero => exact ⟨-48, by decide, by decide⟩
  | succ n ih =>
    obtain ⟨q,hq,hq'⟩ := ih
    let y := jet 5 (tower (n+1) true)
    let b := 7*y.a-40*y.b
    have hy : y.a%5=1 := jet_a_mod5 _
    have hb : b%5 ≠ 0 := by dsimp [b]; omega
    refine ⟨q*q*b, mod5_square_mul hq hb, ?_⟩
    rw [gap_recurrence, hq', firstCut_succ, pow_split]
    change 5 * ((5 ^ firstCut n * q) * (5 ^ firstCut n * q)) * b =
      (5 * (5 ^ firstCut n * 5 ^ firstCut n)) * (q*q*b)
    ac_rfl

/-- The closed weighted evaluation difference has exactly the same 5-adic order. -/
theorem closed_factor5 (n : Nat) :
    ∃ q : Int, q%5 ≠ 0 ∧
      (jet 5 (tower (n+1) false)).b - (jet 5 (tower (n+1) true)).b =
        5^firstCut (n+1)*q := by
  obtain ⟨q,hq,hq'⟩ := gap_factor5 n
  refine ⟨q*q*(-7), mod5_square_mul hq (by decide), ?_⟩
  rw [(towerStep 5 n).1, hq', firstCut_succ, pow_split]
  change (5*7) * (-((5^firstCut n*q)*(5^firstCut n*q))) =
    (5*(5^firstCut n*5^firstCut n))*(q*q*(-7))
  simp only [Int.mul_neg]
  ac_rfl

/-- The closed gap is divisible by the stated power and not by its successor. -/
theorem closed_exact_order (n : Nat) :
    let r := firstCut (n+1)
    let d := (jet 5 (tower (n+1) false)).b - (jet 5 (tower (n+1) true)).b
    (5:Int)^r ∣ d ∧ ¬ (5:Int)^(r+1) ∣ d := by
  dsimp only
  obtain ⟨q,hq,hq'⟩ := closed_factor5 n
  rw [hq', Int.pow_succ]
  refine ⟨⟨q,rfl⟩, ?_⟩
  rw [Int.mul_dvd_mul_iff_left (Int.pow_ne_zero (n := 5) (m := firstCut (n+1)) (by decide))]
  exact fun h => hq ((Int.dvd_iff_emod_eq_zero ..).mp h)

/-- An integer polynomial encoded by ascending coefficients, evaluated at 5. -/
def eval5 : List Int → Int
  | [] => 0
  | a::as => a + 5*eval5 as

/-- The first k coefficients control the evaluation modulo the kth power of 5. -/
theorem pow_dvd_eval5_of_prefix_zero (k : Nat) (c : List Int)
    (h : ∀ i < k, c[i]?.getD 0 = 0) :
    (5:Int)^k ∣ eval5 c := by
  induction k generalizing c with
  | zero => exact ⟨eval5 c, by simp⟩
  | succ k ih =>
    cases c with
    | nil => exact ⟨0, by simp [eval5]⟩
    | cons a cs =>
      have ha : a = 0 := h 0 (by omega)
      have hh : ∀ i < k, cs[i]?.getD 0 = 0 := by
        intro i hi
        exact h (i+1) (by omega)
      obtain ⟨b,hb⟩ := ih cs hh
      refine ⟨b, ?_⟩
      rw [eval5,ha,Int.zero_add,hb,Int.pow_succ]
      ac_rfl

/-- A polynomial representing the closed gap and vanishing below the known cut
has a nonzero coefficient at that cut. No lower coefficient can create a carry. -/
theorem first_nonzero_of_eval5 (n : Nat) (c : List Int)
    (he : eval5 c = (jet 5 (tower (n+1) false)).b - (jet 5 (tower (n+1) true)).b)
    (hl : ∀ i < firstCut (n+1), c[i]?.getD 0 = 0) :
    c[firstCut (n+1)]?.getD 0 ≠ 0 := by
  intro h
  have hz : ∀ i < firstCut (n+1)+1, c[i]?.getD 0 = 0 := by
    intro i hi
    by_cases e : i = firstCut (n+1)
    · simpa only [e] using h
    · exact hl i (by omega)
  have hd := pow_dvd_eval5_of_prefix_zero _ c hz
  rw [he] at hd
  exact (closed_exact_order n).2 hd

#print axioms first_nonzero_of_eval5
#print axioms closed_exact_order
#print axioms gap_recurrence
#print axioms gap_factor5
#print axioms closed_factor5

end PathTwins.Book
