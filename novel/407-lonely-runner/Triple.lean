import Runner
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Three speeds x, y, x+y.

For coprime positive integers x, y the largest simultaneous distance from the
integers at speeds x, y, x+y is

* 1/3 when x ≡ y ≢ 0 (mod 3), and
* (L-1)/(3L) otherwise, where L is whichever of x+2y, 2x+y is ≡ 1 (mod 3).

Fold the phases of x t and y t into [0,1). Beating d keeps both phases and
their sum away from the integers, and y α - x β is an integer. On the
admissible triangle that integer lies strictly between y-k-1 and y-k.
Attainment is a Bézout lift of the vertex (1-2d, d). -/
namespace Runner.Triple

open Runner

def Wins3 (x y d t : ℝ) : Prop := Far d (x*t) ∧ Far d (y*t) ∧ Far d ((x+y)*t)

def Exact3 (x y d : ℝ) : Prop :=
  (∃ t, Wins3 x y d t) ∧ ∀ r t, Wins3 x y r t → r ≤ d

/-- The closed form. -/
noncomputable def value (x y : ℕ) : ℝ :=
  if x % 3 = y % 3 then 1/3
  else if (x+2*y) % 3 = 1 then (((x+2*y)/3 : ℕ) : ℝ)/((x+2*y : ℕ) : ℝ)
  else (((2*x+y)/3 : ℕ) : ℝ)/((2*x+y : ℕ) : ℝ)

private theorem gap (a b : ℤ) (h : (a : ℝ) < b) (k : (b : ℝ) < a + 1) : False := by
  have hab : a < b := Int.cast_lt.mp h
  have hba : b < a + 1 := Int.cast_lt (R := ℝ) |>.mp (by push_cast; exact k)
  omega

private theorem cell (u d : ℝ) (a : ℤ) (l : a+d ≤ u) (r : u ≤ a+1-d) : Far d u := by
  intro b
  rcases le_or_gt b a with h | h
  · linarith [Int.cast_le (R := ℝ) |>.mpr h, le_abs_self (u-b)]
  · have e : (a : ℝ)+1 ≤ b := by exact_mod_cast (show a+1 ≤ b by omega)
    linarith [neg_le_abs (u-b)]

/-- Phase in [0,1) of a far point stays d away from both ends. -/
private theorem phase (u d : ℝ) (h : Far d u) :
    d ≤ u - ⌊u⌋ ∧ d ≤ 1 - (u - ⌊u⌋) := by
  have h0 := h ⌊u⌋
  have h1 := h (⌊u⌋+1)
  have f := Int.floor_le u
  have g := Int.lt_floor_add_one u
  push_cast at h1
  rw [abs_of_nonneg (by linarith)] at h0
  rw [abs_of_neg (by linarith)] at h1
  constructor <;> linarith

private theorem symm3 (x y d t : ℝ) (w : Wins3 x y d t) : Wins3 y x d t := by
  obtain ⟨a, b, c⟩ := w
  exact ⟨b, a, by rwa [add_comm]⟩

/-- The trapped integer: the core of the upper bound. -/
private theorem core (x y k z : ℤ) (hx : 0 < x) (hy : 0 < y)
    (hL : x + 2*y = 3*k+1) (α β d : ℝ) (hd : d*(3*k+1) = k)
    (ha : d < α) (hb : d < β) (hs : α+β < 1-d) (hz : (y:ℝ)*α - x*β = z) : False := by
  have xr : (0:ℝ) < x := by exact_mod_cast hx
  have yr : (0:ℝ) < y := by exact_mod_cast hy
  have hk : (0:ℝ) < 3*k+1 := by
    have : (0:ℤ) < 3*k+1 := by omega
    exact_mod_cast this
  have hLr : (x:ℝ) + 2*y = 3*k+1 := by exact_mod_cast hL
  have e1 := mul_lt_mul_of_pos_left hs yr
  have e2 := mul_lt_mul_of_pos_left hb (add_pos xr yr)
  have e3 := mul_lt_mul_of_pos_left hs xr
  have e4 := mul_lt_mul_of_pos_left ha (add_pos xr yr)
  -- (x+2y) d = k
  have ld : ((x:ℝ)+2*y)*d = k := by rw [hLr]; linarith
  have key : ((2:ℝ)*x+y)*d - x - (y-k-1) = y/(3*k+1) := by
    have hd' : d = k/(3*k+1) := by rw [eq_div_iff hk.ne']; linarith
    have hx' : (x:ℝ) = 3*k+1-2*y := by linarith
    rw [hd', hx']
    field_simp
    ring
  have pos : (0:ℝ) < y/(3*k+1) := div_pos yr hk
  apply gap (y-k-1) z
  · push_cast; nlinarith
  · push_cast; nlinarith

/-- The upper bound for any (x, y) with x + 2y = 3k+1. -/
private theorem upperL (x y k : ℕ) (hx : 0 < x) (hy : 0 < y) (hL : x + 2*y = 3*k+1)
    (r t : ℝ) (w : Wins3 x y r t) : r ≤ (k:ℝ)/(3*k+1) := by
  set d : ℝ := (k:ℝ)/(3*k+1) with hdd
  have hk : (0:ℝ) < 3*k+1 := by positivity
  have hd : d*(3*k+1) = k := by rw [hdd]; field_simp
  by_contra! h
  obtain ⟨f, g, i⟩ := w
  have pf := phase _ _ f
  have pg := phase _ _ g
  set a := ⌊(x:ℝ)*t⌋
  set b := ⌊(y:ℝ)*t⌋
  set α := (x:ℝ)*t - a
  set β := (y:ℝ)*t - b
  have s1 := i (a+b+1)
  have s0 := i (a+b)
  push_cast at s1 s0
  rw [show ((x:ℝ)+y)*t - (a+b+1) = α+β-1 by simp only [α, β]; ring] at s1
  rw [show ((x:ℝ)+y)*t - (a+b) = α+β by simp only [α, β]; ring] at s0
  have hz : (y:ℝ)*α - x*β = ((x:ℤ)*b - (y:ℤ)*a : ℤ) := by
    push_cast; simp only [α, β]; ring
  have hxi : (0:ℤ) < x := by exact_mod_cast hx
  have hyi : (0:ℤ) < y := by exact_mod_cast hy
  have hLi : (x:ℤ) + 2*y = 3*(k:ℤ)+1 := by exact_mod_cast hL
  have hd' : d*(3*((k:ℤ):ℝ)+1) = ((k:ℤ):ℝ) := by push_cast; exact hd
  rcases le_or_gt (α+β) 1 with hs | hs
  · rw [abs_of_nonpos (by linarith)] at s1
    exact core x y k _ hxi hyi hLi α β d hd' (by linarith) (by linarith) (by linarith) hz
  · rw [abs_of_pos (by linarith)] at s1
    have hz' : (y:ℝ)*(1-α) - x*(1-β) = ((y:ℤ) - x - ((x:ℤ)*b - (y:ℤ)*a) : ℤ) := by
      have hz2 := hz
      push_cast at hz2 ⊢
      linear_combination -hz2
    exact core x y k _ hxi hyi hLi (1-α) (1-β) d hd' (by linarith) (by linarith)
      (by linarith) hz'

/-- Attainment for x + 2y = 3k+1 by a Bézout lift of the phases (1-2d, d). -/
private theorem lowerL (x y k : ℕ) (hx : 0 < x) (cop : Nat.Coprime x y)
    (hL : x + 2*y = 3*k+1) : ∃ t, Wins3 x y ((k:ℝ)/(3*k+1)) t := by
  set d : ℝ := (k:ℝ)/(3*k+1) with hdd
  have hk : (0:ℝ) < 3*k+1 := by positivity
  have hd : d*(3*k+1) = k := by rw [hdd]; field_simp
  have d0 : 0 ≤ d := by positivity
  have d3 : 3*d ≤ 1 := by
    rw [hdd, mul_div_assoc', div_le_one hk]; linarith
  have hLr : (x:ℝ) + 2*y = 3*k+1 := by exact_mod_cast hL
  have xr : (0:ℝ) < x := by exact_mod_cast hx
  let m : ℤ := (y:ℤ) - k
  let b : ℤ := m * x.gcdA y
  let a : ℤ := -m * x.gcdB y
  let t : ℝ := ((a:ℝ) + (1-2*d))/x
  have bez := Nat.gcd_eq_gcd_ab x y
  rw [show x.gcd y = 1 from cop] at bez
  have e : (x:ℤ)*b - (y:ℤ)*a = m := by
    simp only [b, a]; push_cast at bez
    linear_combination (-m) * bez
  have er : (x:ℝ)*b - (y:ℝ)*a = (y:ℝ) - k := by
    have := congrArg (fun v : ℤ => (v:ℝ)) e
    push_cast at this; simpa [m] using this
  have xt : (x:ℝ)*t = a + (1-2*d) := mul_div_cancel₀ _ xr.ne'
  have yt : (y:ℝ)*t = b + d := by
    apply mul_left_cancel₀ xr.ne'
    rw [← mul_assoc, mul_comm (x:ℝ) y, mul_assoc, xt]
    have ld : ((x:ℝ)+2*y)*d = k := by rw [hLr]; linarith
    linarith
  refine ⟨t, ?_, ?_, ?_⟩
  · rw [xt]; exact cell _ _ a (by linarith) (by linarith)
  · rw [yt]; exact cell _ _ b (by linarith) (by linarith)
  · rw [add_mul, xt, yt]; exact cell _ _ (a+b) (by push_cast; linarith) (by push_cast; linarith)

theorem exactL (x y k : ℕ) (hx : 0 < x) (hy : 0 < y) (cop : Nat.Coprime x y)
    (hL : x + 2*y = 3*k+1) : Exact3 x y ((k:ℝ)/(3*k+1)) :=
  ⟨lowerL x y k hx cop hL, upperL x y k hx hy hL⟩

/-- No time beats 1/3, for any speeds x, y, x+y. -/
theorem upperThird (x y r t : ℝ) (w : Wins3 x y r t) : r ≤ 1/3 := by
  by_contra! h
  obtain ⟨f, g, i⟩ := w
  have pf := phase _ _ f
  have pg := phase _ _ g
  have s1 := i (⌊x*t⌋ + ⌊y*t⌋ + 1)
  push_cast at s1
  rw [show (x+y)*t - (⌊x*t⌋ + ⌊y*t⌋ + 1) = (x*t-⌊x*t⌋) + (y*t-⌊y*t⌋) - 1 by ring] at s1
  have := abs_le.mp (le_refl |(x*t-⌊x*t⌋) + (y*t-⌊y*t⌋) - 1|)
  rcases abs_cases ((x*t-⌊x*t⌋) + (y*t-⌊y*t⌋) - 1) with ⟨c, _⟩ | ⟨c, _⟩ <;> linarith

private theorem farThird (n : ℕ) (h : n % 3 ≠ 0) : Far (1/3) ((n:ℝ)*(1/3)) := by
  intro a
  have hz : (n:ℤ) - 3*a ≠ 0 := by omega
  have h1 : (1:ℝ) ≤ |((n:ℤ) - 3*a : ℤ)| := by
    have := Int.one_le_abs hz
    exact_mod_cast this
  push_cast at h1
  rw [show (n:ℝ)*(1/3) - a = ((n:ℝ) - 3*a)/3 by ring, abs_div,
    abs_of_pos (by norm_num : (0:ℝ) < 3)]
  linarith

theorem exactThird (x y : ℕ) (hx : x % 3 ≠ 0) (h : x % 3 = y % 3) :
    Exact3 x y (1/3) := by
  refine ⟨⟨1/3, farThird x hx, farThird y (by omega), ?_⟩, upperThird x y⟩
  have := farThird (x+y) (by omega)
  push_cast at this; exact this

/-- **Three-speed sum family.** For coprime positive x, y the maximal loneliness of
the speeds x, y, x+y is `value x y`. -/
theorem sumSpectrum (x y : ℕ) (hx : 0 < x) (hy : 0 < y) (cop : Nat.Coprime x y) :
    Exact3 x y (value x y) := by
  unfold value
  split_ifs with h1 h2
  · refine exactThird x y ?_ h1
    intro h0
    have h3 : 3 ∣ x.gcd y := Nat.dvd_gcd (by omega) (by omega)
    rw [cop] at h3; omega
  · have e : (x+2*y) = 3*((x+2*y)/3)+1 := by omega
    have := exactL x y ((x+2*y)/3) hx hy cop e
    rw [show (((x+2*y : ℕ)) : ℝ) = 3*(((x+2*y)/3 : ℕ) : ℝ)+1 by exact_mod_cast e]
    exact this
  · have e : (y+2*x) = 3*((2*x+y)/3)+1 := by omega
    obtain ⟨⟨t, w⟩, u⟩ := exactL y x ((2*x+y)/3) hy hx cop.symm e
    rw [show (((2*x+y : ℕ)) : ℝ) = 3*(((2*x+y)/3 : ℕ) : ℝ)+1 by
      exact_mod_cast (show 2*x+y = 3*((2*x+y)/3)+1 by omega)]
    exact ⟨⟨t, symm3 _ _ _ _ w⟩, fun r t w => u r t (symm3 _ _ _ _ w)⟩

end Runner.Triple
