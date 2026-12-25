import Runner
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Max
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Field.Basic

/-! Four speeds y, x, x+y, x+2y, every coprime pair.

Write Q = y and P = x+y, so the speeds are Q, P-Q, P, P+Q (as in `Runner.Wins`).
Call L a *seam* when L is one of 2P+Q, P+2Q, 2P-Q and L ≡ 1 or 2 (mod 4).
For coprime 0 < Q < P the largest simultaneous distance from the integers is

* 1/4 when no speed is divisible by 4, and
* ⌊L/4⌋/L otherwise, for the seam L with the smallest ratio (L mod 4)/L.

`Runner.oddSpectrum` is the case P, Q odd. Here one of P, Q may be even, so a
seam can be ≡ 2 (mod 4). The trap is the same folding: beating d puts the
integer N = 4z - c, for the relevant corner value c, strictly inside a window
of width less than L. That bounds N to -5..1, and each value contradicts the
choice of L by plain integer arithmetic. Attainment is the Bézout lift of
`Runner.liftPhases`. -/
namespace Runner.Quad

open Runner

/-- The seam values: corner values with residue 1 or 2 mod 4. -/
def Seam (P Q L : ℕ) : Prop :=
  (L = 2*P+Q ∨ L = P+2*Q ∨ L = 2*P-Q) ∧ (L % 4 = 1 ∨ L % 4 = 2)

/-- `L` has the smallest ratio `(L mod 4)/L` among seams, i.e. the largest
value `⌊L/4⌋/L = 1/4 - (L mod 4)/(4L)`. -/
def Best (P Q L : ℕ) : Prop := ∀ n, Seam P Q n → (L % 4) * n ≤ (n % 4) * L

/-- Some speed among Q, P-Q, P, P+Q is divisible by 4. -/
def Stuck (P Q : ℕ) : Prop :=
  Q % 4 = 0 ∨ (P-Q) % 4 = 0 ∨ P % 4 = 0 ∨ (P+Q) % 4 = 0

private theorem parity (P Q : ℕ) (cop : Nat.Coprime P Q) : P % 2 = 1 ∨ Q % 2 = 1 := by
  by_contra! h
  have a : 2 ∣ P := Nat.dvd_of_mod_eq_zero (by omega)
  have b : 2 ∣ Q := Nat.dvd_of_mod_eq_zero (by omega)
  have := Nat.dvd_gcd a b
  rw [cop] at this
  omega

set_option maxHeartbeats 8000000 in
/-- The integer contradiction. `N` is `4z - c` for the corner value `c`. -/
private theorem trapInt (P Q L r : ℕ) (N : ℤ) (hQ : 0 < Q) (hPQ : Q < P)
    (par : P % 2 = 1 ∨ Q % 2 = 1) (seam : L = 2*P+Q ∨ L = P+2*Q ∨ L = 2*P-Q)
    (hr : L % 4 = r) (r12 : r = 1 ∨ r = 2)
    (best : ∀ n, (n = 2*P+Q ∨ n = P+2*Q ∨ n = 2*P-Q) →
      (n % 4 = 1 → r*n ≤ L) ∧ (n % 4 = 2 → r*n ≤ 2*L))
    (stuck : Stuck P Q)
    (case :
      ((N + (2*P+Q)) % 4 = 0 ∧ -((2*P+Q)*r : ℤ) < N*L ∧ N*L < (Q*r : ℤ)) ∨
      ((N + (2*P-Q)) % 4 = 0 ∧ -((2*P-Q)*r : ℤ) < N*L ∧ N*L < (Q*r : ℤ)) ∨
      ((N + (P+2*Q)) % 4 = 0 ∧ -((P+2*Q)*r : ℤ) < N*L ∧ N*L < (P*r : ℤ)) ∨
      ((N + (P-2*Q)) % 4 = 0 ∧ -(P*r : ℤ) < N*L ∧ N*L < (P*r : ℤ))) : False := by
  obtain ⟨M, hM⟩ : ∃ M, M = N * L := ⟨_, rfl⟩
  rw [← hM] at case
  rcases r12 with rfl | rfl <;> rcases seam with hs | hs | hs <;>
  rcases case with ⟨hc, h1, h2⟩ | ⟨hc, h1, h2⟩ | ⟨hc, h1, h2⟩ | ⟨hc, h1, h2⟩ <;>
  · push_cast at h1 h2
    have lo : -6*(L : ℤ) < M := by omega
    have hi : M < 2*(L : ℤ) := by omega
    have hL : 0 < (L : ℤ) := by omega
    have n1 : -6 < N := by
      by_contra! h
      nlinarith
    have n2 : N < 2 := by
      by_contra! h
      nlinarith
    have b1 := best _ (Or.inl rfl)
    have b2 := best _ (Or.inr (Or.inl rfl))
    have b3 := best _ (Or.inr (Or.inr rfl))
    unfold Stuck at stuck
    interval_cases N <;> omega

/-- The real trap, with the phases scaled by `L = 4m + r`. -/
private theorem trap (P Q L r m : ℕ) (hQ : 0 < Q) (hPQ : Q < P)
    (par : P % 2 = 1 ∨ Q % 2 = 1) (seam : L = 2*P+Q ∨ L = P+2*Q ∨ L = 2*P-Q)
    (hr : L % 4 = r) (hm : L = 4*m+r) (r12 : r = 1 ∨ r = 2)
    (best : ∀ n, (n = 2*P+Q ∨ n = P+2*Q ∨ n = 2*P-Q) →
      (n % 4 = 1 → r*n ≤ L) ∧ (n % 4 = 2 → r*n ≤ 2*L))
    (stuck : Stuck P Q) (x y : ℝ)
    (hx : (m : ℝ) < x) (hy : (m : ℝ) < y) (ux : 2*x ≤ 4*m+r) (uy : 2*y ≤ 4*m+r)
    (sep : (m : ℝ) < |x-y|) (z : ℤ)
    (hz : (z : ℝ)*(4*m+r) = P*x+Q*y ∨ (z : ℝ)*(4*m+r) = P*x-Q*y) : False := by
  have hL : (L : ℝ) = 4*m+r := by exact_mod_cast hm
  have qp : (0 : ℝ) < Q := by exact_mod_cast hQ
  have pq : (Q : ℝ) < P := by exact_mod_cast hPQ
  have pp : (0 : ℝ) < P := qp.trans pq
  have dp : (0 : ℝ) < P-Q := by linarith
  have go := trapInt P Q L r
  rcases lt_or_ge x y with h | h
  · rw [abs_of_neg (by linarith : x-y < 0)] at sep
    rcases hz with hz | hz
    · -- y > x+m, plus sign: corner P+2Q
      have a := mul_lt_mul_of_pos_left hx pp
      have b := mul_lt_mul_of_pos_left (show 2*(m : ℝ) < y by linarith) qp
      have c := mul_lt_mul_of_pos_left (show 2*x < 4*m+r-2*m by linarith) pp
      have e := mul_le_mul_of_nonneg_left uy qp.le
      apply go (4*z-(P+2*Q)) hQ hPQ par seam hr r12 best stuck
      refine Or.inr (Or.inr (Or.inl ⟨by omega, ?_, ?_⟩))
      · have : ((-((P+2*Q)*r) : ℤ) : ℝ) < ((4*z-(P+2*Q))*L : ℤ) := by
          push_cast; rw [hL]; nlinarith
        exact_mod_cast this
      · have : (((4*z-(P+2*Q))*L : ℤ) : ℝ) < ((P*r : ℤ) : ℝ) := by
          push_cast; rw [hL]; nlinarith
        exact_mod_cast this
    · -- y > x+m, minus sign: corner P-2Q
      have a := mul_lt_mul_of_pos_left (show x < y-m by linarith) pp
      have b := mul_le_mul_of_nonneg_left uy dp.le
      have c := mul_lt_mul_of_pos_left hx pp
      have e := mul_le_mul_of_nonneg_left uy qp.le
      apply go (4*z-(P-2*Q)) hQ hPQ par seam hr r12 best stuck
      refine Or.inr (Or.inr (Or.inr ⟨by omega, ?_, ?_⟩))
      · have : ((-(P*r) : ℤ) : ℝ) < ((4*z-(P-2*Q))*L : ℤ) := by
          push_cast; rw [hL]; nlinarith
        exact_mod_cast this
      · have : (((4*z-(P-2*Q))*L : ℤ) : ℝ) < ((P*r : ℤ) : ℝ) := by
          push_cast; rw [hL]; nlinarith
        exact_mod_cast this
  · rw [abs_of_nonneg (by linarith : 0 ≤ x-y)] at sep
    rcases hz with hz | hz
    · -- x > y+m, plus sign: corner 2P+Q
      have a := mul_lt_mul_of_pos_left (show 2*(m : ℝ) < x by linarith) pp
      have b := mul_lt_mul_of_pos_left hy qp
      have c := mul_le_mul_of_nonneg_left ux pp.le
      have e := mul_lt_mul_of_pos_left (show 2*y < 4*m+r-2*m by linarith) qp
      apply go (4*z-(2*P+Q)) hQ hPQ par seam hr r12 best stuck
      refine Or.inl ⟨by omega, ?_, ?_⟩
      · have : ((-((2*P+Q)*r) : ℤ) : ℝ) < ((4*z-(2*P+Q))*L : ℤ) := by
          push_cast; rw [hL]; nlinarith
        exact_mod_cast this
      · have : (((4*z-(2*P+Q))*L : ℤ) : ℝ) < ((Q*r : ℤ) : ℝ) := by
          push_cast; rw [hL]; nlinarith
        exact_mod_cast this
    · -- x > y+m, minus sign: corner 2P-Q
      have a := mul_lt_mul_of_pos_left (show y+m < x by linarith) pp
      have b := mul_lt_mul_of_pos_left hy dp
      have c := mul_le_mul_of_nonneg_left ux pp.le
      have e := mul_lt_mul_of_pos_left hy qp
      apply go (4*z-(2*P-Q)) hQ hPQ par seam hr r12 best stuck
      refine Or.inr (Or.inl ⟨by omega, ?_, ?_⟩)
      · have : ((-((2*P-Q)*r) : ℤ) : ℝ) < ((4*z-(2*P-Q))*L : ℤ) := by
          push_cast; rw [hL]; nlinarith
        exact_mod_cast this
      · have : (((4*z-(2*P-Q))*L : ℤ) : ℝ) < ((Q*r : ℤ) : ℝ) := by
          push_cast; rw [hL]; nlinarith
        exact_mod_cast this

/-- **Four-speed seam formula.** If some speed is divisible by 4 and `L` is the
best seam, the exact loneliness of `Q, P-Q, P, P+Q` is `⌊L/4⌋/L`. -/
theorem seamExact (P Q L : ℕ) (hQ : 0 < Q) (hPQ : Q < P) (cop : Nat.Coprime P Q)
    (stuck : Stuck P Q) (ok : Seam P Q L) (best : Best P Q L) :
    Exact Q P (((L/4 : ℕ) : ℝ)/L) := by
  have par := parity P Q cop
  obtain ⟨choices, res⟩ := ok
  have lin : ∀ n, (n = 2*P+Q ∨ n = P+2*Q ∨ n = 2*P-Q) →
      (n % 4 = 1 → (L % 4)*n ≤ L) ∧ (n % 4 = 2 → (L % 4)*n ≤ 2*L) := by
    intro n hn
    constructor
    · intro h
      have := best n ⟨hn, Or.inl h⟩
      rw [h] at this; omega
    · intro h
      have := best n ⟨hn, Or.inr h⟩
      rw [h] at this; omega
  set m := L/4 with hmdef
  set r := L % 4 with hrdef
  have hm : L = 4*m+r := by omega
  have r12 : r = 1 ∨ r = 2 := res
  let d : ℝ := (m : ℝ)/L
  have pos : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have pl : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have f : (L : ℝ) = 4*m+r := by exact_mod_cast hm
  have rr : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have e : (L : ℝ)*d = m := mul_div_cancel₀ _ pl.ne'
  have hd : 4*d < 1 := by nlinarith
  have dn : 0 ≤ d := div_nonneg (Nat.cast_nonneg _) pl.le
  change Exact Q P d
  constructor
  · rcases choices with h | h | h
    · rw [h] at e
      push_cast at e
      obtain ⟨t,a,b,x,y⟩ := liftPhases P Q m cop pos (2*d) (-d) (by linarith)
      refine ⟨t, cell _ _ a ?_ ?_, cell _ _ (b-a-1) ?_ ?_,
        cell _ _ (b-1) ?_ ?_, cell _ _ (b+a) ?_ ?_⟩ <;> push_cast <;> linarith
    · rw [h] at e
      push_cast at e
      obtain ⟨t,a,b,x,y⟩ := liftPhases P Q m cop pos d (-2*d) (by linarith)
      refine ⟨t, cell _ _ a ?_ ?_, cell _ _ (b-a-1) ?_ ?_,
        cell _ _ (b-1) ?_ ?_, cell _ _ (b+a-1) ?_ ?_⟩ <;> push_cast <;> linarith
    · rw [h, Nat.cast_sub (by omega : Q ≤ 2*P)] at e
      push_cast at e
      obtain ⟨t,a,b,x,y⟩ := liftPhases P Q m cop pos (2*d) d (by linarith)
      refine ⟨t, cell _ _ a ?_ ?_, cell _ _ (b-a-1) ?_ ?_,
        cell _ _ b ?_ ?_, cell _ _ (b+a) ?_ ?_⟩ <;> push_cast <;> linarith
  · intro r' t w
    by_contra! h
    obtain ⟨a, ha⟩ := folded (Q*t)
    obtain ⟨b, hb⟩ := folded (P*t)
    obtain ⟨u,g,i,j⟩ := w
    have hm' := h.trans_le (g (b-a))
    have hu := h.trans_le (j (b+a))
    push_cast at hm' hu
    rw [show (P-Q : ℝ)*t-(b-a : ℝ) = (P*t-b)-(Q*t-a) by ring] at hm'
    rw [show (P+Q : ℝ)*t-(b+a : ℝ) = (P*t-b)+(Q*t-a) by ring] at hu
    obtain ⟨sep,z,hz⟩ := signs _ _ Q P d ((Q : ℤ)*b-(P : ℤ)*a)
      (by push_cast; ring) hm' hu
    set X := |Q*t-a|
    set Y := |P*t-b|
    have hX : d < X := h.trans_le (u a)
    have hY : d < Y := h.trans_le (i b)
    have sX := mul_lt_mul_of_pos_right hX pl
    have sY := mul_lt_mul_of_pos_right hY pl
    have tX := mul_le_mul_of_nonneg_right ha pl.le
    have tY := mul_le_mul_of_nonneg_right hb pl.le
    have sS := mul_lt_mul_of_pos_right sep pl
    rw [← abs_of_pos pl, ← abs_mul, abs_of_pos pl] at sS
    apply trap P Q L r m hQ hPQ par choices hrdef.symm hm r12 lin stuck (X*L) (Y*L)
      (by linarith) (by linarith) (by linarith) (by linarith)
      (by rw [show X*L-Y*L = (X-Y)*L by ring]; linarith) z
    rcases hz with hz | hz
    · left; rw [← f, hz]; ring
    · right; rw [← f, hz]; ring

/-- Below the seams: with no speed divisible by 4 the value is 1/4. -/
theorem quarterExact (P Q : ℕ) (hPQ : Q < P) (free : ¬ Stuck P Q) :
    Exact Q P (1/4) := by
  unfold Stuck at free
  have far (n : ℤ) (h : n % 4 ≠ 0) : Far (1/4) ((n : ℝ)*(1/4)) := by
    intro a
    have hz : n - 4*a ≠ 0 := by omega
    have h1 : (1 : ℝ) ≤ |((n - 4*a : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hz
    push_cast at h1
    rw [show (n : ℝ)*(1/4) - a = ((n : ℝ) - 4*a)/4 by ring, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  constructor
  · refine ⟨1/4, ?_, ?_, ?_, ?_⟩
    · have := far Q (by omega); push_cast at this; exact this
    · have := far ((P : ℤ)-Q) (by omega); push_cast at this; exact this
    · have := far P (by omega); push_cast at this; exact this
    · have := far ((P : ℤ)+Q) (by omega); push_cast at this; exact this
  · intro r' t w
    by_contra! h
    obtain ⟨a, ha⟩ := folded (Q*t)
    obtain ⟨b, hb⟩ := folded (P*t)
    obtain ⟨u,g,i,j⟩ := w
    have hm' := h.trans_le (g (b-a))
    have hu := h.trans_le (j (b+a))
    push_cast at hm' hu
    rw [show (P-Q : ℝ)*t-(b-a : ℝ) = (P*t-b)-(Q*t-a) by ring] at hm'
    rw [show (P+Q : ℝ)*t-(b+a : ℝ) = (P*t-b)+(Q*t-a) by ring] at hu
    obtain ⟨sep,-,-⟩ := signs _ _ Q P (1/4) ((Q : ℤ)*b-(P : ℤ)*a)
      (by push_cast; ring) hm' hu
    have hX : 1/4 < |Q*t-a| := h.trans_le (u a)
    have hY : 1/4 < |P*t-b| := h.trans_le (i b)
    rcases abs_cases (|Q*t-a| - |P*t-b|) with ⟨c, _⟩ | ⟨c, _⟩ <;> linarith

/-- A best seam exists as soon as some speed is divisible by 4. -/
theorem bestSeam (P Q : ℕ) (hQ : 0 < Q) (hPQ : Q < P) (cop : Nat.Coprime P Q)
    (stuck : Stuck P Q) : ∃ L, Seam P Q L ∧ Best P Q L := by
  classical
  have par := parity P Q cop
  unfold Stuck at stuck
  let S := ({2*P+Q, P+2*Q, 2*P-Q} : Finset ℕ).filter (fun n => n % 4 = 1 ∨ n % 4 = 2)
  have mem : ∀ n, n ∈ S ↔ Seam P Q n := by
    intro n
    simp only [S, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Seam]
  have ne : S.Nonempty := by
    by_cases a : (2*P+Q) % 4 = 1 ∨ (2*P+Q) % 4 = 2
    · exact ⟨_, (mem _).2 ⟨Or.inl rfl, a⟩⟩
    by_cases b : (P+2*Q) % 4 = 1 ∨ (P+2*Q) % 4 = 2
    · exact ⟨_, (mem _).2 ⟨Or.inr (Or.inl rfl), b⟩⟩
    exact ⟨_, (mem _).2 ⟨Or.inr (Or.inr rfl), by omega⟩⟩
  obtain ⟨L, hL, low⟩ := S.exists_min_image (fun n => ((n % 4 : ℕ) : ℚ)/n) ne
  have sL := (mem L).1 hL
  refine ⟨L, sL, fun n hn => ?_⟩
  have k := low n ((mem n).2 hn)
  have pL : (0 : ℚ) < L := by exact_mod_cast (show 0 < L by rcases sL.1 with h|h|h <;> omega)
  have pn : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by rcases hn.1 with h|h|h <;> omega)
  rw [div_le_div_iff₀ pL pn] at k
  exact_mod_cast k

/-- **Full four-speed spectrum.** For coprime `0 < Q < P` the speeds
`Q, P-Q, P, P+Q` (that is `y, x, x+y, x+2y` with `x = P-Q`, `y = Q`) have exact
loneliness 1/4 when no speed is divisible by 4, and `⌊L/4⌋/L` for the best seam
`L` otherwise. -/
theorem fourSpectrum (P Q : ℕ) (hQ : 0 < Q) (hPQ : Q < P) (cop : Nat.Coprime P Q) :
    (¬ Stuck P Q ∧ Exact Q P (1/4)) ∨
    (Stuck P Q ∧ ∃ L, Seam P Q L ∧ Best P Q L ∧ Exact Q P (((L/4 : ℕ) : ℝ)/L)) := by
  by_cases s : Stuck P Q
  · obtain ⟨L, h, k⟩ := bestSeam P Q hQ hPQ cop s
    exact Or.inr ⟨s, L, h, k, seamExact P Q L hQ hPQ cop s h k⟩
  · exact Or.inl ⟨s, quarterExact P Q hPQ s⟩

end Runner.Quad
