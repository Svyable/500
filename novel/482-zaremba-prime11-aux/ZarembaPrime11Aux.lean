/-
ProofAtlas #482 — Zaremba bound 5 for powers of 11: auxiliary-seed attack.

Label: PURE Lean mechanism / obstruction core (core-only Lean 4.36, no Mathlib).
This file does NOT prove bound 5 for all 11^n. It formalizes:
  * the continuant matrix of a continued-fraction word and its determinant;
  * the exact concatenation denominator formula;
  * the auxiliary-factor extraction identity (one-off mechanism): an aux word
    of denominator u*T linked to a pure word of denominator T by
    r_aux + u*r_pure = sigma*T with m*u + sigma = 11 concatenates to
    denominator 11*T^2 (so T = 11^n gives 11^(2n+1));
  * the exact obstruction to uniformizing that mechanism by the natural
    auxiliary-pair invariant: pair sums divisible by 11 force the two
    determinant signs to be EQUAL (mod 11), while the pair recursion needs
    them OPPOSITE; and pair + extraction link forces u | r' , contradicting
    the determinant (coprimality) for u > 1;
  * the classical fold wall digit: z = 11 gives middle digit 10 > 5;
  * finite bound-5 seed words for 11^c, c = 1,3,5,7,9, by `decide`
    (kernel-checked decide only).
Finite witnesses are not a proof for all n. See README.md.
-/

namespace ZarembaPrime11Aux

/-- 2x2 integer matrix, entries (a b / c d). -/
structure Mat where
  a : Int
  b : Int
  c : Int
  d : Int
deriving DecidableEq, Repr

namespace Mat

def mul (M N : Mat) : Mat :=
  ⟨M.a * N.a + M.b * N.c, M.a * N.b + M.b * N.d,
   M.c * N.a + M.d * N.c, M.c * N.b + M.d * N.d⟩

instance : Mul Mat := ⟨mul⟩

def transpose (M : Mat) : Mat := ⟨M.a, M.c, M.b, M.d⟩

def det (M : Mat) : Int := M.a * M.d - M.b * M.c

theorem ext {M N : Mat} (ha : M.a = N.a) (hb : M.b = N.b)
    (hc : M.c = N.c) (hd : M.d = N.d) : M = N := by
  cases M; cases N; simp_all

theorem mul_a (M N : Mat) : (M * N).a = M.a * N.a + M.b * N.c := rfl
theorem mul_b (M N : Mat) : (M * N).b = M.a * N.b + M.b * N.d := rfl
theorem mul_c (M N : Mat) : (M * N).c = M.c * N.a + M.d * N.c := rfl
theorem mul_d (M N : Mat) : (M * N).d = M.c * N.b + M.d * N.d := rfl
theorem transpose_a (M : Mat) : M.transpose.a = M.a := rfl
theorem transpose_b (M : Mat) : M.transpose.b = M.c := rfl
theorem transpose_c (M : Mat) : M.transpose.c = M.b := rfl
theorem transpose_d (M : Mat) : M.transpose.d = M.d := rfl

theorem mul_assoc (M N P : Mat) : (M * N) * P = M * (N * P) := by
  apply ext <;>
    simp only [mul_a, mul_b, mul_c, mul_d, Int.mul_add, Int.add_mul,
      Int.mul_assoc] <;> omega

theorem transpose_mul (M N : Mat) : (M * N).transpose = N.transpose * M.transpose := by
  apply ext <;>
    simp only [mul_a, mul_b, mul_c, mul_d, transpose_a, transpose_b,
      transpose_c, transpose_d, Int.mul_comm] <;> omega

end Mat

/-- Digit matrix [[d,1],[1,0]]. -/
def digitMat (d : Nat) : Mat := ⟨d, 1, 1, 0⟩

/-- Continuant matrix of a word: product of digit matrices, left to right.
    For w = [d1,...,dk], (wordMat w).a = K(w) is the denominator of
    [0; w], .b = K(w.dropLast) (prefix continuant r), .c = K(w.tail)
    (numerator a), .d = K(w.tail.dropLast). -/
def wordMat : List Nat → Mat
  | [] => ⟨1, 0, 0, 1⟩
  | d :: w => digitMat d * wordMat w

theorem wordMat_append (w v : List Nat) :
    wordMat (w ++ v) = wordMat w * wordMat v := by
  induction w with
  | nil =>
      show wordMat v = ⟨1, 0, 0, 1⟩ * wordMat v
      apply Mat.ext <;> simp [Mat.mul_a, Mat.mul_b, Mat.mul_c, Mat.mul_d]
  | cons d w ih =>
      simp only [List.cons_append, wordMat, ih, Mat.mul_assoc]

theorem digitMat_transpose (d : Nat) : (digitMat d).transpose = digitMat d := rfl

theorem wordMat_singleton (d : Nat) : wordMat [d] = digitMat d := by
  apply Mat.ext <;> simp [wordMat, digitMat, Mat.mul_a, Mat.mul_b, Mat.mul_c, Mat.mul_d]

theorem wordMat_reverse (w : List Nat) :
    wordMat w.reverse = (wordMat w).transpose := by
  induction w with
  | nil => rfl
  | cons d w ih =>
      rw [List.reverse_cons, wordMat_append, ih]
      show (wordMat w).transpose * wordMat [d] = (digitMat d * wordMat w).transpose
      rw [Mat.transpose_mul, digitMat_transpose, wordMat_singleton]

/-- Determinant of a word matrix is a sign: ±1. -/
theorem det_wordMat_sign (w : List Nat) :
    (wordMat w).det = 1 ∨ (wordMat w).det = -1 := by
  induction w with
  | nil => exact Or.inl rfl
  | cons d w ih =>
      have hdet : (digitMat d * wordMat w).det = -(wordMat w).det := by
        have hcomm : (wordMat w).b * ((d : Int) * (wordMat w).a)
            = (wordMat w).a * ((d : Int) * (wordMat w).b) := by ac_rfl
        simp only [Mat.det, Mat.mul_a, Mat.mul_b, Mat.mul_c, Mat.mul_d, digitMat,
          Int.one_mul, Int.zero_mul, Int.add_zero]
        simp only [Int.mul_add, Int.sub_eq_add_neg, Int.mul_comm]
        omega
      show (digitMat d * wordMat w).det = 1 ∨ (digitMat d * wordMat w).det = -1
      rw [hdet]
      rcases ih with h | h <;> rw [h] <;> simp

/-- Bound-5 digit predicate (decidable checker form). -/
def bound5Check (w : List Nat) : Bool :=
  w.all (fun d => decide (1 ≤ d ∧ d ≤ 5))

theorem bound5Check_iff (w : List Nat) :
    bound5Check w = true ↔ ∀ d ∈ w, 1 ≤ d ∧ d ≤ 5 := by
  simp [bound5Check, List.all_eq_true]

/-- Exact concatenation denominator formula:
    K(x ++ [m] ++ reverse y) = (qx*m + rx)*qy + qx*ry,
    where q = .a (denominator), r = .b (prefix continuant). -/
theorem concat_denominator (x y : List Nat) (m : Nat) :
    (wordMat (x ++ [m] ++ y.reverse)).a
      = ((wordMat x).a * m + (wordMat x).b) * (wordMat y).a
        + (wordMat x).a * (wordMat y).b := by
  rw [wordMat_append, wordMat_append, wordMat_reverse, wordMat_singleton]
  simp only [Mat.mul_a, Mat.mul_b, Mat.transpose_a, Mat.transpose_c, digitMat,
    Int.mul_one]
  simp only [Int.add_mul]
  omega

/-- Auxiliary extraction identity (the positive one-off mechanism).
    Pure word denominator T, aux word denominator u*T, link
    r_aux + u * r_pure = sigma * T, middle digit m with m*u + sigma = 11:
    concatenation denominator is exactly 11 * T^2.
    With T = 11^n this is 11^(2n+1): an odd-exponent step, IF such a
    linked pair of bound-5 words exists at exponent n. -/
theorem extraction_denominator (T u m sigma rPure rAux : Int)
    (hlink : rAux + u * rPure = sigma * T) (hmu : m * u + sigma = 11) :
    (T * m + rPure) * (u * T) + T * rAux = 11 * T * T := by
  have h1 : (T * m + rPure) * (u * T) + T * rAux
      = (m * u) * (T * T) + T * (rAux + u * rPure) := by
    simp only [Int.mul_add, Int.add_mul]; ac_rfl
  rw [h1, hlink]
  have h2 : (m * u) * (T * T) + T * (sigma * T) = (m * u + sigma) * (T * T) := by
    simp only [Int.add_mul]; ac_rfl
  rw [h2, hmu]; ac_rfl

/-- Word-level extraction: pure word x (denominator T), aux word y
    (denominator u*T) satisfying the link, concatenate x ++ [m] ++ reverse y
    to get denominator 11*T^2. Digits of the concatenation are digits of x,
    m, and digits of y, so bound 5 is preserved when m ≤ 5. -/
theorem extraction_word (x y : List Nat) (m : Nat) (T u sigma : Int)
    (hx : (wordMat x).a = T) (hy : (wordMat y).a = u * T)
    (hlink : (wordMat y).b + u * (wordMat x).b = sigma * T)
    (hmu : (m : Int) * u + sigma = 11) :
    (wordMat (x ++ [m] ++ y.reverse)).a = 11 * T * T := by
  rw [concat_denominator, hx, hy]
  exact extraction_denominator T u m sigma (wordMat x).b (wordMat y).b hlink hmu

/-- Pair obstruction, mod 11 (the exact wall for the natural pair invariant).
    An auxiliary pair at exponent n ≥ 1 would need
      a + a' = sigma * 11^n,   r + r' = sigma * 11^n
    (both sums divisible by 11) with denominators divisible by 11, and the
    pair recursion R + R' = sigma * 11^(2n+1) needs determinant signs
    eps + eps' = 0. But the determinant identities force eps = eps':
    a' ≡ -a, r' ≡ -r (mod 11) gives eps' ≡ -r'a' ≡ -ra ≡ eps (mod 11),
    and eps, eps' ∈ {±1}. So the required opposite-sign pair does not exist,
    for any auxiliary factor u and any sigma. -/
theorem pair_sign_obstruction
    (q r a s q' r' a' s' eps eps' : Int)
    (hdet : q * s - r * a = eps) (hdet' : q' * s' - r' * a' = eps')
    (hq : 11 ∣ q) (hq' : 11 ∣ q')
    (ha : 11 ∣ (a + a')) (hr : 11 ∣ (r + r'))
    (heps : eps = 1 ∨ eps = -1) (heps' : eps' = 1 ∨ eps' = -1) :
    eps = eps' := by
  obtain ⟨kq, hkq⟩ := hq
  obtain ⟨kq', hkq'⟩ := hq'
  obtain ⟨ka, hka⟩ := ha
  obtain ⟨kr, hkr⟩ := hr
  -- eps' - eps is divisible by 11, but lies in {-2, 0, 2}.
  have hdiff : ∃ t : Int, eps' - eps = 11 * t := by
    refine ⟨kq' * s' - kq * s - (kr * 11 * ka - kr * a - r * ka), ?_⟩
    have ha' : a' = 11 * ka - a := by omega
    have hr' : r' = 11 * kr - r := by omega
    have hka11 : ka * (11 * (kr * 11)) = 11 * (ka * (kr * 11)) := by ac_rfl
    rw [← hdet, ← hdet', hkq, hkq', ha', hr']
    simp only [Int.mul_add, Int.add_mul, Int.sub_eq_add_neg, Int.mul_neg,
      Int.neg_mul, Int.mul_assoc, Int.mul_comm]
    omega
  obtain ⟨t, ht⟩ := hdiff
  rcases heps with rfl | rfl <;> rcases heps' with rfl | rfl <;> omega

/-- Triple obstruction: pair invariant + extraction link is impossible for
    u > 1. The pair sum r + r' = sigma*T and the extraction link
    r + u*rPure = sigma*T force r' = u*rPure, so u divides both r' and the
    companion denominator q' = u*T, contradicting the determinant identity
    q'*s' - r'*a' = ±1 (coprimality of r' and q'). -/
theorem triple_obstruction
    (u T sigma r r' rPure q' a' s' eps' : Int)
    (hpair : r + r' = sigma * T)
    (hlink : r + u * rPure = sigma * T)
    (hq' : q' = u * T)
    (hdet' : q' * s' - r' * a' = eps')
    (heps' : eps' = 1 ∨ eps' = -1)
    (hu : 1 < u) : False := by
  have hr' : r' = u * rPure := by omega
  -- u divides eps' = q'*s' - r'*a', and eps' = ±1, so u ∣ 1.
  have hdiv : u ∣ eps' := by
    rw [← hdet', hq', hr']
    refine ⟨T * s' - rPure * a', ?_⟩
    simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg]
    ac_rfl
  rcases heps' with rfl | rfl
  · have : u ∣ (1 : Int) := hdiv
    have h1 : u ≤ 1 := Int.le_of_dvd (by omega) this
    omega
  · have : u ∣ (1 : Int) := by
      have := Int.dvd_neg.mpr hdiv
      simpa using this
    have h1 : u ≤ 1 := Int.le_of_dvd (by omega) this
    omega

/-- Classical fold wall: middle digit of F_z is z - 1; bound 5 needs z ≤ 6,
    but an odd-exponent step for prime 11 needs z = 11, digit 10 > 5.
    Boundary: z = 6 is the largest fold preserving bound 5. -/
theorem fold_wall : ¬ (11 - 1 ≤ 5) ∧ (6 - 1 ≤ 5) ∧ ¬ (7 - 1 ≤ 5) := by decide

theorem fold_digit_le_five_iff {z : Nat} (hz : 1 ≤ z) : z - 1 ≤ 5 ↔ z ≤ 6 := by
  omega

/- Finite bound-5 seed words (kernel `decide`; denominators 11^c).
   These are finite witnesses only — not a proof for all n. -/

theorem seed_c1 : (wordMat [3, 1, 2]).a = 11 ^ 1
    ∧ bound5Check [3, 1, 2] = true := by decide

theorem seed_c3 : (wordMat [2, 2, 1, 5, 2, 2, 1, 1, 2]).a = 11 ^ 3
    ∧ bound5Check [2, 2, 1, 5, 2, 2, 1, 1, 2] = true := by decide

theorem seed_c5 : (wordMat [2, 3, 2, 1, 5, 2, 2, 2, 2, 1, 3, 3, 2]).a = 11 ^ 5
    ∧ bound5Check [2, 3, 2, 1, 5, 2, 2, 2, 2, 1, 3, 3, 2] = true := by decide

theorem seed_c7 :
    (wordMat [2, 1, 1, 1, 1, 1, 3, 1, 2, 2, 1, 1, 1, 5, 1, 1, 2, 2, 1, 1, 5, 1, 2, 2]).a
      = 11 ^ 7
    ∧ bound5Check [2, 1, 1, 1, 1, 1, 3, 1, 2, 2, 1, 1, 1, 5, 1, 1, 2, 2, 1, 1, 5, 1, 2, 2]
      = true := by decide

theorem seed_c9 :
    (wordMat [4, 1, 1, 1, 5, 2, 1, 4, 2, 4, 1, 2, 1, 4, 3, 1, 4, 5, 1, 2, 1, 5, 1, 2]).a
      = 11 ^ 9
    ∧ bound5Check [4, 1, 1, 1, 5, 2, 1, 4, 2, 4, 1, 2, 1, 4, 3, 1, 4, 5, 1, 2, 1, 5, 1, 2]
      = true := by decide

/-- One-off extraction example (u = 3, m = 3, sigma = 2, T = 11^2):
    pure word [3,1,3,1,1,3] (denominator 121, r = 34) and aux word
    [5,5,2,1,1,2] (denominator 363 = 3*121, r = 140) satisfy
    140 + 3*34 = 242 = 2*121, so concatenation has denominator 11^5.
    This shows the link mechanism fires one-off; the obstruction theorems
    above show the natural pair invariant cannot uniformize it. -/
theorem extraction_example :
    (wordMat ([3, 1, 3, 1, 1, 3] ++ [3] ++ [5, 5, 2, 1, 1, 2].reverse)).a = 11 ^ 5
    ∧ bound5Check ([3, 1, 3, 1, 1, 3] ++ [3] ++ [5, 5, 2, 1, 1, 2].reverse) = true := by
  decide

end ZarembaPrime11Aux
