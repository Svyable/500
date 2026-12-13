import Atlas

/-!
Binary certificates for a finite set of offsets, an upper bound on a prime
count and the omitted residue at each small prime. All checks reduce in
the kernel. No search or primality oracle enters the proof.
-/
namespace PrimePatterns.Bitmap
open Finset

def points (n x : ℕ) : Finset ℕ := (range n).filter (fun a => x.testBit a)

def weight : ℕ → ℕ → ℕ
  | 0, x => x % 2
  | n+1, x => if x = 0 then 0 else
      weight n (x % 2^(2^n)) + weight n (x >>> (2^n))

private theorem split (k x : ℕ) :
    (points (k+k) x).card = (points k (x % 2^k)).card + (points k (x >>> k)).card := by
  let A := points k (x % 2^k)
  let B := points k (x >>> k)
  have hu : points (k+k) x = A ∪ B.image (k + ·) := by
    ext i
    simp only [A, B, points, mem_union, mem_image, mem_filter, mem_range,
      Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hi, ht⟩
      by_cases h : i < k
      · exact .inl ⟨h, h, ht⟩
      · exact .inr ⟨i-k, ⟨by omega, by rwa [Nat.add_sub_of_le (by omega : k ≤ i)]⟩, by omega⟩
    · rintro (⟨hi, _, ht⟩ | ⟨j, ⟨hj, ht⟩, rfl⟩) <;> exact ⟨by omega, ht⟩
  have hd : Disjoint A (B.image (k + ·)) := by
    apply disjoint_left.mpr
    intro i hi h
    have := mem_range.mp (mem_filter.mp hi).1
    obtain ⟨j, _, he⟩ := mem_image.mp h
    omega
  rw [hu, card_union_of_disjoint hd, card_image_of_injective _ (fun _ _ => Nat.add_left_cancel)]

theorem count (n x : ℕ) : (points (2^n) x).card = weight n x := by
  induction n generalizing x with
  | zero =>
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;>
      simp [points, weight, filter_singleton, h]
  | succ n ih =>
    rw [weight]
    split
    · subst x
      simp [points]
    · rw [Nat.pow_succ, Nat.mul_two, split, ih, ih]

/-- A row of 2^k bits spaced p apart. -/
def row (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => let a := row p k; a ||| (a <<< (p*2^k))

theorem row_spec {p : ℕ} (hp : 0 < p) (k t : ℕ) :
    (row p k).testBit t = true ↔ t < p * 2^k ∧ p ∣ t := by
  induction k generalizing t with
  | zero =>
    rw [row, Nat.testBit_one_eq_true_iff_self_eq_zero, Nat.pow_zero, Nat.mul_one]
    refine ⟨fun h => h.symm ▸ ⟨hp, dvd_zero _⟩, ?_⟩
    rintro ⟨hl, hd⟩
    by_contra hn
    exact (Nat.not_le_of_lt hl) (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd)
  | succ k ih =>
    rw [row, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq, ih, ih, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_two]
    have hd : p ∣ p * 2^k := dvd_mul_right _ _
    constructor
    · rintro (⟨hl,h⟩ | ⟨hl, hh, h⟩)
      · exact ⟨by omega, h⟩
      · exact ⟨by omega, by simpa [Nat.add_sub_of_le hl] using Nat.dvd_add hd h⟩
    · rintro ⟨hl, h⟩
      by_cases hh : t < p*2^k
      · exact .inl ⟨hh, h⟩
      · exact .inr ⟨by omega, by omega, Nat.dvd_sub h hd⟩

/-- Each row starts at a proper multiple of d, so a set bit is composite. -/
def strike (k d : ℕ) : ℕ := (row d k) <<< (d+d)

def cover : List (ℕ × ℕ) → ℕ
  | [] => 3
  | (d,k) :: xs => if d < 2 then cover xs else strike k d ||| cover xs

theorem prime_clear (xs : List (ℕ × ℕ)) {a : ℕ} (ha : a.Prime) :
    (cover xs).testBit a = false := by
  induction xs with
  | nil =>
    have := ha.two_le
    have he : 3 = 2^2 - 1 := rfl
    rw [cover, he, Nat.testBit_two_pow_sub_one, decide_eq_false_iff_not]
    omega
  | cons v xs ih =>
    obtain ⟨d,k⟩ := v
    by_cases h : d < 2
    · simpa only [cover, ite_eq_left h] using ih
    rw [cover, ite_eq_right h, Nat.testBit_or, ih, Bool.or_false]
    by_contra hf
    have ht : (strike k d).testBit a = true := by cases he : (strike k d).testBit a <;> simp_all
    rw [strike, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
      row_spec (by omega : 0 < d)] at ht
    have hd : d ∣ a := by
      simpa [Nat.add_sub_of_le ht.1] using Nat.dvd_add (Nat.dvd_add (dvd_refl d) (dvd_refl d)) ht.2.2
    have := ha.eq_one_or_self_of_dvd d hd
    omega

def candidates (n : ℕ) (xs : List (ℕ × ℕ)) : ℕ :=
  (2^(n+1) - 1) ^^^ (cover xs % 2^(n+1))

theorem pi_bound {n k : ℕ} (hn : n < 2^k) (xs : List (ℕ × ℕ)) :
    Window.pi n ≤ weight k (candidates n xs) := by
  rw [← count]
  apply card_le_card
  intro a ha
  obtain ⟨hm, hp⟩ := mem_filter.mp ha
  have hl := mem_range.mp hm
  refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
  simp [candidates, Nat.testBit_two_pow_sub_one, prime_clear xs hp, hl]

/-- A code below p gives a proper factor of p. A larger code stores
a missing residue and the depth of its progression mask. -/
def accepts (n x p code : ℕ) : Bool :=
  if code < p then decide (1 < code ∧ p % code = 0)
  else
    let a := code % p
    let k := code / p
    decide (2^n ≤ p * 2^k ∧ (x &&& (row p k <<< a)) = 0)

theorem omitted {n x p c : ℕ} (hp : Nat.Prime p) (hc : accepts n x p c = true) :
    Avoids (points (2^n) x) p (c % p) := by
  unfold accepts at hc
  split at hc
  · rw [decide_eq_true_eq] at hc
    have := hp.eq_one_or_self_of_dvd c (Nat.dvd_of_mod_eq_zero hc.2)
    omega
  · simp only [decide_eq_true_eq] at hc
    refine ⟨Nat.mod_lt _ hp.pos, ?_⟩
    intro t ht he
    have hl := mem_range.mp (mem_filter.mp ht).1
    have hb := (mem_filter.mp ht).2
    have hs : c % p ≤ t := he ▸ Nat.mod_le _ _
    have hm : (row p (c / p) <<< (c % p)).testBit t = true := by
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, row_spec hp.pos]
      refine ⟨hs, lt_of_le_of_lt (Nat.sub_le _ _) (lt_of_lt_of_le hl hc.1), ?_⟩
      rw [← he, Nat.dvd_iff_mod_eq_zero]
      exact Nat.sub_mod_eq_zero_of_mod_eq (Nat.mod_mod _ _).symm
    have ht' := congrArg (fun z : ℕ => z.testBit t) hc.2
    simp only [Nat.testBit_and, hb, hm, Bool.and_self] at ht'
    simp at ht'

/-- Return the exclusive upper bound of the verified range, or zero on error. -/
def endAt (n x : ℕ) : ℕ → List ℕ → ℕ
  | p, [] => p
  | p, c :: cs => if accepts n x p c then endAt n x (p+1) cs else 0

theorem endAt_sound {n x : ℕ} (p : ℕ) (cs : List ℕ) :
    ∀ q ≥ p, q < endAt n x p cs → Nat.Prime q → ∃ r, Avoids (points (2^n) x) q r := by
  induction cs generalizing p with
  | nil => intro q h h'; rw [endAt] at h'; omega
  | cons c cs ih =>
    intro q hq hl hp
    rw [endAt] at hl
    split at hl
    next hc =>
      by_cases he : q = p
      · subst q
        exact ⟨_, omitted hp hc⟩
      exact ih (p+1) q (by omega) hl hp
    next => omega

theorem admissible {n x : ℕ} (cs : List ℕ)
    (hl : weight n x < endAt n x 2 cs) : Admissible (points (2^n) x) := by
  intro p hp
  by_cases h : p < endAt n x 2 cs
  · exact endAt_sound 2 cs _ hp.two_le h hp
  · apply large_prime
    rw [count]
    omega

theorem inside {n x w : ℕ} (h : x < 2^(w+1)) (he : x % 2 = 0) :
    ∀ a ∈ points (2^n) x, 1 ≤ a ∧ a ≤ w := by
  intro a ha
  have ht := (mem_filter.mp ha).2
  constructor
  · by_contra hh
    have : a = 0 := by omega
    simp [this, he] at ht
  · by_contra hh
    have hx := Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right
      (by decide : 0 < 2) (show w+1 ≤ a by omega)))
    simp [hx] at ht

end PrimePatterns.Bitmap
