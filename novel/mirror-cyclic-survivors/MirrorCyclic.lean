module

public import Std
public import Lean.Elab.Tactic.Omega

/-!
# Cyclic signed prefix windows: modular survivor correction

Sven Hardy Benson, with AI assistance. Mathematical mechanism credited to
Victor Logvinovich and Jean-Claude Perez, Platonic Mirror-Bicone Addendum
v2.3, Theorem 2 (pinned bf1880225beaeed783a319d158c704a8a99c9edd).
This independent adaptation distinguishes a zero integer sum from a zero
residue. It is not a primality result.

The generic window lemmas take periodic or antiperiodic prefix sequences
as inputs. The sign-word transport and symbolic counting argument are
explained separately in the accompanying note.
-/

@[expose] public section
namespace MirrorCyclic

/-- Consecutive sum of n prefix values starting at i. -/
def window (t : Nat → Int) : Nat → Nat → Int
  | 0, _ => 0
  | n + 1, i => t i + window t n (i + 1)

theorem window_succ_end (t : Nat → Int) (n i : Nat) :
    window t (n + 1) i = window t n i + t (i + n) := by
  induction n generalizing i with
  | zero => simp [window]
  | succ n ih =>
    change t i + window t (n + 1) (i + 1) =
      (t i + window t n (i + 1)) + t (i + (n + 1))
    rw [ih]
    have he : i + 1 + n = i + (n + 1) := by omega
    rw [he]
    omega

theorem window_step (t : Nat → Int) (n i : Nat) :
    window t n (i + 1) = window t n i - t i + t (i + n) := by
  have h := window_succ_end t n i
  change t i + window t n (i + 1) = _ at h
  omega

theorem window_periodic_constant (t : Nat → Int) (k : Nat)
    (hp : ∀ i, t (i + k) = t i) (i : Nat) :
    window t k i = window t k 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [window_step, hp i, ih]
    omega

theorem window_antiperiodic (t : Nat → Int) (k : Nat)
    (hp : ∀ i, t (i + k) = -t i) (n i : Nat) :
    window t n (i + k) = -window t n i := by
  induction n generalizing i with
  | zero => simp [window]
  | succ n ih =>
    change t (i + k) + window t n (i + k + 1) =
      -(t i + window t n (i + 1))
    have he : i + k + 1 = i + 1 + k := by omega
    rw [hp i, he, ih]
    omega

theorem window_parity (t : Nat → Int)
    (hs : ∀ i, t i = 1 ∨ t i = -1) (n i : Nat) :
    window t n i % 2 = (n : Int) % 2 := by
  induction n generalizing i with
  | zero => simp [window]
  | succ n ih =>
    change (t i + window t n (i + 1)) % 2 = ((n + 1 : Nat) : Int) % 2
    have h := ih (i + 1)
    rcases hs i with hsign | hsign <;> omega

/-- An even-valued path with consecutive increments bounded by two cannot
cross zero without visiting zero. -/
theorem even_path_hits_zero (f : Nat → Int)
    (hstep : ∀ i, f i - 2 ≤ f (i + 1))
    (heven : ∀ i, f i % 2 = 0) (h0 : 0 ≤ f 0) :
    ∀ n, f n ≤ 0 → ∃ i, i ≤ n ∧ f i = 0 := by
  intro n
  induction n with
  | zero =>
    intro hn
    exact ⟨0, Nat.le_refl 0, by omega⟩
  | succ n ih =>
    intro hn
    by_cases h : f n ≤ 0
    · obtain ⟨i, hi, hz⟩ := ih h
      exact ⟨i, by omega, hz⟩
    · have ha := hstep n
      have hb := heven n
      exact ⟨n + 1, Nat.le_refl _, by omega⟩

/-- Odd length, negative total sign: some consecutive window is exactly zero.
The normalized rotation is t_i times that window and is therefore also zero. -/
theorem anti_window_zero (t : Nat → Int) (k : Nat) (hk : k % 2 = 1)
    (hs : ∀ i, t i = 1 ∨ t i = -1)
    (hp : ∀ i, t (i + k) = -t i) :
    ∃ i, i < k ∧ t i * window t (k + 1) i = 0 := by
  let f := fun i => window t (k + 1) i
  have heven (i : Nat) : f i % 2 = 0 := by
    have h := window_parity t hs (k + 1) i
    dsimp [f]
    omega
  have hstep (i : Nat) : f i - 2 ≤ f (i + 1) ∧ f (i + 1) ≤ f i + 2 := by
    have h := window_step t (k + 1) i
    have he : i + (k + 1) = i + 1 + k := by omega
    rw [he, hp (i + 1)] at h
    dsimp [f]
    rcases hs i with ha | ha <;> rcases hs (i + 1) with hb | hb <;> omega
  have hend : f k = -f 0 := by
    simpa only [f, Nat.zero_add] using window_antiperiodic t k hp (k + 1) 0
  have hz : ∃ i, i ≤ k ∧ f i = 0 := by
    by_cases h : 0 ≤ f 0
    · exact even_path_hits_zero f (fun i => (hstep i).1) heven h k (by omega)
    · have hn (i : Nat) : (-f i) % 2 = 0 := by
        have q := heven i
        omega
      obtain ⟨i, hi, hz⟩ := even_path_hits_zero (fun i => -f i)
        (fun i => by
          change -f i - 2 ≤ -f (i + 1)
          have q := (hstep i).2
          omega) hn (by omega) k (by omega)
      exact ⟨i, hi, by omega⟩
  obtain ⟨i, hi, hz⟩ := hz
  by_cases h : i = k
  · rw [h] at hz
    have hzero : f 0 = 0 := by omega
    exact ⟨0, by omega, by rw [show window t (k + 1) 0 = 0 from hzero, Int.mul_zero]⟩
  · exact ⟨i, by omega, by rw [show window t (k + 1) i = 0 from hz, Int.mul_zero]⟩

/-- A nontrivial positive-total sign word has periodic prefixes. Every normalized
rotation then equals T+1 or 1-T; the sign determines which. -/
theorem periodic_normalized (t : Nat → Int) (k : Nat)
    (hp : ∀ i, t (i + k) = t i) (i : Nat) (hs : t i = 1 ∨ t i = -1) :
    t i * window t (k + 1) i = 1 + t i * window t k 0 := by
  rw [window_succ_end, hp i, window_periodic_constant t k hp i]
  rcases hs with h | h
  · rw [h]
    omega
  · rw [h]
    omega

/-- Modular survival requires both integers to be nonmultiples, not merely
nonzero. The plus and minus signs must each occur within the period. -/
theorem periodic_survival_iff (M : Int) (t : Nat → Int) (k : Nat)
    (hp : ∀ i, t (i + k) = t i)
    (hs : ∀ i, t i = 1 ∨ t i = -1)
    (hplus : ∃ i, i < k ∧ t i = 1) (hminus : ∃ i, i < k ∧ t i = -1) :
    (∀ i, i < k → ¬ M ∣ t i * window t (k + 1) i) ↔
      (¬ M ∣ window t k 0 + 1) ∧ (¬ M ∣ 1 - window t k 0) := by
  constructor
  · intro h
    obtain ⟨i, hi, hpi⟩ := hplus
    obtain ⟨j, hj, hmj⟩ := hminus
    have a := h i hi
    have b := h j hj
    rw [periodic_normalized t k hp i (hs i), hpi] at a
    rw [periodic_normalized t k hp j (hs j), hmj] at b
    have ha : 1 + 1 * window t k 0 = window t k 0 + 1 := by omega
    have hb : 1 + (-1) * window t k 0 = 1 - window t k 0 := by omega
    rw [ha] at a
    rw [hb] at b
    exact ⟨a, b⟩
  · rintro ⟨a, b⟩ i _hi
    rw [periodic_normalized t k hp i (hs i)]
    rcases hs i with h | h
    · rw [h]
      have ha : 1 + 1 * window t k 0 = window t k 0 + 1 := by omega
      simpa only [ha] using a
    · rw [h]
      have hb : 1 + (-1) * window t k 0 = 1 - window t k 0 := by omega
      simpa only [hb] using b

/-- Independent finite rotation checker: a set bit means the negative sign. -/
def signAt (mask i : Nat) : Int := if mask.testBit i then -1 else 1

def prefixAt (k mask shift : Nat) : Nat → Int
  | 0 => 1
  | j + 1 => prefixAt k mask shift j * signAt mask ((shift + j) % k)

def rotatedSum (k mask shift : Nat) : Int :=
  (List.range (k + 1)).foldl (fun s j => s + prefixAt k mask shift j) 0

def survives (k : Nat) (M : Int) (mask : Nat) : Bool :=
  (List.range k).all fun shift => rotatedSum k mask shift % M != 0

def survivorCount (k : Nat) (M : Int) : Nat :=
  ((List.range (2 ^ k)).filter fun mask => mask != 0 && survives k M mask).length

def survivesExactZero (k : Nat) (mask : Nat) : Bool :=
  (List.range k).all fun shift => rotatedSum k mask shift != 0

def survivorCountExactZero (k : Nat) : Nat :=
  ((List.range (2 ^ k)).filter fun mask => mask != 0 && survivesExactZero k mask).length

set_option maxHeartbeats 2000000 in
/-- At k=7 in base two, generalized Fermat divisor F_0(2)=3. -/
theorem seven_mod_three : survivorCount 7 3 = 21 := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem seven_exact_zero : survivorCountExactZero 7 = 28 := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem seven_large_modulus : survivorCount 7 9 = 28 := by decide +kernel

/-- The sign word (-,-,+,+,+,+,+) survives the exact-zero test, but not mod 3. -/
theorem seven_counterexample :
    survivesExactZero 7 3 = true ∧ survives 7 3 3 = false ∧ rotatedSum 7 3 0 = 6 := by
  decide +kernel

/-- The corresponding actual eight-term base-two integer has proper divisor 3. -/
theorem binary_gap_counterexample :
    (1 + 2^1 + 2^2 + 2^4 + 2^6 + 2^8 + 2^10 + 2^12 : Nat) =
      5463 ∧ 5463 = 3 * 1821 := by decide +kernel

end MirrorCyclic
