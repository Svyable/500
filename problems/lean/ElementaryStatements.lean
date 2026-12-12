/- Elementary ProofAtlas statement pins, core-only Lean v4.36.0.
   Statements only: Twin #17, Goldbach #20, Collatz #155 are OPEN.
   No proof of any of them is claimed here. -/
namespace ProofAtlas500

def IsPrime (p : Nat) : Prop :=
  2 <= p /\ forall d, d ∣ p -> d = 1 \/ d = p

/-- #17 Twin Prime: infinitely many prime pairs differing by 2. OPEN. -/
def TwinPrime : Prop :=
  forall N, exists p, N <= p /\ IsPrime p /\ IsPrime (p + 2)

/-- #20 Binary Goldbach: every even n > 2 is a sum of two primes. OPEN. -/
def Goldbach : Prop :=
  forall n, (exists m, n = 2 * m) -> 2 < n ->
    exists p q, IsPrime p /\ IsPrime q /\ p + q = n

def collatzStep (n : Nat) : Nat := if n % 2 = 0 then n / 2 else 3 * n + 1

def iterateStep : Nat -> Nat -> Nat
  | 0, n => n
  | k + 1, n => iterateStep k (collatzStep n)

/-- #155 Collatz: every positive n reaches 1. OPEN. -/
def Collatz : Prop :=
  forall n, 0 < n -> exists k, iterateStep k n = 1

-- Positive controls (finite instances only, not the conjectures).
theorem prime_two : IsPrime 2 := by
  refine ⟨Nat.le_refl 2, ?_⟩
  intro d hd
  obtain ⟨c, hc⟩ := hd
  have hd0 : d ≠ 0 := by rintro rfl; simp at hc
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have hdle : d <= 2 := by
    have : d * 1 <= d * c := Nat.mul_le_mul_left d (Nat.one_le_iff_ne_zero.mpr hc0)
    omega
  omega

theorem collatz_one : exists k, iterateStep k 1 = 1 := ⟨0, rfl⟩

theorem goldbach_four : exists p q, IsPrime p /\ IsPrime q /\ p + q = 4 :=
  ⟨2, 2, prime_two, prime_two, rfl⟩

-- Falsifier control: 4 is not prime under the pinned definition.
theorem not_prime_four : ¬ IsPrime 4 := by
  intro h
  have h2 := h.2 2 ⟨2, rfl⟩
  omega

end ProofAtlas500

#print axioms ProofAtlas500.prime_two
#print axioms ProofAtlas500.collatz_one
#print axioms ProofAtlas500.not_prime_four
