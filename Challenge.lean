module
/-!
# Four maximal families of integer tiles at least period 210

The first Boolean picks shift 70 or 42 and the second picks label 7 or 2.
Each of four distinct tiles has fourteen points. A subfamily admits a common
unique tiling complement with period group 210ℤ precisely when it takes at
most one tile per shift. There are four maximal subfamilies, exceeding the
two prime divisors of 14. See README.md for the companion results.
-/
@[expose] public section
namespace FourCycle

abbrev I := Bool × Bool
def u (a : Bool) : Int := if a then 7 else 2
def s (q : Bool) : Int := if q then 70 else 42
def shift (q a : Bool) (i : Int) := if u a ∣ i then s q else 0
def point (j : I) (i : Int) := 15*i + shift j.1 j.2 i
def inside (i : Int) := 0 ≤ i ∧ i < 14
def Tile (j : I) (x : Int) := ∃ i, inside i ∧ x = point j i
def Tiles (A C : Int → Prop) :=
  ∀ t, ∃ x, (A x ∧ C (t-x)) ∧ ∀ y, A y → C (t-y) → y = x
def Least (C : Int → Prop) :=
  ∀ t : Int, (∀ x, C (x+t) ↔ C x) ↔ 210 ∣ t
def Works (S : I → Prop) := ∃ C, Least C ∧ ∀ j, S j → Tiles (Tile j) C
def mark (a b : Bool) (x : Int) : Int :=
  if a = b then (if 15 ∣ x then 0 else u a)
  else (if 3 ∣ x then 0 else u a) + (if 5 ∣ x then 0 else u b)
def facet (j i : I) := i.2 = if i.1 then j.1 else j.2
def Sub (S T : I → Prop) := ∀ i, S i → T i
def Maximal (S : I → Prop) :=
  Works S ∧ ∀ T, Works T → Sub S T → Sub T S
def PrimeDivisor (p : Nat) :=
  p ∣ 14 ∧ 2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p
def enumerate (n : Fin 4) : I := (decide (n.val ≥ 2),decide (n.val % 2 = 1))

theorem residue (j : I) (i : Int) : 14 ∣ point j i - i := by sorry

theorem distinct (i j : I) (e : Tile i = Tile j) : i = j := by sorry

theorem primes (p : Nat) : PrimeDivisor p ↔ p = 2 ∨ p = 7 := by sorry

theorem pattern (S : I → Prop) : Works S ↔ ∃ j, Sub S (facet j) := by sorry

theorem four :
    (∀ i j, facet (enumerate i) = facet (enumerate j) → i = j) ∧
    ∀ S, Maximal S ↔ ∃ n : Fin 4, S = facet (enumerate n) := by sorry

theorem counterexample :
    (∀ j, ∃ f : Fin 14 → Int, (∀ i k, f i = f k → i = k) ∧
      ∀ x, Tile j x ↔ ∃ i, x = f i) ∧
    (∀ S, Maximal S ↔ ∃ j, S = facet j) ∧
    ¬ ∃ code : (I → Prop) → Nat,
      (∀ S, Maximal S → PrimeDivisor (code S)) ∧
      (∀ S T, Maximal S → Maximal T → code S = code T → S = T) := by sorry

end FourCycle
