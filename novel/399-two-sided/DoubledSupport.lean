/-! # Doubled support obstruction (candidate core-only Lean certificate).
The parity checks and abstract two-coordinate lemma are separated from
the inherited cyclic enumeration and its written support-to-code bridge.
Kernel replay is required before any PURE claim.
-/
namespace DoubledSupport

def oneBit (b : Bool) : Nat := if b then 1 else 0

def equalCount : List (Bool × Bool) → Nat
  | [] => 0
  | (a,b) :: xs => (if a = b then 1 else 0) + equalCount xs

def onesCount : List (Bool × Bool) → Nat
  | [] => 0
  | (a,b) :: xs => oneBit a + oneBit b + onesCount xs

/-- Counting equal pairs and light-1 words gives the number of pairs modulo 2. -/
theorem equal_ones_parity (xs : List (Bool × Bool)) :
    (equalCount xs + onesCount xs) % 2 = xs.length % 2 := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rcases x with ⟨a,b⟩
    cases a <;> cases b <;>
      simp [equalCount, onesCount, oneBit] <;> omega

/-- A balanced slice (one light-1 word per pair on average) has even
    equal-copy count, whether or not each pair is individually complementary. -/
theorem balanced_slice_even (xs : List (Bool × Bool))
    (h : onesCount xs = xs.length) : equalCount xs % 2 = 0 := by
  have hp := equal_ones_parity xs
  rw [h] at hp
  omega

/-- An opposite-label pair can match either target label. -/
theorem choose_copy (a b t : Bool) (h : a ≠ b) :
    ∃ k : Bool, (if k then b else a) = t := by
  by_cases ha : a = t
  · exact ⟨false, ha⟩
  · have hb : b = t := by
      cases a <;> cases b <;> cases t <;> simp_all
    exact ⟨true, hb⟩

/-- At two singleton-heavy coordinates with distinct heavy owners A and B,
    fix the copy of C, select B to match C at the first coordinate and A
    to match C at the second. No other coordinate can be rainbow. -/
theorem two_coordinate_obstruction
    (a0 a1 b0 b1 ci cj : Bool)
    (ha : a0 ≠ a1) (hb : b0 ≠ b1) :
    ∃ u v : Bool,
      (if u then a1 else a0) = cj ∧
      (if v then b1 else b0) = ci := by
  obtain ⟨u, hu⟩ := choose_copy a0 a1 cj ha
  obtain ⟨v, hv⟩ := choose_copy b0 b1 ci hb
  exact ⟨u,v,hu,hv⟩

/-- Dot product over F2 of ten-bit row masks. -/
def bit (x i : Nat) : Nat := (x / 2 ^ i) % 2
def dotParity (r x : Nat) : Nat :=
  ((List.range 10).foldl (fun acc i => acc + bit r i * bit x i) 0) % 2

def trivialKernel (rows : List Nat) : Bool :=
  (List.range 1024).all fun x =>
    x == 0 || !(rows.all fun r => dotParity r x == 0)

def rows11_101 : List Nat := [1023,449,131,518,269,794,180,40,720,864]
def rows13_83 : List Nat := [1023,417,674,5,523,406,332,152,592,864]
def rows19_43 : List Nat := [1023,17,195,390,780,681,290,660,344,608]
def rows25_53 : List Nat := [1023,137,298,676,273,707,390,788,600,96]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem kernel11_101 : trivialKernel rows11_101 = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem kernel13_83 : trivialKernel rows13_83 = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem kernel19_43 : trivialKernel rows19_43 = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem kernel25_53 : trivialKernel rows25_53 = true := by decide

/-- A removed row allows a nonzero kernel; boundary control on the first system. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem missing_row_falsifier : trivialKernel rows11_101.tail = false := by decide

end DoubledSupport

#print axioms DoubledSupport.balanced_slice_even
#print axioms DoubledSupport.two_coordinate_obstruction
#print axioms DoubledSupport.kernel11_101
#print axioms DoubledSupport.kernel13_83
#print axioms DoubledSupport.kernel19_43
#print axioms DoubledSupport.kernel25_53
