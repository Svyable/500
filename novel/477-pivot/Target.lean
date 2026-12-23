import ClockProof
namespace Pivot
open Clock
-- After k steps of appending and reflecting, a former label i has this rank.
def rank (q : Nat) : Nat → Nat → Nat
| 0, i => i
| k+1, i => q+k+1 - rank q k i

def liftE (q : Nat) : Nat → E → E
| 0, e => e
| k+1, e => flip (q+k+1) (liftE q k e)

-- Newest vertex first. A path of k edges starting at the old zero.
def arm (q : Nat) : Nat → List E
| 0 => []
| k+1 => (0,q+k+1) :: (arm q k).map (flip (q+k+1))

def walk (q k : Nat) (es : List E) := arm q k ++ es.map (liftE q k)

-- Attach a fresh path of h edges rooted at its new endpoint zero,
-- using one more edge to the old vertex now at rank q+1.
def pivot (q h : Nat) (es : List E) :=
  (0,q+1) :: (arm (q+1) h ++ es.map (liftE q (h+1)))

def Attach : Prop := ∀ c q es x h, History c q es → x ≤ q →
  (h = 2*x ∨ h = 2*(q-x)+1) →
  rank q (h+1) x = q+1 ∧ History (c+(h+1)) (q+(h+1)) (pivot q h es)

def orient (m : Nat) (turn : Bool) (es : List E) :=
  if turn then es.map (flip m) else es

def Pair : Prop := ∀ c q es a b, History c q es → a/2 = b/2 →
  ∃ (turn : Bool) (d : Nat),
    let base := orient (q+a) turn (walk q a es)
    let old := if turn then q+a-rank q a 0 else rank q a 0
    History d (q+a) base ∧ rank (q+a) (b+1) old = q+a+1 ∧
    History (d+(b+1)) (q+a+(b+1)) (pivot (q+a) b base)
end Pivot

namespace Pivot
open Clock List
-- The fresh path starts at zero. The old vertices are disjoint and exhaust
-- the other ranks, with their original incidence transported by rank.
def Profile : Prop := ∀ q h,
  (∃ tail : List Nat, chain (0::tail) = arm (q+1) h ∧ tail.length = h ∧
    ((0::tail) ++ (range (q+1)).map (rank q (h+1))).Perm (range (q+(h+1)+1))) ∧
  (∀ i j, i ≤ j → j ≤ q →
    liftE q (h+1) (i,j) = edge (rank q (h+1) i) (rank q (h+1) j))

def Spectrum : Prop := ∀ c n es, History c n es →
  (es.map wt).Perm (range' 1 n)
end Pivot

namespace Pivot
open Clock List
def matched (q a b : Nat) := b/2 = a/2 ∨ b/2 = q+(a+1)/2
def mark (q a : Nat) (turn : Bool) :=
  if turn then q+a-rank q a 0 else rank q a 0

def Exact : Prop := ∀ q a b, matched q a b ↔
    ∃ turn, rank (q+a) (b+1) (mark q a turn) = q+a+1

def Adjacent : Prop := ∀ c q es a b, History c q es → matched q a b →
  ∃ (turn : Bool) (d : Nat),
    let base := orient (q+a) turn (walk q a es)
    let out := pivot (q+a) b base
    History d (q+a) base ∧ rank (q+a) (b+1) (mark q a turn) = q+a+1 ∧
    History (d+(b+1)) (q+a+(b+1)) out ∧
    (out.map wt).Perm (range' 1 (q+a+(b+1)))
end Pivot
