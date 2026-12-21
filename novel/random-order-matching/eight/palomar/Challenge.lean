import Init

/-! Target for the uncompressed matching theorem. Each list entry is a
neighborhood mask. A policy sees only the reversed visible history,
including the current request. Private memory of a deterministic policy
is a function of that history. Invalid decisions are charged as skips. -/
namespace MatchingSpec

def inserts (x : Nat) : List Nat → List (List Nat)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (inserts x ys).map (y :: ·)

def orders : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => (orders xs).flatMap (inserts x)

/-- Offline relabeling. Entry i gives the new singleton mask of role i. -/
def rename (labels : List Nat) (row : Nat) : Nat :=
  ((List.range 8).map (fun i => if row.testBit i then labels[i]?.getD 0 else 0)).sum

abbrev Policy := List Nat → Nat

/-- A policy returns an offline index. Returning 8 always skips. -/
def play (p : Policy) : List Nat → List Nat → List Nat → Nat
  | _, _, [] => 0
  | seen, used, x :: xs =>
    let i := p (x :: seen)
    if i < 8 ∧ i ∉ used ∧ x.testBit i = true then
      1 + play p (x :: seen) (i :: used) xs
    else play p (x :: seen) used xs

def instances : List (Nat × List Nat) :=
  [(1569, [1,3,5,10,22,41,127,255]), (1280, [1,3,5,10,19,44,127,255]),
   (640, [1,3,5,10,21,42,127,255]), (144, [1,3,5,10,19,48,127,255]),
   (144, [1,3,5,10,19,36,127,255])]

def total (p : Policy) : Nat :=
  (instances.map fun g => g.1 *
    ((orders [1,2,4,8,16,32,64,128]).map fun labels =>
      ((orders (g.2.map (rename labels))).map (play p [] [])).sum).sum).sum

/-- The precise outstanding theorem for registration. -/
def Claim : Prop := ∀ p : Policy, total p ≤ 39929274737248

end MatchingSpec
