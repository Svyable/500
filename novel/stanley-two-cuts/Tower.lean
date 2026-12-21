import Amplify
namespace PathTwins
open Tree
set_option maxHeartbeats 2000000

def plain (n : Nat) : State := ⟨0,n,fun _ => 0⟩

theorem noCut (t : Tree) (f : State → Int) (h : ∀ x, 0 < x.cuts → f x = 0) :
    total (branch t) f = f (plain (size t)) := by
  induction t generalizing f with
  | empty => exact Int.add_zero _
  | node l r il ir =>
    rw [branch, splitTotal, prodTotal, il]
    · rw [ir]
      · rw [h (detach _) (by exact Nat.zero_lt_succ _), Int.add_zero]
        rfl
      · intro y hy
        rw [h (fuse _ y) (by change 0 < 0 + y.cuts; omega),
            h (detach _) (by exact Nat.zero_lt_succ _), Int.add_zero]
    · intro x hx
      change total (branch r) (fun y => f (fuse x y) + f (detach (fuse x y))) = 0
      have z (y : State) : f (fuse x y) + f (detach (fuse x y)) = 0 := by
        rw [h (fuse x y) (by change 0 < x.cuts + y.cuts; omega),
            h (detach _) (by exact Nat.zero_lt_succ _), Int.add_zero]
      rw [ir _ (fun y _ => z y)]
      exact z _

def tower : Nat → Bool → Tree
  | 0, b => seed b
  | n+1, false => node (node (tower n false) (tower n false))
                       (node (tower n true) (tower n true))
  | n+1, true => node (node (tower n false) (tower n true))
                      (node (tower n true) (tower n false))

def order : Nat → Nat
  | 0 => 3
  | n+1 => 4 * order n + 3

def depth : Nat → Nat
  | 0 => 0
  | n+1 => 2 * depth n + 2

theorem quadratic (n : Nat) :
    order n + 1 = (depth n + 2) * (depth n + 2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [order, depth, show 2 * depth n + 2 + 2 = 2 * (depth n + 2) by omega]
    rw [Nat.mul_mul_mul_comm, ← ih]
    omega

theorem towerSize (n : Nat) (b : Bool) : size (tower n b) = order n := by
  induction n generalizing b with
  | zero => exact seedSize b
  | succ n ih => cases b <;> simp only [tower, size, ih, order] <;> omega

theorem towerCenter (n : Nat) (b : Bool) : centered (tower (n+1) b) := by
  cases b <;> simp only [tower, centered, size, towerSize] <;> omega

theorem towerDifferent (n : Nat) : ¬ Iso (tower n false) (tower n true) := by
  induction n with
  | zero => exact fun h => Bool.false_ne_true (seedRead false true h)
  | succ n ih =>
    intro h
    rw [tower, tower, Iso] at h
    rcases h with ⟨g,_⟩ | ⟨g,_⟩ <;> rw [Iso] at g <;> simp [ih] at g

theorem towerBranches (n : Nat) :
    Agree (depth n) (branch (tower n false)) (branch (tower n true)) := by
  induction n with
  | zero =>
    intro f hf
    rw [noCut _ f hf, noCut _ f hf, towerSize, towerSize]
  | succ n ih => exact liftAgree (amplify ih)

theorem towerForests (n : Nat) :
    Agree (depth (n+1)) (forest (tower (n+1) false)) (forest (tower (n+1) true)) :=
  amplify (towerBranches n)

/-- Multiplicity of an unrooted partition given by its part counts.
Closing the root adds the last component but deletes no further edge. -/
noncomputable def coeff (k : Nat) (t : Tree) (m : Nat → Nat) : Int := by
  letI := Classical.propDecidable
  exact total (forest t) (fun s => if s.cuts ≤ k ∧ (detach s).bag = m then 1 else 0)

theorem sameU (n : Nat) (m : Nat → Nat) :
    coeff (depth (n+1)) (tower (n+1) false) m =
    coeff (depth (n+1)) (tower (n+1) true) m := by
  unfold coeff
  apply towerForests
  intro s hs
  simp [Nat.not_le.mpr hs]

/-- A strict counterexample to the even-order formula of Conjecture 15,
Aliste-Prieto, de Mier and Zamora, arXiv:2002.08186. -/
theorem counterexample :
    ∃ s t : Tree, size s = 255 ∧ size t = 255 ∧ centered s ∧ centered t ∧
      ¬ Iso s t ∧ (∀ m, coeff 14 s m = coeff 14 t m) ∧
      255 < 6 * 2^(14/2) - 2 :=
  ⟨tower 3 false, tower 3 true, towerSize 3 false, towerSize 3 true,
   towerCenter 2 false, towerCenter 2 true, towerDifferent 3, sameU 2, by decide⟩

end PathTwins
#print axioms PathTwins.quadratic
#print axioms PathTwins.towerForests
#print axioms PathTwins.counterexample
