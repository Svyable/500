import PathTwins
namespace PathTwins
open Tree
set_option maxHeartbeats 2000000

/-- One state per edge subset. The component meeting the parent is open.
The other components are recorded by their multiplicities by order. -/
structure State where
  cuts : Nat
  root : Nat
  bag : Nat → Nat

def unitState : State := ⟨0,0,fun _ => 0⟩
def fuse (x y : State) : State :=
  ⟨x.cuts + y.cuts, x.root + y.root + 1, fun i => x.bag i + y.bag i⟩
def detach (x : State) : State :=
  ⟨x.cuts + 1, 0, fun i => x.bag i + if x.root = i then 1 else 0⟩
def choices (x : State) := [x,detach x]

def combine (A B : List State) := A.flatMap fun a => B.map (fuse a)
def branch : Tree → List State
  | empty => [unitState]
  | node l r => (combine (branch l) (branch r)).flatMap choices

def forest : Tree → List State
  | empty => [unitState]
  | node l r => combine (branch l) (branch r)

def total (A : List State) (f : State → Int) := (A.map f).sum

def Agree (k : Nat) (A B : List State) : Prop :=
  ∀ f : State → Int, (∀ x, k < x.cuts → f x = 0) → total A f = total B f

theorem addTotal (A : List State) (f g : State → Int) :
    total A (fun x => f x + g x) = total A f + total A g := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    unfold total at *
    simp only [List.map_cons, List.sum_cons, ih]
    omega

theorem swap (A B : List State) (f : State → State → Int) :
    total A (fun x => total B (f x)) = total B (fun y => total A (fun x => f x y)) := by
  induction A with
  | nil =>
    change 0 = total B (fun _ => 0)
    induction B with
    | nil => rfl
    | cons _ _ ih => exact (show (0 : Int) = 0 + _ by rw [Int.zero_add]; exact ih)
  | cons a A ih =>
    change total B (f a) + total A (fun x => total B (f x)) =
      total B (fun y => f a y + total A (fun x => f x y))
    rw [addTotal, ih]

theorem negTotal (A : List State) (f : State → Int) :
    total A (fun x => -f x) = -total A f := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    change -f a + total A (fun x => -f x) = -(f a + total A f)
    omega

theorem cancel {A B : List State} {k : Nat} (eq : Agree k A B)
    (g : State → State → Int) (anti : ∀ x y, g x y = -g y x)
    (high : ∀ x y, k < x.cuts ∨ k < y.cuts → g x y = 0) :
    total A (fun x => total B (g x)) = 0 := by
  have rep (x : State) := eq (g x) (fun y hy => high x y (.inr hy))
  simp only [← rep]
  have h := swap A A g
  have e (y : State) : total A (fun x => g x y) = -total A (g y) := by
    rw [← negTotal]
    exact congrArg (total A) (funext fun x => anti x y)
  simp only [e, negTotal] at h
  omega

theorem sumAppend (l m : List Int) : (l ++ m).sum = l.sum + m.sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.cons_append, List.sum_cons, ih, Int.add_assoc]

theorem prodTotal (A B : List State) (f : State → Int) :
    total (combine A B) f = total A (fun a => total B (fun b => f (fuse a b))) := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    change total (B.map (fuse a) ++ combine A B) f =
      total B (fun b => f (fuse a b)) + total A (fun x => total B (fun b => f (fuse x b)))
    rw [← ih]
    simp [total, sumAppend, Function.comp_def]

theorem splitTotal (A : List State) (f : State → Int) :
    total (A.flatMap choices) f = total A (fun x => f x + f (detach x)) := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    change f a + (f (detach a) + total (A.flatMap choices) f) =
      f a + f (detach a) + total A (fun x => f x + f (detach x))
    rw [ih, Int.add_assoc]

theorem liftAgree {A B : List State} {k : Nat} (eq : Agree k A B) :
    Agree k (A.flatMap choices) (B.flatMap choices) := by
  intro f hf
  rw [splitTotal, splitTotal]
  apply eq
  intro x hx
  rw [hf x hx, hf (detach x) (by change k < x.cuts+1; omega), Int.add_zero]

end PathTwins
