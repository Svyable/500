import Seven
import Roster

/-!
Two symbols are exchanged between two-site blocks. An involution on
plan labels repairs their marginal counts at each block separately.
The other sites carry information needed to keep all rows distinct.
-/
namespace Warning.Matched
open Seven
variable {k r t : Nat}

abbrev Pair := Mode × Mode
abbrev Block := Fin 5 → Pair

def left (x : Fin 5) : Pair :=
  match x.val with
  | 0 => (0,1)
  | 1 => (0,2)
  | 2 => (1,0)
  | 3 => (2,0)
  | _ => (2,3)

def flip (x : Fin 5) : Fin 5 := if x = 2 then 4 else if x = 4 then 2 else x
def right (x : Fin 5) : Pair := left (flip x)
def plain (x : Mode) : Fin 5 := ⟨x.val,by omega⟩
def small (x : Fin 2) : Mode := ⟨x.val,by omega⟩
def mirror (b : Fin 2) (x : Fin 5) : Fin 5 := if b = 0 then x else flip x
def other (b : Fin 2) : Fin 2 := if b = 0 then 1 else 0

abbrev Data (k r : Nat) := (Fin k → Mode) × (Fin r → Fin 2)
abbrev Tag (k : Nat) := Fin k × Fin 2 × Fin 5
abbrev Event (k r : Nat) := (Fin k → Pair) × (Fin (r+1) → Mode)

def countDigit (w : Fin k → Fin 5) (x : Fin 5) :=
  (List.finRange k).countP (fun i => decide (w i = x))

structure Code (k r t : Nat) where
  pack : Data k r → Fin k → Fin 5
  unique : Function.Injective pack
  twos : ∀ a, countDigit (pack a) 2 = t
  fours : ∀ a, countDigit (pack a) 4 = t
  tag : Tag k → Fin (r+1) → Mode
  separate : Function.Injective tag

inductive Plan (k r : Nat) where
  | core (a : Data k r) (b : Fin 2)
  | extra (a : Data k r) (b : Fin 2) (i : Fin k) (hit : a.1 i = 2)

open Plan
variable (C : Code k r t)

def index : Plan k r → Fin k → Fin 5
  | core a _, j => plain (a.1 j)
  | extra a b i _, j => if j = i then 4 else mirror b (C.pack a j)

def flags : Plan k r → Fin (r+1) → Mode
  | core a b => fun j => small (Fin.cases (motive := fun _ => Fin 2) b a.2 j)
  | extra a b i _ => C.tag (i,b,C.pack a i)

def render (m : Block) (p : Plan k r) : Event k r :=
  (fun j => m (index C p j), flags C p)

private theorem plain_inj : Function.Injective plain := by
  intro a b
  revert a b
  decide +kernel

private theorem small_inj : Function.Injective small := by
  intro a b
  revert a b
  decide +kernel

private theorem noFour : ∀ a, plain a ≠ 4 := by decide +kernel

private theorem unmirror (b : Fin 2) : Function.Injective (mirror b) := by
  intro x y
  revert b x y
  decide +kernel

private theorem separateRows (p q : Plan k r)
    (a : ∀ j, index C p j = index C q j) (e : flags C p = flags C q) : p = q := by
  cases p with
  | core s b =>
    cases q with
    | core z c =>
      have u : s.1 = z.1 := funext fun j => plain_inj (a j)
      have v : b = c := small_inj (congrFun e 0)
      have w : s.2 = z.2 := funext fun j => small_inj (congrFun e j.succ)
      rw [Prod.ext u w,v]
    | extra z c i h =>
      exact False.elim (noFour (s.1 i) (by simpa only [index,ite_true] using a i))
  | extra s b i h =>
    cases q with
    | core z c =>
      exact False.elim (noFour (z.1 i) (by simpa only [index,ite_true] using (a i).symm))
    | extra z c j g =>
      have eq : (i,b,C.pack s i) = (j,c,C.pack z j) := C.separate e
      obtain ⟨rfl,rfl,saved⟩ := Prod.mk.inj eq |>.imp_right Prod.mk.inj
      have same : s = z := by
        apply C.unique
        funext x
        by_cases hx : x = i
        · exact hx.symm ▸ saved
        · apply unmirror b
          simpa only [index,hx,ite_false] using a x
      subst z
      rfl

theorem distinct (m : Block) (hm : Function.Injective m) :
    Function.Injective (render C m) := by
  intro p q h
  exact separateRows C p q (fun j => hm (congrFun (congrArg Prod.fst h) j))
    (congrArg Prod.snd h)

theorem distinctBoth : Function.Injective (render C left) ∧
    Function.Injective (render C right) := by
  constructor <;> apply distinct <;> intro i j <;> revert i j <;> decide +kernel

/-- Only a core row using 2 exchanges places with its own marked row.
At any other marked position, complement the sign instead. -/
def exchange (x : Fin k) : Plan k r → Plan k r
  | core a b => if h : a.1 x = 2 then extra a b x h else core a b
  | extra a b i h => if x = i then core a b else extra a (other b) i h

theorem twice (x : Fin k) (p : Plan k r) :
    exchange x (exchange x p) = p := by
  have toggles : ∀ b, other (other b) = b := by decide +kernel
  cases p with
  | core a b => by_cases h : a.1 x = 2 <;> simp [exchange,h]
  | extra a b i h =>
    by_cases e : x = i
    · subst x; simp [exchange,h]
    · simp [exchange,e,toggles]

theorem paired (x : Fin k) (p : Plan k r) :
    left (index C p x) = right (index C (exchange x p) x) := by
  have untouched : ∀ u, u ≠ 2 → left (plain u) = right (plain u) := by decide +kernel
  have toggles : ∀ b u, left (mirror b u) = right (mirror (other b) u) := by decide +kernel
  cases p with
  | core a b =>
    by_cases h : a.1 x = 2
    · simp [exchange,index,h] <;> rfl
    · simp only [exchange,index,dite_eq_right h]; exact untouched _ h
  | extra a b i h =>
    by_cases e : x = i
    · subst x; simp [exchange,index,h] <;> rfl
    · simp only [index,exchange,ite_eq_right e]; exact toggles b (C.pack a x)

abbrev Site (k r : Nat) := (Fin k × Bool) ⊕ Fin (r+1)
def read (w : Event k r) : Site k r → Mode
  | .inl (i,b) => if b then (w.1 i).1 else (w.1 i).2
  | .inr j => w.2 j

def tally (l : List (Plan k r)) (m : Block) (y : Site k r) (a : Mode) :=
  l.countP (fun p => decide (read (render C m p) y = a))

theorem frequencies (l : List (Plan k r)) (nd : l.Nodup) (all : ∀ p, p ∈ l)
    (y : Site k r) (a : Mode) : tally C l left y a = tally C l right y a := by
  rcases y with ⟨i,b⟩|j
  · have uniq : (l.map (exchange i)).Nodup := by
      apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun {p q} ne e => ne (by
        have h := congrArg (exchange i) e
        rwa [twice,twice] at h)) nd
    have perm : (l.map (exchange i)).Perm l := by
      apply (List.perm_ext_iff_of_nodup uniq nd).mpr
      exact fun p => ⟨fun _ => all p,fun _ => List.mem_map.mpr ⟨_,all _,twice i p⟩⟩
    unfold tally
    rw [← perm.countP_eq (fun p => decide (read (render C right p) (.inl (i,b)) = a))]
    simp only [List.countP_map,Function.comp_def,read,render,paired]
    rfl
  · rfl

include C in
theorem finitePlans : ∃ l : List (Plan k r), l.Nodup ∧ ∀ p, p ∈ l := by
  open Roster in
    exact roster (prod (words (prod (digits 4) (digits 4)) k) (words (digits 4) (r+1)))
      (render C left) (distinctBoth C).1

end Warning.Matched
