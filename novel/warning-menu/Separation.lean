import Matched
import Balanced

/-! Response guarantees for two menus with matching summary data. -/
namespace Warning.Matched
open Seven Plan
variable {k r t : Nat} (C : Code k r t)

def hits (u v : Pair) := bit u.1 v.1 + bit u.2 v.2

def cost (u v : Event k r) : Nat :=
  ((List.finRange k).map fun j => hits (u.1 j) (v.1 j)).sum +
  ((List.finRange (r+1)).map fun j => bit (u.2 j) (v.2 j)).sum

def distance (u v : Event k r) := 2*k+(r+1) - cost u v
def loss (m : Block) (x : Event k r) (p : Plan k r) := cost (render C m p) x

theorem distances (p q : Plan k r) :
    distance (render C left p) (render C left q) =
    distance (render C right p) (render C right q) := by
  have iso : ∀ i j, hits (left i) (left j) = hits (right i) (right j) := by decide +kernel
  simp only [distance,cost,render,iso]

private theorem boundSum {α : Type} (l : List α) (f : α → Nat) (u : Nat)
    (h : ∀ j, f j ≤ u) : (l.map f).sum ≤ l.length * u := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons]
    have := h i
    omega

private theorem respond (m : Block) (u : Nat)
    (block : ∀ z : Pair, ∃ d, hits (m (plain d)) z ≤ u) (x : Event k r) :
    ∃ p, loss C m x p ≤ k*u := by
  let s := fun i => Classical.choose (block (x.1 i))
  have aux : ∀ z : Mode, ∃ b, bit (small b) z ≤ 0 := by decide +kernel
  let w := fun j => Classical.choose (aux (x.2 j))
  let a : Data k r := (s,fun j => w j.succ)
  let p := core a (w 0)
  have h (j) : bit (flags C p j) (x.2 j) ≤ 0 := by
    cases j using Fin.cases
    · exact Classical.choose_spec (aux (x.2 0))
    · rename_i j
      exact Classical.choose_spec (aux (x.2 j.succ))
  have one := boundSum (List.finRange k) (fun j => hits (m (plain (s j))) (x.1 j))
    u (fun j => Classical.choose_spec (block (x.1 j)))
  have two := boundSum (List.finRange (r+1)) (fun j => bit (flags C p j) (x.2 j)) 0 h
  rw [List.length_finRange] at one
  rw [Nat.mul_zero] at two
  exact ⟨p,Nat.le_trans (Nat.add_le_add one two) (by simp)⟩

theorem zero : Sharp (loss C right) 0 := by
  have avoid : ∀ z : Pair, ∃ d, hits (right (plain d)) z ≤ 0 := by
    rintro ⟨x,y⟩
    revert x y
    decide +kernel
  exact ⟨by simpa using respond C right 0 avoid,
    (fun _ => (0,0),fun _ => 0),fun _ => Nat.zero_le _⟩

private theorem pivotBound (l : List (Fin k)) (nd : l.Nodup) (j : Fin k)
    (f : Fin k → Nat) (w : Fin k → Fin 5) (x : Fin 5)
    (h : ∀ i, i ≠ j → w i ≠ x → 1 ≤ f i) :
    l.length ≤ (l.map f).sum + l.countP (fun i => decide (w i = x)) +
      (if j ∈ l then 1 else 0) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨fresh,nl⟩ := List.nodup_cons.mp nd
    have step := ih nl
    simp only [List.length_cons,List.map_cons,List.sum_cons,List.countP_cons,
      decide_eq_true_eq,List.mem_cons]
    by_cases hj : i = j
    · subst i
      simp only [eq_self,true_or,ite_true]
      rw [ite_eq_right fresh] at step
      omega
    · have ne := Ne.symm hj
      by_cases he : w i = x
      · simp only [ne,false_or,he,ite_true]; omega
      · have := h i hj he
        simp only [ne,false_or,he,ite_false]; omega

/-- Attacking each pair with 00 misses only the symbol 4. A marked
word has at most t copies of 4 before its one overwritten position. -/
theorem force (p : Plan k r) :
    k - (t+1) ≤ loss C left (fun _ => (0,0),fun _ => 0) p := by
  unfold loss cost
  apply Nat.le_trans _ (Nat.le_add_right _ _)
  cases p with
  | core a b =>
    have v : ∀ d, hits (left (plain d)) (0,0) = 1 := by decide +kernel
    have aux (l : List (Fin k)) :
        (l.map (fun i => hits (left (plain (a.1 i))) (0,0))).sum = l.length := by
      induction l with
      | nil => rfl
      | cons i l ih => rw [List.map_cons,List.sum_cons,v,ih,List.length_cons,Nat.add_comm]
    simp only [render,index,aux,List.length_finRange]
    omega
  | extra a b j h =>
    let x : Fin 5 := if b = 0 then 4 else 2
    let f := fun i => hits (left (index C (extra a b j h) i)) (0,0)
    have ok : ∀ d z, z ≠ (if d = 0 then 4 else 2) →
        1 ≤ hits (left (mirror d z)) (0,0) := by decide +kernel
    have e : countDigit (C.pack a) x = t := by
      unfold x
      split
      · exact C.fours a
      · exact C.twos a
    have a1 := pivotBound (List.finRange k) (List.nodup_finRange _) j f (C.pack a) x
      (fun i ne hx => by simpa only [f,index,ne,ite_false] using ok b (C.pack a i) hx)
    unfold countDigit at e
    rw [List.length_finRange,e,ite_eq_left (List.mem_finRange j)] at a1
    exact (show k - (t+1) ≤ ((List.finRange k).map f).sum by omega)

private theorem optimum {P X : Type} (L : X → P → Nat) (x : X)
    (u : Nat) (h : ∀ y, ∃ p, L y p ≤ u) : ∃ a, Sharp L a := by
  classical
  induction u with
  | zero => exact ⟨0,h,x,fun _ => Nat.zero_le _⟩
  | succ u ih =>
    by_cases ok : ∀ y, ∃ p, L y p ≤ u
    · exact ih ok
    · refine ⟨u+1,h,?_⟩
      exact Classical.byContradiction fun no => ok fun y => Classical.byContradiction fun e =>
        no ⟨y,fun p => Nat.lt_of_not_ge (fun hp => e ⟨p,hp⟩)⟩

theorem large : ∃ a, k - (t+1) ≤ a ∧ Sharp (loss C left) a := by
  have localBound : ∀ z : Pair, ∃ d, hits (left (plain d)) z ≤ 1 := by
    rintro ⟨x,y⟩
    revert x y
    decide +kernel
  let x : Event k r := (fun _ => (0,0),fun _ => 0)
  obtain ⟨a,ha⟩ := optimum _ x _ (respond C left 1 localBound)
  obtain ⟨p,hp⟩ := ha.1 x
  exact ⟨a,Nat.le_trans (force C p) hp,ha⟩

open Balanced Roster

private theorem positive (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos _) ih

/-- A capacity test involving just three integers. -/
theorem capacity (fit : 2*t ≤ k) (tags : k*(2*5) ≤ 4^(r+1))
    (room : 4^k * 2^r * fact t * fact t * fact (k-2*t) ≤ fact k * 3^(k-2*t)) :
    Nonempty (Code k r t) := by
  obtain ⟨l,nd,counts,size⟩ := supply k t fit
  rw [← size] at room
  have enough := Nat.le_of_mul_le_mul_right
    (Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_right room (positive _)) (positive _))
    (positive _)
  obtain ⟨f,hf,h⟩ := embed (prod (words (digits 4) k) (words (digits 2) r)) l nd enough
  let e := words (digits 4) (r+1)
  obtain ⟨g,hg,_⟩ := embed (prod (digits k) (prod (digits 2) (digits 5))) e.rows e.unique
    (by rw [e.size]; exact tags)
  exact ⟨⟨f,hf,fun x => (counts _ (h x)).1,fun x => (counts _ (h x)).2,g,hg⟩⟩

/-- The two menus have a common complete roster, injective encodings,
equal labelled counts, equal pair distances and a certified gap. -/
def Separation (k r t b : Nat) : Prop :=
  ∃ (C : Code k r t) (l : List (Plan k r)) (a : Nat),
    l.Nodup ∧ (∀ p, p ∈ l) ∧
    Function.Injective (render C left) ∧ Function.Injective (render C right) ∧
    (∀ y v, tally C l left y v = tally C l right y v) ∧
    (∀ p q, distance (render C left p) (render C left q) =
      distance (render C right p) (render C right q)) ∧
    Sharp (loss C left) a ∧ Sharp (loss C right) 0 ∧ b ≤ a

theorem separation (fit : 2*t ≤ k) (tags : k*(2*5) ≤ 4^(r+1))
    (room : 4^k * 2^r * fact t * fact t * fact (k-2*t) ≤ fact k * 3^(k-2*t)) :
    Separation k r t (k-(t+1)) := by
  obtain ⟨D⟩ := capacity fit tags room
  obtain ⟨l,nd,all⟩ := finitePlans D
  obtain ⟨a,lower,sharp⟩ := large D
  exact ⟨D,l,a,nd,all,(distinctBoth D).1,(distinctBoth D).2,
    frequencies D l nd all,distances D,sharp,zero D,lower⟩

set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/-- Four symbols, 2,007 sites. The difference exceeds 47 percent. -/
theorem above47 : Separation 1000 6 54 945 ∧ 47*(2*1000+(6+1)) < 100*945 := by
  exact ⟨separation (k := 1000) (r := 6) (t := 54)
    (by decide) (by decide) (by decide +kernel), by decide⟩

/-- A larger finite instance, still using the same two five-entry tables. -/
theorem above474 : Separation 10000 8 513 9486 ∧ 474*(2*10000+(8+1)) < 1000*9486 := by
  exact ⟨separation (k := 10000) (r := 8) (t := 513)
    (by decide) (by decide) (by decide +kernel), by decide⟩

end Warning.Matched
