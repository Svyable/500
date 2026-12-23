import Target
namespace Cross
open List
def scan (A y : Nat) : List Rule → Nat → List Nat → List Nat → List Nat → Bool
| [],_,_,_,_ => true
| (r,s)::rs,p,l,h,w => (if r then h else l).any fun x =>
    w.contains (x + fromRank A y p s) &&
    scan A y rs x (if r then l else l.erase x) (if r then h.erase x else h)
      (w.erase (x + fromRank A y p s))

def check (c : Nat) (rev : Bool) :=
  let A := 4+c/2
  let B := 4+(c+1)/2
  (range' 1 B).any fun y => scan A y (rules c rev) 0
    (range' 1 (A-1)) ((range' 1 B).erase y)
    (((range' 1 (A+B)).erase y).erase (A+y))

theorem spec (c : Nat) (rev : Bool) : check c rev = true ↔ Possible c rev := by
  have aux (A y : Nat) (rs : List Rule) (p : Nat) (l h w : List Nat) :
      scan A y rs p l h w = true ↔ Assign A y rs p l h w := by
    induction rs generalizing p l h w with
    | nil => simp [scan,Assign]
    | cons a rs ih =>
      obtain ⟨r,s⟩ := a
      simp [scan,Assign,any_eq_true,ih]
  simp [Possible,check,any_eq_true,aux]
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
theorem test0false : check 0 false = false := by decide +kernel
theorem test0true : check 0 true = false := by decide +kernel
theorem test1false : check 1 false = false := by decide +kernel
theorem test1true : check 1 true = false := by decide +kernel
theorem test2false : check 2 false = false := by decide +kernel
theorem test2true : check 2 true = false := by decide +kernel
theorem test3false : check 3 false = false := by decide +kernel
theorem test3true : check 3 true = false := by decide +kernel
theorem test4false : check 4 false = false := by decide +kernel
theorem test4true : check 4 true = false := by decide +kernel
theorem test5false : check 5 false = true := by decide +kernel
theorem test5true : check 5 true = true := by decide +kernel
theorem sharp : Threshold := by
  intro c hc rev
  rw [← spec]
  have h : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> cases rev <;>
    simp [test0false, test0true, test1false, test1true, test2false, test2true, test3false, test3true, test4false, test4true, test5false, test5true]
end Cross
