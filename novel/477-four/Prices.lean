import Orbit
namespace Four
def X (t i : Nat) : Int := min (18*(i:Int)-5*t) (12*(i:Int)-3*t)
def Y (t i : Nat) : Int := max (3*(t:Int)-9*i) (max (3*(i:Int)-t) (21*(i:Int)-13*t))
private theorem bounds (t i : Nat) :
    X t i ≤ 18*(i:Int)-5*t ∧ X t i ≤ 12*(i:Int)-3*t ∧
    3*(t:Int)-9*i ≤ Y t i ∧ 3*(i:Int)-t ≤ Y t i ∧ 21*(i:Int)-13*t ≤ Y t i := by
  unfold X Y;omega

set_option maxHeartbeats 2000000
theorem tri (t x y z a b c : Nat) (hz : z<x)
    (e : gap x a=y) (d : gap y b=z) (f : gap z c=x) :
    X t x + X t y + X t z ≤ Y t a + Y t b + Y t c := by
  have := bounds t x
  have := bounds t y
  have := bounds t z
  have := bounds t a
  have := bounds t b
  have := bounds t c
  unfold gap at *
  have : c=x+z := by omega
  have p : a=x+y ∨ x=a+y := by omega
  have q : b=y+z ∨ y=b+z := by omega
  rcases p with p|p <;> rcases q with q|q <;> omega

theorem pair (t x y a b : Nat) (l : y<x)
    (e : gap x a=y) (d : gap y b=x) :
    X t x + X t y ≤ Y t a + Y t b := by
  have := bounds t x
  have := bounds t y
  have := bounds t a
  have := bounds t b
  unfold gap at *
  have : b=x+y := by omega
  have p : a=x+y ∨ x=a+y := by omega
  rcases p with p|p <;> omega

private def hinge (k i : Nat) : Int := max ((k:Int)-3*i) 0

private theorem bend (k n : Nat) :
    6 * total (labels n) (hinge k) + 3*(k:Int) ≤ (k:Int)*k + 2 := by
  induction n generalizing k with
  | zero =>
    have : total (labels 0) (hinge k) = 0 := rfl
    by_cases e : k ≤ 2
    · have : k=0 ∨ k=1 ∨ k=2 := by omega
      rcases this with rfl|rfl|rfl <;> decide
    have a := Int.mul_le_mul_of_nonneg_right (show (3:Int) ≤ k by omega)
      (show (0:Int) ≤ k by omega)
    omega
  | succ n ih =>
    have head : total (labels (n+1)) (hinge k) =
        hinge k 1 + total (labels n) (hinge (k-3)) := by
      unfold labels total
      rw [List.range'_succ,List.map_cons,List.sum_cons]
      congr 1
      have shift : List.range' 2 n = (List.range' 1 n).map (·+1) := by
        clear ih
        induction n with
        | zero => rfl
        | succ n hn =>
          rw [List.range'_1_concat,List.range'_1_concat (s:=1),List.map_append,hn]
          simp;omega
      rw [show 1+1=2 by rfl,shift,List.map_map]
      have e : hinge k ∘ (·+1) = hinge (k-3) := by
        funext i
        simp only [Function.comp_apply,hinge];omega
      rw [e]
    rw [head]
    have t := ih (k-3)
    unfold hinge at *
    by_cases b : k < 3
    · have : k=0 ∨ k=1 ∨ k=2 := by omega
      rcases this with rfl|rfl|rfl <;> simp at t ⊢ <;> omega
    have eq : ((k-3:Nat):Int) = (k:Int)-3 := by omega
    rw [eq,Int.sub_mul,Int.mul_sub,Int.mul_sub] at t
    rw [eq]
    omega

private theorem indices (n : Nat) :
    2 * total (labels n) (fun x => (x:Int)) = (n:Int)*n + n := by
  unfold total labels
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_1_concat,List.map_append,List.sum_append]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.natCast_add,
      Int.natCast_one,Int.add_mul,Int.mul_add,Int.one_mul,Int.mul_one]
    omega

private theorem scale (s : List Nat) (a : Int) (f : Price) :
    total s (fun x => a*f x) = a*total s f := by
  unfold total
  induction s <;> simp_all [Int.mul_add]

theorem lower (n : Nat) :
    (n:Int)*n + 9*n ≤ 2*total (labels n) (X n) - 2*total (labels n) (Y n) + 8 := by
  have pt : (fun i => X n i + (9*(i:Int) + (6*hinge n i + 6*hinge (2*n) i))) =
      (fun i => Y n i + 10*(n:Int)) := by
    funext i
    unfold X Y hinge; omega
  have h := congrArg (total (labels n)) pt
  simp only [addSum,scale,constSum] at h
  have len : (labels n).length=n := List.length_range'
  rw [len] at h
  have a := bend n n
  have b := bend (2*n) n
  rw [Int.natCast_mul,show ((2:Nat):Int)=2 by rfl,Int.mul_assoc 2,Int.mul_left_comm (n:Int) 2] at b
  have i : 2 * total (labels n) (Nat.cast : Price) = (n:Int)*n + n := indices n
  omega

/-- Leave one representative at each positive parent. Pay separately
for every other vertex and every weight cycle longer than three. -/
theorem pressure {n : Nat} {u : Seq} (t : Tree n u) (big : 8 < n)
    (free : List Nat)
    (nz : ∀ i ∈ labels n, i ∉ free → u i ≠ 0)
    (thin : ∀ i ∈ labels n, i ∉ free → ∀ j ∈ labels n, j ∉ free → u i = u j → i=j)
    (short : ∀ i ∈ labels n, i ∉ free → brief u i) :
    n + 9 ≤ 18 * free.length := by
  let k := 9*(n:Int)
  let q := fun i => if i ∈ free then k else Y n (u i)
  have y (x) (a : x ∈ labels n) : 0 ≤ Y n x := by unfold Y;omega
  have upper (i) (a : i ∈ labels n) : X n i ≤ k := by
    have := mem.mp a
    unfold k X
    omega
  have low (i) (a : i ∈ labels n) : Y n (u i) ≤ q i := by
    have := t.bound i a
    unfold q k Y
    split <;> omega
  have h : total (labels n) (X n) ≤ total (labels n) q := by
    apply aggregate t
    · intro x a eq
      by_cases f : x ∈ free
      · simpa [q,f] using upper x a
      have := nz x a f
      have := low x a
      have := bounds n x
      have := bounds n (u x)
      unfold w gap at eq
      omega
    · intro x a y b l e d
      have := pair n _ _ _ _ l e d
      have := low x a
      have := low y b
      omega
    · intro x a y b z c _ l _ e d g
      have := tri n _ _ _ _ _ _ l e d g
      have := low x a
      have := low y b
      have := low z c
      omega
    · intro x a e
      have f : x ∈ free := Classical.byContradiction fun m => e (short x a m)
      simpa [q,f] using upper x a
  have pay := budget t free nz thin (Y n) k (by unfold k;omega) y q
    (fun i _ a => by simp [q,a]) (fun i _ a => by simp [q,a])
  unfold k at pay
  have := lower n
  apply Classical.byContradiction
  intro bad
  have l := Int.mul_le_mul_of_nonneg_left
    (show 18*(free.length:Int) ≤ (n:Int)+8 by omega) (show (0:Int) ≤ n by omega)
  rw [Int.mul_add,Int.mul_comm (n:Int) 8,Int.mul_left_comm (n:Int) 18] at l
  rw [Int.mul_assoc] at pay
  omega

theorem pathTail {n : Nat} {u : Seq} (t : Chain n u) (s : Short n u) : n ≤ 27 := by
  by_cases big : 8 < n
  · obtain ⟨a,b,h⟩ := t.root
    have p := pressure t.toTree big [a,b]
      (fun i m f e => f (by simp [h i m e]))
      (fun i m f j l _ => t.thin i m j l (fun e => f (by simp [h i m e])))
      (fun i m _ => s i m)
    simp at p
    omega
  omega
end Four
