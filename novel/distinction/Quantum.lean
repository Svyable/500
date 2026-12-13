import Rotation
set_option autoImplicit false
namespace Distinction.Quantum
variable {N : Nat}
-- The k+1 real coordinates use weight 1/k on the final coordinate.
-- These rational amplitudes embed into the real numbers.
def sum {X : Type} (l : List X) (f : X → Rat) := (l.map f).foldr (· + ·) 0

theorem sum_shift {X : Type} (l : List X) (f : X → Rat) (a : Rat) :
    sum l (fun x => f x + a) = sum l f + (l.length:Rat)*a := by
  induction l with
  | nil => simp [sum]; grind
  | cons x l ih =>
    change f x + a + sum l (fun x => f x + a) = f x + sum l f + _ * a
    rw [ih,List.length_cons]
    grind

theorem dot_shift {X : Type} (l : List X) (f g : X → Rat) (a b : Rat) :
    sum l (fun x => (f x+a)*(g x+b)) =
    sum l (fun x => f x*g x) + a*sum l g + b*sum l f + (l.length:Rat)*a*b := by
  induction l with
  | nil => simp [sum]; grind
  | cons x l ih =>
    rw [List.length_cons]
    simp only [sum,List.map_cons,List.foldr_cons] at ih ⊢
    rw [ih]
    grind

variable {k : Nat}
abbrev Vec (k : Nat) := (Fin k → Rat) × Rat
def total (x : Vec k) := sum (List.finRange k) x.1
def inner (x y : Vec k) :=
  sum (List.finRange k) (fun i => x.1 i*y.1 i) + x.2*y.2*(k:Rat)⁻¹
def project (x : Vec k) := (total x,x.2)
def evolve (p : Step N) (x : Vec k) : Vec k :=
  let y := spin p (project x)
  (fun i => x.1 i + (y.1-total x)*(k:Rat)⁻¹, y.2)

theorem evolution (hk : 0 < k) (p : Step N) (x : Vec k) :
    project (evolve p x) = spin p (project x) := by
  have inv := Rat.mul_inv_cancel k (Rat.ne_of_gt (Rat.natCast_pos.mpr hk))
  apply Prod.ext
  · change sum _ (fun i => x.1 i + ((spin p (project x)).1-total x)*(k:Rat)⁻¹) = _
    rw [sum_shift,List.length_finRange]
    unfold total
    grind
  · rfl

theorem isometry (hk : 0 < k) (p : Step N) (x y : Vec k) :
    inner (evolve p x) (evolve p y) = inner x y := by
  have inv := Rat.mul_inv_cancel k (Rat.ne_of_gt (Rat.natCast_pos.mpr hk))
  have a := preserves p (project x) (project y)
  simp only [inner,evolve]
  rw [dot_shift,List.length_finRange]
  simp only [project,total] at a ⊢
  grind

def ket (a : Fin k) : Vec k := (fun i => if i = a then 1 else 0,0)

private theorem pulse {X : Type} [DecidableEq X] (l : List X) (a : X)
    (nodup : l.Nodup) : sum l (fun i => if i = a then 1 else 0) =
      if a ∈ l then 1 else 0 := by
  induction l with
  | nil => simp [sum]
  | cons x l ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nodup
    change (if x = a then (1:Rat) else 0) + sum l _ = _
    rw [ih nd]
    by_cases eq : x = a
    · subst x; simp [fresh]; grind
    · simp [eq,Ne.symm eq]; grind

theorem basis (a b : Fin k) : inner (ket a) (ket b) = if a = b then 1 else 0 := by
  have e : (fun i : Fin k => (ket a).1 i * (ket b).1 i) =
      (fun i => if i = a then (if a = b then (1:Rat) else 0) else 0) := by
    funext i
    by_cases h : i = a
    · subst i; simp [ket]
    · simp [ket,h]
  unfold inner
  rw [e]
  by_cases eq : a = b
  · simp only [eq,ite_true]
    rw [pulse _ b (List.nodup_finRange k)]
    simp [ket,List.mem_finRange]; grind
  · have z (l : List (Fin k)) : sum l (fun _ => 0) = 0 := by
      induction l <;> simp_all [sum] <;> grind
    simp [eq,z,ket]; grind

def state (p : Step N) (a : Fin k) : Nat → Vec k
  | 0 => ket a
  | i+1 => evolve p (state p a i)

theorem readable (p : Step N) (a b : Fin k) (i : Nat) :
    inner (state p a i) (state p b i) = if a = b then 1 else 0 := by
  induction i with
  | zero => exact basis a b
  | succ i ih => rw [state,state,isometry (Nat.zero_lt_of_lt a.isLt),ih]

theorem trajectory (p : Step N) (a : Fin k) (i : Nat) :
    project (state p a i) = phase p i := by
  induction i with
  | zero =>
    simp only [state,phase,project,ket,total]
    rw [pulse _ a (List.nodup_finRange k)]
    simp [List.mem_finRange]
  | succ i ih => rw [state,evolution (Nat.zero_lt_of_lt a.isLt),ih,phase]

def score (x : Vec k) := x.2*x.2*(k:Rat)⁻¹
theorem progress (p : Step N) (a : Fin k) (i : Nat) (hi : i < N) :
    score (state p a i) < score (state p a (i+1)) := by
  have y (n) : (state p a n).2 = (phase p n).2 := congrArg Prod.snd (trajectory p a n)
  simp only [score,y]
  exact Rat.mul_lt_mul_of_pos_right (arbitrary_horizon p i hi)
    (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.zero_lt_of_lt a.isLt)))
end Distinction.Quantum
