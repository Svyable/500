import Search
set_option autoImplicit false
namespace Difference
variable {X : Type} {L : List X} {R S : X → X → Prop} {d : X → X → Nat}

-- Adjoin one new, known least state. No new paths between the old states.
def extend (R : X → X → Prop) : Option X → Option X → Prop
  | none, _ => True
  | some _, none => False
  | some x, some y => R x y

def plus (L : List X) := none :: L.map some

theorem plus_covers (all : Covers L) : Covers (plus L) := by
  intro z
  cases z with
  | none => exact List.mem_cons_self
  | some x => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x,all x,rfl⟩)

theorem extend_order (h : OrderLaw R) : OrderLaw (extend R) := by
  refine ⟨?_,?_,?_⟩
  · rintro (_|x)
    · trivial
    · exact h.1 x
  · intro x y z
    cases x <;> cases y <;> cases z <;> simp [extend]
    exact h.2.1 _ _ _
  · intro x y
    cases x <;> cases y <;> simp [extend]
    exact h.2.2 _ _

theorem unchanged (L : List X) (R : X → X → Prop) (x y : X) :
    dist (plus L) (extend R) (some x) (some y) = dist L R x y := by
  have a : dist (L.map some) (extend R) (some x) (some y) = dist L R x y := by
    induction L with
    | nil => rfl
    | cons z t ih =>
      rw [List.map_cons,dist_cons,ih,dist_cons R z t]
      have t : dist [some z] (extend R) (some x) (some y) = dist [z] R x y := rfl
      rw [t]
  rw [plus, dist_cons, a]
  simp [dist,deficit,loss,count,past,extend]

-- The new distances read the clock, including its absolute normalization.
theorem probe_value (L : List X) (R : X → X → Prop) (x : X) :
    dist (plus L) (extend R) none (some x) = 1 + clock L R x := by
  have sum : dist (L.map some) (extend R) none (some x) + count L (R x) =
      L.length + count L (past R x) := by
    induction L with
    | nil => rfl
    | cons z t ih =>
      rw [List.map_cons, dist_cons]
      have step : dist [some z] (extend R) none (some x) =
          count [z] (past R x) + (1 - count [z] (R x)) := by
        by_cases a : R z x <;> by_cases b : R x z <;> simp [dist,deficit,loss,past,count,extend,a,b]
      rw [step]
      simp only [List.map_nil,count,List.map_cons,List.sum_cons,List.sum_nil,List.length_cons] at *
      split <;> split <;> omega
  have t : dist [none] (extend R) none (some x) = 1 := by
    simp [dist,deficit,loss,count,past,extend]
  have q := count_le L (R x)
  rw [plus,dist_cons,t,clock]
  omega

def readProbe (d : X → X → Nat) (h : X → Nat) (x y : X) := h x + d x y = h y

theorem probe_recovers (all : Covers L) (p : Realizes L d R) :
    readProbe d (fun x => dist (plus L) (extend R) none (some x)) = R := by
  funext x y
  apply propext
  have r := recover (E := R) (x := x) (y := y) all
  rw [closure_eq _ p.1.1 p.1.2.1,p.2] at r
  simp only [readProbe,probe_value,r]
  omega

theorem one_probe (all : Covers L) (p : Realizes L d R) (q : Realizes L d S) :
    (∀ x, dist (plus L) (extend R) none (some x) =
      dist (plus L) (extend S) none (some x)) ↔ R = S := by
  constructor
  · intro e
    exact (probe_recovers all p).symm.trans
      ((congrArg (readProbe d) (funext e)).trans (probe_recovers all q))
  · rintro rfl x; rfl

-- An arbitrary unknown common offset in the readings cancels. Integer
-- errors whose pairwise spread is below two preserve the threshold test.
theorem noisy_probe (all : Covers L) (p : Realizes L d R) (h : X → Int)
    (err : X → Int)
    (model : ∀ x, h x = (dist (plus L) (extend R) none (some x) : Int) + err x)
    (spread : ∀ x y, err x - err y < 2) (x y : X) :
    R x y ↔ h x + (d x y : Int) < h y + 2 := by
  have a := model x
  have b := model y
  rw [probe_value] at a b
  have c := spread x y
  have f := spread y x
  have cl := closure_eq R p.1.1 p.1.2.1
  by_cases t : R x y
  · have u := recover (E := R) (x := x) (y := y) all
    rw [cl,p.2] at u
    have z := u.mp t
    exact iff_of_true t (by omega)
  · have u := gap_four (E := R) (x := x) (y := y) all (by rw [cl]; exact t)
    rw [cl,p.2] at u
    exact iff_of_false t (by omega)
end Difference
