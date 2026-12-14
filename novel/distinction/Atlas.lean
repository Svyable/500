import Rigidity
set_option autoImplicit false

/-!
A complete inverse by a single row of directed deficits.
The independent coordinates are a : X → Nat, with a x ≤ d o x.
All formulas use Nat addition, so no subtraction underflow or division by two.
-/
namespace Difference
variable {X : Type} {L : List X} {d : X → X → Nat} {o x y : X}
  {a b : X → Nat} {R : X → X → Prop}

def OrderLaw (R : X → X → Prop) : Prop :=
  (∀ x, R x x) ∧ (∀ x y z, R x y → R y z → R x z) ∧ (∀ x y, R x y → R y x → x = y)

def Realizes (L : List X) (d : X → X → Nat) (R : X → X → Prop) :=
  OrderLaw R ∧ dist L R = d

def decode (d : X → X → Nat) (o : X) (a : X → Nat) (x y : X) :=
  d o x + 2*a y + d x y = d o y + 2*a x

def face (d : X → X → Nat) (o : X) (a : X → Nat) (x y : X) (n : Nat) :=
  d o x + 2*a y + d x y = d o y + 2*a x + 2*n

def Solution (L : List X) (d : X → X → Nat) (o : X) (a : X → Nat) :=
  a o = 0 ∧ ∀ x y, face d o a x y (deficit L (decode d o a) x y)

def reflect (d : X → X → Nat) (o : X) (a : X → Nat) (x : X) := d o x - a x

theorem faces_of_table (o : X) (h : dist L R = d) (x y : X) :
    face d o (deficit L R o) x y (deficit L R x y) := by
  subst d
  have u := exact_gap L R o x
  have v := exact_gap L R o y
  have w := exact_gap L R x y
  unfold face
  omega

theorem decode_row (all : Covers L) (o : X) (h : Realizes L d R) :
    decode d o (deficit L R o) = R := by
  funext x y
  apply propext
  have c := closure_eq R h.1.1 h.1.2.1
  have p := deficit_zero (E := R) (x := x) (y := y) all
  rw [c] at p
  have t := faces_of_table o h.2 x y
  unfold face at t
  unfold decode
  rw [← p]
  omega

theorem row_solution (all : Covers L) (o : X) (h : Realizes L d R) :
    Solution L d o (deficit L R o) := by
  have c := closure_eq R h.1.1 h.1.2.1
  have z := (deficit_zero (E := R) (x := o) (y := o) all).mpr .stay
  rw [c] at z
  refine ⟨z,?_⟩
  rw [decode_row all o h]
  exact faces_of_table o h.2

theorem solution_table (m : IsMetric d) (s : Solution L d o a) :
    dist L (decode d o a) = d := by
  funext u v
  have p := s.2 u v
  have q := s.2 v u
  unfold face at p q
  rw [m.symm v u] at q
  unfold dist
  omega

theorem solution_order (m : IsMetric d) (s : Solution L d o a) :
    OrderLaw (decode d o a) := by
  refine ⟨?_,?_,?_⟩
  · intro u; unfold decode; rw [(m.zero u u).mpr rfl,Nat.add_zero]
  · intro u v w h g
    have p := s.2 u w
    have t := m.tri u v w
    unfold face at p
    unfold decode at *
    omega
  · intro u v h g
    apply (m.zero u v).mp
    unfold decode at *
    omega

theorem solution_realizes (m : IsMetric d) (s : Solution L d o a) :
    Realizes L d (decode d o a) := ⟨solution_order m s, solution_table m s⟩

theorem solution_row (m : IsMetric d) (s : Solution L d o a) :
    deficit L (decode d o a) o = a := by
  funext u
  have p := s.2 o u
  unfold face at p
  rw [s.1,(m.zero o o).mpr rfl] at p
  omega

theorem solution_bound (m : IsMetric d) (s : Solution L d o a) (x : X) :
    a x ≤ d o x := by
  have p := s.2 x o
  unfold face at p
  rw [s.1,(m.zero o o).mpr rfl,m.symm x o] at p
  omega

theorem reverse_row (o : X) (h : dist L R = d) :
    deficit L (rev R) o = reflect d o (deficit L R o) := by
  subst d
  funext u
  unfold reflect dist
  have t : deficit L (rev R) o u = deficit L R u o := Nat.add_comm _ _
  omega

theorem reverse_realizes (h : Realizes L d R) : Realizes L d (rev R) := by
  refine ⟨⟨h.1.1,fun x y z p q => h.1.2.1 z y x q p,
    fun x y p q => h.1.2.2 x y q p⟩,?_⟩
  rw [← h.2]
  funext u v
  exact reverse_dist _ _ _ _

theorem solution_duality (all : Covers L) (m : IsMetric d) (s : Solution L d o a) :
    Solution L d o (reflect d o a) ∧
      decode d o (reflect d o a) = rev (decode d o a) := by
  have h := solution_realizes m s
  have p := reverse_row o h.2
  rw [solution_row m s] at p
  rw [← p]
  exact ⟨row_solution all o (reverse_realizes h),decode_row all o (reverse_realizes h)⟩

theorem classify (all : Covers L) (m : IsMetric d) (o : X) :
    Realizes L d R ↔ ∃ a, Solution L d o a ∧ decode d o a = R := by
  constructor
  · intro h
    exact ⟨_,row_solution all o h,decode_row all o h⟩
  · rintro ⟨a,s,rfl⟩
    exact solution_realizes m s

-- The only possible orbit of size one is the antichain.
theorem self_dual_iff (all : Covers L) (m : IsMetric d) (s : Solution L d o a) :
    reflect d o a = a ↔ ∀ x y, decode d o a x y ↔ x = y := by
  have h := solution_order m s
  have p := (solution_duality all m s).2
  constructor
  · intro e x y
    rw [e] at p
    have q : decode d o a x y ↔ decode d o a y x :=
      iff_of_eq (congrFun (congrFun p x) y)
    exact ⟨fun v => h.2.2 _ _ v (q.mp v), by rintro rfl; exact h.1 _⟩
  · intro f
    have r : rev (decode d o a) = decode d o a := by
      funext x y
      apply propext
      unfold rev
      rw [f,f,eq_comm]
    have q := reverse_row o (solution_table m s)
    rw [r, solution_row m s] at q
    exact q.symm

-- Local pruning rule. The permitted values for an oriented pair of
-- length D are 0, D, and the integers from 2 through D-2.
def Allowed (D i : Nat) := i = 0 ∨ i = D ∨ (2 ≤ i ∧ i + 2 ≤ D)

theorem pair_choices (all : Covers L) (m : IsMetric d) (s : Solution L d o a) (u v : X) :
    ∃ i, Allowed (d u v) i ∧ face d o a u v i := by
  let T := decode d o a
  have h : Realizes L d T := solution_realizes m s
  have c := closure_eq T h.1.1 h.1.2.1
  refine ⟨deficit L T u v,?_,s.2 u v⟩
  have t : d u v = deficit L T u v + deficit L T v u := by rw [← h.2]; rfl
  have gap (x y : X) : deficit L T x y = 0 ∨ 2 ≤ deficit L T x y := by
    rw [← c]
    by_cases q : Path T x y
    · exact Or.inl ((deficit_zero all).mpr q)
    · exact Or.inr (deficit_two all q)
  have p := gap u v
  have q := gap v u
  unfold Allowed
  omega
end Difference
