import Difference
set_option autoImplicit false
namespace Difference
variable {X : Type} {L : List X} {E F : X → X → Prop} {x y z : X}
noncomputable section

def Comparable (E : X → X → Prop) (x y : X) := Path E x y ∨ Path E y x

-- A missing arrow incurs two independent witnesses, at x and at y.
theorem deficit_two (all : Covers L) (miss : ¬ Path E x y) :
    2 ≤ deficit L (Path E) x y := by
  have a : loss L (past (Path E) x) (past (Path E) y) ≠ 0 :=
    fun h => miss ((loss_zero all).mp h x .stay)
  have b : loss L (Path E y) (Path E x) ≠ 0 :=
    fun h => miss ((loss_zero all).mp h y .stay)
  unfold deficit
  omega

theorem gap_four (all : Covers L) (miss : ¬ Path E x y) :
    clock L (Path E) y + 4 ≤ clock L (Path E) x + dist L (Path E) x y := by
  rw [exact_gap]
  have := deficit_two all miss
  omega

theorem short_edge (all : Covers L) (h : dist L (Path E) x y < 4) : Comparable E x y := by
  by_cases a : Path E x y
  · exact .inl a
  by_cases b : Path E y x
  · exact .inr b
  have p := deficit_two all a
  have q := deficit_two all b
  unfold dist at h
  omega

-- Edges computable directly from the table. A long tight side can always
-- be traversed through the two consecutive sides instead.
def Link (d : X → X → Nat) (x y : X) :=
  0 < d x y ∧ (d x y < 4 ∨
    (∃ z, 0 < d y z ∧ d x y + d y z = d x z) ∨
    (∃ z, 0 < d x z ∧ d y x + d x z = d y z))

theorem link_comparable (all : Covers L) (h : Link (dist L (Path E)) x y) :
    Comparable E x y := by
  rcases h with ⟨p, s | ⟨z,q,t⟩ | ⟨z,q,t⟩⟩
  · exact short_edge all s
  · have a := between all t
    have b := zero_iff (E := E) (x := x) (y := y) all
    have c := zero_iff (E := E) (x := y) (y := z) all
    unfold Comparable
    grind
  · have a := between all t
    have b := zero_iff (E := E) (x := x) (y := y) all
    have c := zero_iff (E := E) (x := x) (y := z) all
    unfold Comparable
    grind

-- The orientation of a single adjacent comparison determines all the
-- others at the same vertex, also for a fork, via failed triangle equality.
theorem turn_test (all : Covers L) (xy : Comparable E x y) (yz : Comparable E y z)
    (p : 0 < dist L (Path E) x y) (q : 0 < dist L (Path E) y z) :
    dist L (Path E) x y + dist L (Path E) y z = dist L (Path E) x z ↔
      (Path E x y ↔ Path E y z) := by
  have a := zero_iff (E := E) (x := x) (y := y) all
  have b := zero_iff (E := E) (x := y) (y := z) all
  constructor
  · intro t
    have h := between all t
    grind
  · intro h
    rcases xy with e | e
    · have f := h.mp e
      have i := (recover all).mp e
      have j := (recover all).mp f
      have k := (recover all).mp (e.join f)
      omega
    · have f : Path E z y := by unfold Comparable at yz; grind
      have i := (recover all).mp e
      have j := (recover all).mp f
      have k := (recover all).mp (f.join e)
      rw [symmetric L _ x y, symmetric L _ y z, symmetric L _ x z]
      omega

def Shared (L : List X) (E F : X → X → Prop) (x y : X) :=
  0 < dist L (Path E) x y ∧ Comparable E x y ∧ Comparable F x y

def Connected (G : X → X → Prop) := ∀ x y, Path G x y

theorem propagate (all : Covers L) (eq : dist L (Path E) = dist L (Path F))
    (a : Shared L E F x y) (b : Shared L E F y z)
    (h : Path E x y ↔ Path F x y) : (Path E y z ↔ Path F y z) := by
  have i := turn_test all a.2.1 b.2.1 a.1 b.1
  have j := turn_test all a.2.2 b.2.2 (eq ▸ a.1) (eq ▸ b.1)
  rw [eq] at i
  grind

theorem increment (all : Covers L) (eq : dist L (Path E) = dist L (Path F))
    (a : Shared L E F x y) (h : Path E x y ↔ Path F x y) :
    clock L (Path E) x + clock L (Path F) y =
    clock L (Path E) y + clock L (Path F) x := by
  by_cases e : Path E x y
  · have p := (recover all).mp e
    have q := (recover all).mp (h.mp e)
    rw [eq] at p
    omega
  · have p := (recover all).mp (a.2.1.resolve_left e)
    have q := (recover all).mp (a.2.2.resolve_left (mt h.mpr e))
    rw [eq] at p
    omega

-- Integrate the recovered signed increments. No pole or bottom is assumed.
theorem synchronize (all : Covers L) (eq : dist L (Path E) = dist L (Path F))
    (a : Shared L E F x y) (h : Path E x y ↔ Path F x y)
    (walk : Path (Shared L E F) y z) :
    clock L (Path E) y + clock L (Path F) z =
    clock L (Path E) z + clock L (Path F) y := by
  suffices (clock L (Path E) y + clock L (Path F) z =
      clock L (Path E) z + clock L (Path F) y) ∧
      ∃ w, Shared L E F w z ∧ (Path E w z ↔ Path F w z) from this.1
  induction walk with
  | stay => exact ⟨rfl,x,a,h⟩
  | @step u v _ b ih =>
    obtain ⟨t,w,c,r⟩ := ih
    have g := propagate all eq c b r
    have m := increment all eq b g
    exact ⟨by omega,u,b,g⟩

theorem anchored_unique (all : Covers L) (eq : dist L (Path E) = dist L (Path F))
    (conn : Connected (Shared L E F)) (a : Shared L E F x y)
    (h : Path E x y ↔ Path F x y) : Path E = Path F := by
  funext u v
  apply propext
  have i := synchronize all eq a h (conn y u)
  have j := synchronize all eq a h (conn y v)
  rw [recover all, recover all, eq]
  omega

theorem shared_rigidity (all : Covers L) (eq : dist L (Path E) = dist L (Path F))
    (conn : Connected (Shared L E F)) :
    Path E = Path F ∨ Path E = rev (Path F) := by
  by_cases ex : ∃ x y, Shared L E F x y
  · obtain ⟨u,v,a⟩ := ex
    by_cases h : Path E u v ↔ Path F u v
    · exact Or.inl (anchored_unique all eq conn a h)
    have flip : Shared L E (rev F) = Shared L E F := by
      funext i j
      simp only [Shared, Comparable, path_rev, rev, or_comm (a := Path F j i)]
    have eq' : dist L (Path E) = dist L (Path (rev F)) := by
      rw [eq, path_rev]
      funext i j
      exact (reverse_dist _ _ _ _).symm
    right
    rw [← path_rev]
    apply anchored_unique all eq' (flip ▸ conn) (x := u) (y := v) (flip ▸ a)
    rw [path_rev]
    have p := a.1
    rw [eq] at p
    have b := a.2.2
    have c := zero_iff (E := F) (x := u) (y := v) all
    unfold Comparable at b
    unfold rev
    grind
  · left
    funext u v
    have e : u = v := by
      have k := conn u v
      cases k with
      | stay => rfl
      | step _ b => exact False.elim (ex ⟨_,_,b⟩)
    subst v
    exact propext ⟨fun _ => .stay, fun _ => .stay⟩

theorem link_rigidity (all : Covers L) (conn : Connected (Link (dist L (Path E)))) :
    dist L (Path E) = dist L (Path F) ↔ Path E = Path F ∨ Path E = rev (Path F) := by
  constructor
  · intro eq
    apply shared_rigidity all eq
    intro u v
    have p := conn u v
    induction p with
    | stay => exact .stay
    | step _ e ih => exact .step ih ⟨e.1,link_comparable all e,link_comparable all (eq ▸ e)⟩
  · rintro (e|e)
    · rw [e]
    · rw [e]
      funext u v
      exact reverse_dist _ _ _ _
end
end Difference
