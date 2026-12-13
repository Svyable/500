import Rigidity
set_option autoImplicit false
namespace Difference
variable {X : Type} {L : List X} {E : X → X → Prop} {x y z : X}

theorem dist_append (R : X → X → Prop) (a b : List X) (u v : X) :
    dist (a ++ b) R u v = dist a R u v + dist b R u v := by
  simp only [dist, deficit, loss, count, List.map_append, List.sum_append]
  omega

theorem extract_point (u : X) (hu : u ∈ L) :
    ∃ l : List X, (∀ v ∈ L, v ≠ u → v ∈ l) ∧
    ∀ (R : X → X → Prop) i j, dist L R i j = dist [u] R i j + dist l R i j := by
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hu
  refine ⟨a ++ b, ?_, ?_⟩
  · simp only [List.mem_append, List.mem_cons]
    grind
  · intro R i j
    rw [dist_append, dist_cons R u b, dist_append]
    omega

theorem local_equal (e : dist L (Path E) x y = 0) (hz : z ∈ L) :
    (Path E z x ↔ Path E z y) ∧ (Path E x z ↔ Path E y z) := by
  obtain ⟨l,_,s⟩ := extract_point z hz
  rw [s] at e
  have p : dist [z] (Path E) x y = 0 := by omega
  simp [dist, deficit, loss, past, count] at p
  grind

-- At distance four, incomparable points exhaust the budget at their own
-- coordinates. Every other coordinate must agree, including that of z.
theorem twins (all : Covers L) (d : dist L (Path E) x y = 4)
    (inc : ¬ Comparable E x y) (zx : z ≠ x) (zy : z ≠ y) :
    dist L (Path E) x z = dist L (Path E) y z := by
  have xy : ¬ Path E x y := fun p => inc (.inl p)
  have yx : ¬ Path E y x := fun p => inc (.inr p)
  have xx : Path E x x := .stay
  have yy : Path E y y := .stay
  have ne : y ≠ x := by intro p; subst y; exact xy xx
  obtain ⟨a,h,s⟩ := extract_point x (all x)
  obtain ⟨b,k,t⟩ := extract_point y (h y (all y) ne)
  have dx : dist [x] (Path E) x y = 2 := by
    simp [dist, deficit, loss, past, count, xy, yx, xx]
  have dy : dist [y] (Path E) x y = 2 := by
    simp [dist, deficit, loss, past, count, xy, yx, yy]
  rw [s,t,dx,dy] at d
  have e : dist b (Path E) x y = 0 := by omega
  obtain ⟨p,q⟩ := local_equal e (k z (h z (all z) zx) zy)
  have eq : dist [x] (Path E) x z + dist [y] (Path E) x z =
      dist [x] (Path E) y z + dist [y] (Path E) y z := by
    simp [dist, deficit, loss, past, count, xy, yx, xx, yy, p, q]
    grind
  have a₁ := triangle b (Path E) x y z
  have a₂ := triangle b (Path E) y x z
  rw [s,t,s (Path E) y z,t (Path E) y z]
  rw [symmetric b _ y x] at a₂
  omega

def Strong (d : X → X → Nat) (x y : X) :=
  Link d x y ∨ (d x y = 4 ∧ ∃ z, z ≠ x ∧ z ≠ y ∧ d x z ≠ d y z)

theorem forced (all : Covers L) (edge : Strong (dist L (Path E)) x y) :
    0 < dist L (Path E) x y ∧ Comparable E x y := by
  rcases edge with h | ⟨d,z,u,v,m⟩
  · exact ⟨h.1,link_comparable all h⟩
  · exact ⟨by omega, Classical.byContradiction (fun hn => m (twins all d hn u v))⟩

theorem strong_rigidity {F : X → X → Prop} (all : Covers L)
    (conn : Connected (Strong (dist L (Path E)))) :
    dist L (Path E) = dist L (Path F) ↔ Path E = Path F ∨ Path E = rev (Path F) := by
  constructor
  · intro eq
    apply shared_rigidity all eq
    intro u v
    have p := conn u v
    induction p with
    | stay => exact .stay
    | step _ e ih =>
      exact .step ih ⟨(forced all e).1,(forced all e).2,(forced (E := F) all (eq ▸ e)).2⟩
  · rintro (e|e)
    · rw [e]
    · rw [e]
      funext u v
      exact reverse_dist _ _ _ _
end Difference
