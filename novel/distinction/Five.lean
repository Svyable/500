import Four
set_option autoImplicit false
namespace Difference
variable {X : Type} {L : List X} {E : X → X → Prop} {x y z w : X}

def Far (d : X → X → Nat) (x y z : X) :=
  d x z + 3 = d y z ∨ d y z + 3 = d x z

def UniqueFar (d : X → X → Nat) (x y : X) :=
  ∃ z, Far d x y z ∧ ∀ w, Far d x y w → w = z

theorem witness (h : dist L (Path E) x y = 1) :
    ∃ z ∈ L, dist [z] (Path E) x y = 1 := by
  induction L with
  | nil => simp [dist,deficit,loss,count] at h
  | cons u l ih =>
    rw [dist_cons] at h
    by_cases p : dist [u] (Path E) x y = 1
    · exact ⟨u,by simp,p⟩
    obtain ⟨v,hv,e⟩ := ih (by omega)
    exact ⟨v,by simp [hv],e⟩

theorem own_coords (xy : ¬ Path E x y) (yx : ¬ Path E y x)
    (p : Path E w x ↔ Path E w y) (q : Path E x w ↔ Path E y w) :
    dist [x] (Path E) x w + dist [y] (Path E) x w =
    dist [x] (Path E) y w + dist [y] (Path E) y w := by
  have xx : Path E x x := .stay
  have yy : Path E y y := .stay
  simp [dist, deficit, loss, past, count, xy, yx, xx, yy, p, q]
  grind

noncomputable def local3 (E : X → X → Prop) (x y z a b : X) :=
  dist [x] (Path E) a b + dist [y] (Path E) a b + dist [z] (Path E) a b

theorem unique_jump (xy : ¬ Path E x y) (yx : ¬ Path E y x)
    (e : dist [z] (Path E) x y = 1) : Far (local3 E x y z) x y z := by
  have xx : Path E x x := .stay
  have yy : Path E y y := .stay
  have zz : Path E z z := .stay
  have a : Path E x z → ¬Path E z y := fun p q => xy (p.join q)
  have b : Path E y z → ¬Path E z x := fun p q => yx (p.join q)
  simp [Far, local3, dist, deficit, loss, past, count, xy, yx, xx, yy, zz] at e ⊢
  by_cases h : Path E x z <;> by_cases i : Path E y z <;>
    by_cases j : Path E z x <;> by_cases k : Path E z y <;>
      simp [h,i,j,k] at e ⊢ <;> grind

theorem five_profile (all : Covers L) (d : dist L (Path E) x y = 5)
    (inc : ¬ Comparable E x y) : UniqueFar (dist L (Path E)) x y := by
  have xy : ¬ Path E x y := fun p => inc (.inl p)
  have yx : ¬ Path E y x := fun p => inc (.inr p)
  have xx : Path E x x := .stay
  have yy : Path E y y := .stay
  have ne : y ≠ x := by intro p; subst y; exact xy xx
  obtain ⟨a,h,s⟩ := extract_point x (all x)
  obtain ⟨b,k,t⟩ := extract_point y (h y (all y) ne)
  have dx : dist [x] (Path E) x y = 2 := by simp [dist, deficit, loss, past, count, xy, yx, xx]
  have dy : dist [y] (Path E) x y = 2 := by simp [dist, deficit, loss, past, count, xy, yx, yy]
  have e : dist b (Path E) x y = 1 := by
    have p := d
    rw [s,t,dx,dy] at p
    omega
  obtain ⟨z,hz,u⟩ := witness e
  obtain ⟨c,hc,v⟩ := extract_point z hz
  rw [v,u] at e
  have zero : dist c (Path E) x y = 0 := by omega
  have same (w : X) : dist c (Path E) x w = dist c (Path E) y w := by
    have i := triangle c (Path E) x y w
    have j := triangle c (Path E) y x w
    rw [symmetric c _ y x] at j
    omega
  have splitD (i j : X) : dist L (Path E) i j = local3 E x y z i j + dist c (Path E) i j := by
    rw [s,t,v]
    unfold local3
    omega
  refine ⟨z,?_,?_⟩
  · have j := unique_jump xy yx u
    unfold Far at *
    rw [splitD x z,splitD y z,same]
    omega
  · intro w hw
    by_cases i : w = x
    · subst w
      have r := (zero_iff (E := E) (x := x) (y := x) all).mpr ⟨xx,xx⟩
      unfold Far at hw
      rw [symmetric L _ y x] at hw
      omega
    by_cases j : w = y
    · subst w
      have r := (zero_iff (E := E) (x := y) (y := y) all).mpr ⟨yy,yy⟩
      unfold Far at hw
      omega
    by_cases l : w = z
    · exact l
    obtain ⟨p,q⟩ := local_equal zero (hc w (k w (h w (all w) i) j) l)
    have own := own_coords xy yx p q
    have m := coord_bound (Path E) (x := x) (y := w) z
    have n := coord_bound (Path E) (x := y) (y := w) z
    unfold Far at hw
    rw [splitD x w,splitD y w,same] at hw
    unfold local3 at hw
    omega

def Extended (d : X → X → Nat) (x y : X) :=
  Strong d x y ∨ (d x y = 5 ∧ ¬UniqueFar d x y)

theorem extended_forced (all : Covers L) (edge : Extended (dist L (Path E)) x y) :
    0 < dist L (Path E) x y ∧ Comparable E x y := by
  rcases edge with h|⟨d,n⟩
  · exact forced all h
  · exact ⟨by omega, Classical.byContradiction (fun m => n (five_profile all d m))⟩

theorem extended_rigidity {F : X → X → Prop} (all : Covers L)
    (conn : Connected (Extended (dist L (Path E)))) :
    dist L (Path E) = dist L (Path F) ↔ Path E = Path F ∨ Path E = rev (Path F) := by
  constructor
  · intro eq
    apply shared_rigidity all eq
    intro u v
    have p := conn u v
    induction p with
    | stay => exact .stay
    | step _ e ih =>
      exact .step ih ⟨(extended_forced all e).1,(extended_forced all e).2,
        (extended_forced (E := F) all (eq ▸ e)).2⟩
  · rintro (e|e)
    · rw [e]
    · rw [e]
      funext u v
      exact reverse_dist _ _ _ _
end Difference
