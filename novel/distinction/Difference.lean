import Init

/-!
Finite distinctions and oriented reachability. Lean 4.36, Init only.
Finite state spaces use an exhaustive list. A duplicate-free list counts each
state once. General list results also permit positive integer multiplicities.
The clock is combinatorial. No physical entropy law is assumed or proved.
-/
namespace Difference
variable {X V : Type}

-- A transposition preserves bare distinction. Invariance under just these
-- relabelings suffices for the two obstructions below.
open Classical in
noncomputable def swap (a b x : X) := if x = a then b else if x = b then a else x

theorem swap_twice (a b x : X) : swap a b (swap a b x) = x := by
  unfold swap
  grind

theorem swap_distinction (a b x y : X) :
    swap a b x ≠ swap a b y ↔ x ≠ y := by
  have h : Function.Injective (swap a b) := by
    intro u v e
    simpa only [swap_twice] using congrArg (swap a b) e
  exact ⟨fun n e => n (congrArg _ e), fun n e => n (h e)⟩

theorem no_pole (s : X → V) (inv : ∀ a b x, s (swap a b x) = s x)
    (x y : X) : s x = s y := by
  simpa [swap] using inv y x y

theorem uniform_pairs (f : X → X → V)
    (inv : ∀ a b x y, f (swap a b x) (swap a b y) = f x y)
    {x y u v : X} (xy : x ≠ y) (uv : u ≠ v) : f x y = f u v := by
  let z := swap x u y
  have uz : u ≠ z := by
    simpa [z, show swap x u x = u by simp [swap]] using
      (swap_distinction x u x y).2 xy
  calc
    f x y = f u z := by simpa [z, show swap x u x = u by simp [swap]] using (inv x u x y).symm
    _ = f u v := by simpa [swap, uz, uv] using (inv z v u z).symm

-- Reachability for any directed relation, including nondeterministic rules.
inductive Path (E : X → X → Prop) (x : X) : X → Prop where
  | stay : Path E x x
  | step {y z} : Path E x y → E y z → Path E x z

variable {E : X → X → Prop} {x y z : X}

theorem Path.join (h : Path E x y) (k : Path E y z) : Path E x z := by
  induction k with
  | stay => exact h
  | step _ e ih => exact .step ih e

def rev (R : X → X → Prop) (x y : X) := R y x

theorem reverse_path (h : Path E x y) : Path (rev E) y x := by
  induction h with
  | stay => exact .stay
  | step _ e ih => exact Path.join (.step .stay e) ih

theorem path_rev (E : X → X → Prop) : Path (rev E) = rev (Path E) := by
  funext a b
  exact propext ⟨fun h => reverse_path h, fun h => reverse_path (E := E) h⟩

-- Count a predicate and count its one-sided set difference.
open Classical in
noncomputable def count (L : List X) (p : X → Prop) : Nat :=
  (L.map fun u => if p u then 1 else 0).sum

def Covers (L : List X) := ∀ u, u ∈ L
noncomputable def loss (L : List X) (p q : X → Prop) :=
  count L (fun u => p u ∧ ¬ q u)

variable {L : List X} {p q r : X → Prop}

theorem count_le (L : List X) (p : X → Prop) : count L p ≤ L.length := by
  induction L with
  | nil => simp [count]
  | cons u l ih =>
    simp only [count, List.map_cons, List.sum_cons, List.length_cons] at *
    split <;> omega

theorem count_zero (L : List X) (p : X → Prop) :
    count L p = 0 ↔ ∀ u ∈ L, ¬ p u := by
  induction L with
  | nil => simp [count]
  | cons u l ih =>
    by_cases h : p u <;> simp [count, h] at ih ⊢ <;> exact ih

theorem loss_zero (all : Covers L) : loss L p q = 0 ↔ ∀ u, p u → q u := by
  rw [loss, count_zero]
  exact ⟨fun h u hp => Classical.byContradiction (fun hn => h u (all u) ⟨hp, hn⟩),
    fun h u _ bad => bad.2 (h u bad.1)⟩

theorem balance (L : List X) (p q : X → Prop) :
    count L p + loss L q p = count L q + loss L p q := by
  induction L with
  | nil => simp [loss, count]
  | cons u l ih =>
    simp only [loss, count, List.map_cons, List.sum_cons] at *
    by_cases hp : p u <;> by_cases hq : q u <;> simp [hp, hq] <;> omega

theorem loss_triangle (L : List X) (p q r : X → Prop) :
    loss L p r ≤ loss L p q + loss L q r := by
  induction L with
  | nil => simp [loss, count]
  | cons u l ih =>
    simp only [loss, count, List.map_cons, List.sum_cons] at *
    by_cases hp : p u <;> by_cases hq : q u <;> by_cases hr : r u <;>
      simp [hp, hq, hr] <;> omega

noncomputable section
-- R will be reflexive transitive reachability. Using both past and future
-- makes reversal of all arrows a genuine isometry.
def past (R : X → X → Prop) (x : X) := fun u => R u x
def clock (L : List X) (R : X → X → Prop) (x : X) :=
  count L (past R x) + (L.length - count L (R x))
def deficit (L : List X) (R : X → X → Prop) (x y : X) :=
  loss L (past R x) (past R y) + loss L (R y) (R x)
def dist (L : List X) (R : X → X → Prop) (x y : X) :=
  deficit L R x y + deficit L R y x

variable (L : List X) (R : X → X → Prop) (x y z : X)

theorem reverse_dist : dist L (rev R) x y = dist L R x y := by
  change (loss L (R x) (R y) + loss L (past R y) (past R x)) +
    (loss L (R y) (R x) + loss L (past R x) (past R y)) = _
  unfold dist deficit
  omega

theorem reverse_clock : clock L (rev R) x + clock L R x = 2 * L.length := by
  have h := count_le L (R x)
  have k := count_le L (past R x)
  change count L (R x) + (L.length - count L (past R x)) + clock L R x = _
  unfold clock
  omega

theorem symmetric : dist L R x y = dist L R y x := Nat.add_comm _ _

theorem triangle : dist L R x z ≤ dist L R x y + dist L R y z := by
  have a := loss_triangle L (past R x) (past R y) (past R z)
  have b := loss_triangle L (past R z) (past R y) (past R x)
  have c := loss_triangle L (R x) (R y) (R z)
  have d := loss_triangle L (R z) (R y) (R x)
  unfold dist deficit
  omega

theorem exact_gap :
    clock L R x + dist L R x y = clock L R y + 2 * deficit L R x y := by
  have a := balance L (past R x) (past R y)
  have b := balance L (R x) (R y)
  have c := count_le L (R x)
  have d := count_le L (R y)
  unfold clock dist deficit
  omega

variable {L x y z}

theorem deficit_zero (all : Covers L) :
    deficit L (Path E) x y = 0 ↔ Path E x y := by
  rw [deficit, Nat.add_eq_zero_iff, loss_zero all, loss_zero all]
  exact ⟨fun h => h.1 x .stay,
    fun h => ⟨fun _ k => Path.join k h, fun _ k => Path.join h k⟩⟩

theorem recover (all : Covers L) :
    Path E x y ↔ clock L (Path E) x + dist L (Path E) x y = clock L (Path E) y := by
  rw [← deficit_zero all, exact_gap]
  omega

theorem zero_iff (all : Covers L) :
    dist L (Path E) x y = 0 ↔ Path E x y ∧ Path E y x := by
  rw [dist, Nat.add_eq_zero_iff, deficit_zero all, deficit_zero all]

theorem strict_iff (all : Covers L) (h : Path E x y) :
    clock L (Path E) x < clock L (Path E) y ↔ ¬Path E y x := by
  have a := (recover all).mp h
  have b := zero_iff (E := E) (x := x) (y := y) all
  rw [and_iff_right h] at b
  rw [← b]
  omega


theorem count_self (all : Covers L) (h : p x) : 0 < count L p := by
  have nz : count L p ≠ 0 := fun e => (count_zero L p).mp e x (all x) h
  omega

-- The past alone already gives a sharp budget on strict changes.
theorem past_strict (all : Covers L) (h : Path E x y) (k : ¬ Path E y x) :
    count L (past (Path E) x) < count L (past (Path E) y) := by
  have f := (loss_zero (p := past (Path E) x) (q := past (Path E) y) all).2
    (fun _ t => Path.join t h)
  have g : loss L (past (Path E) y) (past (Path E) x) ≠ 0 :=
    fun e => k ((loss_zero all).mp e y .stay)
  have a := balance L (past (Path E) x) (past (Path E) y)
  omega

theorem irreversible_budget (all : Covers L) (a : Nat → X) (n : Nat)
    (steps : ∀ i, i < n → Path E (a i) (a (i+1)) ∧ ¬Path E (a (i+1)) (a i)) :
    n + 1 ≤ L.length := by
  suffices n + 1 ≤ count L (past (Path E) (a n)) from Nat.le_trans this (count_le _ _)
  induction n with
  | zero => exact count_self (x := a 0) all Path.stay
  | succ n ih =>
    have p₀ := ih (fun i hi => steps i (by omega))
    have pair := steps n (by omega)
    have inc := past_strict all pair.1 pair.2
    omega

-- Every edge can increase strictly exactly when no edge has a return path.
-- An edge returning to itself in one step is also forbidden.
def Acyclic (E : X → X → Prop) := ∀ x y, E x y → ¬ Path E y x

theorem no_return (lt : V → V → Prop) (irr : ∀ a, ¬ lt a a)
    (tr : ∀ a b c, lt a b → lt b c → lt a c)
    (s : X → V) (rise : ∀ a b, E a b → lt (s a) (s b)) : Acyclic E := by
  intro a b edge back
  apply irr (s a)
  have propagate : ∀ c, Path E b c → lt (s a) (s c) := by
    intro c h
    induction h with
    | stay => exact rise _ _ edge
    | step _ e ih => exact tr _ _ _ ih (rise _ _ e)
  exact propagate a back

theorem rank_iff (all : Covers L) :
    (∃ s : X → Nat, ∀ a b, E a b → s a < s b) ↔ Acyclic E := by
  constructor
  · rintro ⟨s, h⟩
    exact no_return (· < ·) Nat.lt_irrefl (fun _ _ _ => Nat.lt_trans) s h
  · intro ac
    exact ⟨clock L (Path E), fun a b e =>
      (strict_iff all (.step .stay e)).2 (ac a b e)⟩

-- Even an externally driven, nondeterministic trajectory cannot beat this
-- bound for a single fixed strict order on the values of a state function.
theorem finite_budget (all : Covers L) (lt : V → V → Prop) (irr : ∀ a, ¬ lt a a)
    (tr : ∀ a b c, lt a b → lt b c → lt a c)
    (s : X → V) (a : Nat → X) (n : Nat)
    (rise : ∀ i, i < n → lt (s (a i)) (s (a (i+1)))) : n + 1 ≤ L.length := by
  let F := fun u v => lt (s u) (s v)
  have ac : Acyclic F := no_return lt irr tr s (fun _ _ h => h)
  exact irreversible_budget (E := F) all a n fun i hi =>
    ⟨.step .stay (rise i hi), ac _ _ (rise i hi)⟩

theorem no_perpetual_rise (all : Covers L) (lt : V → V → Prop) (irr : ∀ a, ¬ lt a a)
    (tr : ∀ a b c, lt a b → lt b c → lt a c)
    (s : X → V) (a : Nat → X) : ¬ ∀ i, lt (s (a i)) (s (a (i+1))) := by
  intro rise
  have h := finite_budget all lt irr tr s a L.length (fun i _ => rise i)
  omega

-- A finite counterexample to "an asymmetric edge forces a strict clock".
inductive Cycle : Fin 3 → Fin 3 → Prop where
  | ab : Cycle 0 1
  | bc : Cycle 1 2
  | ca : Cycle 2 0

theorem cycle_example : (∀ a b, Cycle a b → ¬ Cycle b a) ∧ ¬ Acyclic Cycle := by
  constructor
  · intro a b h k
    cases h <;> cases k
  · exact fun ac => ac 0 1 .ab (.step (.step .stay .bc) .ca)

-- If reachability is a partial order with a bottom and a top, the metric
-- itself identifies the unordered pair of poles. Only its orientation is lost.
structure BoundedOrder (E : X → X → Prop) (b t : X) : Prop where
  bot : ∀ u, Path E b u
  top : ∀ u, Path E u t
  anti : ∀ {u v}, Path E u v → Path E v u → u = v

variable {b t : X}

theorem from_bottom (all : Covers L) (bot : ∀ u, Path E b u) :
    Path E x y ↔ dist L (Path E) b x + dist L (Path E) x y = dist L (Path E) b y := by
  have h := (recover all).mp (bot x)
  have k := (recover all).mp (bot y)
  rw [recover all]
  omega

theorem from_top (all : Covers L) (top : ∀ u, Path E u t) :
    Path E x y ↔ dist L (Path E) t y + dist L (Path E) y x = dist L (Path E) t x := by
  have h := (recover all).mp (top x)
  have k := (recover all).mp (top y)
  rw [recover all, symmetric L _ t y, symmetric L _ t x, symmetric L _ y x]
  omega

theorem dist_cons (u : X) (l : List X) :
    dist (u :: l) R x y = dist [u] R x y + dist l R x y := by
  simp only [dist, deficit, loss, count, List.map_cons, List.sum_cons,
    List.map_nil, List.sum_nil]
  omega

theorem coord_bound (u : X) : dist [u] R x y ≤ 2 := by
  simp [dist, deficit, loss, count, past]
  grind

theorem coord_poles (h : BoundedOrder E b t) (u : X) :
    dist [u] (Path E) x y ≤ dist [u] (Path E) b t := by
  have hb := h.bot u
  have ht := h.top u
  have hu : Path E u b ↔ u = b := ⟨fun p => h.anti p hb, by rintro rfl; exact .stay⟩
  have hv : Path E t u ↔ u = t := ⟨fun p => h.anti ht p, by rintro rfl; exact .stay⟩
  by_cases p : u = b
  · subst u
    have hx := h.top x
    have hy := h.top y
    simp [dist, deficit, loss, count, past, h.bot, hv]
    grind
  by_cases q : u = t
  · subst u
    simp [dist, deficit, loss, count, past, h.top, hu, p]
    grind
  have j : dist [u] (Path E) b t = 2 := by
    simp [dist, deficit, loss, count, past, hb, ht, hu, hv, p, q]
  rw [j]
  exact coord_bound _ _

theorem diameter (h : BoundedOrder E b t) :
    dist L (Path E) x y ≤ dist L (Path E) b t := by
  induction L with
  | nil => simp [dist, deficit, loss, count]
  | cons u l ih =>
    rw [dist_cons, dist_cons (x := b) (y := t)]
    exact Nat.add_le_add (coord_poles h u) ih

theorem all_coords (h : BoundedOrder E b t)
    (eq : dist L (Path E) x y = dist L (Path E) b t) :
    ∀ u ∈ L, dist [u] (Path E) x y = dist [u] (Path E) b t := by
  induction L with
  | nil => simp
  | cons v l ih =>
    rw [dist_cons, dist_cons (x := b) (y := t)] at eq
    have p := coord_poles (x := x) (y := y) h v
    have q := diameter (x := x) (y := y) (L := l) h
    intro u hu
    rcases List.mem_cons.mp hu with e | e
    · subst u; omega
    · exact ih (by omega) u e

theorem only_poles (all : Covers L) (h : BoundedOrder E b t)
    (eq : dist L (Path E) x y = dist L (Path E) b t) :
    (x = b ∧ y = t) ∨ (x = t ∧ y = b) := by
  by_cases e : b = t
  · have f : ∀ u, u = b := fun u => h.anti (e ▸ h.top u : Path E u b) (h.bot u)
    exact Or.inl ⟨f _, (f _).trans e⟩
  have p := all_coords h eq b (all b)
  have q := all_coords h eq t (all t)
  have hb : ∀ u, Path E u b ↔ u = b :=
    fun u => ⟨fun v => h.anti v (h.bot u), by rintro rfl; exact .stay⟩
  have ht : ∀ u, Path E t u ↔ u = t :=
    fun u => ⟨fun v => h.anti (h.top u) v, by rintro rfl; exact .stay⟩
  simp [dist, deficit, loss, count, past, h.bot, hb, Ne.symm e] at p
  simp [dist, deficit, loss, count, past, h.top, ht, e] at q
  grind

-- Complete classification on the same labelled states. The relation recovered
-- is reachability. Adding redundant transitive edges cannot be detected.
theorem one_bit {F : X → X → Prop} {c d : X}
    (all : Covers L) (h : BoundedOrder E b t) (k : BoundedOrder F c d) :
    dist L (Path E) = dist L (Path F) ↔
    Path E = Path F ∨ Path E = rev (Path F) := by
  constructor
  · intro eq
    have a := diameter (L := L) (x := c) (y := d) h
    have j := diameter (L := L) (x := b) (y := t) k
    rw [← eq] at j
    rcases only_poles all h (Nat.le_antisymm a j) with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · left
      funext u v
      apply propext
      rw [from_bottom all h.bot, from_bottom all k.bot, eq]
    · right
      funext u v
      apply propext
      unfold rev
      rw [from_bottom all h.bot, from_top all k.top, eq]
  · rintro (a | a)
    · rw [a]
    · rw [a]
      funext u v
      exact reverse_dist _ _ _ _

-- A metric criterion for the existence of the two poles. No prior order
-- bounds are needed. Three distinct states rule out the two-point antichain.
def Spans (d : X → X → Nat) (a b : X) := ∀ u, d a u + d u b = d a b

theorem triangle_coord {u : X}
    (eq : dist L R x u + dist L R u y = dist L R x y) (v : X) (hv : v ∈ L) :
    dist [v] R x u + dist [v] R u y = dist [v] R x y := by
  induction L with
  | nil => simp at hv
  | cons w l ih =>
    rw [dist_cons, dist_cons (x := u) (y := y), dist_cons (x := x) (y := y)] at eq
    have a := triangle [w] R x u y
    have c := triangle l R x u y
    rcases List.mem_cons.mp hv with e | e
    · subst v; omega
    · exact ih (by omega) e

theorem between (all : Covers L) {u : X}
    (eq : dist L (Path E) x u + dist L (Path E) u y = dist L (Path E) x y) :
    (Path E x u ∧ Path E u y) ∨ (Path E y u ∧ Path E u x) ∨
    (Path E u x ∧ Path E x u) ∨ (Path E u y ∧ Path E y u) := by
  have p := triangle_coord _ eq u (all u)
  have s : Path E u u := .stay
  simp [dist, deficit, loss, count, past, s] at p
  grind

theorem oriented (all : Covers L) (span : Spans (dist L (Path E)) x y)
    (anti : ∀ {u v}, Path E u v → Path E v u → u = v)
    (h : Path E x y) : BoundedOrder E x y := by
  have p : ∀ u, Path E x u ∧ Path E u y := by
    intro u
    have a := span u
    have j := (recover all).mp h
    have c := exact_gap L (Path E) x u
    have d := exact_gap L (Path E) u y
    rw [recover all, recover all]
    omega
  exact ⟨fun u => (p u).1, fun u => (p u).2, @anti⟩

theorem detect_poles (all : Covers L)
    (anti : ∀ {u v}, Path E u v → Path E v u → u = v)
    (third : ∃ u, u ≠ x ∧ u ≠ y) :
    Spans (dist L (Path E)) x y ↔ BoundedOrder E x y ∨ BoundedOrder E y x := by
  constructor
  · intro span
    obtain ⟨u, hx, hy⟩ := third
    rcases between all (span u) with p | p | p | p
    · exact Or.inl (oriented all span anti (p.1.join p.2))
    · have s : Spans (dist L (Path E)) y x := by
        intro z
        rw [symmetric L _ y z, symmetric L _ z x, symmetric L _ y x, Nat.add_comm]
        exact span z
      exact Or.inr (oriented all s anti (p.1.join p.2))
    · exact False.elim (hx (anti p.1 p.2))
    · exact False.elim (hy (anti p.1 p.2))
  · rintro (h | h) u
    · exact (from_bottom all h.bot).mp (h.top u)
    · exact (from_top all h.top).mp (h.bot u)

-- A four-point outward star has precisely the same metric as an antichain.
def star (i j : Fin 4) := i = 0 ∨ i = j
def flat (i j : Fin 4) := i = j
def four : List (Fin 4) := [0,1,2,3]

theorem closure_eq (S : X → X → Prop) (refl : ∀ a, S a a)
    (trans : ∀ a b c, S a b → S b c → S a c) : Path S = S := by
  funext i j
  apply propext
  constructor
  · intro h
    induction h with
    | stay => exact refl _
    | step _ e ih => exact trans _ _ _ ih e
  · exact fun e => .step .stay e

theorem four_cases (P : Fin 4 → Prop) :
    (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  rfl

set_option maxHeartbeats 2000000 in
theorem star_collision :
    dist four (Path star) = dist four (Path flat) ∧
    Path star ≠ Path flat ∧ Path star ≠ rev (Path flat) ∧
    (∀ i j, i ≠ j → dist four (Path star) i j = 4) := by
  have a : Path star = star := closure_eq _ (by unfold star; grind) (by unfold star; grind)
  have b : Path flat = flat := closure_eq _ (by unfold flat; grind) (by unfold flat; grind)
  rw [a, b]
  have p : ∀ i j, dist four star i j = dist four flat i j ∧
      (i ≠ j → dist four star i j = 4) := by
    simp only [four_cases]
    simp +decide [dist, deficit, past, loss, count, star, flat, four]
  have u : star 0 1 := .inl rfl
  refine ⟨funext fun i => funext fun j => (p i j).1, ?_, ?_, fun i j => (p i j).2⟩
  · intro e; rw [e] at u; exact (by decide : (0 : Fin 4) ≠ 1) u
  · intro e; rw [e] at u; exact (by decide : (1 : Fin 4) ≠ 0) u

-- Converse construction. Begin with a finite distance table, with no
-- relation supplied. The triangle equality from a chosen basepoint defines
-- a partial order for every metric. Recomputing dist tests representability.
structure IsMetric (d : X → X → Nat) : Prop where
  zero : ∀ x y, d x y = 0 ↔ x = y
  symm : ∀ x y, d x y = d y x
  tri : ∀ x y z, d x z ≤ d x y + d y z

def radial (d : X → X → Nat) (b x y : X) := d b x + d x y = d b y

theorem radial_closed {d : X → X → Nat} (m : IsMetric d) (b : X) :
    Path (radial d b) = radial d b := by
  apply closure_eq
  · intro a
    simp [radial, (m.zero a a).mpr rfl]
  · intro i j k h g
    have a := m.tri i j k
    have c := m.tri b i k
    unfold radial at *
    omega

theorem radial_bounded {d : X → X → Nat} (m : IsMetric d) (span : Spans d b t) :
    BoundedOrder (radial d b) b t := by
  constructor
  · intro u
    rw [radial_closed m]
    simp [radial, (m.zero b b).mpr rfl]
  · intro u
    rw [radial_closed m]
    exact span u
  · intro i j h k
    rw [radial_closed m] at h k
    unfold radial at h k
    apply (m.zero i j).mp
    omega

theorem is_metric (all : Covers L) (anti : ∀ {u v}, Path E u v → Path E v u → u = v) :
    IsMetric (dist L (Path E)) := by
  refine ⟨?_, symmetric _ _, triangle _ _⟩
  intro i j
  rw [zero_iff all]
  exact ⟨fun h => anti h.1 h.2, by rintro rfl; exact ⟨.stay, .stay⟩⟩

theorem recognize (all : Covers L) {d : X → X → Nat} (m : IsMetric d)
    (span : Spans d b t) (third : ∃ u, u ≠ b ∧ u ≠ t) :
    (∃ E : X → X → Prop, (∀ {u v}, Path E u v → Path E v u → u = v) ∧
      dist L (Path E) = d) ↔ dist L (radial d b) = d := by
  constructor
  · rintro ⟨E, anti, rfl⟩
    rcases (detect_poles all anti third).mp span with h | h
    · have eq : Path E = radial (dist L (Path E)) b := by
        funext i j
        exact propext (from_bottom all h.bot)
      exact congrArg (dist L) eq.symm
    · have eq : rev (Path E) = radial (dist L (Path E)) b := by
        funext i j
        exact propext (from_top all h.top)
      rw [← eq]
      funext i j
      exact reverse_dist _ _ _ _
  · intro eq
    refine ⟨radial d b, @(radial_bounded m span).anti, ?_⟩
    rwa [radial_closed m]

end
end Difference

