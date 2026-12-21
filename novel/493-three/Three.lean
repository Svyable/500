import Init

/-! Exact three-by-three online matching with uniform random arrival.
Rows are neighborhoods. A deterministic policy sees exactly the prefix.
A randomized algorithm can fix its coins before any observations. -/
namespace Three

inductive Row where
  | r0 | r1 | r2 | r3 | r4 | r5 | r6 | r7
  deriving DecidableEq
open Row

def mask : Row → Nat
  | r0 => 0 | r1 => 1 | r2 => 2 | r3 => 3
  | r4 => 4 | r5 => 5 | r6 => 6 | r7 => 7

def rows := [r0,r1,r2,r3,r4,r5,r6,r7]

inductive Act where
  | pass | a | b | c
open Act

def bit : Act → Nat
  | pass => 0 | a => 1 | b => 2 | c => 4

abbrev Triple (α : Type) := α × α × α
abbrev Graph := Triple Row

def orders {α} (g : Triple α) : List (Triple α) :=
  let (x,y,z) := g
  [(x,y,z),(x,z,y),(y,x,z),(y,z,x),(z,x,y),(z,y,x)]

def total {α : Type} (xs : List α) (f : α → Nat) : Nat :=
  (xs.map f).sum

def best (f : Act → Nat) := max (max (f pass) (f a)) (max (f b) (f c))

theorem le_best (f : Act → Nat) (i : Act) : f i ≤ best f := by
  unfold best
  cases i
  · exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  · exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
  · exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  · exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)

-- An unavailable choice has the same effect as passing.
def pick (x : Row) (free : Nat) (i : Act) := mask x &&& free &&& bit i
def gain (v : Nat) := if v = 0 then 0 else 1

def score (g : Graph) (i j k : Act) : Nat :=
  let u := pick g.1 7 i
  let v := pick g.2.1 (7 ^^^ u) j
  let w := pick g.2.2 (7 ^^^ u ^^^ v) k
  gain u + gain v + gain w

-- All assignments are available to the offline optimum.
def opt (g : Graph) := best fun i => best fun j => best (score g i j)

structure Policy where
  first : Row → Act
  second : Row → Row → Act
  last : Graph → Act

def play (p : Policy) (g : Graph) :=
  score g (p.first g.1) (p.second g.1 g.2.1) (p.last g)

def payoff (p : Policy) (g : Graph) := total (orders g) (play p)

-- A single random priority order is reused. At time two, try fresh labels first.
def choose (q : Triple Act) (s : Nat) : Act :=
  if s &&& bit q.1 != 0 then q.1
  else if s &&& bit q.2.1 != 0 then q.2.1
  else if s &&& bit q.2.2 != 0 then q.2.2
  else pass

def fresh (q : Triple Act) : Policy :=
  let first := fun x => choose q (mask x)
  let rest := fun x => 7 ^^^ pick x 7 (first x)
  let second := fun x y =>
    let newBits := mask y &&& (7 ^^^ mask x)
    choose q (if newBits = 0 then mask y &&& rest x else newBits)
  ⟨first, second, fun (x,y,z) =>
    choose q (mask z &&& (rest x ^^^ pick y (rest x) (second x y)))⟩

def lottery := (orders (a,b,c)).map fresh

-- Payoffs in units of 1/36 of a match.
def target : Nat → Nat
  | 1 => 36
  | 2 => 63
  | n => 30 * n

def good (x y z : Row) : Bool :=
  decide (target (opt (x,y,z)) ≤ total lottery (fun p => payoff p (x,y,z)))

set_option maxHeartbeats 0
set_option maxRecDepth 4096

theorem checked (x y : Row) : rows.all (good x y) = true := by
  cases x <;> cases y <;> decide +kernel

theorem member (x : Row) : x ∈ rows := by cases x <;> simp [rows]

theorem guarantee (g : Graph) : target (opt g) ≤
    total lottery (fun p => payoff p g) := by
  obtain ⟨x,y,z⟩ := g
  have h := List.all_eq_true.mp (checked x y) z (member z)
  unfold good at h
  exact of_decide_eq_true h

theorem lower (g : Graph) : 5 * lottery.length * opt g ≤
    total lottery (fun p => payoff p g) := by
  refine Nat.le_trans ?_ (guarantee g)
  change 30 * opt g ≤ target (opt g)
  generalize opt g = n
  match n with
  | 0 | 1 | 2 => decide
  | n+3 => exact Nat.le_refl _

#print axioms lower
theorem mono {α} (xs : List α) {f g : α → Nat}
    (h : ∀ x ∈ xs, f x ≤ g x) : total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact Nat.add_le_add (h x (by simp)) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem plus {α} (xs : List α) (f g : α → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    omega

theorem swap {α β} (xs : List α) (ys : List β) (f : α → β → Nat) :
    total xs (fun x => total ys (f x)) =
    total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    change 0 = total ys (fun _ => 0)
    induction ys with
    | nil => rfl
    | cons y ys ih => exact (congrArg (0 + ·) ih)
  | cons x xs ih =>
    change total ys (f x) + total xs (fun z => total ys (f z)) = total ys (fun y => f x y + total xs (fun z => f z y))
    rw [plus, ih]

def slice (ws : List Graph) (obs : Graph → Row) (x : Row) :=
  ws.filter fun g => decide (obs g = x)

theorem group (ws : List Graph) (obs : Graph → Row) (f : Graph → Nat) :
    total ws f = total rows (fun x => total (slice ws obs x) f) := by
  have h (x : Row) : total (slice ws obs x) f =
      total ws (fun g => if obs g = x then f g else 0) := by
    induction ws with
    | nil => rfl
    | cons g gs ih =>
      unfold slice total at *
      by_cases he : obs g = x <;> simp [he, ih]
  simp only [h]
  rw [swap rows ws (fun x g => if obs g = x then f g else 0)]
  unfold total
  apply congrArg List.sum
  apply List.map_congr_left
  intro g _
  cases obs g <;> simp [rows]

def afterFirst (ws : List Graph) (i : Act) :=
  total rows fun y => best fun j =>
    total (slice ws (fun g => g.2.1) y) fun g => best (score g i j)

def cap (ws : List Graph) :=
  total rows fun x => best (afterFirst (slice ws Prod.fst x))

-- Maximize only after combining worlds sharing the same visible prefix.
theorem hidden (p : Policy) (ws : List Graph) : total ws (play p) ≤ cap ws := by
  rw [group ws Prod.fst]
  apply mono
  intro x _
  apply Nat.le_trans _ (le_best _ (p.first x))
  rw [group _ (fun g => g.2.1)]
  apply mono
  intro y _
  apply Nat.le_trans _ (le_best _ (p.second x y))
  apply mono
  intro g hg
  obtain ⟨h1,h2⟩ := List.mem_filter.mp hg
  have hx : g.1 = x := of_decide_eq_true (List.mem_filter.mp h1).2
  have hy : g.2.1 = y := of_decide_eq_true h2
  unfold play
  rw [hx,hy]
  exact le_best _ _

-- The six labelings of a singleton inside a pair inside the full set.
def hard : List Graph :=
  [(r1,r3,r7),(r2,r3,r7),(r1,r5,r7),(r4,r5,r7),(r2,r6,r7),(r4,r6,r7)]

theorem perfect (g : Graph) (hg : g ∈ hard) : opt g = 3 := by
  simp only [hard, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem appendSum (xs ys : List Nat) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.cons_append, List.sum_cons, ih, Nat.add_assoc]

theorem from_cap (gs : List Graph) (p : Policy) :
    total gs (payoff p) ≤ cap (gs.flatMap orders) := by
  have h := hidden p (gs.flatMap orders)
  have e (xs : List Graph) : total (xs.flatMap orders) (play p) = total xs (payoff p) := by
    induction xs with
    | nil => rfl
    | cons g gs ih =>
      simp only [total, List.flatMap_cons, List.map_append, appendSum,
        List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      rfl
  rwa [e] at h

theorem upper (p : Policy) : total hard (payoff p) ≤ 90 :=
  Nat.le_trans (from_cap hard p) (by decide +kernel)

inductive Size where
  | one | two | three

def count : Size → Nat
  | .one => 1 | .two => 2 | .three => 3

-- Six equally weighted adversarial graphs for each possible positive optimum.
def prior : Size → List Graph
  | .one => [(r0,r0,r1),(r0,r0,r2),(r0,r0,r4),(r0,r0,r3),(r0,r0,r5),(r0,r0,r6)]
  | .two => [(r0,r1,r3),(r0,r2,r3),(r0,r1,r5),(r0,r4,r5),(r0,r2,r6),(r0,r4,r6)]
  | .three => hard

theorem supported (s : Size) : (prior s).length = 6 ∧
    ∀ g ∈ prior s, opt g = count s := by
  cases s <;> refine ⟨rfl, ?_⟩
  all_goals
    intro g hg
    simp only [prior, hard, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem ceiling (s : Size) (p : Policy) :
    total (prior s) (payoff p) ≤ target (count s) := by
  refine Nat.le_trans (from_cap (prior s) p) ?_
  cases s <;> decide +kernel

/-- A single policy attains all three conditional optima. For each class the
six-point distribution gives the matching upper bound on every deterministic
table. Both sides count matches over 36 equally weighted outcomes. -/
theorem simultaneous :
    (lottery.length = 6 ∧ ∀ g, target (opt g) ≤ total lottery (fun p => payoff p g)) ∧
    ∀ s, ((prior s).length = 6 ∧ ∀ g ∈ prior s, opt g = count s) ∧
         ∀ p, total (prior s) (payoff p) ≤ target (count s) :=
  ⟨⟨rfl, guarantee⟩, fun s => ⟨supported s, ceiling s⟩⟩

#print axioms upper
#print axioms simultaneous
/-- Every uniform seed list, allowing repetitions, has a fixed hard graph.
Both sides are summed over all six arrival orders before comparison. -/
theorem adversary (ps : List Policy) :
    ∃ g ∈ hard, opt g = 3 ∧
      total ps (fun p => payoff p g) ≤ 5 * ps.length * opt g := by
  have h : total ps (fun p => total hard (payoff p)) ≤ ps.length * 90 := by
    induction ps with
    | nil => exact Nat.zero_le _
    | cons p ps ih =>
      rw [List.length_cons, Nat.succ_mul, Nat.add_comm _ 90]
      exact Nat.add_le_add (upper p) ih
  rw [swap ps hard payoff] at h
  by_cases ex : ∃ g ∈ hard, opt g = 3 ∧
      total ps (fun p => payoff p g) ≤ 5 * ps.length * opt g
  · exact ex
  exfalso
  have worse (g : Graph) (hg : g ∈ hard) :
      15 * ps.length + 1 ≤ total ps (fun p => payoff p g) := by
    have ho := perfect g hg
    have hn := Nat.lt_of_not_ge (fun le => ex ⟨g, hg, ho, le⟩)
    rw [ho] at hn
    omega
  have bound := Nat.le_trans (mono hard worse) h
  simp only [hard, total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at bound
  omega

/-- Exact primal and dual strategies for the finite competitive ratio. -/
theorem five_sixths :
    (lottery.length = 6 ∧ ∀ g, 5 * lottery.length * opt g ≤
      total lottery (fun p => payoff p g)) ∧
    (∀ ps : List Policy, ∃ g ∈ hard, opt g = 3 ∧
      total ps (fun p => payoff p g) ≤ 5 * ps.length * opt g) :=
  ⟨⟨rfl, lower⟩, adversary⟩

-- For arbitrary coin laws, comparison of expectations is enough.
-- Only two properties are needed. Strict improvement cannot reverse
-- pointwise domination, and strict inequalities add.
theorem arbitrary_law (better : (Policy → Nat) → (Policy → Nat) → Prop)
    (dom : ∀ f g, (∀ p, f p ≤ g p) → ¬ better f g)
    (add : ∀ f g u v, better f g → better u v →
       better (fun p => f p + u p) (fun p => g p + v p)) :
    ∃ g ∈ hard, opt g = 3 ∧ ¬ better (fun p => payoff p g) (fun _ => 5 * opt g) := by
  by_cases ex : ∃ g ∈ hard, opt g = 3 ∧
      ¬ better (fun p => payoff p g) (fun _ => 5 * opt g)
  · exact ex
  exfalso
  have win (g : Graph) (hg : g ∈ hard) :
      better (fun p => payoff p g) (fun _ => 15) := by
    have ho := perfect g hg
    have w : better (fun p => payoff p g) (fun _ => 5 * opt g) :=
      Classical.byContradiction fun h => ex ⟨g, hg, ho, h⟩
    rw [ho] at w
    exact w
  have w1 := win (r1,r3,r7) (by simp [hard])
  have w2 := win (r2,r3,r7) (by simp [hard])
  have w3 := win (r1,r5,r7) (by simp [hard])
  have w4 := win (r4,r5,r7) (by simp [hard])
  have w5 := win (r2,r6,r7) (by simp [hard])
  have w6 := win (r4,r6,r7) (by simp [hard])
  have w := add _ _ _ _ w1 (add _ _ _ _ w2 (add _ _ _ _ w3
    (add _ _ _ _ w4 (add _ _ _ _ w5 w6))))
  exact dom _ _ upper w

#print axioms five_sixths
#print axioms arbitrary_law

end Three
