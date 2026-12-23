/-!
# Erdős 80: the Edwards / Khadzhiivanov--Nikiforov book bound

Classical formalization (Edwards, unpublished; Khadzhiivanov--Nikiforov
1979; as recorded by Bollobás--Nikiforov, "Books in graphs",
arXiv:math/0405080, Theorem 1 / Corollary 2).  No priority claim.
Erdős 80 growth remains OPEN; this is not a submission-ready resolution.

**Statement.**  For a graph with `n` vertices, `e` edges and booksize
`bk` (every edge in at most `bk` triangles), **if `e > n²/4`** then

  `bk ≥ 2e/n - n/3`,   cross-multiplied:  `6e ≤ n² + 3n·bk`,

and moreover `n < 6·bk` (the `bk > n/6` jump above the bipartite
threshold).  The hypothesis `e > n²/4` is essential and was omitted
from the prose of #421/#423: `K_{7,8}` (`n=15, e=56, bk=0`,
`4e = 224 < 225 = n²`) falsifies the unconditional inequality
(`edwards_unconditional_false` below, kernel `decide`).
Equality holds on the `H_{s,t}` family of #421
(`6e = n² + 3n·bk` there), so the bound is tight at `c_s`, closing
the matching lower bound against #421 for `s ≥ 5` (where `c_s > 1/4`).

**Proof shape** (Bollobás--Nikiforov Theorem 1 counting, in directed
list form; the max-degree neighbourhood step is `neighbourhood_pages_le`
below, and the full closure uses the triangle count, which is the
classical route).  With `S₁ = Σ_{directed edge xy} pages(x,y)`,
`Q = Σ_{directed edge xy} eq(x,y)` where
`eq(x,y) = #{w : G x w ↔ G y w}` (= pages + common non-neighbours),
`U = Σ_{directed edge xy} pages(x,y)·eq(x,y)`, `D = Σ_v d(v)²`:

- `Q + 2D = 2ne + 2S₁`   (`eq + d(x) + d(y) = n + 2·pages`, summed);
- `n·S₁ ≤ 3U`            (pigeonhole: for a triangle `xyz` and any `w`,
  two of `x,y,z` have equal adjacency to `w`);
- `U ≤ bk·Q` and `S₁ ≤ 2·bk·e`   (`pages ≤ bk` on edges);
- Cauchy `4e² ≤ nD`, and `bk > 0` from the #423 counting core
  `Σd² ≤ e(n+bk)` (copied below, same encoding) since `4e > n²`.

Combining gives `6·bk·(D - ne) ≤ (6·bk - n)·S₁`, hence `n < 6·bk`,
then `3D ≤ 2ne + 6·bk·e`, and Cauchy again yields `6e ≤ n² + 3n·bk`.

Encoding reuses #423 (`research/erdos-80-counting/Counting.lean`)
verbatim: adjacency `G : V → V → Prop`, symmetric; `deg`/`pages`
counted over an explicit list `L`; handshaking `2e = Σd` as interface
hypothesis.  Lean core only, no Mathlib; irreflexivity is not needed.
-/

namespace Erdos80Edwards

variable {V : Type} {G : V → V → Prop} [DecidableRel G] {L : List V}

/-- Indicator of a decidable proposition, as a natural. -/
def ind (p : Prop) [Decidable p] : Nat := if p then 1 else 0

/-- Degree of `v` counted over the vertex list `L`. -/
def deg (L : List V) (G : V → V → Prop) [DecidableRel G] (v : V) : Nat :=
  (L.map fun u => ind (G v u)).sum

/-- Pages of the book on `xy`: common neighbours in `L`
(the count of `Erdos600.Page G x y z`, i.e. `G x z ∧ G y z`). -/
def pages (L : List V) (G : V → V → Prop) [DecidableRel G] (x y : V) : Nat :=
  (L.map fun z => ind (G x z ∧ G y z)).sum

/-- Vertices whose adjacency to `x` and to `y` agree:
pages plus common non-neighbours of `x, y`. -/
def eqCount (L : List V) (G : V → V → Prop) [DecidableRel G] (x y : V) : Nat :=
  (L.map fun w => ind (G x w ↔ G y w)).sum

/-- `S₁`: pages summed over directed edges (`= 6·#triangles` in the
usual reading). -/
def pageSum (L : List V) (G : V → V → Prop) [DecidableRel G] : Nat :=
  (L.map fun x => (L.map fun y => ind (G x y) * pages L G x y).sum).sum

/-- `Q`: `eqCount` summed over directed edges. -/
def eqSum (L : List V) (G : V → V → Prop) [DecidableRel G] : Nat :=
  (L.map fun x => (L.map fun y => ind (G x y) * eqCount L G x y).sum).sum

/-- `U`: `pages · eqCount` summed over directed edges. -/
def weightedSum (L : List V) (G : V → V → Prop) [DecidableRel G] : Nat :=
  (L.map fun x =>
    (L.map fun y => ind (G x y) * (pages L G x y * eqCount L G x y)).sum).sum

/-! ## Generic list-sum lemmas (first principles) -/

private theorem sum_map_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons]; omega

private theorem sum_map_congr {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ x ∈ l, f x = g x) : (l.map f).sum = (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h a (by simp), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem sum_map_le {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

private theorem sum_swap {α : Type} (l : List α) (f : α → α → Nat) :
    (l.map fun v => (l.map fun u => f v u).sum).sum
      = (l.map fun u => (l.map fun v => f v u).sum).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, sum_map_add]
    have eta : (t.map (f a)).sum = (t.map fun u => f a u).sum := rfl
    omega

private theorem sum_map_mul_right {α : Type} (l : List α) (f : α → Nat)
    (k : Nat) : (l.map fun x => f x * k).sum = (l.map f).sum * k := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons]; grind

private theorem sum_const_one {α : Type} (l : List α) :
    (l.map fun _ => 1).sum = l.length := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

/-! ## The one-edge estimate `d(x) + d(y) ≤ n + pages(x,y)` -/

/-- **Union bound.** `d(x) + d(y) ≤ n + |N(x) ∩ N(y)|`: pointwise,
`1_{G x z} + 1_{G y z} ≤ 1 + 1_{G x z ∧ G y z}`. -/
theorem deg_add_le (x y : V) :
    deg L G x + deg L G y ≤ L.length + pages L G x y := by
  have hpoint : ∀ z ∈ L, ind (G x z) + ind (G y z)
      ≤ 1 + ind (G x z ∧ G y z) := by
    intro z _
    by_cases hx : G x z <;> by_cases hy : G y z <;> simp [ind, hx, hy]
  calc deg L G x + deg L G y
      = (L.map fun z => ind (G x z) + ind (G y z)).sum := by
        rw [sum_map_add]; rfl
    _ ≤ (L.map fun z => 1 + ind (G x z ∧ G y z)).sum := sum_map_le hpoint
    _ = L.length + pages L G x y := by
        rw [sum_map_add, sum_const_one]; rfl

/-! ## Double counting: `2·Σd² = Σ_{directed edges} (d(source)+d(target))` -/

private theorem ind_congr_symm (sym : ∀ {x y : V}, G x y → G y x) (u v : V) :
    ind (G v u) = ind (G u v) := by
  by_cases h : G v u
  · have h' : G u v := sym h
    simp [ind, h, h']
  · have h' : ¬ G u v := fun h'' => h (sym h'')
    simp [ind, h, h']

/-- **Double-counting identity.** Twice the sum of squared degrees is
the sum over directed edges `v → u` of `d(v) + d(u)`; equivalently
`Σ_v d(v)² = Σ_{undirected edges uv} (d(u) + d(v))`. -/
theorem two_mul_sum_deg_sq (sym : ∀ {x y : V}, G x y → G y x) :
    2 * (L.map fun v => deg L G v * deg L G v).sum
      = (L.map fun v => (L.map fun u =>
          ind (G v u) * (deg L G v + deg L G u)).sum).sum := by
  have hsplit : ∀ v : V, (L.map fun u =>
        ind (G v u) * (deg L G v + deg L G u)).sum
      = (L.map fun u => ind (G v u) * deg L G v).sum
        + (L.map fun u => ind (G v u) * deg L G u).sum := by
    intro v
    rw [← sum_map_add]
    exact sum_map_congr (fun u _ => Nat.mul_add _ _ _)
  have hsource : ∀ v : V, (L.map fun u => ind (G v u) * deg L G v).sum
      = deg L G v * deg L G v := by
    intro v
    rw [sum_map_mul_right]; rfl
  have htarget : (L.map fun v =>
        (L.map fun u => ind (G v u) * deg L G u).sum).sum
      = (L.map fun v => deg L G v * deg L G v).sum := by
    rw [sum_swap]
    apply sum_map_congr
    intro u _
    have hdeg : (L.map fun v => ind (G v u)).sum = deg L G u :=
      sum_map_congr (fun v _ => ind_congr_symm (G := G) sym u v)
    calc (L.map fun v => ind (G v u) * deg L G u).sum
        = (L.map fun v => ind (G v u)).sum * deg L G u :=
          sum_map_mul_right L _ _
      _ = deg L G u * deg L G u := by rw [hdeg]
  calc 2 * (L.map fun v => deg L G v * deg L G v).sum
      = (L.map fun v => deg L G v * deg L G v).sum
        + (L.map fun v => deg L G v * deg L G v).sum := by omega
    _ = (L.map fun v => deg L G v * deg L G v).sum
        + (L.map fun v =>
            (L.map fun u => ind (G v u) * deg L G u).sum).sum := by
        rw [htarget]
    _ = (L.map fun v => (L.map fun u =>
          ind (G v u) * (deg L G v + deg L G u)).sum).sum := by
        rw [← sum_map_add]
        apply sum_map_congr
        intro v _
        rw [hsplit v, hsource v]

/-! ## The counting core and its corollary -/

/-- **Counting core, directed form.** If every edge has at most `bk`
pages, then `2·Σ_v d(v)² ≤ (Σ_v d(v))·(n + bk)`. -/
theorem counting_core_directed (sym : ∀ {x y : V}, G x y → G y x)
    {bk : Nat} (hbk : ∀ x y : V, G x y → pages L G x y ≤ bk) :
    2 * (L.map fun v => deg L G v * deg L G v).sum
      ≤ (L.map fun v => deg L G v).sum * (L.length + bk) := by
  rw [two_mul_sum_deg_sq (L := L) (G := G) sym]
  have hpoint : ∀ v ∈ L, ∀ u ∈ L,
      ind (G v u) * (deg L G v + deg L G u)
        ≤ ind (G v u) * (L.length + bk) := by
    intro v _ u _
    by_cases h : G v u
    · have h1 := deg_add_le (L := L) (G := G) v u
      have h2 := hbk v u h
      have hind : ind (G v u) = 1 := by simp [ind, h]
      rw [hind]; simp only [Nat.one_mul]; omega
    · have hind : ind (G v u) = 0 := by simp [ind, h]
      rw [hind]; simp
  calc (L.map fun v => (L.map fun u =>
          ind (G v u) * (deg L G v + deg L G u)).sum).sum
      ≤ (L.map fun v => (L.map fun u =>
          ind (G v u) * (L.length + bk)).sum).sum :=
        sum_map_le (fun v hv => sum_map_le (hpoint v hv))
    _ = (L.map fun v => deg L G v).sum * (L.length + bk) := by
        rw [← sum_map_mul_right]
        apply sum_map_congr
        intro v _
        rw [sum_map_mul_right]; rfl

/-- **Counting core.** With `2e = Σ_v d(v)` (handshaking, supplied as
the interface hypothesis `he`) and every edge in at most `bk`
triangles: `Σ_v d(v)² ≤ e·(n + bk)`. -/
theorem counting_core (sym : ∀ {x y : V}, G x y → G y x)
    {bk e : Nat} (hbk : ∀ x y : V, G x y → pages L G x y ≤ bk)
    (he : 2 * e = (L.map fun v => deg L G v).sum) :
    (L.map fun v => deg L G v * deg L G v).sum ≤ e * (L.length + bk) := by
  have hdir := counting_core_directed (L := L) (G := G) sym hbk
  rw [← he] at hdir
  have hmul : (2 * e) * (L.length + bk) = 2 * (e * (L.length + bk)) := by grind
  omega

private theorem two_mul_le (a b : Nat) : 2 * a * b ≤ a * a + b * b := by
  rcases Nat.le_total a b with h | h
  · obtain ⟨k, rfl⟩ := Nat.le.dest h; grind
  · obtain ⟨k, rfl⟩ := Nat.le.dest h; grind

private theorem cauchy_step {s q n x : Nat} (h : s * s ≤ n * q) (hn : 0 < n) :
    (s + x) * (s + x) ≤ (n + 1) * (q + x * x) := by
  have key : 2 * s * x ≤ q + n * (x * x) := by
    refine Nat.le_of_mul_le_mul_left (c := n) ?_ hn
    have h1 := two_mul_le s (n * x)
    grind
  grind

/-- **Cauchy.** `(Σ f)² ≤ n·Σ f²` over a list of length `n`. -/
theorem cauchy {α : Type} (l : List α) (f : α → Nat) :
    (l.map f).sum * (l.map f).sum
      ≤ l.length * (l.map fun x => f x * f x).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    by_cases ht : t.length = 0
    · cases t with
      | nil => simp
      | cons b t' => simp at ht
    · have hn : 0 < t.length := Nat.pos_of_ne_zero ht
      have hstep := cauchy_step ih hn (x := f a)
      grind

/-! ## Additional generic list-sum lemmas -/

private theorem sum_map_mul_left {α : Type} (l : List α) (k : Nat)
    (f : α → Nat) : (l.map fun x => k * f x).sum = k * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; grind

private theorem sum_const {α : Type} (l : List α) (k : Nat) :
    (l.map fun _ => k).sum = l.length * k := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; grind

private theorem ind_mul {p q : Prop} [Decidable p] [Decidable q] :
    ind p * ind q = ind (p ∧ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [ind, hp, hq]

/-- Product of two list sums as a double sum. -/
private theorem mul_sum_sum {α : Type} (l : List α) (a b : α → Nat) :
    (l.map a).sum * (l.map b).sum
      = (l.map fun z => (l.map fun w => a z * b w).sum).sum := by
  rw [← sum_map_mul_right]
  apply sum_map_congr
  intro z _
  rw [← sum_map_mul_left]

/-- Cyclic permutation of a triple list sum. -/
private theorem sum_cyclic1 {α : Type} (l : List α) (f : α → α → α → Nat) :
    (l.map fun x => (l.map fun y => (l.map fun z => f y z x).sum).sum).sum
      = (l.map fun x => (l.map fun y => (l.map fun z => f x y z).sum).sum).sum := by
  calc (l.map fun x => (l.map fun y => (l.map fun z => f y z x).sum).sum).sum
      = (l.map fun y => (l.map fun x => (l.map fun z => f y z x).sum).sum).sum :=
        sum_swap l (fun x y => (l.map fun z => f y z x).sum)
    _ = (l.map fun y => (l.map fun z => (l.map fun x => f y z x).sum).sum).sum :=
        sum_map_congr (fun y _ => sum_swap l (fun x z => f y z x))
    _ = (l.map fun x => (l.map fun y => (l.map fun z => f x y z).sum).sum).sum := rfl

private theorem sum_cyclic2 {α : Type} (l : List α) (f : α → α → α → Nat) :
    (l.map fun x => (l.map fun y => (l.map fun z => f z x y).sum).sum).sum
      = (l.map fun x => (l.map fun y => (l.map fun z => f x y z).sum).sum).sum := by
  calc (l.map fun x => (l.map fun y => (l.map fun z => f z x y).sum).sum).sum
      = (l.map fun x => (l.map fun y => (l.map fun z => f y z x).sum).sum).sum :=
        sum_cyclic1 l (fun a b c => f b c a)
    _ = (l.map fun x => (l.map fun y => (l.map fun z => f x y z).sum).sum).sum :=
        sum_cyclic1 l f

/-! ## Max-degree neighbourhood counting -/

/-- **Neighbourhood page count.** The pages of books on edges at `v`,
summed over neighbours `u` of `v`, count directed triangles through
`v` (twice the edges inside `N(v)` in the usual reading). -/
theorem neighbourhood_pages_eq (v : V) :
    (L.map fun u => ind (G v u) * pages L G v u).sum
      = (L.map fun u =>
          (L.map fun z => ind (G v u ∧ G v z ∧ G u z)).sum).sum := by
  apply sum_map_congr
  intro u _
  show ind (G v u) * (L.map fun z => ind (G v z ∧ G u z)).sum = _
  rw [← sum_map_mul_left]
  apply sum_map_congr
  intro z _
  rw [ind_mul]

/-- **Max-degree neighbourhood step.** For every vertex `v` (in
particular a maximum-degree vertex, `Δ = deg L G v`), the books on
edges at `v` have total page count at most `Δ · bk`: each neighbour
contributes `pages(v,u) ≤ bk`.  This is the neighbourhood count named
as the next flip in #423; the full Edwards closure below uses the
classical triangle count over all edges, which is strictly stronger
(averaging over `N(v)` alone loses the books not incident to `v`). -/
theorem neighbourhood_pages_le {bk : Nat}
    (hbk : ∀ x y : V, G x y → pages L G x y ≤ bk) (v : V) :
    (L.map fun u => ind (G v u) * pages L G v u).sum ≤ deg L G v * bk := by
  calc (L.map fun u => ind (G v u) * pages L G v u).sum
      ≤ (L.map fun u => ind (G v u) * bk).sum := by
        apply sum_map_le
        intro u _
        by_cases h : G v u
        · have hind : ind (G v u) = 1 := by simp [ind, h]
          rw [hind]; simp only [Nat.one_mul]; exact hbk v u h
        · have hind : ind (G v u) = 0 := by simp [ind, h]
          rw [hind]; simp
    _ = deg L G v * bk := sum_map_mul_right L _ bk

/-! ## The three directed sums -/

/-- `S₁ ≤ 2·bk·e`: pages on directed edges, each at most `bk`. -/
theorem pageSum_le {bk e : Nat}
    (hbk : ∀ x y : V, G x y → pages L G x y ≤ bk)
    (he : 2 * e = (L.map fun v => deg L G v).sum) :
    pageSum L G ≤ 2 * bk * e := by
  have hrow : ∀ x : V,
      (L.map fun y => ind (G x y) * pages L G x y).sum ≤ deg L G x * bk :=
    fun x => neighbourhood_pages_le (L := L) (G := G) hbk x
  calc pageSum L G
      ≤ (L.map fun x => deg L G x * bk).sum := sum_map_le (fun x _ => hrow x)
    _ = (L.map fun v => deg L G v).sum * bk := sum_map_mul_right L _ bk
    _ = 2 * bk * e := by rw [← he]; grind

/-- Pointwise identity behind `Q`: agreeing vertices plus the two
degrees equal `n` plus twice the pages. -/
theorem eqCount_add_deg (x y : V) :
    eqCount L G x y + deg L G x + deg L G y
      = L.length + 2 * pages L G x y := by
  have hpoint : ∀ w ∈ L, ind (G x w ↔ G y w) + ind (G x w) + ind (G y w)
      = 1 + 2 * ind (G x w ∧ G y w) := by
    intro w _
    by_cases hx : G x w <;> by_cases hy : G y w <;> simp [ind, hx, hy]
  calc eqCount L G x y + deg L G x + deg L G y
      = (L.map fun w =>
          ind (G x w ↔ G y w) + ind (G x w) + ind (G y w)).sum := by
        rw [sum_map_add, sum_map_add]; rfl
    _ = (L.map fun w => 1 + 2 * ind (G x w ∧ G y w)).sum :=
        sum_map_congr hpoint
    _ = L.length + 2 * pages L G x y := by
        rw [sum_map_add, sum_const_one, sum_map_mul_left]; rfl

/-- **`Q` identity.** `Q + 2·Σd² = 2ne + 2S₁`. -/
theorem eqSum_add_two_mul_deg_sq (sym : ∀ {x y : V}, G x y → G y x)
    {e : Nat} (he : 2 * e = (L.map fun v => deg L G v).sum) :
    eqSum L G + 2 * (L.map fun v => deg L G v * deg L G v).sum
      = 2 * L.length * e + 2 * pageSum L G := by
  have hpoint : ∀ x ∈ L, ∀ y ∈ L,
      ind (G x y) * (eqCount L G x y + (deg L G x + deg L G y))
        = ind (G x y) * L.length + 2 * (ind (G x y) * pages L G x y) := by
    intro x _ y _
    have h := eqCount_add_deg (L := L) (G := G) x y
    have h' : eqCount L G x y + (deg L G x + deg L G y)
        = L.length + 2 * pages L G x y := by omega
    rw [h']; grind
  have hsum : (L.map fun x => (L.map fun y =>
        ind (G x y) * (eqCount L G x y + (deg L G x + deg L G y))).sum).sum
      = (L.map fun x => (L.map fun y =>
          ind (G x y) * L.length + 2 * (ind (G x y) * pages L G x y)).sum).sum :=
    sum_map_congr (fun x hx => sum_map_congr (hpoint x hx))
  have hleft : (L.map fun x => (L.map fun y =>
        ind (G x y) * (eqCount L G x y + (deg L G x + deg L G y))).sum).sum
      = eqSum L G + 2 * (L.map fun v => deg L G v * deg L G v).sum := by
    have hsplit : ∀ x : V, (L.map fun y =>
          ind (G x y) * (eqCount L G x y + (deg L G x + deg L G y))).sum
        = (L.map fun y => ind (G x y) * eqCount L G x y).sum
          + (L.map fun y => ind (G x y) * (deg L G x + deg L G y)).sum := by
      intro x
      rw [← sum_map_add]
      exact sum_map_congr (fun y _ => Nat.mul_add _ _ _)
    calc (L.map fun x => (L.map fun y =>
            ind (G x y) * (eqCount L G x y + (deg L G x + deg L G y))).sum).sum
        = (L.map fun x =>
            (L.map fun y => ind (G x y) * eqCount L G x y).sum
            + (L.map fun y =>
                ind (G x y) * (deg L G x + deg L G y)).sum).sum :=
          sum_map_congr (fun x _ => hsplit x)
      _ = eqSum L G + (L.map fun x => (L.map fun y =>
              ind (G x y) * (deg L G x + deg L G y)).sum).sum := by
          rw [sum_map_add]; rfl
      _ = eqSum L G + 2 * (L.map fun v => deg L G v * deg L G v).sum := by
          rw [two_mul_sum_deg_sq (L := L) (G := G) sym]
  have hright : (L.map fun x => (L.map fun y =>
        ind (G x y) * L.length + 2 * (ind (G x y) * pages L G x y)).sum).sum
      = 2 * L.length * e + 2 * pageSum L G := by
    have hsplit : ∀ x : V, (L.map fun y =>
          ind (G x y) * L.length + 2 * (ind (G x y) * pages L G x y)).sum
        = deg L G x * L.length
          + 2 * (L.map fun y => ind (G x y) * pages L G x y).sum := by
      intro x
      rw [sum_map_add, sum_map_mul_right, ← sum_map_mul_left]; rfl
    calc (L.map fun x => (L.map fun y =>
            ind (G x y) * L.length + 2 * (ind (G x y) * pages L G x y)).sum).sum
        = (L.map fun x => deg L G x * L.length
            + 2 * (L.map fun y => ind (G x y) * pages L G x y).sum).sum :=
          sum_map_congr (fun x _ => hsplit x)
      _ = (L.map fun x => deg L G x * L.length).sum
            + 2 * pageSum L G := by
          rw [sum_map_add, sum_map_mul_left]; rfl
      _ = 2 * L.length * e + 2 * pageSum L G := by
          rw [sum_map_mul_right, ← he]; grind
  rw [hleft] at hsum
  rw [hright] at hsum
  exact hsum

/-- `U ≤ bk·Q`: `pages ≤ bk` on every directed edge. -/
theorem weightedSum_le {bk : Nat}
    (hbk : ∀ x y : V, G x y → pages L G x y ≤ bk) :
    weightedSum L G ≤ bk * eqSum L G := by
  calc weightedSum L G
      ≤ (L.map fun x =>
          (L.map fun y => bk * (ind (G x y) * eqCount L G x y)).sum).sum := by
        apply sum_map_le
        intro x _
        apply sum_map_le
        intro y _
        by_cases h : G x y
        · have hind : ind (G x y) = 1 := by simp [ind, h]
          rw [hind]
          simp only [Nat.one_mul]
          exact Nat.mul_le_mul_right _ (hbk x y h)
        · have hind : ind (G x y) = 0 := by simp [ind, h]
          rw [hind]; simp
    _ = (L.map fun x =>
          bk * (L.map fun y => ind (G x y) * eqCount L G x y).sum).sum :=
        sum_map_congr (fun x _ => sum_map_mul_left L bk _)
    _ = bk * eqSum L G := sum_map_mul_left L bk _

/-! ## The pigeonhole count `n·S₁ ≤ 3U` -/

/-- Quadruple list sum, `w` outermost. -/
private def quadSum (L : List V) (f : V → V → V → V → Nat) : Nat :=
  (L.map fun w => (L.map fun x => (L.map fun y =>
    (L.map fun z => f w x y z).sum).sum).sum).sum

private theorem triple_add {α : Type} (l : List α) (f g : α → α → α → Nat) :
    (l.map fun x => (l.map fun y =>
        (l.map fun z => f x y z + g x y z).sum).sum).sum
      = (l.map fun x => (l.map fun y => (l.map fun z => f x y z).sum).sum).sum
        + (l.map fun x => (l.map fun y =>
            (l.map fun z => g x y z).sum).sum).sum := by
  calc (l.map fun x => (l.map fun y =>
          (l.map fun z => f x y z + g x y z).sum).sum).sum
      = (l.map fun x => (l.map fun y =>
            (l.map fun z => f x y z).sum
            + (l.map fun z => g x y z).sum).sum).sum :=
        sum_map_congr (fun x _ => sum_map_congr (fun y _ => sum_map_add l _ _))
    _ = (l.map fun x =>
            (l.map fun y => (l.map fun z => f x y z).sum).sum
            + (l.map fun y => (l.map fun z => g x y z).sum).sum).sum :=
        sum_map_congr (fun x _ => sum_map_add l _ _)
    _ = (l.map fun x => (l.map fun y => (l.map fun z => f x y z).sum).sum).sum
          + (l.map fun x => (l.map fun y =>
              (l.map fun z => g x y z).sum).sum).sum :=
        sum_map_add l _ _

private theorem quadSum_add (f g : V → V → V → V → Nat) :
    quadSum L (fun w x y z => f w x y z + g w x y z)
      = quadSum L f + quadSum L g := by
  calc quadSum L (fun w x y z => f w x y z + g w x y z)
      = (L.map fun w =>
            (L.map fun x => (L.map fun y =>
              (L.map fun z => f w x y z).sum).sum).sum
            + (L.map fun x => (L.map fun y =>
              (L.map fun z => g w x y z).sum).sum).sum).sum :=
        sum_map_congr (fun w _ => triple_add L (f w) (g w))
    _ = quadSum L f + quadSum L g := sum_map_add L _ _

private theorem quadSum_le {f g : V → V → V → V → Nat}
    (h : ∀ w ∈ L, ∀ x ∈ L, ∀ y ∈ L, ∀ z ∈ L, f w x y z ≤ g w x y z) :
    quadSum L f ≤ quadSum L g :=
  sum_map_le (fun w hw => sum_map_le (fun x hx =>
    sum_map_le (fun y hy => sum_map_le (h w hw x hx y hy))))

private theorem quadSum_cyclic1 (f : V → V → V → V → Nat) :
    quadSum L (fun w x y z => f w y z x) = quadSum L f :=
  sum_map_congr (fun w _ => sum_cyclic1 L (f w))

private theorem quadSum_cyclic2 (f : V → V → V → V → Nat) :
    quadSum L (fun w x y z => f w z x y) = quadSum L f :=
  sum_map_congr (fun w _ => sum_cyclic2 L (f w))

/-- `U` as a quadruple count: directed edge, page, agreeing vertex. -/
theorem weightedSum_eq_quad :
    weightedSum L G = quadSum L (fun w x y z =>
      ind (G x y ∧ G x z ∧ G y z ∧ (G x w ↔ G y w))) := by
  have hrow : ∀ x y : V,
      ind (G x y) * (pages L G x y * eqCount L G x y)
        = (L.map fun z => (L.map fun w =>
            ind (G x y ∧ G x z ∧ G y z ∧ (G x w ↔ G y w))).sum).sum := by
    intro x y
    have hprod : pages L G x y * eqCount L G x y
        = (L.map fun z => (L.map fun w =>
            ind (G x z ∧ G y z) * ind (G x w ↔ G y w)).sum).sum :=
      mul_sum_sum L _ _
    rw [hprod, ← sum_map_mul_left]
    apply sum_map_congr
    intro z _
    rw [← sum_map_mul_left]
    apply sum_map_congr
    intro w _
    by_cases h1 : G x y <;> by_cases h2 : G x z <;> by_cases h3 : G y z <;>
      by_cases h4 : (G x w ↔ G y w) <;> simp [ind, h1, h2, h3, h4]
  calc weightedSum L G
      = (L.map fun x => (L.map fun y => (L.map fun z => (L.map fun w =>
          ind (G x y ∧ G x z ∧ G y z ∧ (G x w ↔ G y w))).sum).sum).sum).sum :=
        sum_map_congr (fun x _ => sum_map_congr (fun y _ => hrow x y))
    _ = (L.map fun x => (L.map fun y => (L.map fun w => (L.map fun z =>
          ind (G x y ∧ G x z ∧ G y z ∧ (G x w ↔ G y w))).sum).sum).sum).sum :=
        sum_map_congr (fun x _ => sum_map_congr (fun y _ => sum_swap L _))
    _ = (L.map fun x => (L.map fun w => (L.map fun y => (L.map fun z =>
          ind (G x y ∧ G x z ∧ G y z ∧ (G x w ↔ G y w))).sum).sum).sum).sum :=
        sum_map_congr (fun x _ => sum_swap L _)
    _ = quadSum L (fun w x y z =>
          ind (G x y ∧ G x z ∧ G y z ∧ (G x w ↔ G y w))) :=
        sum_swap L _

/-- `n·S₁` as a quadruple count: ordered triangle, arbitrary vertex. -/
theorem length_mul_pageSum_eq_quad :
    L.length * pageSum L G
      = quadSum L (fun _ x y z => ind (G x y ∧ G x z ∧ G y z)) := by
  have htri : pageSum L G
      = (L.map fun x => (L.map fun y =>
          (L.map fun z => ind (G x y ∧ G x z ∧ G y z)).sum).sum).sum := by
    apply sum_map_congr
    intro x _
    apply sum_map_congr
    intro y _
    show ind (G x y) * (L.map fun z => ind (G x z ∧ G y z)).sum = _
    rw [← sum_map_mul_left]
    exact sum_map_congr (fun z _ => ind_mul)
  calc L.length * pageSum L G
      = (L.map fun _ => pageSum L G).sum := (sum_const L _).symm
    _ = quadSum L (fun _ x y z => ind (G x y ∧ G x z ∧ G y z)) :=
        sum_map_congr (fun _ _ => htri)

/-- **Pigeonhole count.** `n·S₁ ≤ 3U`: for each ordered triangle
`xyz` and vertex `w`, at least one of the three edges has `w` as an
agreeing vertex (two of the three adjacency bits `G x w, G y w, G z w`
coincide).  This is the directed form of Bollobás--Nikiforov (5). -/
theorem length_mul_pageSum_le (sym : ∀ {x y : V}, G x y → G y x) :
    L.length * pageSum L G ≤ 3 * weightedSum L G := by
  rw [length_mul_pageSum_eq_quad, weightedSum_eq_quad]
  calc quadSum L (fun _ x y z => ind (G x y ∧ G x z ∧ G y z))
      ≤ quadSum L (fun w x y z =>
          ind (G x y ∧ G x z ∧ G y z ∧ (G x w ↔ G y w))
          + ind (G y z ∧ G y x ∧ G z x ∧ (G y w ↔ G z w))
          + ind (G z x ∧ G z y ∧ G x y ∧ (G z w ↔ G x w))) := by
        apply quadSum_le
        intro w _ x _ y _ z _
        by_cases htri : G x y ∧ G x z ∧ G y z
        · by_cases hx : G x w <;> by_cases hy : G y w <;> by_cases hz : G z w <;>
            simp [ind, htri,
              sym htri.1, sym htri.2.1, sym htri.2.2, hx, hy, hz]
        · have hind : ind (G x y ∧ G x z ∧ G y z) = 0 := by simp [ind, htri]
          rw [hind]; exact Nat.zero_le _
    _ = quadSum L (fun w x y z =>
            ind (G x y ∧ G x z ∧ G y z ∧ (G x w ↔ G y w)))
          + quadSum L (fun w x y z =>
            ind (G x y ∧ G x z ∧ G y z ∧ (G x w ↔ G y w)))
          + quadSum L (fun w x y z =>
            ind (G x y ∧ G x z ∧ G y z ∧ (G x w ↔ G y w))) := by
        rw [quadSum_add, quadSum_add,
          quadSum_cyclic1 (f := fun w x y z =>
            ind (G x y ∧ G x z ∧ G y z ∧ (G x w ↔ G y w))),
          quadSum_cyclic2 (f := fun w x y z =>
            ind (G x y ∧ G x z ∧ G y z ∧ (G x w ↔ G y w)))]
    _ = 3 * quadSum L (fun w x y z =>
          ind (G x y ∧ G x z ∧ G y z ∧ (G x w ↔ G y w))) := by grind

/-! ## Edwards bound: algebra and assembly -/

private theorem aux1 (n bk k S : Nat) (hk : n + k = 6 * bk) :
    n * S + k * S = 6 * (bk * S) := by grind

private theorem aux2 (n bk k e : Nat) (hk : n + k = 6 * bk) :
    k * (2 * bk * e) + 2 * (n * (bk * e)) = 12 * (bk * (bk * e)) := by grind

/-- The arithmetic core of Corollary 2 of Bollobás--Nikiforov:
from `nS₁ ≤ 3U`, `U ≤ bk·Q`, `Q + 2D = 2ne + 2S₁`, `S₁ ≤ 2·bk·e`,
Cauchy `4e² ≤ nD`, `n² < 4e` and `bk > 0`, conclude Edwards
`6e ≤ n² + 3n·bk` and the jump `n < 6·bk`. -/
private theorem edwards_algebra (n e bk S Q U D : Nat)
    (h1 : n * S ≤ 3 * U) (h2 : U ≤ bk * Q)
    (h3 : Q + 2 * D = 2 * n * e + 2 * S)
    (h4 : S ≤ 2 * bk * e)
    (h5 : (2 * e) * (2 * e) ≤ n * D)
    (h6 : n * n < 4 * e) (hb : 0 < bk) :
    6 * e ≤ n * n + 3 * n * bk ∧ n < 6 * bk := by
  have he : 0 < e := by omega
  have hn : 0 < n := by
    by_cases h : n = 0
    · subst h
      have hpos : 0 < (2 * e) * (2 * e) := Nat.mul_pos (by omega) (by omega)
      omega
    · omega
  have hD : n * e < D := by
    have h7 : n * (n * e) < n * D := by
      calc n * (n * e) = e * (n * n) := by grind
        _ < e * (4 * e) := (Nat.mul_lt_mul_left he).mpr h6
        _ = (2 * e) * (2 * e) := by grind
        _ ≤ n * D := h5
    exact Nat.lt_of_mul_lt_mul_left h7
  have hI : n * S + 6 * (bk * D) ≤ 6 * (bk * (n * e)) + 6 * (bk * S) := by
    have hmul : 3 * bk * (Q + 2 * D) = 3 * bk * (2 * n * e + 2 * S) := by
      rw [h3]
    have e1 : 3 * bk * (Q + 2 * D) = 3 * (bk * Q) + 6 * (bk * D) := by grind
    have e2 : 3 * bk * (2 * n * e + 2 * S)
        = 6 * (bk * (n * e)) + 6 * (bk * S) := by grind
    omega
  have h6bk : n < 6 * bk := by
    by_cases h : 6 * bk ≤ n
    · have h9 : 6 * (bk * S) ≤ n * S := by
        have h9' := Nat.mul_le_mul_right S h
        grind
      have h10 : bk * D ≤ bk * (n * e) := by omega
      have h11 : D ≤ n * e := Nat.le_of_mul_le_mul_left h10 hb
      omega
    · omega
  refine ⟨?_, h6bk⟩
  obtain ⟨k, hk⟩ := Nat.le.dest (Nat.le_of_lt h6bk)
  have hkey : k * S ≤ k * (2 * bk * e) := Nat.mul_le_mul_left k h4
  have h3D : 3 * D ≤ 2 * n * e + 6 * bk * e := by
    have h12 : bk * (3 * D) ≤ bk * (2 * n * e + 6 * bk * e) := by
      have hexp := aux1 n bk k S hk
      have hexp2 := aux2 n bk k e hk
      have e3 : bk * (3 * D) = 3 * (bk * D) := by grind
      have e4 : bk * (2 * n * e + 6 * bk * e)
          = 2 * (bk * (n * e)) + 6 * (bk * (bk * e)) := by grind
      have e5 : bk * (n * e) = n * (bk * e) := by grind
      omega
    exact Nat.le_of_mul_le_mul_left h12 hb
  have hfin : e * (6 * e) ≤ e * (n * n + 3 * n * bk) := by
    have h13 : n * (3 * D) ≤ n * (2 * n * e + 6 * bk * e) :=
      Nat.mul_le_mul_left n h3D
    have e6 : n * (3 * D) = 3 * (n * D) := by grind
    have e7 : n * (2 * n * e + 6 * bk * e)
        = 2 * (e * (n * n)) + 6 * (e * (n * bk)) := by grind
    have e8 : e * (6 * e) = 6 * (e * e) := by grind
    have e9 : e * (n * n + 3 * n * bk)
        = e * (n * n) + 3 * (e * (n * bk)) := by grind
    have e10 : (2 * e) * (2 * e) = 4 * (e * e) := by grind
    omega
  exact Nat.le_of_mul_le_mul_left hfin he

/-- Above the bipartite threshold the booksize is positive: from the
#423 counting core `Σd² ≤ e(n + bk)` plus Cauchy. -/
theorem bk_pos_of_gt_quarter (sym : ∀ {x y : V}, G x y → G y x)
    {bk e : Nat} (hbk : ∀ x y : V, G x y → pages L G x y ≤ bk)
    (he : 2 * e = (L.map fun v => deg L G v).sum)
    (hhyp : L.length * L.length < 4 * e) : 0 < bk := by
  by_cases hb : bk = 0
  · subst hb
    have hepos : 0 < e := by omega
    have hcore := counting_core (L := L) (G := G) sym hbk he
    have hcau := cauchy L (fun v => deg L G v)
    rw [← he] at hcau
    have hDle : (L.map fun v => deg L G v * deg L G v).sum
        ≤ e * L.length := by
      have : e * (L.length + 0) = e * L.length := by grind
      omega
    have hle : e * (4 * e) ≤ e * (L.length * L.length) := by
      calc e * (4 * e) = (2 * e) * (2 * e) := by grind
        _ ≤ L.length * (L.map fun v => deg L G v * deg L G v).sum := hcau
        _ ≤ L.length * (e * L.length) := Nat.mul_le_mul_left _ hDle
        _ = e * (L.length * L.length) := by grind
    have h4 : 4 * e ≤ L.length * L.length :=
      Nat.le_of_mul_le_mul_left hle hepos
    omega
  · omega

private theorem edwards_aux (sym : ∀ {x y : V}, G x y → G y x)
    {bk e : Nat} (hbk : ∀ x y : V, G x y → pages L G x y ≤ bk)
    (he : 2 * e = (L.map fun v => deg L G v).sum)
    (hhyp : L.length * L.length < 4 * e) :
    6 * e ≤ L.length * L.length + 3 * L.length * bk
      ∧ L.length < 6 * bk := by
  have hcau := cauchy L (fun v => deg L G v)
  rw [← he] at hcau
  exact edwards_algebra L.length e bk (pageSum L G) (eqSum L G)
    (weightedSum L G) (L.map fun v => deg L G v * deg L G v).sum
    (length_mul_pageSum_le (L := L) (G := G) sym)
    (weightedSum_le (L := L) (G := G) hbk)
    (eqSum_add_two_mul_deg_sq (L := L) (G := G) sym he)
    (pageSum_le (L := L) (G := G) hbk he)
    hcau hhyp
    (bk_pos_of_gt_quarter (L := L) (G := G) sym hbk he hhyp)

/-- **Edwards / Khadzhiivanov--Nikiforov bound** (Bollobás--Nikiforov,
"Books in graphs", Corollary 2; classical formalization, no priority
claim).  If `e > n²/4` (cross-multiplied hypothesis
`L.length * L.length < 4 * e`) and every edge lies in at most `bk`
triangles, then `bk ≥ 2e/n - n/3`, cross-multiplied as
`6e ≤ n² + 3n·bk`.  Tight on `H_{s,t}` (#421) for `s ≥ 5`, where
equality holds; Erdős 80 growth remains OPEN. -/
theorem edwards (sym : ∀ {x y : V}, G x y → G y x)
    {bk e : Nat} (hbk : ∀ x y : V, G x y → pages L G x y ≤ bk)
    (he : 2 * e = (L.map fun v => deg L G v).sum)
    (hhyp : L.length * L.length < 4 * e) :
    6 * e ≤ L.length * L.length + 3 * L.length * bk :=
  (edwards_aux (L := L) (G := G) sym hbk he hhyp).1

/-- **The jump above the bipartite threshold:** `e > n²/4` forces
`bk > n/6` (Edwards' theorem as conjectured by Erdős). -/
theorem edwards_six_mul_bk_gt (sym : ∀ {x y : V}, G x y → G y x)
    {bk e : Nat} (hbk : ∀ x y : V, G x y → pages L G x y ≤ bk)
    (he : 2 * e = (L.map fun v => deg L G v).sum)
    (hhyp : L.length * L.length < 4 * e) :
    L.length < 6 * bk :=
  (edwards_aux (L := L) (G := G) sym hbk he hhyp).2

/-! ## The hypothesis is essential: `K_{7,8}` falsifier -/

/-- Complete bipartite graph `K_{7,8}` on `Fin 15`. -/
def completeBipartite78 (x y : Fin 15) : Prop := (x.val < 7) ≠ (y.val < 7)

instance : DecidableRel completeBipartite78 := fun x y => by
  unfold completeBipartite78; infer_instance

/-- **FALSIFIER (unconditional Edwards is false).** Without the
hypothesis `e > n²/4`, the bound `6e ≤ n² + 3n·bk` fails:
`K_{7,8}` has `n = 15, e = 56, bk = 0` and `4e = 224 < 225 = n²`,
yet `6e = 336 > 225`.  (Kernel `decide`.)
This corrects the hypothesis-free prose in #421/#423. -/
theorem edwards_unconditional_false :
    ¬ ∀ (V : Type) (G : V → V → Prop) [DecidableRel G] (L : List V)
        (bk e : Nat),
        (∀ x y : V, G x y → pages L G x y ≤ bk) →
        2 * e = (L.map fun v => deg L G v).sum →
        6 * e ≤ L.length * L.length + 3 * L.length * bk := by
  intro h
  have hle := h (Fin 15) completeBipartite78 (List.finRange 15) 0 56
    (by decide) (by decide)
  simp [List.length_finRange] at hle


/-! ## Stability identity and equality structure

Exact deficit accounting for the proof above.  With slacks
`A = 3U - nS₁` (triangle-agreement excess), `B = bk·Q - U`,
`C = 2·bk·e - S₁` (page deficit), `P = nD - 4e²` (Cauchy slack,
half the degree variance), `k = 6·bk - n` and Edwards deficit
`Δ = n² + 3n·bk - 6e`, the identity
`4·bk·e·Δ = 6·bk·P + n·(A + 3B + kC)` holds; under `e > n²/4` every
slack is nonnegative, so equality `Δ = 0` forces `A = C = P = 0`:
the graph is regular, every edge has exactly `bk` pages, and every
vertex is adjacent to exactly one or two vertices of every triangle
(never all three, never none).  Equality is attained by `H_{s,t}`
(`s ≥ 5`, #421) and by the complete 3-partite `K_{t,t,t}` (`c = 1/3`;
`K_{2,2,2}` below), so an `H_{s,t}`-only classification is false.
Full classification of equality graphs remains OPEN. -/

/-- Squared difference of naturals (one truncated term is zero). -/
def sqDiff (a b : Nat) : Nat := (a - b) * (a - b) + (b - a) * (b - a)

/-- Degree variance, unnormalised: `Σ_{x,y} (d(x) - d(y))²`. -/
def degreeVariance (L : List V) (G : V → V → Prop) [DecidableRel G] : Nat :=
  (L.map fun x => (L.map fun y => sqDiff (deg L G x) (deg L G y)).sum).sum

/-- Page deficit: `Σ_{directed edge xy} (bk - pages(x,y))`. -/
def pageDeficitSum (L : List V) (G : V → V → Prop) [DecidableRel G]
    (bk : Nat) : Nat :=
  (L.map fun x =>
    (L.map fun y => ind (G x y) * (bk - pages L G x y)).sum).sum

/-- Triangle-agreement excess `A = 3U - nS₁` as a quadruple count:
for each ordered triangle `xyz` and vertex `w`, the number of the
three edges whose endpoints agree on adjacency to `w`, minus one
(always `0` or `2`, since the agreement count is `1` or `3`). -/
def triangleExcess (L : List V) (G : V → V → Prop) [DecidableRel G] : Nat :=
  quadSum L (fun w x y z =>
    ind (G x y ∧ G x z ∧ G y z)
      * ((ind (G x w ↔ G y w) + ind (G y w ↔ G z w)
          + ind (G z w ↔ G x w)) - 1))

private theorem sum_eq_zero_of_mem {α : Type} {l : List α} {f : α → Nat}
    (h : (l.map f).sum = 0) {x : α} (hx : x ∈ l) : f x = 0 := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons] at h
    cases List.mem_cons.mp hx with
    | inl he => subst he; omega
    | inr hm => exact ih (by omega) hm

private theorem quadSum_congr {f g : V → V → V → V → Nat}
    (h : ∀ w x y z : V, f w x y z = g w x y z) :
    quadSum L f = quadSum L g :=
  sum_map_congr (fun w _ => sum_map_congr (fun x _ =>
    sum_map_congr (fun y _ => sum_map_congr (fun z _ => h w x y z))))

theorem sqDiff_add_two_mul (a b : Nat) :
    sqDiff a b + 2 * (a * b) = a * a + b * b := by
  rcases Nat.le_total a b with h | h
  · obtain ⟨k, rfl⟩ := Nat.le.dest h; unfold sqDiff; grind
  · obtain ⟨k, rfl⟩ := Nat.le.dest h; unfold sqDiff; grind

theorem sqDiff_eq_zero {a b : Nat} (h : sqDiff a b = 0) : a = b := by
  unfold sqDiff at h
  rcases Nat.le_total a b with hle | hle
  · obtain ⟨k, rfl⟩ := Nat.le.dest hle
    have e1 : a - (a + k) = 0 := Nat.sub_eq_zero_of_le (Nat.le_add_right a k)
    have e2 : a + k - a = k := Nat.add_sub_cancel_left a k
    rw [e1, e2] at h
    have hk : k = 0 := by
      by_cases hc : k = 0
      · exact hc
      · have hpos : 0 < k * k :=
          Nat.mul_pos (Nat.pos_of_ne_zero hc) (Nat.pos_of_ne_zero hc)
        omega
    omega
  · obtain ⟨k, rfl⟩ := Nat.le.dest hle
    have e1 : b + k - b = k := Nat.add_sub_cancel_left b k
    have e2 : b - (b + k) = 0 := Nat.sub_eq_zero_of_le (Nat.le_add_right b k)
    rw [e1, e2] at h
    have hk : k = 0 := by
      by_cases hc : k = 0
      · exact hc
      · have hpos : 0 < k * k :=
          Nat.mul_pos (Nat.pos_of_ne_zero hc) (Nat.pos_of_ne_zero hc)
        omega
    omega

/-- **Variance identity.** `Σ_{x,y}(d(x)-d(y))² + 2(Σd)² = 2n·Σd²`,
so the Cauchy slack `P = nD - 4e²` is half the degree variance. -/
theorem degreeVariance_add :
    degreeVariance L G
        + 2 * ((L.map fun v => deg L G v).sum
            * (L.map fun v => deg L G v).sum)
      = 2 * L.length * (L.map fun v => deg L G v * deg L G v).sum := by
  have hsum : degreeVariance L G
        + (L.map fun x =>
            (L.map fun y => 2 * (deg L G x * deg L G y)).sum).sum
      = (L.map fun x =>
            (L.map fun y => deg L G x * deg L G x).sum).sum
        + (L.map fun x =>
            (L.map fun y => deg L G y * deg L G y).sum).sum := by
    unfold degreeVariance
    rw [← sum_map_add, ← sum_map_add]
    apply sum_map_congr
    intro x _
    rw [← sum_map_add, ← sum_map_add]
    exact sum_map_congr (fun y _ => sqDiff_add_two_mul _ _)
  have hmid : (L.map fun x =>
        (L.map fun y => 2 * (deg L G x * deg L G y)).sum).sum
      = 2 * ((L.map fun v => deg L G v).sum
          * (L.map fun v => deg L G v).sum) := by
    calc (L.map fun x =>
            (L.map fun y => 2 * (deg L G x * deg L G y)).sum).sum
        = 2 * (L.map fun x =>
            (L.map fun y => deg L G x * deg L G y).sum).sum := by
          rw [← sum_map_mul_left]
          apply sum_map_congr
          intro x _
          rw [← sum_map_mul_left]
      _ = 2 * ((L.map fun v => deg L G v).sum
            * (L.map fun v => deg L G v).sum) := by
          rw [mul_sum_sum]
  have hleft : (L.map fun x =>
        (L.map fun y => deg L G x * deg L G x).sum).sum
      = L.length * (L.map fun v => deg L G v * deg L G v).sum := by
    rw [← sum_map_mul_left]
    exact sum_map_congr (fun x _ => sum_const L _)
  have hright : (L.map fun x =>
        (L.map fun y => deg L G y * deg L G y).sum).sum
      = L.length * (L.map fun v => deg L G v * deg L G v).sum :=
    sum_const L _
  have hexp : 2 * L.length * (L.map fun v => deg L G v * deg L G v).sum
      = L.length * (L.map fun v => deg L G v * deg L G v).sum
        + L.length * (L.map fun v => deg L G v * deg L G v).sum := by grind
  omega

/-- **Page-deficit identity.** `C + S₁ = 2·bk·e`. -/
theorem pageDeficitSum_add {bk e : Nat}
    (hbk : ∀ x y : V, G x y → pages L G x y ≤ bk)
    (he : 2 * e = (L.map fun v => deg L G v).sum) :
    pageDeficitSum L G bk + pageSum L G = 2 * bk * e := by
  have hpoint : ∀ x y : V,
      ind (G x y) * (bk - pages L G x y) + ind (G x y) * pages L G x y
        = ind (G x y) * bk := by
    intro x y
    by_cases h : G x y
    · have hind : ind (G x y) = 1 := by simp [ind, h]
      rw [hind]; simp only [Nat.one_mul]
      have := hbk x y h; omega
    · have hind : ind (G x y) = 0 := by simp [ind, h]
      rw [hind]; simp
  have hsum : pageDeficitSum L G bk + pageSum L G
      = (L.map fun x => (L.map fun y => ind (G x y) * bk).sum).sum := by
    unfold pageDeficitSum pageSum
    rw [← sum_map_add]
    apply sum_map_congr
    intro x _
    rw [← sum_map_add]
    exact sum_map_congr (fun y _ => hpoint x y)
  rw [hsum]
  calc (L.map fun x => (L.map fun y => ind (G x y) * bk).sum).sum
      = (L.map fun x => deg L G x * bk).sum :=
        sum_map_congr (fun x _ => sum_map_mul_right L _ bk)
    _ = (L.map fun v => deg L G v).sum * bk := sum_map_mul_right L _ bk
    _ = 2 * bk * e := by rw [← he]; grind

/-- **Triangle-excess identity.** `A + n·S₁ = 3U`: the pigeonhole
slack is exactly the agreement excess over ordered triangles. -/
theorem triangleExcess_add (sym : ∀ {x y : V}, G x y → G y x) :
    triangleExcess L G + L.length * pageSum L G
      = 3 * weightedSum L G := by
  have hpoint : ∀ w x y z : V,
      ind (G x y ∧ G x z ∧ G y z)
          * ((ind (G x w ↔ G y w) + ind (G y w ↔ G z w)
              + ind (G z w ↔ G x w)) - 1)
        + ind (G x y ∧ G x z ∧ G y z)
      = ind ((G x y ∧ G x z ∧ G y z) ∧ (G x w ↔ G y w))
        + ind ((G x y ∧ G x z ∧ G y z) ∧ (G y w ↔ G z w))
        + ind ((G x y ∧ G x z ∧ G y z) ∧ (G z w ↔ G x w)) := by
    intro w x y z
    by_cases htri : G x y ∧ G x z ∧ G y z <;>
      by_cases hx : G x w <;> by_cases hy : G y w <;> by_cases hz : G z w <;>
      simp [ind, htri, hx, hy, hz]
  have hsplit : triangleExcess L G
        + quadSum L (fun _ x y z => ind (G x y ∧ G x z ∧ G y z))
      = quadSum L (fun w x y z =>
            ind ((G x y ∧ G x z ∧ G y z) ∧ (G x w ↔ G y w)))
        + quadSum L (fun w x y z =>
            ind ((G x y ∧ G x z ∧ G y z) ∧ (G y w ↔ G z w)))
        + quadSum L (fun w x y z =>
            ind ((G x y ∧ G x z ∧ G y z) ∧ (G z w ↔ G x w))) := by
    calc triangleExcess L G
          + quadSum L (fun _ x y z => ind (G x y ∧ G x z ∧ G y z))
        = quadSum L (fun w x y z =>
            ind (G x y ∧ G x z ∧ G y z)
              * ((ind (G x w ↔ G y w) + ind (G y w ↔ G z w)
                  + ind (G z w ↔ G x w)) - 1)
            + ind (G x y ∧ G x z ∧ G y z)) :=
          (quadSum_add _ _).symm
      _ = quadSum L (fun w x y z =>
            ind ((G x y ∧ G x z ∧ G y z) ∧ (G x w ↔ G y w))
            + ind ((G x y ∧ G x z ∧ G y z) ∧ (G y w ↔ G z w))
            + ind ((G x y ∧ G x z ∧ G y z) ∧ (G z w ↔ G x w))) :=
          quadSum_congr hpoint
      _ = quadSum L (fun w x y z =>
              ind ((G x y ∧ G x z ∧ G y z) ∧ (G x w ↔ G y w)))
          + quadSum L (fun w x y z =>
              ind ((G x y ∧ G x z ∧ G y z) ∧ (G y w ↔ G z w)))
          + quadSum L (fun w x y z =>
              ind ((G x y ∧ G x z ∧ G y z) ∧ (G z w ↔ G x w))) := by
          rw [quadSum_add, quadSum_add]
  have hxy : quadSum L (fun w x y z =>
        ind ((G x y ∧ G x z ∧ G y z) ∧ (G x w ↔ G y w)))
      = weightedSum L G := by
    rw [weightedSum_eq_quad]
    apply quadSum_congr
    intro w x y z
    by_cases h1 : G x y <;> by_cases h2 : G x z <;> by_cases h3 : G y z <;>
      by_cases h4 : (G x w ↔ G y w) <;> simp [ind, h1, h2, h3, h4]
  have hyz : quadSum L (fun w x y z =>
        ind ((G x y ∧ G x z ∧ G y z) ∧ (G y w ↔ G z w)))
      = weightedSum L G := by
    calc quadSum L (fun w x y z =>
            ind ((G x y ∧ G x z ∧ G y z) ∧ (G y w ↔ G z w)))
        = quadSum L (fun w x y z =>
            ind (G y z ∧ G y x ∧ G z x ∧ (G y w ↔ G z w))) := by
          apply quadSum_congr
          intro w x y z
          have sxy : G y x ↔ G x y := ⟨fun h => sym h, fun h => sym h⟩
          have sxz : G z x ↔ G x z := ⟨fun h => sym h, fun h => sym h⟩
          by_cases h1 : G x y <;> by_cases h2 : G x z <;>
            by_cases h3 : G y z <;> by_cases h4 : (G y w ↔ G z w) <;>
            simp [ind, h1, h2, h3, h4, sxy, sxz]
      _ = weightedSum L G := by
          rw [weightedSum_eq_quad, quadSum_cyclic1]
  have hzx : quadSum L (fun w x y z =>
        ind ((G x y ∧ G x z ∧ G y z) ∧ (G z w ↔ G x w)))
      = weightedSum L G := by
    calc quadSum L (fun w x y z =>
            ind ((G x y ∧ G x z ∧ G y z) ∧ (G z w ↔ G x w)))
        = quadSum L (fun w x y z =>
            ind (G z x ∧ G z y ∧ G x y ∧ (G z w ↔ G x w))) := by
          apply quadSum_congr
          intro w x y z
          have sxz : G z x ↔ G x z := ⟨fun h => sym h, fun h => sym h⟩
          have syz : G z y ↔ G y z := ⟨fun h => sym h, fun h => sym h⟩
          by_cases h1 : G x y <;> by_cases h2 : G x z <;>
            by_cases h3 : G y z <;> by_cases h4 : (G z w ↔ G x w) <;>
            simp [ind, h1, h2, h3, h4, sxz, syz]
      _ = weightedSum L G := by
          rw [weightedSum_eq_quad, quadSum_cyclic2]
  have htri := length_mul_pageSum_eq_quad (L := L) (G := G)
  omega

/-- Arithmetic core of the stability identity (exact deficit
accounting; every hypothesis is one slack definition). -/
private theorem stability_algebra (n e bk S Q U D A B C P k Delta : Nat)
    (hA : n * S + A = 3 * U) (hB : U + B = bk * Q) (hC : S + C = 2 * bk * e)
    (hP : 4 * e * e + P = n * D) (hk : n + k = 6 * bk)
    (hQ : Q + 2 * D = 2 * n * e + 2 * S)
    (hDelta : 6 * e + Delta = n * n + 3 * n * bk) :
    4 * bk * e * Delta = 6 * bk * P + n * (A + 3 * B + k * C) := by
  have h1 : A + 3 * B + 6 * (bk * D) = k * S + 6 * (bk * (n * e)) := by
    have e1 : 3 * (bk * Q) + 6 * (bk * D)
        = 6 * (bk * (n * e)) + 6 * (bk * S) := by
      have h := congrArg (fun x => 3 * bk * x) hQ
      grind
    have e2 : 6 * (bk * S) = n * S + k * S := by
      have h := congrArg (fun x => x * S) hk; grind
    have e3 : 3 * (bk * Q) = n * S + A + 3 * B := by omega
    omega
  have h2 : A + 3 * B + k * C + 6 * (bk * D)
      = 12 * (bk * (bk * e)) + 4 * (bk * (n * e)) := by
    have e1 : k * S + k * C = k * (2 * bk * e) := by
      have h := congrArg (fun x => k * x) hC; grind
    have e2 : k * (2 * bk * e) + 6 * (bk * (n * e))
        = 12 * (bk * (bk * e)) + 4 * (bk * (n * e)) := by
      have h := congrArg (fun x => x * (bk * e)) hk; grind
    omega
  have h3 : n * (A + 3 * B + k * C) + 6 * (bk * (n * D))
      = 12 * (n * (bk * (bk * e))) + 4 * (n * (bk * (n * e))) := by
    have h := congrArg (fun x => n * x) h2; grind
  have h4 : 6 * (bk * (4 * e * e)) + 6 * (bk * P) = 6 * (bk * (n * D)) := by
    have h := congrArg (fun x => 6 * bk * x) hP; grind
  have h5 : 4 * bk * e * (6 * e) + 4 * bk * e * Delta
      = 4 * bk * e * (n * n) + 4 * bk * e * (3 * n * bk) := by
    have h := congrArg (fun x => 4 * bk * e * x) hDelta; grind
  have e1 : 12 * (n * (bk * (bk * e))) = 4 * bk * e * (3 * n * bk) := by grind
  have e2 : 4 * (n * (bk * (n * e))) = 4 * bk * e * (n * n) := by grind
  have e3 : 6 * (bk * (4 * e * e)) = 4 * bk * e * (6 * e) := by grind
  have e5 : 6 * bk * P = 6 * (bk * P) := by grind
  omega

/-- **Stability identity (THEOREM).** Above the bipartite threshold,
the Edwards deficit `Δ = n² + 3n·bk - 6e` pays exactly for every
slack in the proof:
`4·bk·e·Δ = 6·bk·P + n·(A + 3B + kC)` with `P` the Cauchy slack
(half the degree variance), `A` the triangle-agreement excess,
`B = bk·Q - U`, `C` the page deficit, `k = 6·bk - n > 0`.
Near-equality therefore forces near-regularity, near-constant
pages, and near-`1`-or-`2` triangle hits, quantitatively. -/
theorem edwards_stability (sym : ∀ {x y : V}, G x y → G y x)
    {bk e : Nat} (hbk : ∀ x y : V, G x y → pages L G x y ≤ bk)
    (he : 2 * e = (L.map fun v => deg L G v).sum)
    (hhyp : L.length * L.length < 4 * e) :
    4 * bk * e * (L.length * L.length + 3 * L.length * bk - 6 * e)
      = 6 * bk * (L.length
            * (L.map fun v => deg L G v * deg L G v).sum - 4 * e * e)
        + L.length * (triangleExcess L G
            + 3 * (bk * eqSum L G - weightedSum L G)
            + (6 * bk - L.length) * pageDeficitSum L G bk) := by
  obtain ⟨Delta, hDelta⟩ :=
    Nat.le.dest (edwards (L := L) (G := G) sym hbk he hhyp)
  obtain ⟨B, hB⟩ := Nat.le.dest (weightedSum_le (L := L) (G := G) hbk)
  obtain ⟨k, hk⟩ := Nat.le.dest
    (Nat.le_of_lt (edwards_six_mul_bk_gt (L := L) (G := G) sym hbk he hhyp))
  have hA : L.length * pageSum L G + triangleExcess L G
      = 3 * weightedSum L G := by
    have h := triangleExcess_add (L := L) (G := G) sym; omega
  have hC : pageSum L G + pageDeficitSum L G bk = 2 * bk * e := by
    have h := pageDeficitSum_add (L := L) (G := G) hbk he; omega
  have hcau := cauchy L (fun v => deg L G v)
  rw [← he] at hcau
  obtain ⟨P, hP⟩ := Nat.le.dest hcau
  have hP' : 4 * e * e + P
      = L.length * (L.map fun v => deg L G v * deg L G v).sum := by
    have hexp : (2 * e) * (2 * e) = 4 * e * e := by grind
    omega
  have hid := stability_algebra L.length e bk (pageSum L G) (eqSum L G)
    (weightedSum L G) (L.map fun v => deg L G v * deg L G v).sum
    (triangleExcess L G) B (pageDeficitSum L G bk) P k Delta
    hA hB hC hP' hk
    (eqSum_add_two_mul_deg_sq (L := L) (G := G) sym he) hDelta
  have eDelta : L.length * L.length + 3 * L.length * bk - 6 * e = Delta := by
    omega
  have eP : L.length * (L.map fun v => deg L G v * deg L G v).sum
      - 4 * e * e = P := by omega
  have eB : bk * eqSum L G - weightedSum L G = B := by omega
  have ek : 6 * bk - L.length = k := by omega
  rw [eDelta, eP, eB, ek]
  exact hid

/-- **Stability bounds.** Each slack is paid for by the deficit. -/
theorem edwards_stability_bounds (sym : ∀ {x y : V}, G x y → G y x)
    {bk e : Nat} (hbk : ∀ x y : V, G x y → pages L G x y ≤ bk)
    (he : 2 * e = (L.map fun v => deg L G v).sum)
    (hhyp : L.length * L.length < 4 * e) :
    6 * bk * (L.length
          * (L.map fun v => deg L G v * deg L G v).sum - 4 * e * e)
        ≤ 4 * bk * e
          * (L.length * L.length + 3 * L.length * bk - 6 * e)
      ∧ L.length * triangleExcess L G
        ≤ 4 * bk * e
          * (L.length * L.length + 3 * L.length * bk - 6 * e)
      ∧ L.length * (6 * bk - L.length) * pageDeficitSum L G bk
        ≤ 4 * bk * e
          * (L.length * L.length + 3 * L.length * bk - 6 * e) := by
  have hid := edwards_stability (L := L) (G := G) sym hbk he hhyp
  have hexp : L.length * (triangleExcess L G
        + 3 * (bk * eqSum L G - weightedSum L G)
        + (6 * bk - L.length) * pageDeficitSum L G bk)
      = L.length * triangleExcess L G
        + 3 * (L.length * (bk * eqSum L G - weightedSum L G))
        + L.length * (6 * bk - L.length) * pageDeficitSum L G bk := by grind
  omega

/-- **Equality structure (THEOREM).** If `e > n²/4` and equality
holds in Edwards (`6e = n² + 3n·bk`, as at every `c_s`, `s ≥ 5`, for
`H_{s,t}`, and at `c = 1/3` for `K_{t,t,t}`), then: the graph is
regular on `L`; every edge with endpoints in `L` has exactly `bk`
pages; and every vertex of `L` is adjacent to exactly one or two
vertices of every triangle in `L` (never all three, never none).
These are necessary conditions; full classification is OPEN. -/
theorem edwards_equality_structure (sym : ∀ {x y : V}, G x y → G y x)
    {bk e : Nat} (hbk : ∀ x y : V, G x y → pages L G x y ≤ bk)
    (he : 2 * e = (L.map fun v => deg L G v).sum)
    (hhyp : L.length * L.length < 4 * e)
    (heq : 6 * e = L.length * L.length + 3 * L.length * bk) :
    (∀ x ∈ L, ∀ y ∈ L, deg L G x = deg L G y)
      ∧ (∀ x ∈ L, ∀ y ∈ L, G x y → pages L G x y = bk)
      ∧ (∀ w ∈ L, ∀ x ∈ L, ∀ y ∈ L, ∀ z ∈ L,
          G x y → G x z → G y z →
          ¬ (G x w ∧ G y w ∧ G z w)
            ∧ ¬ (¬ G x w ∧ ¬ G y w ∧ ¬ G z w)) := by
  have hb : 0 < bk := bk_pos_of_gt_quarter (L := L) (G := G) sym hbk he hhyp
  have hjump := edwards_six_mul_bk_gt (L := L) (G := G) sym hbk he hhyp
  have hn : 0 < L.length := by
    by_cases h0 : L.length = 0
    · rw [h0] at heq hhyp; simp at heq; omega
    · omega
  have hid := edwards_stability (L := L) (G := G) sym hbk he hhyp
  have hz : L.length * L.length + 3 * L.length * bk - 6 * e = 0 := by omega
  rw [hz] at hid
  simp only [Nat.mul_zero] at hid
  -- hid : 0 = 6*bk*P + n*(A + 3B + kC); every summand vanishes
  have hP0 : L.length * (L.map fun v => deg L G v * deg L G v).sum
      - 4 * e * e = 0 := by
    have h1 : 6 * bk * (L.length
        * (L.map fun v => deg L G v * deg L G v).sum - 4 * e * e) = 0 := by
      omega
    rcases Nat.mul_eq_zero.mp h1 with h | h
    · omega
    · exact h
  have hBracket : triangleExcess L G
      + 3 * (bk * eqSum L G - weightedSum L G)
      + (6 * bk - L.length) * pageDeficitSum L G bk = 0 := by
    have h1 : L.length * (triangleExcess L G
        + 3 * (bk * eqSum L G - weightedSum L G)
        + (6 * bk - L.length) * pageDeficitSum L G bk) = 0 := by omega
    rcases Nat.mul_eq_zero.mp h1 with h | h
    · omega
    · exact h
  have hA0 : triangleExcess L G = 0 := by omega
  have hC0 : pageDeficitSum L G bk = 0 := by
    have h1 : (6 * bk - L.length) * pageDeficitSum L G bk = 0 := by omega
    rcases Nat.mul_eq_zero.mp h1 with h | h
    · omega
    · exact h
  -- regularity from vanishing variance
  have hvar0 : degreeVariance L G = 0 := by
    have hcau := cauchy L (fun v => deg L G v)
    rw [← he] at hcau
    have hexp : (2 * e) * (2 * e) = 4 * e * e := by grind
    have hDeq : L.length * (L.map fun v => deg L G v * deg L G v).sum
        = 4 * e * e := by omega
    have hvar := degreeVariance_add (L := L) (G := G)
    have e1 : (L.map fun v => deg L G v).sum
        * (L.map fun v => deg L G v).sum = 4 * e * e := by
      rw [← he]; grind
    have e2 : 2 * L.length
        * (L.map fun v => deg L G v * deg L G v).sum
        = 2 * (L.length
            * (L.map fun v => deg L G v * deg L G v).sum) := by grind
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy
    have hterm : sqDiff (deg L G x) (deg L G y) = 0 :=
      sum_eq_zero_of_mem
        (sum_eq_zero_of_mem hvar0 hx) hy
    exact sqDiff_eq_zero hterm
  · intro x hx y hy hxy
    have hterm : ind (G x y) * (bk - pages L G x y) = 0 :=
      sum_eq_zero_of_mem
        (sum_eq_zero_of_mem hC0 hx) hy
    have hind : ind (G x y) = 1 := by simp [ind, hxy]
    rw [hind] at hterm
    simp only [Nat.one_mul] at hterm
    have := hbk x y hxy
    omega
  · intro w hw x hx y hy z hz hxy hxz hyz
    have hterm : ind (G x y ∧ G x z ∧ G y z)
        * ((ind (G x w ↔ G y w) + ind (G y w ↔ G z w)
            + ind (G z w ↔ G x w)) - 1) = 0 :=
      sum_eq_zero_of_mem
        (sum_eq_zero_of_mem
          (sum_eq_zero_of_mem
            (sum_eq_zero_of_mem hA0 hw) hx) hy) hz
    have hind : ind (G x y ∧ G x z ∧ G y z) = 1 := by
      simp [ind, hxy, hxz, hyz]
    rw [hind] at hterm
    simp only [Nat.one_mul] at hterm
    constructor
    · rintro ⟨h1, h2, h3⟩
      simp [ind, h1, h2, h3] at hterm
    · rintro ⟨h1, h2, h3⟩
      simp [ind, h1, h2, h3] at hterm

/-! ## A second equality family: `K_{t,t,t}` (falsifier to
"`H_{s,t}`-only" classification) -/

/-- Complete 3-partite graph `K_{2,2,2}` on `Fin 6`. -/
def complete3Partite222 (x y : Fin 6) : Prop := x.val / 2 ≠ y.val / 2

instance : DecidableRel complete3Partite222 := fun x y => by
  unfold complete3Partite222; infer_instance

/-- **FALSIFIER (`H_{s,t}`-only equality classification is false).**
`K_{2,2,2}` (`n = 6`, `e = 12`, every edge in exactly `2` triangles)
meets `4e = 48 > 36 = n²` and equality `6e = 72 = n² + 3n·bk` with
`bk = 2`, but `n = 6 = 3st` has no solution with `s > 3`, so it is
not an `H_{s,t}`.  Kernel `decide`.  (General family `K_{t,t,t}`:
`n = 3t`, `e = 3t²`, `bk = t`, `c = 1/3`; arithmetic below, graph
counts in `controls.py`.) -/
theorem complete3Partite222_equality :
    (∀ x y : Fin 6, complete3Partite222 x y →
        pages (List.finRange 6) complete3Partite222 x y = 2)
      ∧ 2 * 12 = ((List.finRange 6).map
          fun v => deg (List.finRange 6) complete3Partite222 v).sum
      ∧ 6 * 12 = 6 * 6 + 3 * 6 * 2
      ∧ 6 * 6 < 4 * 12 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- `K_{t,t,t}` parameters satisfy Edwards equality at `c = 1/3`
for every `t ≥ 1` (arithmetic; `n = 3t`, `e = 3t²`, `bk = t`). -/
theorem complete3Partite_arithmetic (t : Nat) (ht : 0 < t) :
    6 * (3 * t * t) = (3 * t) * (3 * t) + 3 * (3 * t) * t
      ∧ (3 * t) * (3 * t) < 4 * (3 * t * t) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp ht)
  constructor <;> grind

#print axioms neighbourhood_pages_eq
#print axioms neighbourhood_pages_le
#print axioms pageSum_le
#print axioms eqCount_add_deg
#print axioms eqSum_add_two_mul_deg_sq
#print axioms weightedSum_le
#print axioms weightedSum_eq_quad
#print axioms length_mul_pageSum_eq_quad
#print axioms length_mul_pageSum_le
#print axioms bk_pos_of_gt_quarter
#print axioms edwards
#print axioms edwards_six_mul_bk_gt
#print axioms edwards_unconditional_false
#print axioms degreeVariance_add
#print axioms pageDeficitSum_add
#print axioms triangleExcess_add
#print axioms edwards_stability
#print axioms edwards_stability_bounds
#print axioms edwards_equality_structure
#print axioms complete3Partite222_equality
#print axioms complete3Partite_arithmetic

end Erdos80Edwards
