/-!
# Erdős 80: the degree-sequence counting core

Classical formalization (Edwards / Khadzhiivanov–Nikiforov circle, as
recorded by Bollobás–Nikiforov, "Books in graphs", arXiv:math/0405080).
For a finite simple graph with `n` vertices, `e` edges, degrees
`d(v)`, and booksize `bk = max` over edges `uv` of `|N(u) ∩ N(v)|`,

  `Σ_v d(v)² ≤ e · (n + bk)`.                              (CORE)

Proof shape: for an edge `uv`,
`d(u) + d(v) = |N(u) ∪ N(v)| + |N(u) ∩ N(v)| ≤ n + bk`, and
`Σ_v d(v)² = Σ_{edges uv} (d(u) + d(v))`.  Equality holds for
complete graphs (and the empty graph); CORE is strict on the
`H_{s,t}` equality family of `research/erdos-80-hst` (#421), so CORE
is not the tight step there.

Corollary (Cauchy `(Σd)² ≤ n·Σd²` plus `Σd = 2e`):
`4e ≤ n·(n + bk)`, i.e. `bk ≥ 4e/n − n`.  This is **strictly weaker**
than the Edwards bound `bk ≥ 2e/n − n/3` when `e/n² < 1/3`, and
CORE + Cauchy alone do not imply Edwards (`edwards_not_from_weak`
below: `n = 15, e = 60, bk = 1` satisfies `4e ≤ n(n+bk)` with
equality yet `bk = 1 < 3 = 2e/n − n/3`).  The full lower bound
needs a further argument (max-degree neighbourhood counting);
formalizing it is the next flip.  Erdős 80 growth remains OPEN;
nothing here is new mathematics or a submission-ready resolution.

Encoding matches the repo's existing graph language
(`research/erdos-600/Packing.lean`, #316): adjacency
`G : V → V → Prop`, symmetric, pages of `xy` are common neighbours
`G x z ∧ G y z` (their `Page`).  Vertices are counted over an
explicit list `L` (take `L` duplicate-free covering `V` for the
usual reading; the inequalities hold for any `L`).  Lean core only,
no Mathlib; irreflexivity is not needed, only symmetry.
-/

namespace Erdos80Counting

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

/-- **Weak lower bound.** From CORE + Cauchy: `4e ≤ n·(n + bk)`,
i.e. `bk ≥ 4e/n − n` in rational terms.  Strictly weaker than
Edwards `bk ≥ 2e/n − n/3` below density `1/3`; see
`edwards_not_from_weak`. -/
theorem weak_lower_bound (sym : ∀ {x y : V}, G x y → G y x)
    {bk e : Nat} (hbk : ∀ x y : V, G x y → pages L G x y ≤ bk)
    (he : 2 * e = (L.map fun v => deg L G v).sum) :
    4 * e ≤ L.length * (L.length + bk) := by
  have hdir := counting_core_directed (L := L) (G := G) sym hbk
  have hcau := cauchy L (fun v => deg L G v)
  by_cases hS : (L.map fun v => deg L G v).sum = 0
  · omega
  · have hpos : 0 < (L.map fun v => deg L G v).sum := Nat.pos_of_ne_zero hS
    refine Nat.le_of_mul_le_mul_left
      (c := (L.map fun v => deg L G v).sum) ?_ hpos
    calc (L.map fun v => deg L G v).sum * (4 * e)
        = 2 * ((L.map fun v => deg L G v).sum
            * (L.map fun v => deg L G v).sum) := by grind
      _ ≤ 2 * (L.length
            * (L.map fun v => deg L G v * deg L G v).sum) :=
          Nat.mul_le_mul_left 2 hcau
      _ = L.length * (2 * (L.map fun v => deg L G v * deg L G v).sum) := by
          grind
      _ ≤ L.length * ((L.map fun v => deg L G v).sum * (L.length + bk)) :=
          Nat.mul_le_mul_left L.length hdir
      _ = (L.map fun v => deg L G v).sum * (L.length * (L.length + bk)) := by
          grind

/-- **FALSIFIER (arithmetic).** The weak bound `4e ≤ n(n+bk)` does
not imply the Edwards bound `bk ≥ 2e/n − n/3` (cross-multiplied:
`6e ≤ n² + 3n·bk`): at `n = 15, e = 60, bk = 1` — the `H_{5,1}`
density `c = 4/15` — the weak bound holds with equality while
Edwards would demand `bk ≥ 3`.  So CORE + Cauchy cannot close the
matching lower bound for #421; a further counting argument is the
exact wall. -/
theorem edwards_not_from_weak :
    ¬ ∀ n e bk : Nat, 4 * e ≤ n * (n + bk) → 6 * e ≤ n * n + 3 * n * bk := by
  intro h
  have hw := h 15 60 1 (by decide)
  omega

#print axioms deg_add_le
#print axioms two_mul_sum_deg_sq
#print axioms counting_core_directed
#print axioms counting_core
#print axioms cauchy
#print axioms weak_lower_bound
#print axioms edwards_not_from_weak

end Erdos80Counting
