/-!
# Erdős 80: Edwards equality classification, next layer

Extension of `Edwards.lean` (merged #426/#429).  There, equality
`6e = n² + 3n·bk` under `4e > n²` forces: regular, every edge in
exactly `bk` triangles, and every vertex adjacent to exactly one or
two vertices of every triangle.  Two equality families are known:
`H_{s,t}` (#421, `c_s = (s-1)/(3s)`) and `K_{t,t,t}` (`c = 1/3`).
Whether they exhaust equality is OPEN; Erdős 80 growth is OPEN.
No priority claim: the bound is Edwards / Khadzhiivanov--Nikiforov
via Bollobás--Nikiforov, arXiv:math/0405080.

This file takes the equality structure of #429 as interface
hypotheses (plus irreflexivity, which the list encoding there did
not need) and proves the next classification layer.  Write `d` for
the common degree and

  `a := d - 2·bk`   (so the claim is `d = a + 2·bk`).

- **`triangle_only_add`**: for a triangle `xyz`, the number of
  vertices adjacent to `x` but to neither `y` nor `z` is exactly
  `a`; in particular `2·bk ≤ d`.
- **`equality_params`**: `d = a + 2·bk`, `n = 3·(a + bk)`,
  `a < bk`, and **`a` is even** — so `a = 1` is impossible
  (falsifier: no equality graph has `d = 2·bk + 1`), and the
  first positive case is `a = 2` (as in `H_{s,1}`).
  Parity proof: fix `v`; count non-edges between `N(v)` and its
  complement two ways.  Each neighbour `w` of `v` has exactly `a`
  common non-neighbours with `v` (`nonPages_eq`), giving `d·a`;
  each non-neighbour `u` contributes its degree inside the
  complement, whose sum is even.  Hence `d·a` is even, and
  `d = a + 2·bk` forces `a` even.
- **`nonPages_eq`**: every edge has exactly `a` common
  non-neighbours (complement: non-adjacent pairs of the complement
  have exactly `a` common neighbours).
- **`a_zero_classification`**: if `a = 0` then non-adjacency is
  an equivalence relation with classes of size `bk`, every vertex
  is non-adjacent to exactly one vertex of any fixed triangle,
  and `n = 3·bk`: the graph is `K_{bk,bk,bk}`.  So the `c = 1/3`
  endpoint is fully classified.
- **`small_n_params`**: for `n ≤ 15`, either `a = 0`
  (`K_{bk,bk,bk}`) or `(n, a, bk) = (15, 2, 3)` (the `H_{5,1}`
  parameters).  Computational exhaustion in `controls.py`
  confirms no equality graph at `n = 9, 12` outside `K_{t,t,t}`.

Residual wall: `a ≥ 2` even, `a < bk` — whether `a = 2` forces
`H_{bk+2,1}` (and blow-ups `H_{s,t}` for general even `a = 2t`)
is the next flip.  Lean core only, same list encoding as
`Edwards.lean`.
-/

namespace Erdos80Equality

variable {V : Type} {G : V → V → Prop} [DecidableRel G] {L : List V}

/-- Indicator of a decidable proposition, as a natural. -/
def ind (p : Prop) [Decidable p] : Nat := if p then 1 else 0

/-- Degree of `v` counted over the vertex list `L`. -/
def deg (L : List V) (G : V → V → Prop) [DecidableRel G] (v : V) : Nat :=
  (L.map fun u => ind (G v u)).sum

/-- Pages of the book on `xy`: common neighbours in `L`. -/
def pages (L : List V) (G : V → V → Prop) [DecidableRel G] (x y : V) : Nat :=
  (L.map fun z => ind (G x z ∧ G y z)).sum

/-- Common non-neighbours of `x` and `y` in `L`. -/
def nonPages (L : List V) (G : V → V → Prop) [DecidableRel G]
    (x y : V) : Nat :=
  (L.map fun z => ind (¬ G x z ∧ ¬ G y z)).sum

/-- Vertices adjacent to `x` but to neither `y` nor `z`. -/
def onlyCount (L : List V) (G : V → V → Prop) [DecidableRel G]
    (x y z : V) : Nat :=
  (L.map fun w => ind (G x w ∧ ¬ G y w ∧ ¬ G z w)).sum

/-! ## Generic list-sum lemmas (first principles, as in Edwards.lean) -/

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

private theorem sum_map_zero {α : Type} (l : List α) :
    (l.map fun _ => 0).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]

private theorem mul_sum_map {α : Type} (l : List α) (f : α → Nat) (k : Nat) :
    k * (l.map f).sum = (l.map fun x => k * f x).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons]; grind

private theorem le_sum_of_mem {α : Type} {l : List α} {f : α → Nat}
    {a : α} (ha : a ∈ l) : f a ≤ (l.map f).sum := by
  induction l with
  | nil => simp at ha
  | cons b t ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | h
    · omega
    · have := ih h; omega

private theorem exists_of_sum_pos {α : Type} {l : List α} {f : α → Nat}
    (h : 0 < (l.map f).sum) : ∃ a ∈ l, 0 < f a := by
  induction l with
  | nil => simp at h
  | cons b t ih =>
    simp only [List.map_cons, List.sum_cons] at h
    by_cases hb : 0 < f b
    · exact ⟨b, by simp, hb⟩
    · obtain ⟨a, ha, hfa⟩ := ih (by omega)
      exact ⟨a, List.mem_cons_of_mem b ha, hfa⟩

/-- A symmetric double sum with zero diagonal is even. -/
private theorem even_double_sum {α : Type} (l : List α) (f : α → α → Nat)
    (hsym : ∀ u w, f u w = f w u) (hdiag : ∀ u, f u u = 0) :
    ∃ k, (l.map fun u => (l.map fun w => f u w).sum).sum = 2 * k := by
  induction l with
  | nil => exact ⟨0, rfl⟩
  | cons a t ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨(t.map fun w => f a w).sum + k, ?_⟩
    simp only [List.map_cons, List.sum_cons, sum_map_add]
    have hcol : (t.map fun u => f u a).sum = (t.map fun w => f a w).sum :=
      sum_map_congr (fun u _ => hsym u a)
    rw [hdiag a]
    omega

/-! ## Equality-structure interface (output of #429) -/

variable {d bk : Nat}

/-- **Triangle partition.** For a triangle `xyz`, neighbours of `x`
split into: adjacent to `x` only (`onlyCount`), adjacent to `x,y`
not `z` (exactly `bk`, since the all-three pattern is excluded and
`pages x y = bk`), and adjacent to `x,z` not `y` (exactly `bk`).
Hence `onlyCount x y z + 2·bk = d`. -/
theorem triangle_only_add (hreg : ∀ x ∈ L, deg L G x = d) (hpages : ∀ x ∈ L, ∀ y ∈ L, G x y → pages L G x y = bk) (hhit : ∀ w ∈ L, ∀ x ∈ L, ∀ y ∈ L, ∀ z ∈ L,
      G x y → G x z → G y z →
      ¬ (G x w ∧ G y w ∧ G z w) ∧ ¬ (¬ G x w ∧ ¬ G y w ∧ ¬ G z w)) {x y z : V} (hx : x ∈ L) (hy : y ∈ L) (hz : z ∈ L)
    (hxy : G x y) (hxz : G x z) (hyz : G y z) :
    onlyCount L G x y z + 2 * bk = d := by
  have hpair_xy : (L.map fun w => ind (G x w ∧ G y w ∧ ¬ G z w)).sum = bk := by
    have h : pages L G x y
        = (L.map fun w => ind (G x w ∧ G y w ∧ ¬ G z w)).sum := by
      apply sum_map_congr
      intro w hw
      by_cases hzw : G z w
      · have hall := (hhit w hw x hx y hy z hz hxy hxz hyz).1
        by_cases hxw : G x w <;> by_cases hyw : G y w <;>
          simp [ind, hxw, hyw, hzw] at hall ⊢
      · by_cases hxw : G x w <;> by_cases hyw : G y w <;>
          simp [ind, hxw, hyw, hzw]
    rw [hpages x hx y hy hxy] at h
    exact h.symm
  have hpair_xz : (L.map fun w => ind (G x w ∧ ¬ G y w ∧ G z w)).sum = bk := by
    have h : pages L G x z
        = (L.map fun w => ind (G x w ∧ ¬ G y w ∧ G z w)).sum := by
      apply sum_map_congr
      intro w hw
      by_cases hyw : G y w
      · have hall := (hhit w hw x hx y hy z hz hxy hxz hyz).1
        by_cases hxw : G x w <;> by_cases hzw : G z w <;>
          simp [ind, hxw, hyw, hzw] at hall ⊢
      · by_cases hxw : G x w <;> by_cases hzw : G z w <;>
          simp [ind, hxw, hyw, hzw]
    rw [hpages x hx z hz hxz] at h
    exact h.symm
  have hdeg : deg L G x = onlyCount L G x y z
      + (L.map fun w => ind (G x w ∧ G y w ∧ ¬ G z w)).sum
      + (L.map fun w => ind (G x w ∧ ¬ G y w ∧ G z w)).sum := by
    simp only [deg, onlyCount]
    rw [← sum_map_add, ← sum_map_add]
    apply sum_map_congr
    intro w hw
    by_cases hxw : G x w <;> by_cases hyw : G y w <;> by_cases hzw : G z w
    · exact absurd ⟨hxw, hyw, hzw⟩
        (hhit w hw x hx y hy z hz hxy hxz hyz).1
    · simp [ind, hxw, hyw, hzw]
    · simp [ind, hxw, hyw, hzw]
    · simp [ind, hxw, hyw, hzw]
    · simp [ind, hxw, hyw, hzw]
    · simp [ind, hxw, hyw, hzw]
    · simp [ind, hxw, hyw, hzw]
    · simp [ind, hxw, hyw, hzw]
  rw [hreg x hx, hpair_xy, hpair_xz] at hdeg
  omega

/-- A triangle exists: `bk > 0` (jump), so `d > 0`, some neighbour
exists, and its book has a page. -/
theorem exists_triangle (hreg : ∀ x ∈ L, deg L G x = d) (hpages : ∀ x ∈ L, ∀ y ∈ L, G x y → pages L G x y = bk) (hparam : 3 * d = L.length + 3 * bk) (hjump : L.length < 6 * bk) (hne : ∃ v, v ∈ L) :
    ∃ x ∈ L, ∃ y ∈ L, ∃ z ∈ L, G x y ∧ G x z ∧ G y z := by
  obtain ⟨v, hv⟩ := hne
  have hbk : 0 < bk := by omega
  have hd : 0 < d := by omega
  have hdegpos : 0 < (L.map fun u => ind (G v u)).sum := by
    have h1 : deg L G v = d := hreg v hv
    show 0 < deg L G v
    omega
  obtain ⟨y, hy, hypos⟩ := exists_of_sum_pos hdegpos
  have hvy : G v y := by
    by_cases h : G v y
    · exact h
    · simp [ind, h] at hypos
  have hpagepos : 0 < (L.map fun z => ind (G v z ∧ G y z)).sum := by
    have h1 : pages L G v y = bk := hpages v hv y hy hvy
    show 0 < pages L G v y
    omega
  obtain ⟨z, hz, hzpos⟩ := exists_of_sum_pos hpagepos
  have hvz : G v z ∧ G y z := by
    by_cases h : G v z ∧ G y z
    · exact h
    · simp [ind, h] at hzpos
  exact ⟨v, hv, y, hy, z, hz, hvy, hvz.1, hvz.2⟩

/-- **Common non-neighbours.** If `d = a + 2·bk`, every edge has
exactly `a` common non-neighbours:
`nonPages + deg x + deg y = n + pages x y` pointwise. -/
theorem nonPages_eq (hreg : ∀ x ∈ L, deg L G x = d) (hpages : ∀ x ∈ L, ∀ y ∈ L, G x y → pages L G x y = bk) (hparam : 3 * d = L.length + 3 * bk) {a : Nat} (ha : d = a + 2 * bk)
    {x y : V} (hx : x ∈ L) (hy : y ∈ L) (hxy : G x y) :
    nonPages L G x y = a := by
  have hsum : nonPages L G x y + deg L G x + deg L G y
      = L.length + pages L G x y := by
    have hpoint : ∀ w ∈ L,
        ind (¬ G x w ∧ ¬ G y w) + ind (G x w) + ind (G y w)
          = 1 + ind (G x w ∧ G y w) := by
      intro w _
      by_cases hxw : G x w <;> by_cases hyw : G y w <;>
        simp [ind, hxw, hyw]
    calc nonPages L G x y + deg L G x + deg L G y
        = (L.map fun w => ind (¬ G x w ∧ ¬ G y w)
            + ind (G x w) + ind (G y w)).sum := by
          rw [sum_map_add, sum_map_add]; rfl
      _ = (L.map fun w => 1 + ind (G x w ∧ G y w)).sum :=
          sum_map_congr hpoint
      _ = L.length + pages L G x y := by
          rw [sum_map_add, sum_const_one]; rfl
  rw [hreg x hx, hreg y hy, hpages x hx y hy hxy] at hsum
  omega

/-- **`a` is even.** Count non-edges between `N(v)` and its
complement.  From the `N(v)` side each neighbour contributes its
`a` common non-neighbours with `v`: total `d·a`.  From the
complement side each `u` contributes its degree inside the
complement (pointwise identity below), whose sum is even.
Hence `d·a` is even and `d = a + 2·bk` forces `a` even. -/
theorem a_even (sym : ∀ x y : V, G x y → G y x) (irrefl : ∀ x : V, ¬ G x x) (hreg : ∀ x ∈ L, deg L G x = d) (hpages : ∀ x ∈ L, ∀ y ∈ L, G x y → pages L G x y = bk) (hparam : 3 * d = L.length + 3 * bk) (hne : ∃ v, v ∈ L) {a : Nat} (ha : d = a + 2 * bk) : ∃ k, a = 2 * k := by
  obtain ⟨v, hv⟩ := hne
  -- cross count, N(v) side
  have hcross_N : (L.map fun w => (L.map fun u =>
        ind (G v w ∧ ¬ G w u ∧ ¬ G v u)).sum).sum = d * a := by
    have hinner : ∀ w ∈ L, (L.map fun u =>
          ind (G v w ∧ ¬ G w u ∧ ¬ G v u)).sum = ind (G v w) * a := by
      intro w hw
      by_cases hvw : G v w
      · have h1 : (L.map fun u => ind (G v w ∧ ¬ G w u ∧ ¬ G v u)).sum
            = nonPages L G w v := by
          apply sum_map_congr
          intro u _
          by_cases h1 : ¬ G w u <;> by_cases h2 : ¬ G v u <;>
            simp [ind, hvw, h1, h2]
        rw [h1, nonPages_eq hreg hpages hparam ha hw hv (sym v w hvw)]
        simp [ind, hvw]
      · have h1 : (L.map fun u => ind (G v w ∧ ¬ G w u ∧ ¬ G v u)).sum = 0 := by
          have h0 : (L.map fun u => ind (G v w ∧ ¬ G w u ∧ ¬ G v u)).sum
              = (L.map fun _ => 0).sum :=
            sum_map_congr (fun u _ => by simp [ind, hvw])
          rw [h0, sum_map_zero]
        rw [h1]; simp [ind, hvw]
    rw [sum_map_congr hinner, sum_map_mul_right]
    have hdegv : deg L G v = d := hreg v hv
    show deg L G v * a = d * a
    rw [hdegv]
  -- cross count, complement side: sum of complement-internal degrees
  have hcross_R : (L.map fun w => (L.map fun u =>
        ind (G v w ∧ ¬ G w u ∧ ¬ G v u)).sum).sum
      = (L.map fun u => (L.map fun w =>
          ind (¬ G v u ∧ ¬ G v w ∧ G w u)).sum).sum := by
    rw [sum_swap]
    apply sum_map_congr
    intro u hu
    -- m_u := #{w in N(v) : not adjacent u} equals complement degree of u
    have hm : (L.map fun w => ind (G v w ∧ ¬ G w u)).sum
        = (L.map fun w => ind (¬ G v w ∧ G w u)).sum := by
      have hpoint : ∀ w ∈ L,
          ind (G v w ∧ ¬ G w u) + ind (G w u)
            = ind (G v w) + ind (¬ G v w ∧ G w u) := by
        intro w _
        by_cases h1 : G v w <;> by_cases h2 : G w u <;>
          simp [ind, h1, h2]
      have hsum : (L.map fun w => ind (G v w ∧ ¬ G w u)).sum
            + (L.map fun w => ind (G w u)).sum
          = deg L G v + (L.map fun w => ind (¬ G v w ∧ G w u)).sum := by
        calc (L.map fun w => ind (G v w ∧ ¬ G w u)).sum
              + (L.map fun w => ind (G w u)).sum
            = (L.map fun w => ind (G v w ∧ ¬ G w u) + ind (G w u)).sum := by
              rw [sum_map_add]
          _ = (L.map fun w => ind (G v w)
                + ind (¬ G v w ∧ G w u)).sum := sum_map_congr hpoint
          _ = deg L G v
              + (L.map fun w => ind (¬ G v w ∧ G w u)).sum := by
              rw [sum_map_add]; rfl
      have hdegu : (L.map fun w => ind (G w u)).sum = d := by
        have h1 : (L.map fun w => ind (G w u)).sum = deg L G u := by
          apply sum_map_congr
          intro w _
          by_cases h : G w u
          · simp [ind, h, sym w u h]
          · have h' : ¬ G u w := fun hh => h (sym u w hh)
            simp [ind, h, h']
        rw [h1, hreg u hu]
      rw [hdegu, hreg v hv] at hsum
      omega
    by_cases hvu : G v u
    · have h0 : (L.map fun w => ind (G v w ∧ ¬ G w u ∧ ¬ G v u)).sum = 0 := by
        have hh : (L.map fun w => ind (G v w ∧ ¬ G w u ∧ ¬ G v u)).sum
            = (L.map fun _ => 0).sum :=
          sum_map_congr (fun w _ => by simp [ind, hvu])
        rw [hh, sum_map_zero]
      have h0' : (L.map fun w => ind (¬ G v u ∧ ¬ G v w ∧ G w u)).sum = 0 := by
        have hh : (L.map fun w => ind (¬ G v u ∧ ¬ G v w ∧ G w u)).sum
            = (L.map fun _ => 0).sum :=
          sum_map_congr (fun w _ => by simp [ind, hvu])
        rw [hh, sum_map_zero]
      rw [h0, h0']
    · have h1 : (L.map fun w => ind (G v w ∧ ¬ G w u ∧ ¬ G v u)).sum
          = (L.map fun w => ind (G v w ∧ ¬ G w u)).sum :=
        sum_map_congr (fun w _ => by
          by_cases h1 : G v w <;> by_cases h2 : G w u <;>
            simp [ind, hvu, h1, h2])
      have h2 : (L.map fun w => ind (¬ G v u ∧ ¬ G v w ∧ G w u)).sum
          = (L.map fun w => ind (¬ G v w ∧ G w u)).sum :=
        sum_map_congr (fun w _ => by
          by_cases h1 : G v w <;> by_cases h2 : G w u <;>
            simp [ind, hvu, h1, h2])
      rw [h1, h2, hm]
  obtain ⟨k, hk⟩ := even_double_sum L
    (fun u w => ind (¬ G v u ∧ ¬ G v w ∧ G w u))
    (by
      intro u w
      have h4 : G u w ↔ G w u :=
        ⟨fun hh => sym u w hh, fun hh => sym w u hh⟩
      by_cases h1 : G v u <;> by_cases h2 : G v w <;>
        by_cases h3 : G w u <;> simp [ind, h1, h2, h3, h4])
    (by intro u; simp [ind, irrefl u])
  have hda : d * a = 2 * k := by rw [← hcross_N, hcross_R, hk]
  -- parity: d = a + 2*bk and d*a even force a even
  rcases Nat.mod_two_eq_zero_or_one a with hmod | hmod
  · exact ⟨a / 2, by omega⟩
  · exfalso
    have ha1 : a = 2 * (a / 2) + 1 := by omega
    have hd1 : d = 2 * (a / 2 + bk) + 1 := by omega
    have hprod : d * a = 2 * (2 * ((a / 2 + bk) * (a / 2))
        + (a / 2 + bk) + a / 2) + 1 := by
      rw [ha1, hd1]; grind
    omega

/-- **Equality parameters.** There is an even `a < bk` with
`d = a + 2·bk` and `n = 3·(a + bk)`.  In particular `a ≠ 1`:
no Edwards-equality graph has `d = 2·bk + 1`. -/
theorem equality_params (sym : ∀ x y : V, G x y → G y x) (irrefl : ∀ x : V, ¬ G x x) (hreg : ∀ x ∈ L, deg L G x = d) (hpages : ∀ x ∈ L, ∀ y ∈ L, G x y → pages L G x y = bk) (hhit : ∀ w ∈ L, ∀ x ∈ L, ∀ y ∈ L, ∀ z ∈ L,
      G x y → G x z → G y z →
      ¬ (G x w ∧ G y w ∧ G z w) ∧ ¬ (¬ G x w ∧ ¬ G y w ∧ ¬ G z w)) (hparam : 3 * d = L.length + 3 * bk) (hjump : L.length < 6 * bk) (hne : ∃ v, v ∈ L) :
    ∃ a, d = a + 2 * bk ∧ L.length = 3 * (a + bk) ∧ a < bk
      ∧ (∃ k, a = 2 * k) ∧ a ≠ 1 := by
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ :=
    exists_triangle hreg hpages hparam hjump hne
  refine ⟨onlyCount L G x y z, ?_, ?_, ?_, ?_, ?_⟩
  · have h := triangle_only_add hreg hpages hhit hx hy hz hxy hxz hyz
    omega
  · have h := triangle_only_add hreg hpages hhit hx hy hz hxy hxz hyz
    omega
  · have h := triangle_only_add hreg hpages hhit hx hy hz hxy hxz hyz
    omega
  · have h := triangle_only_add hreg hpages hhit hx hy hz hxy hxz hyz
    exact a_even sym irrefl hreg hpages hparam hne (by omega)
  · have h := triangle_only_add hreg hpages hhit hx hy hz hxy hxz hyz
    obtain ⟨k, hk⟩ := a_even sym irrefl hreg hpages hparam hne
      (a := onlyCount L G x y z) (by omega)
    omega

/-- **`a = 0` classification: `K_{bk,bk,bk}`.** If `d = 2·bk` then
non-adjacency is transitive (an equivalence relation, reflexive by
irreflexivity, symmetric by `sym`), every class
`{w : ¬ G x w}` has size `bk`, `n = 3·bk`, and every vertex is
non-adjacent to exactly one vertex of any fixed triangle — the
three classes of the triangle partition the graph, adjacent iff
in different classes. -/
theorem a_zero_classification (sym : ∀ x y : V, G x y → G y x) (hreg : ∀ x ∈ L, deg L G x = d) (hpages : ∀ x ∈ L, ∀ y ∈ L, G x y → pages L G x y = bk) (hhit : ∀ w ∈ L, ∀ x ∈ L, ∀ y ∈ L, ∀ z ∈ L,
      G x y → G x z → G y z →
      ¬ (G x w ∧ G y w ∧ G z w) ∧ ¬ (¬ G x w ∧ ¬ G y w ∧ ¬ G z w)) (hparam : 3 * d = L.length + 3 * bk) (ha : d = 2 * bk) :
    (∀ x ∈ L, ∀ y ∈ L, ∀ z ∈ L, ¬ G x z → ¬ G z y → ¬ G x y)
      ∧ (∀ x ∈ L, (L.map fun w => ind (¬ G x w)).sum = bk)
      ∧ L.length = 3 * bk
      ∧ (∀ x ∈ L, ∀ y ∈ L, ∀ z ∈ L, G x y → G x z → G y z →
          ∀ w ∈ L,
            (¬ G x w ∧ G y w ∧ G z w)
              ∨ (G x w ∧ ¬ G y w ∧ G z w)
              ∨ (G x w ∧ G y w ∧ ¬ G z w)) := by
  have ha0 : d = 0 + 2 * bk := by omega
  refine ⟨?_, ?_, by omega, ?_⟩
  · intro x hx y hy z hz hxz hzy hxy
    have hnp : nonPages L G x y = 0 :=
      nonPages_eq hreg hpages hparam ha0 hx hy hxy
    have hterm : ind (¬ G x z ∧ ¬ G y z) ≤ nonPages L G x y := by
      show ind (¬ G x z ∧ ¬ G y z)
          ≤ (L.map fun t => ind (¬ G x t ∧ ¬ G y t)).sum
      exact le_sum_of_mem (f := fun t => ind (¬ G x t ∧ ¬ G y t)) hz
    have hyz : ¬ G y z := fun hh => hzy (sym y z hh)
    simp [ind, hxz, hyz] at hterm
    omega
  · intro x hx
    have hsum : (L.map fun w => ind (¬ G x w)).sum + deg L G x
        = L.length := by
      calc (L.map fun w => ind (¬ G x w)).sum + deg L G x
          = (L.map fun w => ind (¬ G x w) + ind (G x w)).sum := by
            rw [sum_map_add]; rfl
        _ = (L.map fun _ => 1).sum :=
            sum_map_congr (fun w _ => by
              by_cases h : G x w <;> simp [ind, h])
        _ = L.length := sum_const_one L
    rw [hreg x hx] at hsum
    omega
  · intro x hx y hy z hz hxy hxz hyz w hw
    have honly_x : onlyCount L G x y z = 0 := by
      have h := triangle_only_add hreg hpages hhit hx hy hz hxy hxz hyz
      omega
    have honly_y : onlyCount L G y x z = 0 := by
      have h := triangle_only_add hreg hpages hhit hy hx hz
        (sym x y hxy) hyz hxz
      omega
    have honly_z : onlyCount L G z x y = 0 := by
      have h := triangle_only_add hreg hpages hhit hz hx hy
        (sym x z hxz) (sym y z hyz) hxy
      omega
    have hhitw := hhit w hw x hx y hy z hz hxy hxz hyz
    by_cases hxw : G x w <;> by_cases hyw : G y w <;> by_cases hzw : G z w
    · exact absurd ⟨hxw, hyw, hzw⟩ hhitw.1
    · exact Or.inr (Or.inr ⟨hxw, hyw, hzw⟩)
    · exact Or.inr (Or.inl ⟨hxw, hyw, hzw⟩)
    · exfalso
      have hterm : ind (G x w ∧ ¬ G y w ∧ ¬ G z w)
          ≤ onlyCount L G x y z := by
        show ind (G x w ∧ ¬ G y w ∧ ¬ G z w)
            ≤ (L.map fun t => ind (G x t ∧ ¬ G y t ∧ ¬ G z t)).sum
        exact le_sum_of_mem (f := fun t => ind (G x t ∧ ¬ G y t ∧ ¬ G z t)) hw
      simp [ind, hxw, hyw, hzw] at hterm
      omega
    · exact Or.inl ⟨hxw, hyw, hzw⟩
    · exfalso
      have hterm : ind (G y w ∧ ¬ G x w ∧ ¬ G z w)
          ≤ onlyCount L G y x z := by
        show ind (G y w ∧ ¬ G x w ∧ ¬ G z w)
            ≤ (L.map fun t => ind (G y t ∧ ¬ G x t ∧ ¬ G z t)).sum
        exact le_sum_of_mem (f := fun t => ind (G y t ∧ ¬ G x t ∧ ¬ G z t)) hw
      simp [ind, hxw, hyw, hzw] at hterm
      omega
    · exfalso
      have hterm : ind (G z w ∧ ¬ G x w ∧ ¬ G y w)
          ≤ onlyCount L G z x y := by
        show ind (G z w ∧ ¬ G x w ∧ ¬ G y w)
            ≤ (L.map fun t => ind (G z t ∧ ¬ G x t ∧ ¬ G y t)).sum
        exact le_sum_of_mem (f := fun t => ind (G z t ∧ ¬ G x t ∧ ¬ G y t)) hw
      simp [ind, hxw, hyw, hzw] at hterm
      omega
    · exact absurd ⟨hxw, hyw, hzw⟩ hhitw.2

/-- **Small parameters.** With `n = 3·(a+bk)`, `a < bk`, `a` even:
for `n ≤ 15` either `a = 0` (the `K_{bk,bk,bk}` case) or
`(n, a, bk) = (15, 2, 3)` (the `H_{5,1}` parameters). -/
theorem small_n_params {n a bk : Nat} (hn : n = 3 * (a + bk))
    (hlt : a < bk) (heven : ∃ k, a = 2 * k) (hn15 : n ≤ 15) :
    a = 0 ∨ (n = 15 ∧ a = 2 ∧ bk = 3) := by
  obtain ⟨k, hk⟩ := heven
  omega

#print axioms triangle_only_add
#print axioms exists_triangle
#print axioms nonPages_eq
#print axioms a_even
#print axioms equality_params
#print axioms a_zero_classification
#print axioms small_n_params

end Erdos80Equality
