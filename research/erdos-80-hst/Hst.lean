/-!
# Erdős 80: the `H_{s,t}` equality family

Classical construction of Erdős–Faudree–Rousseau, as recorded by
Bollobás–Nikiforov, "Books in graphs" (arXiv:math/0405080), Example 4:
partition the vertices into `3s` blocks `V_{ij}` (`i ∈ [3]`, `j ∈ [s]`)
of size `t`, joining two vertices iff their rows differ **and** their
columns differ.  Then `n = 3st`, `e = 3s(s-1)t² = c_s n²` with
`c_s = (s-1)/(3s)`, and every edge lies in exactly `(s-2)t` triangles,
so the booksize is `(s-2)t = (2c_s - 1/3)n` exactly.  For `s ≥ 5`,
`c_s > 1/4`; hence no bound `bk ≥ (2c - 1/3 + ε)n` (any `ε > 0`) can
hold at `c = c_s`, and any equality classification for the
above-quarter gain must include this family.  This is a formalization
of the classical example, not a new result; Erdős 80 growth remains
open.  Labels: THEOREM (this file) / FALSIFIER (ε-improvement at
`c_s`, via `epsilon_falsifier` + `controls.py`).

Everything is from first principles (Lean core only, no Mathlib):
vertices are `Fin 3 × Fin s × Fin t`, and books/neighbourhoods are
explicit duplicate-free lists whose lengths are the counts.
-/

namespace Erdos80Hst

/-- Vertices of `H_{s,t}`: row, column, copy index. -/
abbrev Vertex (s t : Nat) := Fin 3 × Fin s × Fin t

/-- Adjacency in `H_{s,t}`: rows differ and columns differ. -/
def Adj {s t : Nat} (x y : Vertex s t) : Prop :=
  x.1 ≠ y.1 ∧ x.2.1 ≠ y.2.1

/-- `z` is a page of the book on edge `xy` (a common neighbour). -/
def Page {s t : Nat} (x y z : Vertex s t) : Prop :=
  Adj x z ∧ Adj y z

theorem adj_symm {s t : Nat} {x y : Vertex s t} (h : Adj x y) : Adj y x :=
  ⟨Ne.symm h.1, Ne.symm h.2⟩

theorem adj_irrefl {s t : Nat} (x : Vertex s t) : ¬ Adj x x :=
  fun h => h.1 rfl

/-- The third row, distinct from two distinct rows of `Fin 3`. -/
def third (a b : Fin 3) : Fin 3 :=
  if a = 0 then (if b = 1 then 2 else 1)
  else if a = 1 then (if b = 0 then 2 else 0)
  else (if b = 0 then 1 else 0)

theorem third_spec : ∀ a b : Fin 3, a ≠ b →
    third a b ≠ a ∧ third a b ≠ b ∧
    ∀ c : Fin 3, c ≠ a → c ≠ b → c = third a b := by
  decide

/-! ## Generic list counting (first principles) -/

private theorem sum_const (l : List α) (k : Nat) :
    (l.map (fun _ => k)).sum = l.length * k := by
  induction l with
  | nil => simp
  | cons _ xs ih => simp [ih]; grind

private theorem filter_length_add_compl (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : p x = true <;> simp [hx] <;> omega

/-- In a duplicate-free list, the entries equal to a present `a`
number exactly one. -/
private theorem filter_eq_length_one {α : Type} [DecidableEq α]
    {l : List α} {a : α} (nd : l.Nodup) (ha : a ∈ l) :
    (l.filter (fun x => decide (x = a))).length = 1 := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.nodup_cons] at nd
    by_cases hxa : x = a
    · subst hxa
      have hempty : xs.filter (fun y => decide (y = x)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy
        simp only [decide_eq_true_eq]
        exact fun hyx => nd.1 (hyx ▸ hy)
      simp [hempty]
    · have ha' : a ∈ xs := by
        cases List.mem_cons.mp ha with
        | inl h => exact absurd h.symm hxa
        | inr h => exact h
      simp [hxa, ih nd.2 ha']

/-- Filtering by `x = a ∨ x = b` splits as the sum of the two
singleton filters when `a ≠ b`. -/
private theorem filter_or_length_add {α : Type} [DecidableEq α]
    {a b : α} (hne : a ≠ b) (l : List α) :
    (l.filter (fun x => decide (x = a ∨ x = b))).length
      = (l.filter (fun x => decide (x = a))).length
        + (l.filter (fun x => decide (x = b))).length := by
  have hform : l.filter (fun x => decide (x = a ∨ x = b))
      = l.filter (fun x => decide (x = a) || decide (x = b)) := by
    apply List.filter_congr
    intro x _
    by_cases hxa : x = a <;> by_cases hxb : x = b <;> simp [hxa, hxb]
  rw [hform]
  clear hform
  induction l with
  | nil => rfl
  | cons x xs ih =>
    by_cases hxa : x = a
    · have hxb : x ≠ b := hxa ▸ hne
      simp [hxa, hne, ih]; omega
    by_cases hxb : x = b
    · simp [hxb, Ne.symm hne, ih]; omega
    · simp [hxa, hxb, ih]

/-- In a duplicate-free list, the entries equal to `a` or to `b`
(`a ≠ b`, both present) number exactly two. -/
private theorem filter_eq_or_length {α : Type} [DecidableEq α]
    {l : List α} {a b : α} (nd : l.Nodup) (ha : a ∈ l) (hb : b ∈ l)
    (hne : a ≠ b) :
    (l.filter (fun x => decide (x = a ∨ x = b))).length = 2 := by
  rw [filter_or_length_add hne, filter_eq_length_one nd ha,
    filter_eq_length_one nd hb]

/-- Columns of `Fin s` avoiding two distinct columns: `s - 2` of them. -/
theorem cols_avoid_two_length {s : Nat} {a b : Fin s} (hne : a ≠ b) :
    ((List.finRange s).filter
      (fun j => decide (j ≠ a ∧ j ≠ b))).length + 2 = s := by
  have hcompl := filter_length_add_compl (List.finRange s)
    (fun j => decide (j ≠ a ∧ j ≠ b))
  have hcompl' : (List.finRange s).filter
        (fun j => !decide (j ≠ a ∧ j ≠ b))
      = (List.finRange s).filter (fun j => decide (j = a ∨ j = b)) := by
    apply List.filter_congr
    intro j _
    by_cases hja : j = a <;> by_cases hjb : j = b <;> simp [hja, hjb]
  rw [hcompl', List.length_finRange,
    filter_eq_or_length (List.nodup_finRange s)
      (List.mem_finRange a) (List.mem_finRange b) hne] at hcompl
  omega

/-- Columns of `Fin s` avoiding one column: `s - 1` of them. -/
theorem cols_avoid_one_length {s : Nat} (a : Fin s) :
    ((List.finRange s).filter (fun j => decide (j ≠ a))).length + 1 = s := by
  have hcompl := filter_length_add_compl (List.finRange s)
    (fun j => decide (j ≠ a))
  have hcompl' : (List.finRange s).filter (fun j => !decide (j ≠ a))
      = (List.finRange s).filter (fun j => decide (j = a ∨ j = a)) := by
    apply List.filter_congr
    intro j _
    by_cases hja : j = a <;> simp [hja]
  -- the `a ∨ a` filter is the singleton count; reuse the two-point
  -- argument through the complement directly:
  rw [hcompl'] at hcompl
  have hone : ((List.finRange s).filter
      (fun j => decide (j = a ∨ j = a))).length = 1 := by
    have hfilter : (List.finRange s).filter
          (fun j => decide (j = a ∨ j = a))
        = (List.finRange s).filter (fun j => decide (j = a)) := by
      apply List.filter_congr
      intro j _
      by_cases hja : j = a <;> simp [hja]
    rw [hfilter]
    exact filter_eq_length_one (List.nodup_finRange s)
      (List.mem_finRange a)
  rw [List.length_finRange, hone] at hcompl
  omega

/-! ## Product lists of vertices -/

/-- All triples from three lists, in order. -/
def prodList {α β γ : Type} (A : List α) (B : List β) (C : List γ) :
    List (α × β × γ) :=
  A.flatMap (fun a => B.flatMap (fun b => C.map (fun c => (a, b, c))))

theorem mem_prodList {α β γ : Type} {A : List α} {B : List β}
    {C : List γ} {z : α × β × γ} :
    z ∈ prodList A B C ↔ z.1 ∈ A ∧ z.2.1 ∈ B ∧ z.2.2 ∈ C := by
  constructor
  · intro h
    obtain ⟨a, ha, h⟩ := List.mem_flatMap.mp h
    obtain ⟨b, hb, h⟩ := List.mem_flatMap.mp h
    obtain ⟨c, hc, h⟩ := List.mem_map.mp h
    subst h
    exact ⟨ha, hb, hc⟩
  · rintro ⟨ha, hb, hc⟩
    apply List.mem_flatMap.mpr
    exact ⟨z.1, ha, List.mem_flatMap.mpr
      ⟨z.2.1, hb, List.mem_map.mpr ⟨z.2.2, hc, rfl⟩⟩⟩

theorem length_prodList {α β γ : Type} (A : List α) (B : List β)
    (C : List γ) :
    (prodList A B C).length = A.length * B.length * C.length := by
  unfold prodList
  rw [List.length_flatMap]
  have hinner : ∀ b : β, (C.map (fun c => (b, c))).length = C.length :=
    fun _ => List.length_map _
  have hmap : (A.map (fun a =>
        (B.flatMap (fun b => C.map (fun c => (a, b, c)))).length))
      = A.map (fun _ => B.length * C.length) := by
    apply List.map_congr_left
    intro a _
    rw [List.length_flatMap]
    have : (B.map (fun b =>
          (C.map (fun c => (a, b, c))).length))
        = B.map (fun _ => C.length) := by
      apply List.map_congr_left
      intro b _
      exact List.length_map _
    rw [this, sum_const]
  rw [hmap, sum_const]
  grind

theorem nodup_prodList {α β γ : Type} {A : List α} {B : List β}
    {C : List γ} (hA : A.Nodup) (hB : B.Nodup) (hC : C.Nodup) :
    (prodList A B C).Nodup := by
  unfold prodList List.Nodup at *
  rw [List.pairwise_flatMap]
  constructor
  · intro a _
    rw [List.pairwise_flatMap]
    constructor
    · intro b _
      exact hC.map (fun c => (a, b, c))
        (fun _ _ huv h => huv (congrArg Prod.snd (Prod.ext_iff.mp h).2))
    · refine hB.imp (fun {b₁ b₂} hb x hx y hy hxy => ?_)
      obtain ⟨c₁, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨c₂, _, rfl⟩ := List.mem_map.mp hy
      exact hb (congrArg Prod.fst (Prod.ext_iff.mp hxy).2)
  · refine hA.imp (fun {a₁ a₂} ha x hx y hy hxy => ?_)
    obtain ⟨b₁, _, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨c₁, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b₂, _, hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨c₂, _, rfl⟩ := List.mem_map.mp hy
    exact ha (Prod.ext_iff.mp hxy).1

/-! ## The book on an edge: exactly `(s-2)t` pages -/

/-- Explicit duplicate-free list of all pages of the book on `xy`. -/
def pages {s t : Nat} (x y : Vertex s t) : List (Vertex s t) :=
  prodList [third x.1 y.1]
    ((List.finRange s).filter (fun j => decide (j ≠ x.2.1 ∧ j ≠ y.2.1)))
    (List.finRange t)

theorem mem_pages {s t : Nat} {x y z : Vertex s t} (hxy : Adj x y) :
    z ∈ pages x y ↔ Page x y z := by
  obtain ⟨h1, h2, h3⟩ := third_spec x.1 y.1 hxy.1
  unfold pages
  rw [mem_prodList]
  constructor
  · rintro ⟨hz1, hz2, -⟩
    have hz1' : z.1 = third x.1 y.1 := List.mem_singleton.mp hz1
    have hz2' := (List.mem_filter.mp hz2).2
    simp only [decide_eq_true_eq] at hz2'
    exact ⟨⟨fun h => h1 (hz1' ▸ h.symm), fun h => hz2'.1 h.symm⟩,
      ⟨fun h => h2 (hz1' ▸ h.symm), fun h => hz2'.2 h.symm⟩⟩
  · rintro ⟨⟨hxa, hxb⟩, ⟨hya, hyb⟩⟩
    refine ⟨List.mem_singleton.mpr (h3 z.1 (Ne.symm hxa) (Ne.symm hya)),
      List.mem_filter.mpr ⟨List.mem_finRange _,
        by simp [Ne.symm hxb, Ne.symm hyb]⟩,
      List.mem_finRange _⟩

/-- **Booksize count.** Every edge of `H_{s,t}` lies in exactly
`(s-2)t` triangles: the pages form a duplicate-free list of that
length, so `bk(H_{s,t}) = (s-2)t`. -/
theorem book_exact {s t : Nat} {x y : Vertex s t} (hxy : Adj x y) :
    (pages x y).Nodup ∧ (pages x y).length = (s - 2) * t ∧
    ∀ z, Page x y z ↔ z ∈ pages x y := by
  have hcols := cols_avoid_two_length hxy.2
  refine ⟨?_, ?_, fun z => (mem_pages hxy).symm⟩
  · exact nodup_prodList (by simp)
      ((List.nodup_finRange s).filter _) (List.nodup_finRange t)
  · unfold pages
    rw [length_prodList, List.length_finRange]
    simp only [List.length_cons, List.length_nil, Nat.zero_add,
      Nat.one_mul]
    obtain ⟨k, hk⟩ : ∃ k, s = k + 2 := ⟨s - 2, by omega⟩
    subst hk
    simp at hcols ⊢
    rw [hcols]

/-- Every edge lies in a triangle when `s ≥ 3` and `t ≥ 1`
(the Erdős 80 eligibility hypothesis). -/
theorem edge_in_triangle {s t : Nat} (hs : 3 ≤ s) (ht : 1 ≤ t)
    {x y : Vertex s t} (hxy : Adj x y) : ∃ z, Page x y z := by
  obtain ⟨-, hlen, hmem⟩ := book_exact hxy
  have hpos : 0 < (pages x y).length := by
    rw [hlen]
    exact Nat.mul_pos (by omega) ht
  obtain ⟨z, hz⟩ := List.exists_mem_of_length_pos hpos
  exact ⟨z, (hmem z).mpr hz⟩

/-! ## Order, degree, edges -/

/-- All vertices of `H_{s,t}`. -/
def verts (s t : Nat) : List (Vertex s t) :=
  prodList (List.finRange 3) (List.finRange s) (List.finRange t)

theorem verts_length (s t : Nat) : (verts s t).length = 3 * s * t := by
  unfold verts
  rw [length_prodList, List.length_finRange, List.length_finRange,
    List.length_finRange]

theorem verts_nodup (s t : Nat) : (verts s t).Nodup :=
  nodup_prodList (List.nodup_finRange 3) (List.nodup_finRange s)
    (List.nodup_finRange t)

/-- Explicit duplicate-free list of all neighbours of `x`. -/
def neighbours {s t : Nat} (x : Vertex s t) : List (Vertex s t) :=
  prodList ((List.finRange 3).filter (fun i => decide (i ≠ x.1)))
    ((List.finRange s).filter (fun j => decide (j ≠ x.2.1)))
    (List.finRange t)

theorem mem_neighbours {s t : Nat} {x z : Vertex s t} :
    z ∈ neighbours x ↔ Adj x z := by
  unfold neighbours
  rw [mem_prodList]
  constructor
  · rintro ⟨hz1, hz2, -⟩
    have h1 := (List.mem_filter.mp hz1).2
    have h2 := (List.mem_filter.mp hz2).2
    simp only [decide_eq_true_eq] at h1 h2
    exact ⟨Ne.symm h1, Ne.symm h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨List.mem_filter.mpr ⟨List.mem_finRange _,
        by simp [Ne.symm h1]⟩,
      List.mem_filter.mpr ⟨List.mem_finRange _,
        by simp [Ne.symm h2]⟩,
      List.mem_finRange _⟩

/-- `H_{s,t}` is `2(s-1)t`-regular. -/
theorem degree_exact {s t : Nat} (x : Vertex s t) :
    (neighbours x).Nodup ∧ (neighbours x).length = 2 * (s - 1) * t ∧
    ∀ z, Adj x z ↔ z ∈ neighbours x := by
  have hrows := cols_avoid_one_length (s := 3) x.1
  have hcols := cols_avoid_one_length x.2.1
  refine ⟨nodup_prodList ((List.nodup_finRange 3).filter _)
      ((List.nodup_finRange s).filter _) (List.nodup_finRange t),
    ?_, fun z => (mem_neighbours).symm⟩
  unfold neighbours
  rw [length_prodList, List.length_finRange]
  obtain ⟨k, hk⟩ : ∃ k, s = k + 1 := ⟨s - 1, by
    have hpos := x.2.1.isLt
    omega⟩
  subst hk
  simp at hrows hcols ⊢
  rw [hrows, hcols]

/-! ## Equality arithmetic at `c_s = (s-1)/(3s)`

Stated cross-multiplied over `Nat` (exact, no division): with
`n = 3st`, `e = 3s(s-1)t²`, `bk = (s-2)t`, the identities below are
`e = c_s n²` and `bk = (2c_s - 1/3)n`.  The checker `controls.py`
verifies the same identities in `Fraction` arithmetic. -/

/-- Density identity: `(3s)·e = (s-1)·n²`, i.e. `e = c_s n²`. -/
theorem density_identity (s t : Nat) :
    (3 * s) * (3 * s * (s - 1) * t * t) = (s - 1) * (3 * s * t) ^ 2 := by
  grind

/-- Book identity: `(3s)·bk = (s-2)·n`, i.e. `bk = (2c_s - 1/3)n`
since `2c_s - 1/3 = (s-2)/(3s)`. -/
theorem book_identity (s t : Nat) :
    (3 * s) * ((s - 2) * t) = (s - 2) * (3 * s * t) := by
  grind

/-- For `s ≥ 5`, `c_s > 1/4`: cross-multiplied, `4(s-1) > 3s`.
At `s = 4`, `c_4 = 1/4` exactly (boundary). -/
theorem above_quarter {s : Nat} (hs : 5 ≤ s) : 3 * s < 4 * (s - 1) := by
  omega

theorem quarter_boundary : 4 * (4 - 1) = 3 * 4 := by decide

/-- **FALSIFIER.** Any improvement of the coefficient at `c_s` is
false: for every `d ≥ 1`, the demanded book `((s-2)+d)t` strictly
exceeds the actual book `(s-2)t` of `H_{s,t}` (for `t ≥ 1`), while
`H_{s,t}` has density exactly `c_s` and every edge in a triangle.
In rational terms: `bk(H_{s,t}) = (2c_s - 1/3)n < (2c_s - 1/3 + ε)n`
for every `ε > 0`.  Equality classifications must include `H_{s,t}`. -/
theorem epsilon_falsifier {s t d : Nat} (ht : 1 ≤ t) (hd : 1 ≤ d) :
    (s - 2) * t < ((s - 2) + d) * t := by
  have : (s - 2) * t + 1 * t ≤ ((s - 2) + d) * t := by
    rw [Nat.add_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right t hd) _
  omega

#print axioms book_exact
#print axioms edge_in_triangle
#print axioms degree_exact
#print axioms density_identity
#print axioms book_identity
#print axioms epsilon_falsifier

end Erdos80Hst
