import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Stanley Conjecture 15: SimpleGraph bridge for the #317 inductive tree model

Standalone verification copy. In the repository this file sits next to
`novel/stanley-cut-twins/every-budget/Solution.lean` and imports it; here the
definitions it needs (`T`, `edges`, `degree`, `interior`, `peak`, `Mask`,
`maskCoeff`, `RootIso`, `Iso`, `Twins`) are reproduced verbatim in statement
form so the bridge can be kernel-checked without the rest of the package.

Credit: Ali Romman (aliromman/math #7, merged 26 Nov 2026) is earlier for the
refutation at every m ≥ 5 and already has a Mathlib `SimpleGraph` bridge;
Ashton William Allen's November 2026 large-k refutation is earlier for large
k. No first/priority claim is made here. This file only translates the #317
inductive presentation into Mathlib `SimpleGraph` language.

## What is proved unconditionally here
* `graph a : SimpleGraph (Fin (edges a + 1))` for every inductive tree `a`,
  with adjacency defined by recursion on the presentation (root = vertex 0;
  `glue` identifies the two roots; `stem` adds a fresh root joined to the old
  root). Symmetry and irreflexivity are proved, not assumed.
* Vertex count: `Fintype.card (Fin (edges a + 1)) = edges a + 1`.
* `graph_connected`: `graph a` is a connected `SimpleGraph`.
* Adjacency recursion equations at the root for `stem`/`glue`.
* `graph_degree_le_peak`: `(graph a).degree v ≤ peak a` for every vertex
  (bridge hypothesis 1, discharged); root degree is exactly `degree a`.
* `graph_isTree`: `graph a` is a tree (connected, proved above, plus
  `Nat.card (graph a).edgeSet = edges a` via the degree-sum formula and
  `totalNbr_eq_two_mul_edges`), hence acyclic. Acyclicity was the third
  pinned gap next to items 2-3 below; it is now discharged, leaving exactly
  items 2-3.

## Exact wall (pinned, not proved)
Item 1 of the original three bridge hypotheses is now proved
(`graph_degree_le_peak`). The precise remaining implication is two items:
2. isomorphism reflection: a `SimpleGraph` isomorphism `graph a ≃g graph b`
   implies the inductive `Iso a b` (the converse direction is not needed)
   — proved below for `edges a ≤ 1` (`iso_reflection_of_edges_le_one`),
   with the general invariants `edges_eq_of_graph_iso` /
   `peak_eq_of_graph_iso` proved; edges ≥ 2 remains open;
3. coefficient agreement: the graph-side deletion coefficient `F` (any
   isomorphism-invariant function on `SimpleGraph`s) agrees with #317's
   `maskCoeff` on `graph a`.
Acyclicity (`SimpleGraph.IsTree`) IS proved here (`graph_isTree`).
`twins_graph_of_iso_coeff` shows items 2-3 are *sufficient* (with item 1
proved) to transport #317's `Twins n m` into `SimpleGraph` language.
Nothing here claims items 2-3, and `Twins` itself is #317's theorem, not
reproved here.
-/

namespace UnitGap

/-- Reproduced from #317 `Solution.lean` (statement form only). -/
inductive T where
  | dot
  | glue (a b : T)
  | stem (a : T)

open T

def edges : T → Nat
  | dot => 0
  | glue a b => edges a + edges b
  | stem a => edges a + 1

def degree : T → Nat
  | dot => 0
  | glue a b => degree a + degree b
  | stem _ => 1

def interior : T → Nat
  | dot => 0
  | glue a b => max (interior a) (interior b)
  | stem a => max (degree a + 1) (interior a)

def peak (a : T) := max (degree a) (interior a)

abbrev H := Nat → Nat

inductive RootIso : T → T → Prop where
  | refl (a) : RootIso a a
  | sym {a b} : RootIso a b → RootIso b a
  | trans {a b c} : RootIso a b → RootIso b c → RootIso a c
  | comm (a b) : RootIso (glue a b) (glue b a)
  | assoc (a b c) : RootIso (glue (glue a b) c) (glue a (glue b c))
  | unit (a) : RootIso (glue a dot) a
  | glueIso {a b c d} : RootIso a b → RootIso c d → RootIso (glue a c) (glue b d)
  | child {a b} : RootIso a b → RootIso (stem a) (stem b)

def bridge (a b : T) := glue a (stem b)

inductive Iso : T → T → Prop where
  | rooted {a b} : RootIso a b → Iso a b
  | slide (a b) : Iso (bridge a b) (bridge b a)
  | sym {a b} : Iso a b → Iso b a
  | trans {a b c} : Iso a b → Iso b c → Iso a c

def Mask : T → Type
  | dot => Unit
  | glue a b => Mask a × Mask b
  | stem a => Mask a × Bool

def masks : (a : T) → List (Mask a)
  | dot => [()]
  | glue a b => (masks a).flatMap fun x => (masks b).map (fun y => (x, y))
  | stem a => (masks a).flatMap fun x => [(x, false), (x, true)]

def parts : (a : T) → Mask a → Nat × List Nat
  | dot, _ => (0, [])
  | glue a b, (x, y) =>
    let p := parts a x
    let q := parts b y
    (p.1 + q.1, p.2 ++ q.2)
  | stem a, (x, d) =>
    let p := parts a x
    if d then (0, (p.1 + 1) :: p.2) else (p.1 + 1, p.2)

def deleted : (a : T) → Mask a → Nat
  | dot, _ => 0
  | glue a b, (x, y) => deleted a x + deleted b y
  | stem a, (x, d) => deleted a x + if d then 1 else 0

def partition (a : T) (x : Mask a) : H :=
  fun i => (((parts a x).1 + 1) :: (parts a x).2).count i

open Classical in
noncomputable def indicator (k : Nat) (p : H) (g : Nat) (q : H) : Int :=
  if g = k ∧ q = p then 1 else 0

def sum {α : Type} (l : List α) (f : α → Int) := (l.map f).sum

noncomputable def maskCoeff (a : T) (k : Nat) (p : H) :=
  sum (masks a) fun x => indicator k p (deleted a x) (partition a x)

def Twins (n m : Nat) : Prop :=
  ∃ a b : T, edges a + 1 = n ∧ edges b + 1 = n ∧ peak a ≤ 7 ∧ peak b ≤ 7 ∧
    ¬ Iso a b ∧ (∀ k ≤ m, ∀ p : H, maskCoeff a k p = maskCoeff b k p) ∧
    ∃ p : H, maskCoeff a (m + 1) p = maskCoeff b (m + 1) p + 1

/-! ## The graph of an inductive tree

Vertices are `Fin (edges a + 1)`; vertex `0` is the root.
* `dot`: one vertex, no edges.
* `stem a`: fresh root `0`, old vertices shifted by `+1`; new edge `0—1`
  (old root), plus old edges shifted.
* `glue a b`: `a`'s vertices keep their indices `0 … edges a`; `b`'s root is
  identified with `0` and `b`'s other vertex `l ≥ 1` becomes `edges a + l`.
  Adjacency is the union of the two sides under these index maps. -/

/-- Boolean adjacency on raw natural indices (false outside the vertex range). -/
def adjB : T → Nat → Nat → Bool
  | dot, _, _ => false
  | glue a b, i, j =>
      adjB a i j ||
        ((decide (i = 0) || decide (edges a < i)) &&
          (decide (j = 0) || decide (edges a < j)) &&
          adjB b (if i = 0 then 0 else i - edges a)
            (if j = 0 then 0 else j - edges a))
  | stem a, i, j =>
      (decide (i = 0) && decide (j = 1)) || (decide (i = 1) && decide (j = 0)) ||
        (decide (0 < i) && decide (0 < j) && adjB a (i - 1) (j - 1))

theorem adjB_symm (a : T) (i j : Nat) : adjB a i j = adjB a j i := by
  induction a generalizing i j with
  | dot => rfl
  | glue a b iha ihb =>
      simp only [adjB, iha i j, ihb]
      cases adjB a j i <;> cases adjB b _ _ <;>
        simp [Bool.and_comm, Bool.or_comm]
  | stem a ih =>
      simp only [adjB, ih (i - 1) (j - 1)]
      cases decide (i = 0) <;> cases decide (j = 0) <;>
        cases decide (i = 1) <;> cases decide (j = 1) <;>
        cases decide (0 < i) <;> cases decide (0 < j) <;>
        cases adjB a (j - 1) (i - 1) <;> rfl

theorem adjB_irrefl (a : T) (i : Nat) : adjB a i i = false := by
  induction a generalizing i with
  | dot => rfl
  | glue a b iha ihb => simp [adjB, iha i, ihb]
  | stem a ih =>
      simp only [adjB, ih (i - 1)]
      by_cases h0 : i = 0 <;> by_cases h1 : i = 1 <;> simp [h0, h1]

theorem adjB_bounds {a : T} {i j : Nat} (h : adjB a i j = true) :
    i < edges a + 1 ∧ j < edges a + 1 := by
  induction a generalizing i j with
  | dot => simp [adjB] at h
  | glue a b iha ihb =>
      simp only [adjB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with h | ⟨⟨hi, hj⟩, hb⟩
      · have := iha h; simp only [edges]; omega
      · have hb' := ihb hb
        have key : ∀ x : Nat, (x = 0 ∨ edges a < x) →
            (if x = 0 then 0 else x - edges a) < edges b + 1 →
            x < edges a + edges b + 1 := by
          intro x hx h
          rcases hx with rfl | hx
          · omega
          · rw [ite_eq_right (by omega : x ≠ 0)] at h; omega
        simp only [edges]
        exact ⟨key i hi hb'.1, key j hj hb'.2⟩
  | stem a ih =>
      simp only [adjB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      have hstem : edges (stem a) = edges a + 1 := rfl
      rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨⟨hi, hj⟩, ha⟩
      · rw [hstem]; omega
      · rw [hstem]; omega
      · have := ih ha; rw [hstem]; omega

/-- The Mathlib `SimpleGraph` of an inductive tree. -/
def graph (a : T) : SimpleGraph (Fin (edges a + 1)) where
  Adj i j := adjB a i.val j.val = true
  symm := ⟨by intro i j h; rw [adjB_symm]; exact h⟩
  loopless := ⟨by intro i h; rw [adjB_irrefl] at h; exact Bool.noConfusion h⟩

instance (a : T) : DecidableRel (graph a).Adj :=
  fun i j => inferInstanceAs (Decidable (adjB a i.val j.val = true))

theorem graph_adj {a : T} {i j : Fin (edges a + 1)} :
    (graph a).Adj i j ↔ adjB a i.val j.val = true := Iff.rfl

theorem graph_card (a : T) : Fintype.card (Fin (edges a + 1)) = edges a + 1 :=
  Fintype.card_fin _

/-- Root adjacency under `stem`: the fresh root is joined only to the old root. -/
theorem adjB_stem_root (a : T) (j : Nat) :
    adjB (stem a) 0 j = decide (j = 1) := by
  simp [adjB]

/-- Root adjacency under `glue`: neighbours of the identified root are the
root-neighbours from either side (right side reindexed). -/
theorem adjB_glue_root (a b : T) (j : Nat) :
    adjB (glue a b) 0 j =
      (adjB a 0 j ||
        ((decide (j = 0) || decide (edges a < j)) &&
          adjB b 0 (if j = 0 then 0 else j - edges a))) := by
  simp [adjB]

/-! ## Connectedness -/

private theorem reachable_root (a : T) (i : Fin (edges a + 1)) :
    (graph a).Reachable ⟨0, by omega⟩ i := by
  induction a with
  | dot =>
      have : i = ⟨0, by omega⟩ := by
        apply Fin.ext; simp [edges] at i ⊢; omega
      rw [this]
  | glue a b iha ihb =>
      by_cases hi : i.val ≤ edges a
      · -- embed `graph a` into `graph (glue a b)` by index inclusion
        let f : graph a →g graph (glue a b) :=
          { toFun := fun v => ⟨v.val, by simp only [edges]; omega⟩
            map_rel' := by
              intro u v huv
              show adjB (glue a b) u.val v.val = true
              simp only [adjB, show adjB a u.val v.val = true from huv, Bool.true_or] }
        have h := (iha ⟨i.val, by omega⟩).map f
        convert h using 2
      · -- vertex comes from the `b` side: i = edges a + l, l ≥ 1
        obtain ⟨l, hl, hi_eq⟩ : ∃ l : Fin (edges b + 1), 0 < l.val ∧
            i = ⟨edges a + l.val, by have hlt := l.isLt; simp only [edges]; omega⟩ :=
          ⟨⟨i.val - edges a, by
              have hlt := i.isLt; simp only [edges] at hlt; omega⟩, by show 0 < i.val - edges a; omega,
            by apply Fin.ext; show i.val = edges a + (i.val - edges a); omega⟩
        rw [hi_eq]
        let φ : Fin (edges b + 1) → Fin (edges (glue a b) + 1) :=
          fun v => if v.val = 0 then ⟨0, by omega⟩
            else ⟨edges a + v.val, by have hlt := v.isLt; simp only [edges]; omega⟩
        have hφ : ∀ v : Fin (edges b + 1), (φ v).val =
            if v.val = 0 then 0 else edges a + v.val := fun v => by
          simp [φ]; split <;> simp_all
        let f : graph b →g graph (glue a b) :=
          { toFun := φ
            map_rel' := by
              intro u v huv
              show adjB (glue a b) (φ u).val (φ v).val = true
              rw [hφ, hφ]
              simp only [adjB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
              right
              have hu : (if u.val = 0 then 0 else edges a + u.val) = 0 ∨
                  edges a < (if u.val = 0 then 0 else edges a + u.val) := by
                by_cases hu0 : u.val = 0
                · exact Or.inl (by rw [ite_eq_left hu0])
                · exact Or.inr (by rw [ite_eq_right hu0]; omega)
              have hv : (if v.val = 0 then 0 else edges a + v.val) = 0 ∨
                  edges a < (if v.val = 0 then 0 else edges a + v.val) := by
                by_cases hv0 : v.val = 0
                · exact Or.inl (by rw [ite_eq_left hv0])
                · exact Or.inr (by rw [ite_eq_right hv0]; omega)
              refine ⟨⟨hu, hv⟩, ?_⟩
              · have e1 : (if (if u.val = 0 then 0 else edges a + u.val) = 0 then 0
                    else (if u.val = 0 then 0 else edges a + u.val) - edges a) = u.val := by
                  split <;> split <;> simp_all
                have e2 : (if (if v.val = 0 then 0 else edges a + v.val) = 0 then 0
                    else (if v.val = 0 then 0 else edges a + v.val) - edges a) = v.val := by
                  split <;> split <;> simp_all
                rw [e1, e2]; exact huv }
        have h := (ihb l).map f
        have h0 : φ ⟨0, by omega⟩ = ⟨0, by omega⟩ := by apply Fin.ext; simp [hφ]
        have hl' : φ l = ⟨edges a + l.val, by simp only [edges]; omega⟩ := by
          apply Fin.ext; rw [hφ]; simp [show l.val ≠ 0 by omega]
        have h' : (graph (glue a b)).Reachable (φ ⟨0, by omega⟩) (φ l) := h
        rw [h0, hl'] at h'
        exact h'
  | stem a ih =>
      by_cases hi : i.val = 0
      · have : i = ⟨0, by omega⟩ := Fin.ext hi
        rw [this]
      · obtain ⟨l, rfl⟩ : ∃ l : Fin (edges a + 1),
            i = ⟨l.val + 1, by simp only [edges]; omega⟩ :=
          ⟨⟨i.val - 1, by
              have hlt := i.isLt; simp only [edges] at hlt; omega⟩,
            by apply Fin.ext; simp; omega⟩
        let f : graph a →g graph (stem a) :=
          { toFun := fun v => ⟨v.val + 1, by simp only [edges]; omega⟩
            map_rel' := by
              intro u v huv
              show adjB (stem a) (u.val + 1) (v.val + 1) = true
              simp only [adjB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
              exact Or.inr ⟨⟨by omega, by omega⟩, by simpa using (show adjB a u.val v.val = true from huv)⟩ }
        have h := (ih l).map f
        have hedge : (graph (stem a)).Adj ⟨0, by omega⟩
            ⟨1, by simp only [edges]; omega⟩ := by
          show adjB (stem a) 0 1 = true
          rw [adjB_stem_root]; rfl
        have h1 : f ⟨0, by omega⟩ = ⟨1, by simp only [edges]; omega⟩ := by
          apply Fin.ext; rfl
        rw [h1] at h
        exact (SimpleGraph.Adj.reachable hedge).trans h

theorem graph_connected (a : T) : (graph a).Connected := by
  refine ⟨fun u v => ?_⟩
  exact ((reachable_root a u).symm).trans (reachable_root a v)

/-! ## Controls (positive / falsifier / boundary) -/

-- positive: stem edge present; glue star centre joined to both leaves
example : adjB (stem dot) 0 1 = true := by decide
example : adjB (glue (stem dot) (stem dot)) 0 1 = true := by decide
example : adjB (glue (stem dot) (stem dot)) 0 2 = true := by decide
-- falsifier: no loops, leaves of the star are not adjacent
example : adjB (glue (stem dot) (stem dot)) 0 0 = false := by decide
example : adjB (glue (stem dot) (stem dot)) 1 2 = false := by decide
-- boundary: out-of-range indices are never adjacent; dot has no edges
example : adjB (stem dot) 0 2 = false := by decide
example : adjB dot 0 0 = false := by decide
example : (graph (stem dot)).Adj ⟨0, by decide⟩ ⟨1, by decide⟩ := by decide

/-! ## Degree bound: hypothesis 1 discharged

`nbrCount a i` counts neighbours of raw index `i` as a range sum, so the
`stem`/`glue` index maps become `Finset.sum_range_succ'` /
`Finset.sum_range_add` manipulations. The simultaneous induction proves
the root count is exactly `degree a` and every vertex count is at most
`peak a`; the root equality is what makes the `stem` case (old root gains
the fresh root) and the `glue` case (identified roots add) close. -/

/-- Neighbour count of raw index `i` in `graph a`, as a range sum. -/
def nbrCount (a : T) (i : Nat) : Nat :=
  ∑ j ∈ Finset.range (edges a + 1), if adjB a i j then 1 else 0

theorem adjB_eq_false_of_edges_lt_left {a : T} {i j : Nat} (h : edges a < i) :
    adjB a i j = false := by
  cases hb : adjB a i j with
  | false => rfl
  | true => have := (adjB_bounds hb).1; omega

theorem adjB_eq_false_of_edges_lt_right {a : T} {i j : Nat} (h : edges a < j) :
    adjB a i j = false := by
  cases hb : adjB a i j with
  | false => rfl
  | true => have := (adjB_bounds hb).2; omega

/-- `stem`, non-root vertex: neighbours are the shifted old neighbours,
plus the fresh root exactly when `i = 1` (the old root). -/
theorem nbrCount_stem_succ (a : T) {i : Nat} (hi : 0 < i) :
    nbrCount (stem a) i = nbrCount a (i - 1) + if i = 1 then 1 else 0 := by
  unfold nbrCount
  have hsplit : edges (stem a) + 1 = (edges a + 1) + 1 := rfl
  rw [hsplit, Finset.sum_range_succ']
  have hterm : ∀ j : Nat, (if adjB (stem a) i (j + 1) then 1 else 0) =
      if adjB a (i - 1) j then 1 else 0 := by
    intro j
    have hadj : adjB (stem a) i (j + 1) = adjB a (i - 1) j := by
      simp [adjB, hi, show i ≠ 0 by omega]
    rw [hadj]
  rw [Finset.sum_congr rfl (fun j _ => hterm j)]
  have hroot : (if adjB (stem a) i 0 then 1 else 0) = if i = 1 then 1 else 0 := by
    have hadj : adjB (stem a) i 0 = decide (i = 1) := by
      rw [adjB_symm]; exact adjB_stem_root a i
    rw [hadj]; by_cases h : i = 1 <;> simp [h]
  rw [hroot]

/-- `stem`, fresh root: exactly one neighbour. -/
theorem nbrCount_stem_root (a : T) : nbrCount (stem a) 0 = 1 := by
  unfold nbrCount
  have hsplit : edges (stem a) + 1 = (edges a + 1) + 1 := rfl
  rw [hsplit, Finset.sum_range_succ']
  have hterm : ∀ j : Nat, (if adjB (stem a) 0 (j + 1) then 1 else 0) =
      if j = 0 then 1 else 0 := by
    intro j
    rw [adjB_stem_root]
    by_cases h : j = 0 <;> simp [h]
  rw [Finset.sum_congr rfl (fun j _ => hterm j)]
  have hsum : (∑ j ∈ Finset.range (edges a + 1), if j = 0 then 1 else 0) = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  rw [hsum]
  simp [adjB_irrefl]

/-- `glue`, identified root: neighbour counts of the two roots add. -/
theorem nbrCount_glue_root (a b : T) :
    nbrCount (glue a b) 0 = nbrCount a 0 + nbrCount b 0 := by
  unfold nbrCount
  have hsplit : edges (glue a b) + 1 = (edges a + 1) + edges b := by
    simp only [edges]; omega
  rw [hsplit, Finset.sum_range_add]
  have hleft : (∑ j ∈ Finset.range (edges a + 1),
      if adjB (glue a b) 0 j then 1 else 0) =
      ∑ j ∈ Finset.range (edges a + 1), if adjB a 0 j then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    have hadj : adjB (glue a b) 0 j = adjB a 0 j := by
      rw [adjB_glue_root]
      by_cases hj0 : j = 0
      · subst hj0; simp [adjB_irrefl]
      · simp [hj0, show ¬ edges a < j by omega]
    rw [hadj]
  have hright : (∑ x ∈ Finset.range (edges b),
      if adjB (glue a b) 0 (edges a + 1 + x) then 1 else 0) =
      ∑ x ∈ Finset.range (edges b), if adjB b 0 (x + 1) then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro x _
    have hadj : adjB (glue a b) 0 (edges a + 1 + x) = adjB b 0 (x + 1) := by
      rw [adjB_glue_root]
      have h1 : adjB a 0 (edges a + 1 + x) = false :=
        adjB_eq_false_of_edges_lt_right (by omega)
      have h2 : edges a + 1 + x ≠ 0 := by omega
      have h3 : edges a < edges a + 1 + x := by omega
      have h4 : edges a + 1 + x - edges a = x + 1 := by omega
      simp [h1, h3, h4]
    rw [hadj]
  rw [hleft, hright]
  have hb : (∑ j ∈ Finset.range (edges b + 1), if adjB b 0 j then 1 else 0) =
      (∑ x ∈ Finset.range (edges b), if adjB b 0 (x + 1) then 1 else 0) +
        if adjB b 0 0 then 1 else 0 :=
    Finset.sum_range_succ' _ _
  rw [hb]; simp [adjB_irrefl]

/-- `glue`, non-root vertex on the left side: neighbours stay on the left. -/
theorem nbrCount_glue_left (a b : T) {i : Nat} (hi0 : 0 < i) (hia : i ≤ edges a) :
    nbrCount (glue a b) i = nbrCount a i := by
  unfold nbrCount
  have hsplit : edges (glue a b) + 1 = (edges a + 1) + edges b := by
    simp only [edges]; omega
  rw [hsplit, Finset.sum_range_add]
  have hadj : ∀ j : Nat, adjB (glue a b) i j = adjB a i j := by
    intro j
    simp only [adjB]
    simp [show i ≠ 0 by omega, show ¬ edges a < i by omega]
  have hright : (∑ x ∈ Finset.range (edges b),
      if adjB (glue a b) i (edges a + 1 + x) then 1 else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    rw [hadj, adjB_eq_false_of_edges_lt_right (by omega : edges a < edges a + 1 + x)]
    simp
  rw [hright, Nat.add_zero]
  exact Finset.sum_congr rfl (fun j _ => by rw [hadj])

/-- `glue`, non-root vertex on the right side: neighbours are the right-side
neighbours of `i - edges a`, with the identified root at index `0`. -/
theorem nbrCount_glue_right (a b : T) {i : Nat} (hi : edges a < i) :
    nbrCount (glue a b) i = nbrCount b (i - edges a) := by
  unfold nbrCount
  have hsplit : edges (glue a b) + 1 = (edges a + 1) + edges b := by
    simp only [edges]; omega
  rw [hsplit, Finset.sum_range_add]
  have hleft : (∑ j ∈ Finset.range (edges a + 1),
      if adjB (glue a b) i j then 1 else 0) =
      if adjB b (i - edges a) 0 then 1 else 0 := by
    have hsplit' : edges a + 1 = edges a + 1 := rfl
    conv_lhs => rw [show edges a + 1 = edges a + 1 from rfl]
    rw [Finset.sum_range_succ']
    have hzero : (∑ x ∈ Finset.range (edges a),
        if adjB (glue a b) i (x + 1) then 1 else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      rw [Finset.mem_range] at hx
      have hadj : adjB (glue a b) i (x + 1) = false := by
        simp only [adjB]
        have h1 : adjB a i (x + 1) = false := adjB_eq_false_of_edges_lt_left hi
        simp [h1, show ¬ edges a < x + 1 by omega]
      rw [hadj]; simp
    rw [hzero, Nat.zero_add]
    have hadj0 : adjB (glue a b) i 0 = adjB b (i - edges a) 0 := by
      simp only [adjB]
      have h1 : adjB a i 0 = false := adjB_eq_false_of_edges_lt_left hi
      simp [h1, show i ≠ 0 by omega, hi]
    rw [hadj0]
  have hright : (∑ x ∈ Finset.range (edges b),
      if adjB (glue a b) i (edges a + 1 + x) then 1 else 0) =
      ∑ x ∈ Finset.range (edges b), if adjB b (i - edges a) (x + 1) then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro x _
    have hadj : adjB (glue a b) i (edges a + 1 + x) = adjB b (i - edges a) (x + 1) := by
      simp only [adjB]
      have h1 : adjB a i (edges a + 1 + x) = false :=
        adjB_eq_false_of_edges_lt_left hi
      have h2 : edges a + 1 + x ≠ 0 := by omega
      have h3 : edges a < edges a + 1 + x := by omega
      have h4 : edges a + 1 + x - edges a = x + 1 := by omega
      simp [h1, show i ≠ 0 by omega, hi, h3, h4]
    rw [hadj]
  rw [hleft, hright]
  have hb : (∑ j ∈ Finset.range (edges b + 1),
      if adjB b (i - edges a) j then 1 else 0) =
      (∑ x ∈ Finset.range (edges b), if adjB b (i - edges a) (x + 1) then 1 else 0) +
        if adjB b (i - edges a) 0 then 1 else 0 :=
    Finset.sum_range_succ' _ _
  rw [hb]; omega

/-- Simultaneous induction: root neighbour count is exactly `degree a`,
and every vertex neighbour count is at most `peak a`. -/
theorem nbrCount_root_and_le_peak (a : T) :
    nbrCount a 0 = degree a ∧
      ∀ i : Nat, i < edges a + 1 → nbrCount a i ≤ peak a := by
  induction a with
  | dot =>
      constructor
      · simp [nbrCount, edges, adjB, degree]
      · intro i hi
        simp only [edges] at hi
        have : i = 0 := by omega
        subst this
        simp [nbrCount, edges, adjB, peak, degree, interior]
  | glue a b iha ihb =>
      obtain ⟨hroot_a, hle_a⟩ := iha
      obtain ⟨hroot_b, hle_b⟩ := ihb
      have hpeak_a : peak a ≤ peak (glue a b) := by
        simp only [peak, interior, degree]; omega
      have hpeak_b : peak b ≤ peak (glue a b) := by
        simp only [peak, interior, degree]; omega
      constructor
      · rw [nbrCount_glue_root, hroot_a, hroot_b]; rfl
      · intro i hi
        simp only [edges] at hi
        by_cases hi0 : i = 0
        · subst hi0
          rw [nbrCount_glue_root, hroot_a, hroot_b]
          simp only [peak, degree, interior]; omega
        · by_cases hia : i ≤ edges a
          · rw [nbrCount_glue_left a b (by omega) hia]
            exact le_trans (hle_a i (by omega)) hpeak_a
          · rw [nbrCount_glue_right a b (by omega)]
            exact le_trans (hle_b (i - edges a) (by omega)) hpeak_b
  | stem a ih =>
      obtain ⟨hroot_a, hle_a⟩ := ih
      have hpeak_a : peak a ≤ peak (stem a) := by
        simp only [peak, interior, degree]; omega
      constructor
      · rw [nbrCount_stem_root]; rfl
      · intro i hi
        simp only [edges] at hi
        by_cases hi0 : i = 0
        · subst hi0
          rw [nbrCount_stem_root]
          simp only [peak, interior, degree]; omega
        · rw [nbrCount_stem_succ a (by omega : 0 < i)]
          by_cases hi1 : i = 1
          · subst hi1
            have h0 : (1 : Nat) - 1 = 0 := rfl
            rw [h0, hroot_a]
            show degree a + 1 ≤ peak (stem a)
            unfold peak interior degree; omega
          · simp only [ite_eq_right hi1, Nat.add_zero]
            exact le_trans (hle_a (i - 1) (by omega)) hpeak_a

theorem nbrCount_root (a : T) : nbrCount a 0 = degree a :=
  (nbrCount_root_and_le_peak a).1

theorem nbrCount_le_peak (a : T) {i : Nat} (hi : i < edges a + 1) :
    nbrCount a i ≤ peak a :=
  (nbrCount_root_and_le_peak a).2 i hi

/-- The `SimpleGraph` degree is the raw neighbour count. -/
theorem graph_degree_eq_nbrCount (a : T) (v : Fin (edges a + 1)) :
    (graph a).degree v = nbrCount a v.val := by
  unfold SimpleGraph.degree nbrCount
  rw [← Finset.card_filter]
  apply Finset.card_bij (fun j _ => j.val)
  · intro j hj
    simp only [SimpleGraph.mem_neighborFinset, graph_adj] at hj
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨j.isLt, by simpa using hj⟩
  · intro x _ y _ hxy
    exact Fin.ext hxy
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    exact ⟨⟨j, hj.1⟩, by
      simp only [SimpleGraph.mem_neighborFinset, graph_adj]
      simpa using hj.2, rfl⟩

/-- **Bridge hypothesis 1, discharged unconditionally:** every vertex of
`graph a` has `SimpleGraph` degree at most `peak a`. -/
theorem graph_degree_le_peak (a : T) (v : Fin (edges a + 1)) :
    (graph a).degree v ≤ peak a := by
  rw [graph_degree_eq_nbrCount]
  exact nbrCount_le_peak a v.isLt

/-- Root degree is exactly `degree a`. -/
theorem graph_root_degree (a : T) :
    (graph a).degree ⟨0, by omega⟩ = degree a := by
  rw [graph_degree_eq_nbrCount]; exact nbrCount_root a

-- controls: positive (star centre count 2 = peak), falsifier (not 3, leaf
-- count 1), boundary (dot count 0)
example : nbrCount (glue (stem dot) (stem dot)) 0 = 2 := by decide
example : peak (glue (stem dot) (stem dot)) = 2 := by decide
example : nbrCount (glue (stem dot) (stem dot)) 0 ≠ 3 := by decide
example : nbrCount (glue (stem dot) (stem dot)) 1 = 1 := by decide
example : nbrCount dot 0 = 0 := by decide
example : (graph (glue (stem dot) (stem dot))).degree ⟨0, by decide⟩ = 2 := by
  rw [graph_root_degree]; decide

/-! ## Tree property: acyclicity discharged

`totalNbr a` sums the raw neighbour counts over all vertices. Induction on
the presentation (root counts add under `glue`; `stem` adds the fresh root
and its one extra incidence at the old root) gives `totalNbr a = 2 * edges a`.
The degree-sum formula then gives `(graph a).edgeFinset.card = edges a`, and
connectedness plus `edges a + 1` vertices gives `IsTree` by
`SimpleGraph.isTree_iff_connected_and_card`. -/

/-- Sum of raw neighbour counts over all vertices of `graph a`. -/
def totalNbr (a : T) : Nat :=
  ∑ i ∈ Finset.range (edges a + 1), nbrCount a i

theorem totalNbr_eq_two_mul_edges (a : T) : totalNbr a = 2 * edges a := by
  induction a with
  | dot => simp [totalNbr, edges, nbrCount, adjB]
  | glue a b iha ihb =>
      have hleft : (∑ i ∈ Finset.range (edges a + 1), nbrCount (glue a b) i) =
          totalNbr a + nbrCount b 0 := by
        rw [Finset.sum_range_succ']
        have hterm : ∀ x ∈ Finset.range (edges a),
            nbrCount (glue a b) (x + 1) = nbrCount a (x + 1) := by
          intro x hx
          rw [Finset.mem_range] at hx
          exact nbrCount_glue_left a b (by omega) (by omega)
        rw [Finset.sum_congr rfl hterm, nbrCount_glue_root]
        unfold totalNbr
        rw [Finset.sum_range_succ']
        omega
      have hright : (∑ x ∈ Finset.range (edges b),
            nbrCount (glue a b) (edges a + 1 + x)) + nbrCount b 0 =
          totalNbr b := by
        have hterm : ∀ x ∈ Finset.range (edges b),
            nbrCount (glue a b) (edges a + 1 + x) = nbrCount b (x + 1) := by
          intro x _
          rw [nbrCount_glue_right a b (by omega)]
          congr 1
          omega
        rw [Finset.sum_congr rfl hterm]
        unfold totalNbr
        rw [Finset.sum_range_succ']
      have hsplit : edges (glue a b) + 1 = (edges a + 1) + edges b := by
        simp only [edges]; omega
      unfold totalNbr
      rw [hsplit, Finset.sum_range_add, hleft]
      have he : edges (glue a b) = edges a + edges b := rfl
      omega
  | stem a ih =>
      have hsplit : edges (stem a) + 1 = (edges a + 1) + 1 := rfl
      unfold totalNbr
      rw [hsplit, Finset.sum_range_succ']
      have hterm : ∀ x ∈ Finset.range (edges a + 1),
          nbrCount (stem a) (x + 1) = nbrCount a x + if x = 0 then 1 else 0 := by
        intro x _
        rw [nbrCount_stem_succ a (by omega)]
        by_cases hx : x = 0 <;> simp [hx]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      have hone : (∑ x ∈ Finset.range (edges a + 1),
          if x = 0 then 1 else 0) = 1 := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro b _ hb; simp [hb]
        · simp
      rw [hone, nbrCount_stem_root]
      unfold totalNbr at ih
      have he : edges (stem a) = edges a + 1 := rfl
      omega

/-- Edge count of `graph a` is exactly `edges a` (degree-sum formula). -/
theorem graph_card_edgeFinset (a : T) : (graph a).edgeFinset.card = edges a := by
  have hsum : ∑ v, (graph a).degree v = 2 * edges a := by
    simp_rw [graph_degree_eq_nbrCount]
    rw [Fin.sum_univ_eq_sum_range (fun i => nbrCount a i) (edges a + 1)]
    exact totalNbr_eq_two_mul_edges a
  have h := (graph a).sum_degrees_eq_twice_card_edges
  omega

theorem graph_natCard_edgeSet (a : T) :
    Nat.card (graph a).edgeSet = edges a := by
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
    graph_card_edgeFinset]

/-- **`graph a` is a tree**, unconditionally: connected (proved above) with
`edges a` edges on `edges a + 1` vertices. This discharges the acyclicity
gap pinned next to bridge items 2-3; items 2-3 themselves remain open. -/
theorem graph_isTree (a : T) : (graph a).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨graph_connected a, ?_⟩
  rw [graph_natCard_edgeSet]
  simp

theorem graph_isAcyclic (a : T) : (graph a).IsAcyclic :=
  (graph_isTree a).isAcyclic

-- controls: positive (star has 2 edges, is a tree; stem dot is a tree),
-- falsifier (star edge count is not 3, totalNbr is not 6),
-- boundary (dot has 0 edges and is a tree)
example : (graph (glue (stem dot) (stem dot))).edgeFinset.card = 2 := by
  rw [graph_card_edgeFinset]; decide
example : (graph (glue (stem dot) (stem dot))).IsTree :=
  graph_isTree _
example : (graph (stem dot)).IsTree := graph_isTree _
example : (graph (glue (stem dot) (stem dot))).edgeFinset.card ≠ 3 := by
  rw [graph_card_edgeFinset]; decide
example : totalNbr (glue (stem dot) (stem dot)) = 4 := by decide
example : totalNbr (glue (stem dot) (stem dot)) ≠ 6 := by decide
example : (graph dot).edgeFinset.card = 0 := by
  rw [graph_card_edgeFinset]; decide
example : (graph dot).IsTree := graph_isTree _

/-! ## The exact remaining implication, pinned as an interface -/

/-- The original three bridge facts; item 1 is now proved
(`graph_degree_le_peak`), items 2-3 are not (see file header). `F` is any
graph-side deletion coefficient; invariance of `F` under graph isomorphism is
part of what a future definition of `F` must supply, and is not needed for
the transport below because agreement is hypothesised directly on `graph a`. -/
def BridgeHypotheses
    (F : ∀ {V : Type} [Fintype V] [DecidableEq V], SimpleGraph V → Nat → H → Int) :
    Prop :=
  (∀ (a : T) (v : Fin (edges a + 1)), (graph a).degree v ≤ peak a) ∧
  (∀ a b : T, Nonempty (graph a ≃g graph b) → Iso a b) ∧
  (∀ (a : T) (k : Nat) (p : H), F (graph a) k p = maskCoeff a k p)

/-- Conditional transport: #317's `Twins n m` plus `BridgeHypotheses F`
gives two connected `SimpleGraph`s of order `n`, maximum degree at most `7`,
nonisomorphic as `SimpleGraph`s, with `F`-coefficients agreeing through `m`
deletions and differing by exactly one at `m + 1`. Label: CONDITIONAL on
`BridgeHypotheses F`; `Twins` is #317's theorem. -/
theorem twins_graph
    (F : ∀ {V : Type} [Fintype V] [DecidableEq V], SimpleGraph V → Nat → H → Int)
    {n m : Nat} (h : Twins n m) (hb : BridgeHypotheses F) :
    ∃ a b : T, edges a + 1 = n ∧ edges b + 1 = n ∧
      (graph a).Connected ∧ (graph b).Connected ∧
      (∀ v, (graph a).degree v ≤ 7) ∧ (∀ v, (graph b).degree v ≤ 7) ∧
      ¬ Nonempty (graph a ≃g graph b) ∧
      (∀ k ≤ m, ∀ p : H, F (graph a) k p = F (graph b) k p) ∧
      ∃ p : H, F (graph a) (m + 1) p = F (graph b) (m + 1) p + 1 := by
  obtain ⟨a, b, ea, eb, pa, pb, ni, agree, p, gap⟩ := h
  obtain ⟨hdeg, hiso, hcoeff⟩ := hb
  refine ⟨a, b, ea, eb, graph_connected a, graph_connected b,
    fun v => le_trans (hdeg a v) pa, fun v => le_trans (hdeg b v) pb,
    fun e => ni (hiso a b e), fun k hk p => ?_, p, ?_⟩
  · calc F (graph a) k p = maskCoeff a k p := hcoeff a k p
      _ = maskCoeff b k p := agree k hk p
      _ = F (graph b) k p := (hcoeff b k p).symm
  · calc F (graph a) (m + 1) p = maskCoeff a (m + 1) p := hcoeff a (m + 1) p
      _ = maskCoeff b (m + 1) p + 1 := gap
      _ = F (graph b) (m + 1) p + 1 := congrArg (· + 1) (hcoeff b (m + 1) p).symm

theorem twins_graph_of_iso_coeff
    (F : ∀ {V : Type} [Fintype V] [DecidableEq V], SimpleGraph V → Nat → H → Int)
    {n m : Nat} (h : Twins n m)
    (hiso : ∀ a b : T, Nonempty (graph a ≃g graph b) → Iso a b)
    (hcoeff : ∀ (a : T) (k : Nat) (p : H), F (graph a) k p = maskCoeff a k p) :
    ∃ a b : T, edges a + 1 = n ∧ edges b + 1 = n ∧
      (graph a).Connected ∧ (graph b).Connected ∧
      (∀ v, (graph a).degree v ≤ 7) ∧ (∀ v, (graph b).degree v ≤ 7) ∧
      ¬ Nonempty (graph a ≃g graph b) ∧
      (∀ k ≤ m, ∀ p : H, F (graph a) k p = F (graph b) k p) ∧
      ∃ p : H, F (graph a) (m + 1) p = F (graph b) (m + 1) p + 1 :=
  twins_graph F h ⟨fun a v => graph_degree_le_peak a v, hiso, hcoeff⟩

/-- Conditional transport, tree-strengthened: as `twins_graph_of_iso_coeff`
but both graphs are additionally certified trees (`graph_isTree`,
unconditional). Still CONDITIONAL on items 2-3 (iso reflection, coefficient
agreement); `Twins` is #317's theorem. -/
theorem twins_graph_isTree
    (F : ∀ {V : Type} [Fintype V] [DecidableEq V], SimpleGraph V → Nat → H → Int)
    {n m : Nat} (h : Twins n m)
    (hiso : ∀ a b : T, Nonempty (graph a ≃g graph b) → Iso a b)
    (hcoeff : ∀ (a : T) (k : Nat) (p : H), F (graph a) k p = maskCoeff a k p) :
    ∃ a b : T, edges a + 1 = n ∧ edges b + 1 = n ∧
      (graph a).Connected ∧ (graph b).Connected ∧
      (graph a).IsTree ∧ (graph b).IsTree ∧
      (∀ v, (graph a).degree v ≤ 7) ∧ (∀ v, (graph b).degree v ≤ 7) ∧
      ¬ Nonempty (graph a ≃g graph b) ∧
      (∀ k ≤ m, ∀ p : H, F (graph a) k p = F (graph b) k p) ∧
      ∃ p : H, F (graph a) (m + 1) p = F (graph b) (m + 1) p + 1 := by
  obtain ⟨a, b, ea, eb, ca, cb, da, db, ni, agree, gap⟩ :=
    twins_graph_of_iso_coeff F h hiso hcoeff
  exact ⟨a, b, ea, eb, ca, cb, graph_isTree a, graph_isTree b, da, db, ni,
    agree, gap⟩

/-! ## Isomorphism reflection: invariants, attainment, and base cases

First steps toward bridge item 2 (iso reflection), by rooted-tree
reconstruction. A graph isomorphism preserves every vertex degree, hence
preserves `edges` (degree-sum formula) and `peak` — the latter needs the
peak to be *attained* at some vertex (`exists_nbrCount_eq_peak`), proved by
simultaneous induction over the `stem`/`glue` neighbour-count recursions.
Reflection itself is proved for presentations with at most one edge:
there the classification of `RootIso` normal forms (`dot`, `stem dot`) is
complete. The explicit slide `iso_slide_root_edge` is the reconstruction
seed in general: the path `stem (stem dot)` and the star
`glue (stem dot) (stem dot)` are the same unrooted tree, and `Iso`'s slide
across the root edge — precomposed with the `RootIso` unit/comm
normalisation of `bridge dot (stem dot)` — connects them, even though
their root degrees differ (1 vs 2), so no `RootIso` can. The remaining
wall is stated exactly after `iso_reflection_of_edges_le_one`. -/

/-- The peak is attained at some vertex. -/
theorem exists_nbrCount_eq_peak (a : T) :
    ∃ i : Nat, i < edges a + 1 ∧ nbrCount a i = peak a := by
  induction a with
  | dot => exact ⟨0, by decide, by simp [nbrCount, edges, adjB, peak, degree, interior]⟩
  | glue a b iha ihb =>
      obtain ⟨i, hi, hia⟩ := iha
      obtain ⟨j, hj, hjb⟩ := ihb
      have hpeak : peak (glue a b) =
          max (degree a + degree b) (max (peak a) (peak b)) := by
        simp only [peak, interior, degree]; omega
      by_cases hdeg : max (peak a) (peak b) ≤ degree a + degree b
      · refine ⟨0, by simp only [edges]; omega, ?_⟩
        rw [nbrCount_glue_root, nbrCount_root, nbrCount_root, hpeak,
          Nat.max_eq_left hdeg]
      · have hpk : peak (glue a b) = max (peak a) (peak b) := by
          rw [hpeak]; exact Nat.max_eq_right (le_of_lt (lt_of_not_ge hdeg))
        by_cases hab : peak b ≤ peak a
        · rw [hpk, Nat.max_eq_left hab]
          by_cases hi0 : i = 0
          · -- vacuous unless `degree b = 0`; the root attains either way
            refine ⟨0, by simp only [edges]; omega, ?_⟩
            rw [nbrCount_glue_root, nbrCount_root, nbrCount_root]
            have hda : degree a = peak a := by
              rw [← hia, hi0]; exact (nbrCount_root a).symm
            have hdb : degree b = 0 := by
              have hb1 : degree b ≤ peak b := by simp only [peak]; omega
              omega
            omega
          · refine ⟨i, by simp only [edges]; omega, ?_⟩
            rw [nbrCount_glue_left a b (by omega) (by omega)]; exact hia
        · have hba : peak a ≤ peak b := le_of_not_ge hab
          rw [hpk, Nat.max_eq_right hba]
          by_cases hj0 : j = 0
          · refine ⟨0, by simp only [edges]; omega, ?_⟩
            rw [nbrCount_glue_root, nbrCount_root, nbrCount_root]
            have hdb : degree b = peak b := by
              rw [← hjb, hj0]; exact (nbrCount_root b).symm
            have hda : degree a = 0 := by
              have ha1 : degree a ≤ peak a := by simp only [peak]; omega
              omega
            omega
          · refine ⟨edges a + j, by simp only [edges]; omega, ?_⟩
            rw [nbrCount_glue_right a b (by omega),
              show edges a + j - edges a = j by omega]; exact hjb
  | stem a ih =>
      obtain ⟨i, hi, hia⟩ := ih
      have hpeak : peak (stem a) = max (degree a + 1) (peak a) := by
        simp only [peak, interior, degree]; omega
      by_cases h : peak a ≤ degree a + 1
      · refine ⟨1, by simp only [edges]; omega, ?_⟩
        rw [hpeak, Nat.max_eq_left h, nbrCount_stem_succ a (by omega : 0 < 1)]
        simp [nbrCount_root]
      · have hpk : peak (stem a) = peak a := by
          rw [hpeak]; exact Nat.max_eq_right (le_of_lt (lt_of_not_ge h))
        rw [hpk]
        by_cases hi0 : i = 0
        · exfalso
          have hda : degree a = peak a := by
            rw [← hia, hi0]; exact (nbrCount_root a).symm
          omega
        · refine ⟨i + 1, by simp only [edges]; omega, ?_⟩
          rw [nbrCount_stem_succ a (by omega : 0 < i + 1),
            show i + 1 - 1 = i by omega,
            ite_eq_right (show ¬ (i + 1 = 1) by omega), Nat.add_zero]; exact hia

/-- A graph isomorphism preserves the edge count of the presentation. -/
theorem edges_eq_of_graph_iso {a b : T} (e : graph a ≃g graph b) :
    edges a = edges b := by
  have hsum : ∀ x : T, ∑ v, (graph x).degree v = 2 * edges x := by
    intro x
    simp_rw [graph_degree_eq_nbrCount]
    rw [Fin.sum_univ_eq_sum_range (fun i => nbrCount x i) (edges x + 1)]
    exact totalNbr_eq_two_mul_edges x
  have hdeg : ∀ v : Fin (edges a + 1),
      (graph b).degree (e v) = (graph a).degree v := fun v => e.degree_eq v
  have hcomp : ∑ v, (graph b).degree v = ∑ v, (graph a).degree v := by
    rw [← Equiv.sum_comp e.toEquiv (fun v => (graph b).degree v)]
    exact Finset.sum_congr rfl (fun v _ => hdeg v)
  rw [hsum a, hsum b] at hcomp; omega

/-- A graph isomorphism preserves the peak (maximum degree). One inequality
is the proved degree bound `graph_degree_le_peak`; the other is attainment
`exists_nbrCount_eq_peak` transported along the isomorphism. -/
theorem peak_eq_of_graph_iso {a b : T} (e : graph a ≃g graph b) :
    peak a = peak b := by
  apply le_antisymm
  · obtain ⟨i, hi, hia⟩ := exists_nbrCount_eq_peak a
    have h1 : (graph a).degree ⟨i, hi⟩ = peak a := by
      rw [graph_degree_eq_nbrCount]; exact hia
    have h2 : (graph b).degree (e ⟨i, hi⟩) = peak a := by
      rw [e.degree_eq]; exact h1
    rw [← h2]; exact graph_degree_le_peak b _
  · obtain ⟨i, hi, hib⟩ := exists_nbrCount_eq_peak b
    have h1 : (graph b).degree ⟨i, hi⟩ = peak b := by
      rw [graph_degree_eq_nbrCount]; exact hib
    have h2 : (graph a).degree (e.symm ⟨i, hi⟩) = peak b := by
      rw [e.symm.degree_eq]; exact h1
    rw [← h2]; exact graph_degree_le_peak a _

-- controls for attainment: positive (star centre attains peak 2),
-- falsifier (centre count is not 1), boundary (dot attains peak 0)
example : nbrCount (glue (stem dot) (stem dot)) 0 =
    peak (glue (stem dot) (stem dot)) := by decide
example : nbrCount (glue (stem dot) (stem dot)) 0 ≠ 1 := by decide
example : nbrCount dot 0 = peak dot := by decide
-- controls for the invariants: positive (identity iso preserves edges/peak)
example : edges (stem (stem dot)) = edges (stem (stem dot)) :=
  edges_eq_of_graph_iso (SimpleGraph.Iso.refl)
example : peak (glue (stem dot) (stem dot)) = peak (glue (stem dot) (stem dot)) :=
  peak_eq_of_graph_iso (SimpleGraph.Iso.refl)

/-- Classification at zero edges: only `dot`, up to rooted isomorphism. -/
theorem rootIso_of_edges_eq_zero : ∀ b : T, edges b = 0 → RootIso b dot
  | .dot, _ => RootIso.refl _
  | .glue a b, h =>
      (RootIso.glueIso (rootIso_of_edges_eq_zero a (by simp only [edges] at h; omega))
        (rootIso_of_edges_eq_zero b (by simp only [edges] at h; omega))).trans
        (RootIso.unit dot)
  | .stem a, h => by simp only [edges] at h; omega

/-- Classification at one edge: only `stem dot`, up to rooted isomorphism. -/
theorem rootIso_of_edges_eq_one : ∀ b : T, edges b = 1 → RootIso b (stem dot)
  | .dot, h => by simp only [edges] at h; omega
  | .stem a, h =>
      RootIso.child (rootIso_of_edges_eq_zero a (by simp only [edges] at h; omega))
  | .glue a b, h => by
      by_cases ha : edges a = 1
      · have hb : edges b = 0 := by simp only [edges] at h; omega
        exact (RootIso.glueIso (rootIso_of_edges_eq_one a ha)
          (rootIso_of_edges_eq_zero b hb)).trans (RootIso.unit _)
      · have ha0 : edges a = 0 := by simp only [edges] at h; omega
        have hb1 : edges b = 1 := by simp only [edges] at h; omega
        exact ((RootIso.glueIso (rootIso_of_edges_eq_zero a ha0)
          (rootIso_of_edges_eq_one b hb1)).trans
          (RootIso.comm dot (stem dot))).trans (RootIso.unit _)

/-- **Isomorphism reflection, base case (edges ≤ 1):** a `SimpleGraph`
isomorphism between presentations with at most one edge already gives the
inductive `Iso`. Rooted-tree reconstruction in miniature: classify both
sides by edge count (preserved, `edges_eq_of_graph_iso`) and match the
`RootIso` normal forms. -/
theorem iso_reflection_of_edges_le_one {a b : T} (ha : edges a ≤ 1)
    (e : Nonempty (graph a ≃g graph b)) : Iso a b := by
  obtain ⟨e⟩ := e
  have hb : edges b = edges a := (edges_eq_of_graph_iso e).symm
  by_cases h0 : edges a = 0
  · exact Iso.rooted (RootIso.trans (rootIso_of_edges_eq_zero a h0)
      (RootIso.sym (rootIso_of_edges_eq_zero b (by omega))))
  · have h1 : edges a = 1 := by omega
    exact Iso.rooted (RootIso.trans (rootIso_of_edges_eq_one a h1)
      (RootIso.sym (rootIso_of_edges_eq_one b (by omega))))

/-- **Re-rooting across the root edge (the slide, concretely):** the path
`stem (stem dot)` and the star `glue (stem dot) (stem dot)` are `Iso`,
via `bridge dot (stem dot)` — `RootIso`-normalised to the path by
comm/unit — and one slide. Their root degrees are 1 and 2, so this pair
is a falsifier for any strengthening of reflection to `RootIso`. -/
theorem iso_slide_root_edge :
    Iso (stem (stem dot)) (glue (stem dot) (stem dot)) := by
  have h1 : RootIso (bridge dot (stem dot)) (stem (stem dot)) :=
    (RootIso.comm dot (stem (stem dot))).trans (RootIso.unit _)
  exact (Iso.rooted (RootIso.sym h1)).trans (Iso.slide dot (stem dot))

-- controls: positive (both one-edge glue orders classify to `stem dot`),
-- falsifier (root degrees of the slide pair differ: 1 ≠ 2, so the slide
-- is not a `RootIso` artefact), boundary (zero-edge glue classifies to `dot`)
example : RootIso (glue dot (stem dot)) (stem dot) :=
  rootIso_of_edges_eq_one _ (by decide)
example : RootIso (glue (stem dot) dot) (stem dot) :=
  rootIso_of_edges_eq_one _ (by decide)
example : degree (stem (stem dot)) = 1 := by decide
example : degree (glue (stem dot) (stem dot)) = 2 := by decide
example : degree (stem (stem dot)) ≠ degree (glue (stem dot) (stem dot)) := by decide
example : RootIso (glue dot dot) dot := rootIso_of_edges_eq_zero _ (by decide)

/-! Exact remaining wall for bridge item 2 (iso reflection in general):
rooted reflection at edges ≥ 2 — given a graph isomorphism fixing the
root, decompose both graphs at the root (components of `graph a` after
deleting vertex `0` are the child subtrees), match the components by a
degree/peak-sorted bijection, and recurse; plus re-rooting: an arbitrary
graph isomorphism sends the root to some vertex `v`, and iterated slides
along the path from the root to `v` (each slide is one root-edge crossing,
`iso_slide_root_edge` is the first instance) reduce to the rooted case.
Neither the root-deletion component decomposition nor the slide iteration
is formalised yet; item 3 (coefficient agreement) is untouched. -/

#print axioms graph_connected
#print axioms graph_degree_le_peak
#print axioms graph_isTree
#print axioms exists_nbrCount_eq_peak
#print axioms edges_eq_of_graph_iso
#print axioms peak_eq_of_graph_iso
#print axioms rootIso_of_edges_eq_zero
#print axioms rootIso_of_edges_eq_one
#print axioms iso_reflection_of_edges_le_one
#print axioms iso_slide_root_edge
#print axioms twins_graph
#print axioms twins_graph_of_iso_coeff
#print axioms twins_graph_isTree

end UnitGap
