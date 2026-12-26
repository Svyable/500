/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.Quiver.Path.Weight
public import Mathlib.Data.Fintype.Card
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Exact rectangular placement certificates

For a prescribed precedence quiver, the supremum of incoming path weights is a
componentwise least feasible coordinate if every path and its terminal extent
fit the available capacity. On finite vertex types with positive extents a
topological rank certificate bounds the length of every path, so it suffices to
check paths shorter than the number of vertices.

Choose a separating direction for each pair of rectangles. The two induced
precedence certificates are equivalent to a legal placement, with boundary
contact allowed. This is the movable, axis-parallel rectangle model, not a
guarantee about fixed obstacles or a numerical placement heuristic.

Motivation: the public FalconPlacer README (Svyable/Macro-Placement-2026-Contest).
This independent formulation uses Mathlib's native Quiver.Path.addWeight.
The related anchored path-potential method appears in Arthur Freitas Ramos,
David Barros Hulak and Ruy Jose Guerra Barretto de Queiroz, MathEconLib's
ForMathlib/Combinatorics/Quiver/Path/Potential.lean.
-/

@[expose] public section

namespace RectangleCertificate

open Set Quiver

section Axis

variable {V : Type*} [Quiver V]

/-- A directed edge consumes the extent of its source rectangle. -/
def extentWeight (size : V → ℝ) {a b : V} (_ : a ⟶ b) : ℝ := size a

def AxisLegal (size : V → ℝ) (C : ℝ) (x : V → ℝ) : Prop :=
  (∀ v, 0 ≤ x v ∧ x v + size v ≤ C) ∧
  ∀ {u v : V} (_ : u ⟶ v), x u + size u ≤ x v

def Incoming (size : V → ℝ) (b : V) : Set ℝ :=
  Set.range (fun p : Σ a, Path a b => p.2.addWeight (extentWeight size))

noncomputable def earliest (size : V → ℝ) (b : V) : ℝ := sSup (Incoming size b)

theorem incoming_nonempty (size : V → ℝ) (b : V) : (Incoming size b).Nonempty :=
  ⟨0, ⟨⟨b, .nil⟩, by simp⟩⟩

def AllPathBounds (size : V → ℝ) (C : ℝ) : Prop :=
  ∀ a b (p : Path a b), p.addWeight (extentWeight size) + size b ≤ C

theorem legal_path_change {size : V → ℝ} {C : ℝ} {x : V → ℝ}
    (hx : AxisLegal size C x) {a b : V} (p : Path a b) :
    x a + p.addWeight (extentWeight size) ≤ x b := by
  induction p with
  | nil => simp
  | cons p e ih =>
    rw [Path.addWeight_cons]
    have he := hx.2 e
    dsimp only [extentWeight]
    linarith only [ih, he]

theorem legal_all_paths {size : V → ℝ} {C : ℝ} {x : V → ℝ}
    (hx : AxisLegal size C x) : AllPathBounds size C := by
  intro a b p
  linarith only [legal_path_change hx p, (hx.1 a).1, (hx.1 b).2]

theorem incoming_bounded {size : V → ℝ} {C : ℝ} (h : AllPathBounds size C) (b : V) :
    BddAbove (Incoming size b) := by
  refine ⟨C - size b, ?_⟩
  rintro _ ⟨⟨a, p⟩, rfl⟩
  linarith only [h a b p]

/-- The incoming path supremum is itself a legal coordinate vector. -/
theorem earliest_legal {size : V → ℝ} {C : ℝ} (h : AllPathBounds size C) :
    AxisLegal size C (earliest size) := by
  constructor
  · intro v
    refine ⟨le_csSup (incoming_bounded h v) (show 0 ∈ Incoming size v from
      ⟨⟨v, .nil⟩, by simp⟩), ?_⟩
    have hu : earliest size v ≤ C - size v := csSup_le (incoming_nonempty size v) (by
      rintro _ ⟨⟨a,p⟩,rfl⟩
      linarith only [h a v p])
    linarith
  · intro u v e
    have hu : earliest size u ≤ earliest size v - size u := csSup_le
      (incoming_nonempty size u) (by
        rintro _ ⟨⟨a,p⟩,rfl⟩
        have hv : (p.cons e).addWeight (extentWeight size) ≤ earliest size v :=
          le_csSup (incoming_bounded h v) (show (p.cons e).addWeight (extentWeight size) ∈
            Incoming size v from ⟨⟨a,p.cons e⟩, rfl⟩)
        rw [Path.addWeight_cons] at hv
        dsimp only [extentWeight] at hv
        linarith only [hv])
    linarith

/-- No alternative feasible coordinate can lie below the path supremum. -/
theorem earliest_le {size : V → ℝ} {C : ℝ} {x : V → ℝ} (hx : AxisLegal size C x) :
    ∀ b, earliest size b ≤ x b := by
  intro b
  apply csSup_le (incoming_nonempty size b)
  rintro _ ⟨⟨a,p⟩,rfl⟩
  linarith only [legal_path_change hx p, (hx.1 a).1]

theorem axis_iff_all_paths (size : V → ℝ) (C : ℝ) :
    (∃ x, AxisLegal size C x) ↔ AllPathBounds size C :=
  ⟨fun ⟨_, hx⟩ => legal_all_paths hx, fun h => ⟨earliest size, earliest_legal h⟩⟩

/-- Ranks need not distinguish incomparable vertices; every edge strictly advances. -/
def RankCertificate (N : Nat) : Prop :=
  ∃ rank : V → Nat, (∀ v, rank v < N) ∧ ∀ {u v : V} (_ : u ⟶ v), rank u < rank v

def AxisCertificate (size : V → ℝ) (C : ℝ) (N : Nat) : Prop :=
  RankCertificate (V := V) N ∧
  ∀ a b (p : Path a b), p.length < N → p.addWeight (extentWeight size) + size b ≤ C

theorem ranked_path_length {rank : V → Nat}
    (hr : ∀ {u v : V} (_ : u ⟶ v), rank u < rank v)
    {a b : V} (p : Path a b) : rank a + p.length ≤ rank b := by
  induction p with
  | nil => simp
  | cons p e ih =>
    have he := hr e
    simp only [Path.length_cons]
    omega

theorem no_positive_length_cycle {N : Nat} (h : RankCertificate (V := V) N)
    {a : V} (p : Path a a) : p.length = 0 := by
  obtain ⟨rank, _, hr⟩ := h
  have hp := ranked_path_length hr p
  omega

theorem axis_certificate_legal {size : V → ℝ} {C : ℝ} {N : Nat}
    (h : AxisCertificate size C N) : AxisLegal size C (earliest size) := by
  apply earliest_legal
  obtain ⟨⟨rank, hn, hr⟩, hpath⟩ := h
  intro a b p
  apply hpath a b p
  have hlen := ranked_path_length hr p
  have hN := hn b
  omega

variable [Fintype V]

theorem legal_rank {size : V → ℝ} {C : ℝ} {x : V → ℝ}
    (hpos : ∀ v, 0 < size v) (hx : AxisLegal size C x) :
    RankCertificate (V := V) (Fintype.card V) := by
  classical
  let S (v : V) : Finset V := Finset.univ.filter fun w => x w < x v
  refine ⟨fun v => (S v).card, ?_, ?_⟩
  · intro v
    have hs : S v ⊆ Finset.univ := Finset.subset_univ _
    have hp := (Finset.ssubset_iff_of_subset hs).mpr ⟨v, Finset.mem_univ _, by simp [S]⟩
    simpa using Finset.card_lt_card hp
  · intro u v e
    have hlt : x u < x v := by linarith only [hx.2 e, hpos u]
    have hs : S u ⊆ S v := by
      intro w hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2.trans hlt⟩
    have hp := (Finset.ssubset_iff_of_subset hs).mpr ⟨u, by simp [S, hlt], by simp [S]⟩
    exact Finset.card_lt_card hp

theorem axis_iff_finite_certificate (size : V → ℝ) (C : ℝ) (hpos : ∀ v, 0 < size v) :
    (∃ x, AxisLegal size C x) ↔ AxisCertificate size C (Fintype.card V) := by
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨legal_rank hpos hx, fun a b p _ => legal_all_paths hx a b p⟩
  · intro h
    exact ⟨earliest size, axis_certificate_legal h⟩

end Axis

/-- Each relation gets its own quiver carrier, avoiding overlapping instances. -/
structure Vertex (ι : Type*) (E : ι → ι → Prop) where
  label : ι

def vertexEquiv {ι : Type*} (E : ι → ι → Prop) : Vertex ι E ≃ ι where
  toFun := Vertex.label
  invFun := Vertex.mk
  left_inv := by intro x; cases x; rfl
  right_inv := by intro x; rfl

instance {ι : Type*} (E : ι → ι → Prop) : Quiver (Vertex ι E) :=
  ⟨fun u v => PLift (E u.label v.label)⟩

noncomputable instance {ι : Type*} [Fintype ι] (E : ι → ι → Prop) : Fintype (Vertex ι E) :=
  Fintype.ofEquiv ι (vertexEquiv E).symm

@[simp] theorem vertex_card {ι : Type*} [Fintype ι] (E : ι → ι → Prop) :
    Fintype.card (Vertex ι E) = Fintype.card ι := Fintype.card_congr (vertexEquiv E)

inductive Direction
  | left | right | below | above
  deriving DecidableEq

def horizontal {ι : Type*} (d : ι → ι → Direction) (i j : ι) : Prop :=
  i ≠ j ∧ (d i j = .left ∨ d j i = .right)

def vertical {ι : Type*} (d : ι → ι → Direction) (i j : ι) : Prop :=
  i ≠ j ∧ (d i j = .below ∨ d j i = .above)

def RectLegal {ι : Type*} (w h : ι → ℝ) (W H : ℝ) (x y : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ x i ∧ x i + w i ≤ W ∧ 0 ≤ y i ∧ y i + h i ≤ H) ∧
  ∀ i j, i ≠ j → x i + w i ≤ x j ∨ x j + w j ≤ x i ∨
    y i + h i ≤ y j ∨ y j + h j ≤ y i

noncomputable def chooseDirection {ι : Type*} (w h x y : ι → ℝ) (i j : ι) : Direction :=
  if x i + w i ≤ x j then .left else if x j + w j ≤ x i then .right else
    if y i + h i ≤ y j then .below else .above

theorem chosen_direction_valid {ι : Type*} {w h x y : ι → ℝ} {W H : ℝ}
    (hxy : RectLegal w h W H x y) {i j : ι} (hij : i ≠ j) :
    match chooseDirection w h x y i j with
    | .left => x i + w i ≤ x j
    | .right => x j + w j ≤ x i
    | .below => y i + h i ≤ y j
    | .above => y j + h j ≤ y i := by
  unfold chooseDirection
  split_ifs with h1 h2 h3
  · exact h1
  · exact h2
  · exact h3
  · rcases hxy.2 i j hij with h | h | h | h
    · contradiction
    · contradiction
    · contradiction
    · exact h

def RectCertificate {ι : Type*} [Fintype ι] (w h : ι → ℝ) (W H : ℝ)
    (d : ι → ι → Direction) : Prop :=
  AxisCertificate (fun v : Vertex ι (horizontal d) => w v.label) W (Fintype.card ι) ∧
  AxisCertificate (fun v : Vertex ι (vertical d) => h v.label) H (Fintype.card ι)

theorem rect_iff_certificate {ι : Type*} [Fintype ι] (w h : ι → ℝ) (W H : ℝ)
    (hw : ∀ i, 0 < w i) (hh : ∀ i, 0 < h i) :
    (∃ x y, RectLegal w h W H x y) ↔ ∃ d, RectCertificate w h W H d := by
  constructor
  · rintro ⟨x,y,hxy⟩
    let d := chooseDirection w h x y
    refine ⟨d, ?_, ?_⟩
    · rw [← vertex_card (horizontal d)]
      apply (axis_iff_finite_certificate (V := Vertex ι (horizontal d))
        (fun v => w v.label) W (fun v => hw v.label)).mp
      refine ⟨fun v => x v.label, ⟨fun v => ⟨(hxy.1 v.label).1, (hxy.1 v.label).2.1⟩, ?_⟩⟩
      intro u v e
      obtain ⟨hne, hleft | hright⟩ := (show PLift (horizontal d u.label v.label) from e).down
      · have hv := chosen_direction_valid hxy hne
        change chooseDirection w h x y u.label v.label = .left at hleft
        rw [hleft] at hv
        exact hv
      · have hv := chosen_direction_valid hxy hne.symm
        change chooseDirection w h x y v.label u.label = .right at hright
        rw [hright] at hv
        exact hv
    · rw [← vertex_card (vertical d)]
      apply (axis_iff_finite_certificate (V := Vertex ι (vertical d))
        (fun v => h v.label) H (fun v => hh v.label)).mp
      refine ⟨fun v => y v.label, ⟨fun v => (hxy.1 v.label).2.2, ?_⟩⟩
      intro u v e
      obtain ⟨hne, hbelow | habove⟩ := (show PLift (vertical d u.label v.label) from e).down
      · have hv := chosen_direction_valid hxy hne
        change chooseDirection w h x y u.label v.label = .below at hbelow
        rw [hbelow] at hv
        exact hv
      · have hv := chosen_direction_valid hxy hne.symm
        change chooseDirection w h x y v.label u.label = .above at habove
        rw [habove] at hv
        exact hv
  · rintro ⟨d, hxcert, hycert⟩
    let x := earliest (fun v : Vertex ι (horizontal d) => w v.label)
    let y := earliest (fun v : Vertex ι (vertical d) => h v.label)
    have hx : AxisLegal _ W x := axis_certificate_legal hxcert
    have hy : AxisLegal _ H y := axis_certificate_legal hycert
    refine ⟨fun i => x ⟨i⟩, fun i => y ⟨i⟩, ?_, ?_⟩
    · intro i
      exact ⟨(hx.1 ⟨i⟩).1, (hx.1 ⟨i⟩).2, (hy.1 ⟨i⟩).1, (hy.1 ⟨i⟩).2⟩
    · intro i j hij
      cases hd : d i j with
      | left =>
        exact Or.inl (hx.2 (show (⟨i⟩ : Vertex ι (horizontal d)) ⟶ ⟨j⟩ from ⟨⟨hij, Or.inl hd⟩⟩))
      | right =>
        exact Or.inr (Or.inl (hx.2 (show (⟨j⟩ : Vertex ι (horizontal d)) ⟶ ⟨i⟩ from
          ⟨⟨hij.symm, Or.inr hd⟩⟩)))
      | below =>
        exact Or.inr (Or.inr (Or.inl (hy.2 (show (⟨i⟩ : Vertex ι (vertical d)) ⟶ ⟨j⟩ from
          ⟨⟨hij, Or.inl hd⟩⟩))))
      | above =>
        exact Or.inr (Or.inr (Or.inr (hy.2 (show (⟨j⟩ : Vertex ι (vertical d)) ⟶ ⟨i⟩ from
          ⟨⟨hij.symm, Or.inr hd⟩⟩))))

/-- Exact translation from lower-left coordinates to the center-distance
separation rule used by rectangle placement programs. -/
theorem center_separation_iff (x y w v : ℝ) :
    (x + w ≤ y ∨ y + v ≤ x) ↔ (w + v) / 2 ≤ |(x + w / 2) - (y + v / 2)| := by
  by_cases hd : 0 ≤ (x + w / 2) - (y + v / 2)
  · rw [abs_of_nonneg hd]
    constructor
    · rintro (h | h) <;> linarith
    · intro h
      exact Or.inr (by linarith)
  · rw [abs_of_neg (lt_of_not_ge hd)]
    constructor
    · rintro (h | h) <;> linarith
    · intro h
      exact Or.inl (by linarith)

theorem center_bounds_iff (x w W : ℝ) :
    (0 ≤ x ∧ x + w ≤ W) ↔ (w / 2 ≤ x + w / 2 ∧ x + w / 2 ≤ W - w / 2) := by
  constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith

/-- Pairwise widths of one in a container of width one are individually feasible
but a two-vertex precedence path is not. -/
theorem capacity_control :
    ¬ ∃ x : Vertex Bool (fun i j => i = false ∧ j = true) → ℝ,
      AxisLegal (fun _ => 1) 1 x := by
  rintro ⟨x,hx⟩
  let u : Vertex Bool (fun i j => i = false ∧ j = true) := ⟨false⟩
  let v : Vertex Bool (fun i j => i = false ∧ j = true) := ⟨true⟩
  let e : u ⟶ v := ⟨⟨rfl,rfl⟩⟩
  have h := hx.2 e
  have hu := (hx.1 u).1
  have hv := (hx.1 v).2
  linarith

/-- A positive self-cycle cannot have legal coordinates even in an ample container. -/
theorem cycle_control (C : ℝ) :
    ¬ ∃ x : Vertex Unit (fun _ _ => True) → ℝ, AxisLegal (fun _ => 1) C x := by
  rintro ⟨x,hx⟩
  let u : Vertex Unit (fun _ _ => True) := ⟨()⟩
  let e : u ⟶ u := ⟨trivial⟩
  have h := hx.2 e
  linarith

/-- Strictly positive extents are essential for extracting acyclicity:
a zero-extent self-loop is consistent with the coordinate constraints. -/
theorem zero_cycle_control :
    AxisLegal (V := Vertex Unit (fun _ _ => True)) (fun _ => 0) 0 (fun _ => 0) ∧
      ¬ RankCertificate (V := Vertex Unit (fun _ _ => True)) 1 := by
  constructor
  · simp [AxisLegal]
  · rintro ⟨rank, _, hr⟩
    let u : Vertex Unit (fun _ _ => True) := ⟨()⟩
    let e : u ⟶ u := ⟨trivial⟩
    exact (Nat.lt_irrefl (rank u)) (hr e)

end RectangleCertificate

#print axioms RectangleCertificate.legal_all_paths
#print axioms RectangleCertificate.earliest_legal
#print axioms RectangleCertificate.earliest_le
#print axioms RectangleCertificate.axis_iff_all_paths
#print axioms RectangleCertificate.ranked_path_length
#print axioms RectangleCertificate.no_positive_length_cycle
#print axioms RectangleCertificate.axis_certificate_legal
#print axioms RectangleCertificate.axis_iff_finite_certificate
#print axioms RectangleCertificate.rect_iff_certificate
#print axioms RectangleCertificate.capacity_control
#print axioms RectangleCertificate.cycle_control

#print axioms RectangleCertificate.center_separation_iff
#print axioms RectangleCertificate.center_bounds_iff
#print axioms RectangleCertificate.zero_cycle_control
