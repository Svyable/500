module
public import Mathlib
public import Data110

@[expose] public section

/-! A local strict-edge-slicing obstruction for the six published Soiffer et al. planes.
The finite checker uses only natural arithmetic, and the real-affine implication is
proved independently. No claim is made about the global maximum. -/

namespace Slice8Local
open scoped BigOperators
set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev Axis := Fin 8
abbrev Weights := Axis → ℝ
def coord (v : Nat) (i : Axis) : Nat := if v.testBit i.val then 1 else 0
def axis (e : Edge) : Axis := ⟨e.2 % 8, Nat.mod_lt _ (by decide)⟩
def upper (e : Edge) : Nat := e.1 + 2 ^ e.2

def validEdge (e : Edge) : Prop :=
  e.1 < 256 ∧ upper e < 256 ∧ e.2 < 8 ∧
  ∀ i : Axis, coord (upper e) i = coord e.1 i + (if i = axis e then 1 else 0)
instance (e : Edge) : Decidable (validEdge e) := by unfold validEdge; infer_instance

def unique (r : Fin 6) : List Edge := uniqueData[r.val]!
def missed (j : Fin 6) : Edge := missData[j.val]!
def signFn (s : Fin 256) (i : Axis) : Bool := s.val.testBit i.val

def positiveEndpoint (s : Fin 256) (e : Edge) : Nat :=
  if signFn s (axis e) then upper e else e.1
def negativeEndpoint (s : Fin 256) (e : Edge) : Nat :=
  if signFn s (axis e) then e.1 else upper e

def certificate (r : Fin 6) (s : Fin 256) (j : Fin 6) : Conflict :=
  let a := (choices[r.val]!)[s.val]!
  let z := a[if a.size = 1 then 0 else j.val]!
  (conflicts[r.val]!)[z]!

def Support (r : Fin 6) (s : Fin 256) (j : Fin 6) (p : Bool) (x : Ref) : Prop :=
  (x.e ∈ unique r ∨ x.e = missed j) ∧ validEdge x.e ∧
    x.v = (if p then positiveEndpoint s x.e else negativeEndpoint s x.e)
instance (r : Fin 6) (s : Fin 256) (j : Fin 6) (p : Bool) (x : Ref) :
    Decidable (Support r s j p x) := by unfold Support; infer_instance

def sumCoord (xs : List Ref) (i : Axis) : Nat :=
  (xs.map (fun x => coord x.v i)).sum

def CertOK (r : Fin 6) (s : Fin 256) (j : Fin 6) : Prop :=
  let c := certificate r s j
  c.pos ≠ [] ∧ c.pos.length = c.neg.length ∧
  (∀ i : Axis, sumCoord c.pos i = sumCoord c.neg i) ∧
  c.pos.all (fun x => decide (Support r s j true x)) = true ∧
  c.neg.all (fun x => decide (Support r s j false x)) = true
instance (r : Fin 6) (s : Fin 256) (j : Fin 6) : Decidable (CertOK r s j) := by
  unfold CertOK
  infer_instance

theorem checked (r : Fin 6) : ∀ (s : Fin 256) (j : Fin 6), CertOK r s j := by
  fin_cases r <;> decide

-- All numeric input data are independently reconciled with the published rows.
def rows : Array (Array Int) := #[
  #[-9,-9,-9,-9,-7,-14,-24,-8],
  #[-9,-9,-9,-9,-10,-27,-29,39],
  #[-9,-9,-9,-9,-8,-22,6,-15],
  #[-9,-9,-9,-9,-13,-1,16,33],
  #[-9,-9,-9,-9,-11,5,15,-14],
  #[-9,-9,-9,-9,-11,31,-15,4]]
def oldValue (r v : Nat) : Int :=
  1 + 2 * ((List.range 8).map fun i =>
    (rows[r]!)[i]! * (if v.testBit i then 1 else -1)).sum
def oldSliced (r : Nat) (e : Edge) : Bool := decide (oldValue r e.1 * oldValue r (upper e) < 0)
def edges : List Edge := (List.range 8).flatMap fun i =>
  ((List.range 256).filter (fun v => !v.testBit i)).map (fun v => (v,i))
def computedUnique (r : Nat) : List Edge :=
  edges.filter fun e => oldSliced r e &&
    (List.range 6).all (fun t => t == r || !oldSliced t e)
def computedMiss : List Edge :=
  edges.filter fun e => (List.range 6).all (fun t => !oldSliced t e)
theorem unique_exact (r : Fin 6) : unique r = computedUnique r.val := by
  fin_cases r <;> decide
theorem misses_exact : missData.toList = computedMiss := by decide
theorem covered_count : edges.length - computedMiss.length = 1018 := by decide

-- The real-affine reduction uses bit coordinates, related to ±1 coordinates by x = 2 y - 1.
noncomputable def affine (w : Weights) (b : ℝ) (v : Nat) : ℝ :=
  b + ∑ i : Axis, w i * (coord v i : ℝ)
def slices (w : Weights) (b : ℝ) (e : Edge) : Prop :=
  affine w b e.1 * affine w b (upper e) < 0

theorem edge_difference (w : Weights) (b : ℝ) (e : Edge) (h : validEdge e) :
    affine w b (upper e) - affine w b e.1 = w (axis e) := by
  have hc (i : Axis) : (coord (upper e) i : ℝ) =
      (coord e.1 i : ℝ) + (if i = axis e then 1 else 0) := by
    have t := h.2.2.2 i
    by_cases hi : i = axis e
    · simp only [hi] at t ⊢
      exact_mod_cast t
    · simp only [hi, ite_false] at t ⊢
      exact_mod_cast t
  calc
    _ = ∑ i : Axis, w i * (if i = axis e then 1 else 0) := by
      simp only [affine, hc, mul_add, Finset.sum_add_distrib]
      ring
    _ = _ := by simp [mul_ite]

def toMask (s : Axis → Bool) : Fin 256 :=
  ⟨((if s 0 then 1 else 0) + (if s 1 then 2 else 0) +
    (if s 2 then 4 else 0) + (if s 3 then 8 else 0) +
    (if s 4 then 16 else 0) + (if s 5 then 32 else 0) +
    (if s 6 then 64 else 0) + (if s 7 then 128 else 0)) % 256,
    Nat.mod_lt _ (by decide)⟩
theorem mask_spec : ∀ (s : Axis → Bool) (i : Axis), signFn (toMask s) i = s i := by decide

theorem slice_labels (w : Weights) (b : ℝ) (e : Edge) (h : validEdge e)
    (s : Fin 256) (hs : ∀ i : Axis, signFn s i = decide (0 ≤ w i))
    (hsl : slices w b e) :
    0 < affine w b (positiveEndpoint s e) ∧ affine w b (negativeEndpoint s e) < 0 := by
  have hd := edge_difference w b e h
  unfold slices at hsl
  by_cases hw : 0 ≤ w (axis e)
  · simp only [positiveEndpoint, negativeEndpoint, hs]
    simp [hw]
    rcases mul_neg_iff.mp hsl with h' | h' <;> constructor <;> linarith
  · simp only [positiveEndpoint, negativeEndpoint, hs]
    simp [hw]
    rcases mul_neg_iff.mp hsl with h' | h' <;> constructor <;> linarith

theorem sumAffine_eq (w : Weights) (b : ℝ) (xs : List Ref) :
    (xs.map (fun x => affine w b x.v)).sum =
    (xs.length : ℝ) * b + ∑ i : Axis, w i * (sumCoord xs i : ℝ) := by
  induction xs with
  | nil => simp [sumCoord]
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ih]
    simp only [affine, sumCoord, List.length_cons, List.map_cons, List.sum_cons,
      Nat.cast_add, Nat.cast_one, mul_add, Finset.sum_add_distrib]
    ring

private theorem sum_nonneg (xs : List Ref) (f : Ref → ℝ)
    (h : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons]
    exact add_nonneg (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

private theorem sum_nonpos (xs : List Ref) (f : Ref → ℝ)
    (h : ∀ x ∈ xs, f x ≤ 0) : (xs.map f).sum ≤ 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons]
    exact add_nonpos (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem conflict_impossible (w : Weights) (b : ℝ) (c : Conflict)
    (hne : c.pos ≠ []) (hcard : c.pos.length = c.neg.length)
    (hmom : ∀ i : Axis, sumCoord c.pos i = sumCoord c.neg i)
    (hp : ∀ x ∈ c.pos, 0 < affine w b x.v)
    (hn : ∀ x ∈ c.neg, affine w b x.v < 0) : False := by
  have eq : (c.pos.map (fun x => affine w b x.v)).sum =
      (c.neg.map (fun x => affine w b x.v)).sum := by
    simp only [sumAffine_eq, hcard, hmom]
  have ps : 0 < (c.pos.map (fun x => affine w b x.v)).sum := by
    cases h : c.pos with
    | nil => exact (hne h).elim
    | cons x xs =>
      simp only [List.map_cons, List.sum_cons]
      have hx : 0 < affine w b x.v := hp x (by simp [h])
      have ht : 0 ≤ (xs.map (fun x => affine w b x.v)).sum :=
        sum_nonneg xs _ (fun y hy => le_of_lt (hp y (by simp [h,hy])))
      exact add_pos_of_pos_of_nonneg hx ht
  have ns := sum_nonpos c.neg (fun x => affine w b x.v) (fun x hx => le_of_lt (hn x hx))
  linarith

/-- Any real affine replacement preserving all uniquely sliced edges of a plane
cannot recover even one of the six missed edges. This is a local, lossless claim. -/
theorem lossless_replacement (r : Fin 6) (w : Weights) (b : ℝ)
    (hkeep : ∀ e ∈ unique r, slices w b e) (j : Fin 6) :
    ¬ slices w b (missed j) := by
  intro hnew
  let s := toMask (fun i => decide (0 ≤ w i))
  have hs (i : Axis) : signFn s i = decide (0 ≤ w i) := mask_spec _ _
  let c := certificate r s j
  have hc := checked r s j
  change c.pos ≠ [] ∧ c.pos.length = c.neg.length ∧
    (∀ i : Axis, sumCoord c.pos i = sumCoord c.neg i) ∧
    c.pos.all (fun x => decide (Support r s j true x)) = true ∧
    c.neg.all (fun x => decide (Support r s j false x)) = true at hc
  rcases hc with ⟨hne,hcard,hmom,hpos,hneg⟩
  have ha (e : Edge) (he : e ∈ unique r ∨ e = missed j) : slices w b e := by
    rcases he with hu | hm
    · exact hkeep e hu
    · rw [hm]; exact hnew
  apply conflict_impossible w b c hne hcard hmom
  · intro x hx
    have hx' : Support r s j true x := by
      simpa using (List.all_eq_true.mp hpos x hx)
    rcases hx' with ⟨he,hvalid,hv⟩
    change x.v = positiveEndpoint s x.e at hv
    rw [hv]
    exact (slice_labels w b x.e hvalid s hs (ha x.e he)).1
  · intro x hx
    have hx' : Support r s j false x := by
      simpa using (List.all_eq_true.mp hneg x hx)
    rcases hx' with ⟨he,hvalid,hv⟩
    change x.v = negativeEndpoint s x.e at hv
    rw [hv]
    exact (slice_labels w b x.e hvalid s hs (ha x.e he)).2

#print axioms checked
#print axioms unique_exact
#print axioms misses_exact
#print axioms covered_count
#print axioms lossless_replacement

end Slice8Local
