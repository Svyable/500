/-!
# Erdős 80: Edwards equality, the `a = 2` layer — intermediate
# common-neighbour counts are excluded

Extension of `Equality.lean` (merged #436).  There, Edwards equality
with `a := d - 2·bk` forces `a` even, `a = 0` forces `K_{bk,bk,bk}`,
and the first positive case is `a = 2` (as in `H_{bk+2,1}`, #421),
where `d = 2·bk + 2` and `n = 3·bk + 6`.  Whether `a = 2` forces
`H_{bk+2,1}` is OPEN; Erdős 80 growth is OPEN.  No priority claim:
the bound is Edwards / Khadzhiivanov--Nikiforov via
Bollobás--Nikiforov, arXiv:math/0405080.

This file attacks the `a = 2` case through the common-neighbour
count `λ = pages v u` of a **non-edge** `vu`.  In `H_{bk+2,1}` the
only values are `λ = bk + 1` (same column) and `λ = 2·bk` (same
row).  We prove, taking the equality structure of #429/#436 as
interface hypotheses (regular, every edge in exactly `bk`
triangles, every vertex adjacent to one or two vertices of every
triangle), plus irreflexivity and `L.Nodup` (the list encoding
counts with multiplicity otherwise):

- **`a2_nonedge_lambda_bounds`**: `bk + 1 ≤ λ ≤ 2·bk + 2`.
- **`a2_intermediate_excluded`** (`bk ≥ 6`): `λ ≤ bk + 2` or
  `2·bk ≤ λ`.  So the intermediate counts
  `bk + 3 ≤ λ ≤ 2·bk - 1` never occur.

Proof: partition the vertices by adjacency to `v, u` into
`A = N(v)\N(u)`, `B = N(u)\N(v)`, `C = N(v)∩N(u)` (size `λ`) and
`D` = adjacent to neither (size `k = λ - bk`), with
`|A| = |B| = r = bk + 2 - k`.  The triangle-hit condition makes
`A, B` independent; hence every `a ∈ A` has exactly `bk`
neighbours in `C` (its book on `va`) and `bk + 1` neighbours in
`B ∪ D`, and symmetrically for `B`.  Counting `A`--`C` edges two
ways gives `r ≤ λ`, i.e. `λ ≥ bk + 1`.  Counting edges from `D`
to `A, B, C`: `A`--`D` plus `A`--`B` edges total `r(bk+1)` with
`A`--`B ≤ r²`, similarly for `B`, and `C`--`D` edges total
`(λ - r)·bk`; but the degree sum over `D` is only `k(2bk+2)`.
For `3 ≤ k ≤ bk - 1` and `bk ≥ 6` these counts contradict each
other (the deficit is `(k-1)(bk+1-k) - (bk+1) > 0`).

Residual wall (exact): `λ = bk + 2` (`k = 2`), `λ ∈ {2bk+1, 2bk+2}`
(`r ∈ {1, 0}`, near-twins), and `bk ≤ 5` are not excluded by the
intermediate step alone; the dichotomy section at the end of this
file kills `λ = bk + 2` and `λ ∈ {2bk+1, 2bk+2}` for `bk ≥ 4` via
the local distribution of `λ` over one non-neighbourhood (the
small cases `bk ∈ {4, 5}` need the `C`-cover inequality below),
leaving `bk ≤ 3` and the row/column assembly; the near-twin
section at the end of this file further excludes `λ = 2bk + 1`
for `bk ≥ 2` (so `bk = 2`: `λ ∈ {3, 4, 6}`; `bk = 3`:
`λ ∈ {4, 5, 6, 8}`).  Lean core only, same list encoding as
`Equality.lean`.
-/

namespace Erdos80A2

variable {V : Type} {G : V → V → Prop} [DecidableRel G] {L : List V}

/-- Indicator of a decidable proposition, as a natural. -/
def ind (p : Prop) [Decidable p] : Nat := if p then 1 else 0

/-- Degree of `v` counted over the vertex list `L`. -/
def deg (L : List V) (G : V → V → Prop) [DecidableRel G] (v : V) : Nat :=
  (L.map fun u => ind (G v u)).sum

/-- Pages of the book on `xy`: common neighbours in `L`. -/
def pages (L : List V) (G : V → V → Prop) [DecidableRel G] (x y : V) : Nat :=
  (L.map fun z => ind (G x z ∧ G y z)).sum

/-- Number of vertices of `L` satisfying `P`. -/
def count (L : List V) (P : V → Prop) [DecidablePred P] : Nat :=
  (L.map fun x => ind (P x)).sum

/-- Neighbours of `x` inside the class `Q`, counted over `L`. -/
def degIn (L : List V) (G : V → V → Prop) [DecidableRel G]
    (Q : V → Prop) [DecidablePred Q] (x : V) : Nat :=
  (L.map fun y => ind (Q y ∧ G x y)).sum

/-- Directed edge count from class `P` to class `Q`. -/
def cross (L : List V) (G : V → V → Prop) [DecidableRel G]
    (P Q : V → Prop) [DecidablePred P] [DecidablePred Q] : Nat :=
  (L.map fun x => ind (P x) * degIn L G Q x).sum

/-- `A = N(v) \ N(u)` for a fixed pair `v, u`. -/
def inA (G : V → V → Prop) (v u x : V) : Prop := G v x ∧ ¬ G u x

/-- `B = N(u) \ N(v)`. -/
def inB (G : V → V → Prop) (v u x : V) : Prop := ¬ G v x ∧ G u x

/-- `C = N(v) ∩ N(u)`, the common neighbours. -/
def inC (G : V → V → Prop) (v u x : V) : Prop := G v x ∧ G u x

/-- `D` = adjacent to neither `v` nor `u`, excluding `v, u` themselves. -/
def inD (G : V → V → Prop) (v u x : V) : Prop :=
  ¬ G v x ∧ ¬ G u x ∧ x ≠ v ∧ x ≠ u

instance : DecidablePred (inA G v u) :=
  fun x => inferInstanceAs (Decidable (G v x ∧ ¬ G u x))

instance : DecidablePred (inB G v u) :=
  fun x => inferInstanceAs (Decidable (¬ G v x ∧ G u x))

instance : DecidablePred (inC G v u) :=
  fun x => inferInstanceAs (Decidable (G v x ∧ G u x))


/-! ## Generic list-sum lemmas (first principles, as in Equality.lean) -/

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
    have h1 := h a (by simp)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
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

private theorem mul_sum_map {α : Type} (l : List α) (f : α → Nat) (k : Nat) :
    k * (l.map f).sum = (l.map fun x => k * f x).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons]; grind

private theorem sum_map_zero {α : Type} (l : List α) :
    (l.map fun _ => 0).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]

private theorem ind_mul {p q : Prop} [Decidable p] [Decidable q] :
    ind p * ind q = ind (p ∧ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [ind, hp, hq]

variable [DecidableEq V]

instance : DecidablePred (inD G v u) :=
  fun x => inferInstanceAs (Decidable (¬ G v x ∧ ¬ G u x ∧ x ≠ v ∧ x ≠ u))

private theorem sum_const_one {α : Type} (l : List α) :
    (l.map fun _ => 1).sum = l.length := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons,
      List.length_cons]; omega

/-- Sum of `ind (x ≠ u)` over a duplicate-free list containing `u`. -/
private theorem sum_ind_ne {l : List V} (hnd : l.Nodup) {u : V}
    (hu : u ∈ l) : (l.map fun x => ind (x ≠ u)).sum + 1 = l.length := by
  induction l with
  | nil => simp at hu
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    by_cases ha : a = u
    · have hsum : (t.map fun x => ind (x ≠ u)).sum = t.length := by
        have h1 : (t.map fun x => ind (x ≠ u)).sum
            = (t.map fun _ => 1).sum :=
          sum_map_congr (fun x hx => by
            have hxu : x ≠ u := fun h => hnd.1 ((h.trans ha.symm) ▸ hx)
            simp [ind, hxu])
        rw [h1, sum_const_one]
      rw [hsum]
      simp [ind, ha]
    · have hu' : u ∈ t := by
        rcases List.mem_cons.mp hu with h | h
        · exact absurd h.symm ha
        · exact h
      have hih := ih hnd.2 hu'
      have hterm : ind (a ≠ u) = 1 := by simp [ind, ha]
      rw [hterm]
      omega

/-- Sum of `ind (x ≠ v ∧ x ≠ u)` over a duplicate-free list
containing distinct `v, u`. -/
private theorem sum_ind_ne_ne {l : List V} (hnd : l.Nodup) {v u : V}
    (hv : v ∈ l) (hu : u ∈ l) (hne : v ≠ u) :
    (l.map fun x => ind (x ≠ v ∧ x ≠ u)).sum + 2 = l.length := by
  induction l with
  | nil => simp at hv
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    by_cases hav : a = v
    · have hu' : u ∈ t := by
        rcases List.mem_cons.mp hu with h | h
        · exact absurd (hav.symm.trans h.symm) hne
        · exact h
      have hcong : (t.map fun x => ind (x ≠ v ∧ x ≠ u)).sum
          = (t.map fun x => ind (x ≠ u)).sum :=
        sum_map_congr (fun x hx => by
          have hxv : x ≠ v := fun h => hnd.1 ((h.trans hav.symm) ▸ hx)
          by_cases hxu : x = u <;> simp [ind, hxv, hxu])
      have hne' := sum_ind_ne hnd.2 hu'
      rw [hcong]
      have hterm : ind (a ≠ v ∧ a ≠ u) = 0 := by simp [ind, hav]
      rw [hterm]
      omega
    · by_cases hau : a = u
      · have hv' : v ∈ t := by
          rcases List.mem_cons.mp hv with h | h
          · exact absurd (h.trans hau) hne
          · exact h
        have hcong : (t.map fun x => ind (x ≠ v ∧ x ≠ u)).sum
            = (t.map fun x => ind (x ≠ v)).sum :=
          sum_map_congr (fun x hx => by
            have hxu : x ≠ u := fun h => hnd.1 ((h.trans hau.symm) ▸ hx)
            by_cases hxv : x = v <;> simp [ind, hxv, hxu])
        have hne' := sum_ind_ne hnd.2 hv'
        rw [hcong]
        have hterm : ind (a ≠ v ∧ a ≠ u) = 0 := by simp [ind, hau]
        rw [hterm]
        omega
      · have hv' : v ∈ t := by
          rcases List.mem_cons.mp hv with h | h
          · exact absurd h.symm hav
          · exact h
        have hu' : u ∈ t := by
          rcases List.mem_cons.mp hu with h | h
          · exact absurd h.symm hau
          · exact h
        have hih := ih hnd.2 hv' hu'
        have hterm : ind (a ≠ v ∧ a ≠ u) = 1 := by simp [ind, hav, hau]
        rw [hterm]
        omega

/-- Sum of `ind (y = v ∧ P y)` over a duplicate-free list
containing `v` is `ind (P v)`. -/
private theorem sum_ind_eq_and {l : List V} (hnd : l.Nodup) {v : V}
    (hv : v ∈ l) (P : V → Prop) [DecidablePred P] :
    (l.map fun y => ind (y = v ∧ P y)).sum = ind (P v) := by
  induction l with
  | nil => simp at hv
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons]
    by_cases ha : a = v
    · have hzero : (t.map fun y => ind (y = v ∧ P y)).sum = 0 := by
        have h1 : (t.map fun y => ind (y = v ∧ P y)).sum
            = (t.map fun _ => 0).sum :=
          sum_map_congr (fun y hy => by
            have hyv : y ≠ v := fun h => hnd.1 ((h.trans ha.symm) ▸ hy)
            simp [ind, hyv])
        rw [h1, sum_map_zero]
      rw [hzero]
      simp [ind, ha]
    · have hv' : v ∈ t := by
        rcases List.mem_cons.mp hv with h | h
        · exact absurd h.symm ha
        · exact h
      have hih := ih hnd.2 hv'
      rw [hih]
      simp [ind, ha]

/-! ## Cross-count lemmas -/

variable {P Q R : V → Prop} [DecidablePred P] [DecidablePred Q]
  [DecidablePred R]

omit [DecidableEq V] in
private theorem degIn_le_count (x : V) :
    degIn L G Q x ≤ count L Q := by
  apply sum_map_le
  intro y _
  by_cases hq : Q y <;> by_cases hg : G x y <;> simp [ind, hq, hg]

omit [DecidableEq V] in
private theorem cross_le_count_mul :
    cross L G P Q ≤ count L P * count L Q := by
  calc cross L G P Q
      ≤ (L.map fun x => ind (P x) * count L Q).sum :=
        sum_map_le (fun x _ =>
          Nat.mul_le_mul_left _ (degIn_le_count x))
    _ = count L P * count L Q := sum_map_mul_right L _ _

omit [DecidableEq V] in
private theorem cross_eq_count_mul {t : Nat}
    (h : ∀ x ∈ L, P x → degIn L G Q x = t) :
    cross L G P Q = count L P * t := by
  calc cross L G P Q
      = (L.map fun x => ind (P x) * t).sum :=
        sum_map_congr (fun x hx => by
          by_cases hp : P x
          · rw [h x hx hp]
          · simp [ind, hp])
    _ = count L P * t := sum_map_mul_right L _ _

omit [DecidableEq V] in
omit [DecidableEq V] in
private theorem cross_le_count_mul_of_deg_le {t : Nat}
    (h : ∀ x ∈ L, P x → degIn L G Q x ≤ t) :
    cross L G P Q ≤ count L P * t := by
  calc cross L G P Q
      ≤ (L.map fun x => ind (P x) * t).sum :=
        sum_map_le (fun x hx => by
          by_cases hp : P x
          · exact Nat.mul_le_mul_left _ (h x hx hp)
          · simp [ind, hp])
    _ = count L P * t := sum_map_mul_right L _ _

omit [DecidableEq V] in
private theorem cross_add_eq_count_mul {t : Nat}
    (h : ∀ x ∈ L, P x → degIn L G Q x + degIn L G R x = t) :
    cross L G P Q + cross L G P R = count L P * t := by
  have hsum : cross L G P Q + cross L G P R
      = (L.map fun x => ind (P x) * (degIn L G Q x + degIn L G R x)).sum := by
    show (L.map fun x => ind (P x) * degIn L G Q x).sum
        + (L.map fun x => ind (P x) * degIn L G R x).sum = _
    rw [← sum_map_add]
    apply sum_map_congr
    intro x _
    rw [Nat.mul_add]
  rw [hsum]
  calc (L.map fun x => ind (P x) * (degIn L G Q x + degIn L G R x)).sum
      = (L.map fun x => ind (P x) * t).sum :=
        sum_map_congr (fun x hx => by
          by_cases hp : P x
          · rw [h x hx hp]
          · simp [ind, hp])
    _ = count L P * t := sum_map_mul_right L _ _

omit [DecidableEq V] in
private theorem cross_expand :
    cross L G P Q
      = (L.map fun x => (L.map fun y => ind (P x ∧ Q y ∧ G x y)).sum).sum := by
  apply sum_map_congr
  intro x _
  show ind (P x) * (L.map fun y => ind (Q y ∧ G x y)).sum = _
  rw [mul_sum_map]
  apply sum_map_congr
  intro y _
  rw [ind_mul]

omit [DecidableEq V] in
private theorem cross_swap (sym : ∀ x y : V, G x y → G y x) :
    cross L G P Q = cross L G Q P := by
  rw [cross_expand, cross_expand, sum_swap]
  apply sum_map_congr
  intro y _
  apply sum_map_congr
  intro x _
  congr 1
  exact propext ⟨fun h => ⟨h.2.1, h.1, sym x y h.2.2⟩,
    fun h => ⟨h.2.1, h.1, sym y x h.2.2⟩⟩

/-! ## The `A/B/C/D` partition for a non-edge `v, u` -/

variable {v u : V}

omit [DecidableEq V] in
private theorem countA_add_countC :
    count L (inA G v u) + count L (inC G v u) = deg L G v := by
  show (L.map fun x => ind (inA G v u x)).sum
      + (L.map fun x => ind (inC G v u x)).sum = _
  rw [← sum_map_add]
  apply sum_map_congr
  intro x _
  by_cases hvx : G v x <;> by_cases hux : G u x <;>
    simp [ind, inA, inC, hvx, hux]

omit [DecidableEq V] in
private theorem countB_add_countC :
    count L (inB G v u) + count L (inC G v u) = deg L G u := by
  show (L.map fun x => ind (inB G v u x)).sum
      + (L.map fun x => ind (inC G v u x)).sum = _
  rw [← sum_map_add]
  apply sum_map_congr
  intro x _
  by_cases hvx : G v x <;> by_cases hux : G u x <;>
    simp [ind, inB, inC, hvx, hux]

private theorem count_partition (sym : ∀ x y : V, G x y → G y x)
    (irrefl : ∀ x : V, ¬ G x x) (hnd : L.Nodup)
    (hv : v ∈ L) (hu : u ∈ L) (hne : v ≠ u) (huv : ¬ G v u) :
    count L (inD G v u) + count L (inA G v u) + count L (inB G v u)
      + count L (inC G v u) + 2 = L.length := by
  have hsum : count L (inD G v u) + count L (inA G v u)
        + count L (inB G v u) + count L (inC G v u)
      = (L.map fun x => ind (x ≠ v ∧ x ≠ u)).sum := by
    show (L.map fun x => ind (inD G v u x)).sum
        + (L.map fun x => ind (inA G v u x)).sum
        + (L.map fun x => ind (inB G v u x)).sum
        + (L.map fun x => ind (inC G v u x)).sum = _
    rw [← sum_map_add, ← sum_map_add, ← sum_map_add]
    apply sum_map_congr
    intro x _
    by_cases hxv : x = v
    · have hgu : ¬ G u v := fun h => huv (sym u v h)
      simp [ind, inA, inB, inC, inD, hxv, irrefl v, hgu]
    · by_cases hxu : x = u
      · have hgu : ¬ G u v := fun h => huv (sym u v h)
        simp [ind, inA, inB, inC, inD, hxu, irrefl u, huv]
      · by_cases hvx : G v x <;> by_cases hux : G u x <;>
          simp [ind, inA, inB, inC, inD, hvx, hux, hxv, hxu]
  rw [hsum]
  exact sum_ind_ne_ne hnd hv hu hne

private theorem deg_partition (sym : ∀ x y : V, G x y → G y x)
    (irrefl : ∀ x : V, ¬ G x x) (hnd : L.Nodup)
    (hv : v ∈ L) (hu : u ∈ L) (hne : v ≠ u) (huv : ¬ G v u) (x : V) :
    deg L G x = degIn L G (inA G v u) x + degIn L G (inB G v u) x
      + degIn L G (inC G v u) x + degIn L G (inD G v u) x
      + ind (G x v) + ind (G x u) := by
  have hpoint : deg L G x
      = (L.map fun y => ind (inA G v u y ∧ G x y)
          + ind (inB G v u y ∧ G x y) + ind (inC G v u y ∧ G x y)
          + ind (inD G v u y ∧ G x y) + ind (y = v ∧ G x y)
          + ind (y = u ∧ G x y)).sum := by
    apply sum_map_congr
    intro y _
    by_cases hyv : y = v
    · have hgu : ¬ G u v := fun h => huv (sym u v h)
      simp [ind, inA, inB, inC, inD, hyv, irrefl v, hgu, hne]
    · by_cases hyu : y = u
      · have hgu : ¬ G u v := fun h => huv (sym u v h)
        simp [ind, inA, inB, inC, inD, hyu, irrefl u, huv,
          Ne.symm hne]
      · by_cases hvy : G v y <;> by_cases huy : G u y <;>
          by_cases hxy : G x y <;>
          simp [ind, inA, inB, inC, inD, hvy, huy, hxy, hyv, hyu]
  rw [hpoint, sum_map_add, sum_map_add, sum_map_add, sum_map_add,
    sum_map_add, sum_ind_eq_and hnd hv, sum_ind_eq_and hnd hu]
  rfl

omit [DecidableEq V] in
private theorem pages_partition_v (x : V) :
    pages L G v x = degIn L G (inA G v u) x + degIn L G (inC G v u) x := by
  show (L.map fun y => ind (G v y ∧ G x y)).sum = _
  rw [show degIn L G (inA G v u) x + degIn L G (inC G v u) x
      = (L.map fun y => ind (inA G v u y ∧ G x y)
          + ind (inC G v u y ∧ G x y)).sum from by
    show (L.map fun y => ind (inA G v u y ∧ G x y)).sum
        + (L.map fun y => ind (inC G v u y ∧ G x y)).sum = _
    rw [sum_map_add]]
  apply sum_map_congr
  intro y _
  by_cases hvy : G v y <;> by_cases huy : G u y <;>
    by_cases hxy : G x y <;> simp [ind, inA, inC, hvy, huy, hxy]

omit [DecidableEq V] in
private theorem pages_partition_u (x : V) :
    pages L G u x = degIn L G (inB G v u) x + degIn L G (inC G v u) x := by
  show (L.map fun y => ind (G u y ∧ G x y)).sum = _
  rw [show degIn L G (inB G v u) x + degIn L G (inC G v u) x
      = (L.map fun y => ind (inB G v u y ∧ G x y)
          + ind (inC G v u y ∧ G x y)).sum from by
    show (L.map fun y => ind (inB G v u y ∧ G x y)).sum
        + (L.map fun y => ind (inC G v u y ∧ G x y)).sum = _
    rw [sum_map_add]]
  apply sum_map_congr
  intro y _
  by_cases hvy : G v y <;> by_cases huy : G u y <;>
    by_cases hxy : G x y <;> simp [ind, inB, inC, hvy, huy, hxy]

omit [DecidableEq V] in
/-- `A` is independent: an edge inside `A` together with `v` is a
triangle hit by `u` zero times. -/
private theorem degInA_self_zero (sym : ∀ x y : V, G x y → G y x)
    (hhit : ∀ w ∈ L, ∀ x ∈ L, ∀ y ∈ L, ∀ z ∈ L,
      G x y → G x z → G y z →
      ¬ (G x w ∧ G y w ∧ G z w) ∧ ¬ (¬ G x w ∧ ¬ G y w ∧ ¬ G z w))
    (hv : v ∈ L) (hu : u ∈ L) (huv : ¬ G v u)
    {a : V} (ha : a ∈ L) (haA : inA G v u a) :
    degIn L G (inA G v u) a = 0 := by
  have h1 : degIn L G (inA G v u) a = (L.map fun _ => 0).sum :=
    sum_map_congr (fun y hy => by
      by_cases h : inA G v u y ∧ G a y
      · exfalso
        have hnone := (hhit u hu v hv a ha y hy haA.1 h.1.1 h.2).2
        exact hnone ⟨huv,
          fun hh => haA.2 (sym a u hh),
          fun hh => h.1.2 (sym y u hh)⟩
      · simp [ind, h])
  rw [h1, sum_map_zero]

omit [DecidableEq V] in
/-- `B` is independent, symmetrically. -/
private theorem degInB_self_zero (sym : ∀ x y : V, G x y → G y x)
    (hhit : ∀ w ∈ L, ∀ x ∈ L, ∀ y ∈ L, ∀ z ∈ L,
      G x y → G x z → G y z →
      ¬ (G x w ∧ G y w ∧ G z w) ∧ ¬ (¬ G x w ∧ ¬ G y w ∧ ¬ G z w))
    (hv : v ∈ L) (hu : u ∈ L) (huv : ¬ G v u)
    {a : V} (ha : a ∈ L) (haB : inB G v u a) :
    degIn L G (inB G v u) a = 0 := by
  have h1 : degIn L G (inB G v u) a = (L.map fun _ => 0).sum :=
    sum_map_congr (fun y hy => by
      by_cases h : inB G v u y ∧ G a y
      · exfalso
        have hnone := (hhit v hv u hu a ha y hy haB.2 h.1.2 h.2).2
        exact hnone ⟨fun hh => huv (sym u v hh),
          fun hh => haB.1 (sym a v hh),
          fun hh => h.1.1 (sym y v hh)⟩
      · simp [ind, h])
  rw [h1, sum_map_zero]

/-! ## The arithmetic core -/

/-- If `3 ≤ k ≤ b - 1` and `b ≥ 6`, the `D`-degree count cannot
accommodate the forced `A`--`D`, `B`--`D`, `C`--`D` edges. -/
private theorem intermediate_arith (b k r lam d x y z w : Nat)
    (hb : 6 ≤ b) (hk1 : 3 ≤ k) (hk2 : k + 1 ≤ b)
    (hr : r = b + 2 - k) (hlam : lam = b + k) (hd : d = 2 * b + 2)
    (h1 : x + w = r * (b + 1)) (h2 : w ≤ r * r)
    (h3 : y + w = r * (b + 1)) (h4 : z + r * b = lam * b)
    (h5 : x + y + z ≤ k * d) : False := by
  obtain ⟨i, rfl⟩ : ∃ i, k = 3 + i := ⟨k - 3, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, b = 4 + i + j := ⟨b - (4 + i), by omega⟩
  have hr' : r = 3 + j := by omega
  have hlam' : lam = 7 + 2 * i + j := by omega
  have hd' : d = 10 + 2 * i + 2 * j := by omega
  subst hr'; subst hlam'; subst hd'
  have key : 2 * ((3 + j) * (2 + i)) + (4 + 2 * i) * (4 + i + j)
      = (3 + i) * (10 + 2 * i + 2 * j)
        + (2 + 8 * i + 2 * j + 2 * (i * j)) := by grind
  have e1 : (3 + j) * (4 + i + j + 1)
      = (3 + j) * (3 + j) + (3 + j) * (2 + i) := by grind
  have e2 : (7 + 2 * i + j) * (4 + i + j)
      = (3 + j) * (4 + i + j) + (4 + 2 * i) * (4 + i + j) := by grind
  omega

/-! ## Main theorems -/

variable {d bk : Nat}

omit [DecidableEq V] in
/-- **Non-edge common-neighbour bounds in the `a = 2` case.**
`bk + 1 ≤ λ ≤ 2·bk + 2` for every non-edge, where
`λ = pages v u`.  In `H_{bk+2,1}` the values are `bk + 1` and
`2·bk`. -/
theorem a2_nonedge_lambda_bounds (sym : ∀ x y : V, G x y → G y x)
    (_irrefl : ∀ x : V, ¬ G x x) (_hnd : L.Nodup)
    (hreg : ∀ x ∈ L, deg L G x = d)
    (hpages : ∀ x ∈ L, ∀ y ∈ L, G x y → pages L G x y = bk)
    (hhit : ∀ w ∈ L, ∀ x ∈ L, ∀ y ∈ L, ∀ z ∈ L,
      G x y → G x z → G y z →
      ¬ (G x w ∧ G y w ∧ G z w) ∧ ¬ (¬ G x w ∧ ¬ G y w ∧ ¬ G z w))
    (hd : d = 2 * bk + 2) (_hn : L.length = 3 * bk + 6) (hb : 0 < bk)
    (hv : v ∈ L) (hu : u ∈ L) (_hne : v ≠ u) (huv : ¬ G v u) :
    bk + 1 ≤ pages L G v u ∧ pages L G v u ≤ 2 * bk + 2 := by
  -- class sizes: r = |A| = |B|, lam = |C| = pages v u
  have hcountC : count L (inC G v u) = pages L G v u := rfl
  have hA : count L (inA G v u) + pages L G v u = d := by
    have h := countA_add_countC (L := L) (G := G) (v := v) (u := u)
    rw [hcountC, hreg v hv] at h
    exact h
  have hB : count L (inB G v u) + pages L G v u = d := by
    have h := countB_add_countC (L := L) (G := G) (v := v) (u := u)
    rw [hcountC, hreg u hu] at h
    exact h
  -- every a ∈ A has exactly bk neighbours in C
  have hA_degC : ∀ a ∈ L, inA G v u a → degIn L G (inC G v u) a = bk := by
    intro a ha haA
    have h1 : pages L G v a = bk := hpages v hv a ha haA.1
    rw [pages_partition_v (u := u) a,
      degInA_self_zero sym hhit hv hu huv ha haA] at h1
    omega
  -- every c ∈ C has at most bk neighbours in A
  have hC_degA_le : ∀ c ∈ L, inC G v u c → degIn L G (inA G v u) c ≤ bk := by
    intro c hc hcC
    have h1 : pages L G v c = bk := hpages v hv c hc hcC.1
    rw [pages_partition_v (u := u) c] at h1
    omega
  have hcrossAC : cross L G (inA G v u) (inC G v u)
      = count L (inA G v u) * bk := cross_eq_count_mul hA_degC
  have hcrossCA_le : cross L G (inC G v u) (inA G v u)
      ≤ count L (inC G v u) * bk :=
    cross_le_count_mul_of_deg_le hC_degA_le
  have hcrossCA : cross L G (inC G v u) (inA G v u)
      = cross L G (inA G v u) (inC G v u) := cross_swap sym
  rw [hcountC, hcrossCA, hcrossAC] at hcrossCA_le
  have hr_le : count L (inA G v u) ≤ pages L G v u :=
    Nat.le_of_mul_le_mul_right hcrossCA_le hb
  omega

/-- **`a = 2` intermediate exclusion (`bk ≥ 6`).**  For a non-edge
`vu` in an Edwards-equality graph with `d = 2·bk + 2`,
`n = 3·bk + 6`, the common-neighbour count `λ = pages v u`
satisfies `λ ≤ bk + 2` or `2·bk ≤ λ`: the intermediate counts
`bk + 3 ≤ λ ≤ 2·bk - 1` do not occur.  Residual: `λ = bk + 2`,
`λ ∈ {2bk+1, 2bk+2}`, and `bk ≤ 5`. -/
theorem a2_intermediate_excluded (sym : ∀ x y : V, G x y → G y x)
    (irrefl : ∀ x : V, ¬ G x x) (hnd : L.Nodup)
    (hreg : ∀ x ∈ L, deg L G x = d)
    (hpages : ∀ x ∈ L, ∀ y ∈ L, G x y → pages L G x y = bk)
    (hhit : ∀ w ∈ L, ∀ x ∈ L, ∀ y ∈ L, ∀ z ∈ L,
      G x y → G x z → G y z →
      ¬ (G x w ∧ G y w ∧ G z w) ∧ ¬ (¬ G x w ∧ ¬ G y w ∧ ¬ G z w))
    (hd : d = 2 * bk + 2) (hn : L.length = 3 * bk + 6) (hb : 6 ≤ bk)
    (hv : v ∈ L) (hu : u ∈ L) (hne : v ≠ u) (huv : ¬ G v u) :
    pages L G v u ≤ bk + 2 ∨ 2 * bk ≤ pages L G v u := by
  have hcountC : count L (inC G v u) = pages L G v u := rfl
  have hA : count L (inA G v u) + pages L G v u = d := by
    have h := countA_add_countC (L := L) (G := G) (v := v) (u := u)
    rw [hcountC, hreg v hv] at h
    exact h
  have hB : count L (inB G v u) + pages L G v u = d := by
    have h := countB_add_countC (L := L) (G := G) (v := v) (u := u)
    rw [hcountC, hreg u hu] at h
    exact h
  have hcountB : count L (inB G v u) = count L (inA G v u) := by omega
  have hpart := count_partition sym irrefl hnd hv hu hne huv
  rw [hcountC, hn] at hpart
  -- per-vertex class degrees
  have hA_degC : ∀ a ∈ L, inA G v u a → degIn L G (inC G v u) a = bk := by
    intro a ha haA
    have h1 : pages L G v a = bk := hpages v hv a ha haA.1
    rw [pages_partition_v (u := u) a,
      degInA_self_zero sym hhit hv hu huv ha haA] at h1
    omega
  have hB_degC : ∀ a ∈ L, inB G v u a → degIn L G (inC G v u) a = bk := by
    intro a ha haB
    have h1 : pages L G u a = bk := hpages u hu a ha haB.2
    rw [pages_partition_u (v := v) a,
      degInB_self_zero sym hhit hv hu huv ha haB] at h1
    omega
  have hA_degBD : ∀ a ∈ L, inA G v u a →
      degIn L G (inB G v u) a + degIn L G (inD G v u) a = bk + 1 := by
    intro a ha haA
    have hdeg := deg_partition sym irrefl hnd hv hu hne huv a
    rw [hreg a ha, degInA_self_zero sym hhit hv hu huv ha haA,
      hA_degC a ha haA] at hdeg
    have hgv : ind (G a v) = 1 := by simp [ind, sym v a haA.1]
    have hgu : ind (G a u) = 0 := by
      have hna : ¬ G a u := fun hh => haA.2 (sym a u hh)
      simp [ind, hna]
    rw [hgv, hgu] at hdeg
    omega
  have hB_degAD : ∀ a ∈ L, inB G v u a →
      degIn L G (inA G v u) a + degIn L G (inD G v u) a = bk + 1 := by
    intro a ha haB
    have hdeg := deg_partition sym irrefl hnd hv hu hne huv a
    rw [hreg a ha, degInB_self_zero sym hhit hv hu huv ha haB,
      hB_degC a ha haB] at hdeg
    have hgv : ind (G a v) = 0 := by
      have hna : ¬ G a v := fun hh => haB.1 (sym a v hh)
      simp [ind, hna]
    have hgu : ind (G a u) = 1 := by simp [ind, sym u a haB.2]
    rw [hgv, hgu] at hdeg
    omega
  have hC_degBD : ∀ c ∈ L, inC G v u c →
      degIn L G (inB G v u) c + degIn L G (inD G v u) c = bk := by
    intro c hc hcC
    have hdeg := deg_partition sym irrefl hnd hv hu hne huv c
    have hpagesvc : pages L G v c = bk := hpages v hv c hc hcC.1
    rw [pages_partition_v (u := u) c] at hpagesvc
    rw [hreg c hc] at hdeg
    have hgv : ind (G c v) = 1 := by simp [ind, sym v c hcC.1]
    have hgu : ind (G c u) = 1 := by simp [ind, sym u c hcC.2]
    rw [hgv, hgu] at hdeg
    omega
  -- cross counts
  have hcrossAB_le : cross L G (inA G v u) (inB G v u)
      ≤ count L (inA G v u) * count L (inA G v u) := by
    have h := cross_le_count_mul (L := L) (G := G)
      (P := inA G v u) (Q := inB G v u)
    rw [hcountB] at h
    exact h
  have hcrossA : cross L G (inA G v u) (inB G v u)
        + cross L G (inA G v u) (inD G v u)
      = count L (inA G v u) * (bk + 1) := cross_add_eq_count_mul hA_degBD
  have hcrossB : cross L G (inB G v u) (inA G v u)
        + cross L G (inB G v u) (inD G v u)
      = count L (inA G v u) * (bk + 1) := by
    have h := cross_add_eq_count_mul (L := L) (G := G)
      (P := inB G v u) (Q := inA G v u) (R := inD G v u) hB_degAD
    rw [hcountB] at h
    exact h
  have hcrossBA : cross L G (inB G v u) (inA G v u)
      = cross L G (inA G v u) (inB G v u) := cross_swap sym
  have hcrossC : cross L G (inC G v u) (inB G v u)
        + cross L G (inC G v u) (inD G v u)
      = pages L G v u * bk := by
    have h := cross_add_eq_count_mul (L := L) (G := G)
      (P := inC G v u) (Q := inB G v u) (R := inD G v u) hC_degBD
    rw [hcountC] at h
    exact h
  have hcrossCB : cross L G (inC G v u) (inB G v u)
      = count L (inA G v u) * bk := by
    have h1 : cross L G (inC G v u) (inB G v u)
        = cross L G (inB G v u) (inC G v u) := cross_swap sym
    have h2 : cross L G (inB G v u) (inC G v u)
        = count L (inB G v u) * bk := cross_eq_count_mul hB_degC
    rw [hcountB] at h2
    rw [h1, h2]
  -- degree sum over D
  have hDsum : cross L G (inD G v u) (inA G v u)
        + cross L G (inD G v u) (inB G v u)
        + cross L G (inD G v u) (inC G v u)
        + cross L G (inD G v u) (inD G v u)
      = count L (inD G v u) * d := by
    have hdegD : (L.map fun x => ind (inD G v u x) * deg L G x).sum
        = count L (inD G v u) * d := by
      calc (L.map fun x => ind (inD G v u x) * deg L G x).sum
          = (L.map fun x => ind (inD G v u x) * d).sum :=
            sum_map_congr (fun x hx => by
              by_cases hxD : inD G v u x
              · rw [hreg x hx]
              · simp [ind, hxD])
        _ = count L (inD G v u) * d := sum_map_mul_right L _ _
    have hpartD : (L.map fun x => ind (inD G v u x) * deg L G x).sum
        = cross L G (inD G v u) (inA G v u)
          + cross L G (inD G v u) (inB G v u)
          + cross L G (inD G v u) (inC G v u)
          + cross L G (inD G v u) (inD G v u) := by
      have hpoint : (L.map fun x => ind (inD G v u x) * deg L G x).sum
          = (L.map fun x => ind (inD G v u x) * degIn L G (inA G v u) x
              + ind (inD G v u x) * degIn L G (inB G v u) x
              + ind (inD G v u x) * degIn L G (inC G v u) x
              + ind (inD G v u x) * degIn L G (inD G v u) x).sum :=
        sum_map_congr (fun x _ => by
          by_cases hxD : inD G v u x
          · have hgv : ind (G x v) = 0 := by
              have hnx : ¬ G x v := fun hh => hxD.1 (sym x v hh)
              simp [ind, hnx]
            have hgu : ind (G x u) = 0 := by
              have hnx : ¬ G x u := fun hh => hxD.2.1 (sym x u hh)
              simp [ind, hnx]
            rw [deg_partition sym irrefl hnd hv hu hne huv x, hgv, hgu]
            simp [ind, hxD]
          · simp [ind, hxD])
      rw [hpoint, sum_map_add, sum_map_add, sum_map_add]
      rfl
    rw [← hdegD, hpartD]
  have hcrossDA : cross L G (inD G v u) (inA G v u)
      = cross L G (inA G v u) (inD G v u) := cross_swap sym
  have hcrossDB : cross L G (inD G v u) (inB G v u)
      = cross L G (inB G v u) (inD G v u) := cross_swap sym
  have hcrossDC : cross L G (inD G v u) (inC G v u)
      = cross L G (inC G v u) (inD G v u) := cross_swap sym
  -- conclude by the arithmetic core
  by_cases hcon : pages L G v u ≤ bk + 2 ∨ 2 * bk ≤ pages L G v u
  · exact hcon
  exfalso
  have hlo : bk + 2 < pages L G v u :=
    Nat.lt_of_not_ge (fun h => hcon (Or.inl h))
  have hhi : pages L G v u < 2 * bk :=
    Nat.lt_of_not_ge (fun h => hcon (Or.inr h))
  exact intermediate_arith bk (count L (inD G v u)) (count L (inA G v u))
    (pages L G v u) d
    (cross L G (inA G v u) (inD G v u))
    (cross L G (inB G v u) (inD G v u))
    (cross L G (inC G v u) (inD G v u))
    (cross L G (inA G v u) (inB G v u))
    hb (by omega) (by omega) (by omega) (by omega) hd
    (by omega) hcrossAB_le (by omega) (by omega) (by omega)


/-! ## Small cases `bk = 4, 5`: intermediate exclusion via the
`C`-cover inequality

The `D`-degree count of `a2_intermediate_excluded` is exactly
tight at `bk = 5` (`λ ∈ {8, 9}`) and short by one at `bk = 4`
(`λ = 7`), so one more structural input is needed.  It is the
cover inequality for the common-neighbour class `C`: for
`a ∈ A`, `N_C(a)` is independent (a `C`-edge inside it together
with `v` is a triangle hit three times by `a`), so
`M_a = C \ N_C(a)` is a vertex cover of the graph on `C`, and
`2·Σ_{c ∈ M_a} deg_C(c) ≥ cross(C, C)`.  Summing over `a ∈ A`
with `t_c = deg_A(c) = deg_B(c)`, `deg_C(c) = deg_D(c) = bk - t_c`
gives `Σ_c t_c² ≥ r·bk·(r-1)` where `r = |A|`.  At `bk = 5`,
`λ = 8` this contradicts `2 ≤ t_c ≤ 4`, `Σt_c = 20`; at
`bk = 5`, `λ = 9` it contradicts the `A`--`B` page sum together
with `Σ_{x ∈ D} deg_A(x)·deg_B(x) ≥ 18`; at `bk = 4`, `λ = 7`
the `D`-count forces `cross(A,B) ∈ {8, 9}`, the `9` case dies
by a common-neighbour lower bound on the forced `D`-edge, and
the `8` case is an equality case of all three counts, killed
by comparing the pages of the unique missing `A`--`B` pair
against each `x ∈ D`.  Hence intermediate exclusion holds for
`bk ≥ 4`, and the dichotomy below extends to `bk ≥ 4`.
Residual: `bk ≤ 3` dichotomy, row/column assembly, growth OPEN. -/

/-- Common neighbours of `x, y` inside the class `P`. -/
def pairCommon (L : List V) (G : V → V → Prop) [DecidableRel G]
    (P : V → Prop) [DecidablePred P] (x y : V) : Nat :=
  (L.map fun z => ind (P z ∧ G x z ∧ G y z)).sum

private theorem sum_le_strict_at {f g : V → Nat} (hnd : L.Nodup)
    (hle : ∀ x ∈ L, f x ≤ g x) {w : V} (hw : w ∈ L)
    (hstrict : f w + 1 ≤ g w) :
    (L.map f).sum + 1 ≤ (L.map g).sum := by
  have hpoint : ∀ x ∈ L, f x + ind (x = w) ≤ g x := by
    intro x hx
    by_cases hxw : x = w
    · subst hxw
      simp only [ind, ite_true]
      omega
    · have h1 : ind (x = w) = 0 := by simp [ind, hxw]
      rw [h1, Nat.add_zero]
      exact hle x hx
  have hone : (L.map fun x => ind (x = w)).sum = 1 := by
    have h1 := sum_ind_eq_and hnd hw (fun _ => True)
    have hcong : (L.map fun x => ind (x = w)).sum
        = (L.map fun x => ind (x = w ∧ True)).sum :=
      sum_map_congr (fun x _ => by by_cases hx : x = w <;> simp [ind, hx])
    rw [hcong, h1]
    simp [ind]
  calc (L.map f).sum + 1
      = (L.map fun x => f x + ind (x = w)).sum := by
        rw [sum_map_add, hone]
    _ ≤ (L.map g).sum := sum_map_le hpoint

private theorem sum_eq_at_of_le_of_sum_eq {f g : V → Nat}
    (hnd : L.Nodup) (hle : ∀ x ∈ L, f x ≤ g x)
    (hsum : (L.map f).sum = (L.map g).sum) {w : V} (hw : w ∈ L) :
    f w = g w := by
  by_cases hcon : f w = g w
  · exact hcon
  · exfalso
    have hstrict : f w + 1 ≤ g w := by
      have h1 := hle w hw
      omega
    have h2 := sum_le_strict_at hnd hle hw hstrict
    omega

omit [DecidableEq V] in
private theorem prod_sum_map {α : Type} (l : List α) (f g : α → Nat) :
    (l.map f).sum * (l.map g).sum
      = (l.map fun x => (l.map fun y => f x * g y).sum).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have h1 : f a * (t.map g).sum = (t.map fun y => f a * g y).sum :=
      mul_sum_map t g (f a)
    have h2 : (t.map f).sum * g a = (t.map fun x => f x * g a).sum :=
      (sum_map_mul_right t f (g a)).symm
    simp only [List.map_cons, List.sum_cons, sum_map_add]
    grind

omit [DecidableEq V] in
/-- Triple count: summing common `P`-neighbours over `Q × R`
pairs equals `Σ_{z ∈ P} deg_Q(z)·deg_R(z)`. -/
private theorem sum_pairCommon (sym : ∀ x y : V, G x y → G y x) :
    (L.map fun a => ind (Q a)
        * (L.map fun b => ind (R b) * pairCommon L G P a b).sum).sum
      = (L.map fun z => ind (P z) * degIn L G Q z
          * degIn L G R z).sum := by
  have hexpand : ∀ z : V, ind (P z) * degIn L G Q z * degIn L G R z
      = (L.map fun a => (L.map fun b =>
          ind (Q a) * ind (R b) * ind (P z ∧ G a z ∧ G b z)).sum).sum := by
    intro z
    have hdegQ : degIn L G Q z
        = (L.map fun a => ind (Q a) * ind (G a z)).sum :=
      sum_map_congr (fun a _ => by
        show ind (Q a ∧ G z a) = ind (Q a) * ind (G a z)
        rw [← ind_mul]
        congr 1
        by_cases hg : G z a
        · have hg2 := sym z a hg
          simp [ind, hg, hg2]
        · have hg2 : ¬ G a z := fun h => hg (sym a z h)
          simp [ind, hg, hg2])
    have hdegR : degIn L G R z
        = (L.map fun b => ind (R b) * ind (G b z)).sum :=
      sum_map_congr (fun b _ => by
        show ind (R b ∧ G z b) = ind (R b) * ind (G b z)
        rw [← ind_mul]
        congr 1
        by_cases hg : G z b
        · have hg2 := sym z b hg
          simp [ind, hg, hg2]
        · have hg2 : ¬ G b z := fun h => hg (sym b z h)
          simp [ind, hg, hg2])
    rw [hdegQ, hdegR, Nat.mul_assoc, prod_sum_map, mul_sum_map]
    apply sum_map_congr
    intro a _
    rw [mul_sum_map]
    apply sum_map_congr
    intro b _
    by_cases hp : P z <;> by_cases hq : Q a <;> by_cases hr : R b <;>
      by_cases hga : G a z <;> by_cases hgb : G b z <;>
      simp [ind, hp, hq, hr, hga, hgb]
  rw [sum_map_congr (fun z _ => hexpand z)]
  rw [sum_swap]
  apply sum_map_congr
  intro a _
  rw [mul_sum_map, sum_swap]
  apply sum_map_congr
  intro b _
  show ind (Q a) * (ind (R b) * pairCommon L G P a b)
      = (L.map fun z => ind (Q a) * ind (R b)
          * ind (P z ∧ G a z ∧ G b z)).sum
  rw [pairCommon, ← Nat.mul_assoc, mul_sum_map] <;> by_cases hr : R b <;>
    by_cases hp : P z ∧ G a z ∧ G b z <;> simp [ind, hq, hr, hp]


/-- `M_a = C \ N_C(a)`, the cover side of the `C`-cover argument. -/
def inM (G : V → V → Prop) (v u a x : V) : Prop :=
  inC G v u x ∧ ¬ G a x

/-- `N_C(a)`, the independent side of the `C`-cover argument. -/
def inNc (G : V → V → Prop) (v u a x : V) : Prop :=
  inC G v u x ∧ G a x

instance : DecidablePred (inM G v u a) :=
  fun x => inferInstanceAs (Decidable (inC G v u x ∧ ¬ G a x))

instance : DecidablePred (inNc G v u a) :=
  fun x => inferInstanceAs (Decidable (inC G v u x ∧ G a x))

omit [DecidableEq V] in
private theorem exists_pos_of_sum_pos {f : V → Nat}
    (h : 0 < (L.map f).sum) : ∃ x ∈ L, 0 < f x := by
  induction L with
  | nil => simp at h
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons] at h
    by_cases ha : 0 < f a
    · exact ⟨a, by simp, ha⟩
    · have ht : 0 < (t.map f).sum := by omega
      obtain ⟨x, hx, hfx⟩ := ih ht
      exact ⟨x, List.mem_cons_of_mem a hx, hfx⟩

omit [DecidableEq V] in
private theorem le_sum_of_mem {f : V → Nat} {w : V} (hw : w ∈ L) :
    f w ≤ (L.map f).sum := by
  induction L with
  | nil => simp at hw
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hw with h | h
    · subst h
      omega
    · have h1 := ih h
      omega

private theorem sum_mul_ind_eq {f : V → Nat} (hnd : L.Nodup)
    {w : V} (hw : w ∈ L) :
    (L.map fun z => f z * ind (z = w)).sum = f w := by
  induction L with
  | nil => simp at hw
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons]
    by_cases ha : a = w
    · subst ha
      have hzero : (t.map fun z => f z * ind (z = a)).sum = 0 := by
        have h1 : (t.map fun z => f z * ind (z = a)).sum
            = (t.map fun _ => 0).sum :=
          sum_map_congr (fun z hz => by
            have hza : z ≠ a := fun h => hnd.1 (h ▸ hz)
            simp [ind, hza])
        rw [h1, sum_map_zero]
      rw [hzero]
      simp [ind]
    · have hw' : w ∈ t := by
        rcases List.mem_cons.mp hw with h | h
        · exact absurd h.symm ha
        · exact h
      rw [ih hnd.2 hw']
      simp [ind, ha]

private theorem sum_add_le_at {f g : V → Nat} {k : Nat}
    (hnd : L.Nodup) (hle : ∀ x ∈ L, f x ≤ g x) {w : V} (hw : w ∈ L)
    (hstrict : f w + k ≤ g w) :
    (L.map f).sum + k ≤ (L.map g).sum := by
  have hpoint : ∀ x ∈ L, f x + k * ind (x = w) ≤ g x := by
    intro x hx
    by_cases hxw : x = w
    · subst hxw
      simp only [ind, ite_true, Nat.mul_one]
      omega
    · have h1 : ind (x = w) = 0 := by simp [ind, hxw]
      rw [h1, Nat.mul_zero, Nat.add_zero]
      exact hle x hx
  have hone : (L.map fun x => ind (x = w)).sum = 1 := by
    have h1 := sum_ind_eq_and hnd hw (fun _ => True)
    have hcong : (L.map fun x => ind (x = w)).sum
        = (L.map fun x => ind (x = w ∧ True)).sum :=
      sum_map_congr (fun x _ => by by_cases hx : x = w <;> simp [ind, hx])
    rw [hcong, h1]
    simp [ind]
  calc (L.map f).sum + k
      = (L.map fun x => f x + k * ind (x = w)).sum := by
        rw [sum_map_add, ← mul_sum_map, hone, Nat.mul_one]
    _ ≤ (L.map g).sum := sum_map_le hpoint

private theorem sum_add_two_le {f g : V → Nat}
    (hnd : L.Nodup) (hle : ∀ x ∈ L, f x ≤ g x)
    {x y : V} (hx : x ∈ L) (hy : y ∈ L) (hxy : x ≠ y)
    (hfx : f x + 1 ≤ g x) (hfy : f y + 1 ≤ g y) :
    (L.map f).sum + 2 ≤ (L.map g).sum := by
  have hpoint : ∀ z ∈ L, f z + ind (z = x) + ind (z = y) ≤ g z := by
    intro z hz
    by_cases hzx : z = x
    · rw [hzx]
      simp [ind, hxy]
      omega
    · by_cases hzy : z = y
      · rw [hzy]
        simp [ind, Ne.symm hxy]
        omega
      · have h1 : ind (z = x) = 0 := by simp [ind, hzx]
        have h2 : ind (z = y) = 0 := by simp [ind, hzy]
        rw [h1, h2]
        simp only [Nat.add_zero]
        exact hle z hz
  have hone : ∀ w : V, w ∈ L → (L.map fun z => ind (z = w)).sum = 1 := by
    intro w hw
    have h1 := sum_ind_eq_and hnd hw (fun _ => True)
    have hcong : (L.map fun z => ind (z = w)).sum
        = (L.map fun z => ind (z = w ∧ True)).sum :=
      sum_map_congr (fun z _ => by by_cases hz : z = w <;> simp [ind, hz])
    rw [hcong, h1]
    simp [ind]
  calc (L.map f).sum + 2
      = (L.map fun z => f z + ind (z = x) + ind (z = y)).sum := by
        rw [sum_map_add, sum_map_add, hone x hx, hone y hy]
    _ ≤ (L.map g).sum := sum_map_le hpoint

/-! ## The `a = 2` dichotomy (`bk ≥ 4`): `λ ∈ {bk+1, 2bk}`

Fix `v` and let `R_v` be its non-neighbourhood (`|R_v| = bk + 3`),
`λ_u = pages v u` for `u ∈ R_v`.  Summing over `R_v`:
`Σ λ_u = 2(bk+1)²`, since each `x ∈ N(v)` has exactly `bk + 1`
neighbours in `R_v` (degree `2bk+2`, one neighbour `v`, `bk`
neighbours in `N(v)` by the book on `vx`).  Call `u` *low* if
`λ_u ≤ bk + 2` and *high* if `λ_u ≥ 2bk`; by
`a2_intermediate_excluded_of_ge_four` every `u ∈ R_v` is one or
the other.
Low vertices form an independent set in `R_v`: two adjacent lows
have disjoint `R_v`-neighbourhoods (a common `R_v`-neighbour is a
triangle hit zero times by `v`), but each has `deg_{R_v} ≥ bk`
and `2bk > bk + 3 = |R_v|`.  Hence low `R_v`-edges all land in
the high set, so with `s` lows, `s·bk ≤ cross(low,R_v) ≤
cross(high,R_v)` and `2·cross(low,R_v) ≤ cross(R_v,R_v) =
4bk + 4`, giving `s ≤ 2`.  The sum lower bound
`s(bk+1) + (bk+3-s)·2bk ≤ 2(bk+1)²` forces `s ≥ 2`.  Thus
`s = 2`, every bound is tight, lows have `λ = bk + 1` exactly and
highs `λ = 2bk` exactly: the residual cases `λ = bk + 2` and
`λ ∈ {2bk+1, 2bk+2}` of the intermediate exclusion do not occur
for `bk ≥ 4`, and the local distribution is exactly
`[bk+1, bk+1, 2bk × (bk+1)]`, as in `H_{bk+2,1}`.  Residual:
`bk ≤ 3`, and the row/column assembly from the dichotomy. -/

/-- `N(v)`, the neighbourhood of `v`. -/
def inN (G : V → V → Prop) (v x : V) : Prop := G v x

/-- `R_v`, the non-neighbourhood of `v` (excluding `v`). -/
def inRv (G : V → V → Prop) (v x : V) : Prop := ¬ G v x ∧ x ≠ v

/-- Low vertices of `R_v`: `λ ≤ bk + 2`. -/
def inLow (L : List V) (G : V → V → Prop) [DecidableRel G]
    (bk : Nat) (v x : V) : Prop :=
  inRv G v x ∧ pages L G v x ≤ bk + 2

/-- High vertices of `R_v`: `2bk ≤ λ`. -/
def inHigh (L : List V) (G : V → V → Prop) [DecidableRel G]
    (bk : Nat) (v x : V) : Prop :=
  inRv G v x ∧ 2 * bk ≤ pages L G v x

instance : DecidablePred (inN G v) :=
  fun x => inferInstanceAs (Decidable (G v x))

instance : DecidablePred (inRv G v) :=
  fun x => inferInstanceAs (Decidable (¬ G v x ∧ x ≠ v))

instance : DecidablePred (inLow L G bk v) :=
  fun x => inferInstanceAs
    (Decidable (inRv G v x ∧ pages L G v x ≤ bk + 2))

instance : DecidablePred (inHigh L G bk v) :=
  fun x => inferInstanceAs
    (Decidable (inRv G v x ∧ 2 * bk ≤ pages L G v x))

omit [DecidableEq V] in
private theorem cross_ge_count_mul {t : Nat}
    (h : ∀ x ∈ L, P x → t ≤ degIn L G Q x) :
    count L P * t ≤ cross L G P Q := by
  calc count L P * t = (L.map fun x => ind (P x) * t).sum :=
        (sum_map_mul_right L _ _).symm
    _ ≤ cross L G P Q :=
        sum_map_le (fun x hx => by
          by_cases hp : P x
          · exact Nat.mul_le_mul_left _ (h x hx hp)
          · simp [ind, hp])

omit [DecidableEq V] in
private theorem cross_le_of_degIn_le {S : V → Prop} [DecidablePred S]
    (h : ∀ x ∈ L, P x → degIn L G Q x ≤ degIn L G S x) :
    cross L G P Q ≤ cross L G P S :=
  sum_map_le (fun x hx => by
    by_cases hp : P x
    · exact Nat.mul_le_mul_left _ (h x hx hp)
    · simp [ind, hp])

omit [DecidableEq V] in
private theorem cross_eq_of_degIn_eq {S : V → Prop} [DecidablePred S]
    (h : ∀ x ∈ L, P x → degIn L G Q x = degIn L G S x) :
    cross L G P Q = cross L G P S :=
  sum_map_congr (fun x hx => by
    by_cases hp : P x
    · rw [h x hx hp]
    · simp [ind, hp])

omit [DecidableEq V] in
private theorem degIn_le_of_subset {S : V → Prop} [DecidablePred S]
    (h : ∀ y ∈ L, Q y → S y) (x : V) :
    degIn L G Q x ≤ degIn L G S x :=
  sum_map_le (fun y hy => by
    by_cases hq : Q y
    · by_cases hg : G x y <;> simp [ind, hq, hg, h y hy hq]
    · by_cases hg : G x y <;> simp [ind, hq, hg])

omit [DecidableEq V] in
private theorem count_add_of_ind {S : V → Prop} [DecidablePred S]
    (h : ∀ x ∈ L, ind (P x) = ind (Q x) + ind (S x)) :
    count L P = count L Q + count L S := by
  show (L.map fun x => ind (P x)).sum = _
  rw [sum_map_congr h, sum_map_add]
  rfl

omit [DecidableEq V] in
private theorem cross_add_source_of_ind {S T : V → Prop}
    [DecidablePred S] [DecidablePred T]
    (h : ∀ x ∈ L, ind (P x) = ind (S x) + ind (T x)) :
    cross L G P Q = cross L G S Q + cross L G T Q := by
  show (L.map fun x => ind (P x) * degIn L G Q x).sum = _
  rw [sum_map_congr (fun x hx => by rw [h x hx, Nat.add_mul]),
    sum_map_add]
  rfl

omit [DecidableEq V] in
private theorem degIn_add_target_of_ind {S T : V → Prop}
    [DecidablePred S] [DecidablePred T]
    (h : ∀ y ∈ L, ind (Q y) = ind (S y) + ind (T y)) (x : V) :
    degIn L G Q x = degIn L G S x + degIn L G T x := by
  show (L.map fun y => ind (Q y ∧ G x y)).sum = _
  rw [show (L.map fun y => ind (Q y ∧ G x y)).sum
      = (L.map fun y => ind (S y ∧ G x y)
          + ind (T y ∧ G x y)).sum from
    sum_map_congr (fun y hy => by
      by_cases hg : G x y
      · have h1 : ind (Q y ∧ G x y) = ind (Q y) := by
          by_cases hq : Q y <;> simp [ind, hq, hg]
        have h2 : ind (S y ∧ G x y) = ind (S y) := by
          by_cases hs : S y <;> simp [ind, hs, hg]
        have h3 : ind (T y ∧ G x y) = ind (T y) := by
          by_cases ht : T y <;> simp [ind, ht, hg]
        rw [h1, h2, h3, h y hy]
      · simp [ind, hg]), sum_map_add]
  rfl

private theorem sum_ind_eq_one {l : List V} (hnd : l.Nodup)
    {u : V} (hu : u ∈ l) : (l.map fun x => ind (x = u)).sum = 1 := by
  have h := sum_ind_eq_and hnd hu (fun _ => True)
  have hcong : (l.map fun x => ind (x = u)).sum
      = (l.map fun x => ind (x = u ∧ True)).sum :=
    sum_map_congr (fun x _ => by by_cases hx : x = u <;> simp [ind, hx])
  rw [hcong, h]
  simp [ind]

/-- Distinguished-element lower bound: if every `P`-vertex has
`degIn Q ≥ t` and `u` has `≥ t + 1`, the cross count exceeds
`count P * t` by at least one. -/
private theorem cross_ge_distinguished {t : Nat} {w : V}
    (hnd : L.Nodup)
    (h : ∀ x ∈ L, P x → t ≤ degIn L G Q x)
    (hw : w ∈ L) (hPw : P w) (hgt : t + 1 ≤ degIn L G Q w) :
    count L P * t + 1 ≤ cross L G P Q := by
  have hpoint : ∀ x ∈ L, ind (P x) * t + ind (x = w)
      ≤ ind (P x) * degIn L G Q x := by
    intro x hx
    by_cases hxw : x = w
    · subst hxw
      have h1 : ind (P x) = 1 := by simp [ind, hPw]
      rw [h1]
      simp [ind]
      omega
    · have h1 : ind (x = w) = 0 := by simp [ind, hxw]
      rw [h1, Nat.add_zero]
      by_cases hp : P x
      · have h2 : ind (P x) = 1 := by simp [ind, hp]
        rw [h2]
        simp only [Nat.one_mul]
        exact h x hx hp
      · simp [ind, hp]
  calc count L P * t + 1
      = (L.map fun x => ind (P x) * t + ind (x = w)).sum := by
        rw [sum_map_add, sum_map_mul_right,
          sum_ind_eq_one hnd hw]
        rfl
    _ ≤ cross L G P Q := sum_map_le hpoint


private theorem sum_ge_two_at {f : V → Nat} (hnd : L.Nodup)
    {x y : V} (hx : x ∈ L) (hy : y ∈ L) (hxy : x ≠ y) :
    f x + f y ≤ (L.map f).sum := by
  have hpoint : ∀ z ∈ L, f z * ind (z = x) + f z * ind (z = y)
      ≤ f z := by
    intro z _
    by_cases hzx : z = x
    · rw [hzx]
      simp [ind, hxy]
    · by_cases hzy : z = y
      · rw [hzy]
        simp [ind, Ne.symm hxy]
      · simp [ind, hzx, hzy]
  calc f x + f y
      = (L.map fun z => f z * ind (z = x)
          + f z * ind (z = y)).sum := by
        rw [sum_map_add, sum_mul_ind_eq hnd hx,
          sum_mul_ind_eq hnd hy]
    _ ≤ (L.map f).sum := sum_map_le hpoint

/-- **`a = 2` intermediate exclusion, small cases `bk = 4, 5`.**
For a non-edge `vu` in an Edwards-equality graph with
`d = 2·bk + 2`, `n = 3·bk + 6` and `bk ∈ {4, 5}`, the
common-neighbour count `λ = pages v u` satisfies `λ ≤ bk + 2`
or `2·bk ≤ λ`: at `bk = 4` the value `λ = 7` never occurs, and
at `bk = 5` neither `λ = 8` nor `λ = 9` occurs.  Together with
`a2_intermediate_excluded` (`bk ≥ 6`) this gives intermediate
exclusion for all `bk ≥ 4`. -/
theorem a2_intermediate_excluded_small
    (sym : ∀ x y : V, G x y → G y x)
    (irrefl : ∀ x : V, ¬ G x x) (hnd : L.Nodup)
    (hreg : ∀ x ∈ L, deg L G x = d)
    (hpages : ∀ x ∈ L, ∀ y ∈ L, G x y → pages L G x y = bk)
    (hhit : ∀ w ∈ L, ∀ x ∈ L, ∀ y ∈ L, ∀ z ∈ L,
      G x y → G x z → G y z →
      ¬ (G x w ∧ G y w ∧ G z w) ∧ ¬ (¬ G x w ∧ ¬ G y w ∧ ¬ G z w))
    (hd : d = 2 * bk + 2) (hn : L.length = 3 * bk + 6)
    (hb : bk = 4 ∨ bk = 5)
    (hv : v ∈ L) (hu : u ∈ L) (hne : v ≠ u) (huv : ¬ G v u) :
    pages L G v u ≤ bk + 2 ∨ 2 * bk ≤ pages L G v u := by
  by_cases hcon : pages L G v u ≤ bk + 2 ∨ 2 * bk ≤ pages L G v u
  · exact hcon
  exfalso
  have hlo : bk + 2 < pages L G v u :=
    Nat.lt_of_not_ge (fun h => hcon (Or.inl h))
  have hhi : pages L G v u < 2 * bk :=
    Nat.lt_of_not_ge (fun h => hcon (Or.inr h))
  -- class sizes
  have hcountC : count L (inC G v u) = pages L G v u := rfl
  have hAcount : count L (inA G v u) + pages L G v u = d := by
    have h := countA_add_countC (L := L) (G := G) (v := v) (u := u)
    rw [hcountC, hreg v hv] at h
    exact h
  have hBcount : count L (inB G v u) + pages L G v u = d := by
    have h := countB_add_countC (L := L) (G := G) (v := v) (u := u)
    rw [hcountC, hreg u hu] at h
    exact h
  have hcountB : count L (inB G v u) = count L (inA G v u) := by omega
  have hpart := count_partition sym irrefl hnd hv hu hne huv
  rw [hcountC, hn] at hpart
  have hrk : count L (inA G v u) + count L (inD G v u) = bk + 2 := by
    omega
  have hlamk : pages L G v u = bk + count L (inD G v u) := by omega
  -- per-vertex class degrees
  have hA_degC : ∀ a ∈ L, inA G v u a → degIn L G (inC G v u) a = bk := by
    intro a ha haA
    have h1 : pages L G v a = bk := hpages v hv a ha haA.1
    rw [pages_partition_v (u := u) a,
      degInA_self_zero sym hhit hv hu huv ha haA] at h1
    omega
  have hB_degC : ∀ a ∈ L, inB G v u a → degIn L G (inC G v u) a = bk := by
    intro a ha haB
    have h1 : pages L G u a = bk := hpages u hu a ha haB.2
    rw [pages_partition_u (v := v) a,
      degInB_self_zero sym hhit hv hu huv ha haB] at h1
    omega
  have hA_degBD : ∀ a ∈ L, inA G v u a →
      degIn L G (inB G v u) a + degIn L G (inD G v u) a = bk + 1 := by
    intro a ha haA
    have hdeg := deg_partition sym irrefl hnd hv hu hne huv a
    rw [hreg a ha, degInA_self_zero sym hhit hv hu huv ha haA,
      hA_degC a ha haA] at hdeg
    have hgv : ind (G a v) = 1 := by simp [ind, sym v a haA.1]
    have hgu : ind (G a u) = 0 := by
      have hna : ¬ G a u := fun hh => haA.2 (sym a u hh)
      simp [ind, hna]
    rw [hgv, hgu] at hdeg
    omega
  have hB_degAD : ∀ a ∈ L, inB G v u a →
      degIn L G (inA G v u) a + degIn L G (inD G v u) a = bk + 1 := by
    intro a ha haB
    have hdeg := deg_partition sym irrefl hnd hv hu hne huv a
    rw [hreg a ha, degInB_self_zero sym hhit hv hu huv ha haB,
      hB_degC a ha haB] at hdeg
    have hgv : ind (G a v) = 0 := by
      have hna : ¬ G a v := fun hh => haB.1 (sym a v hh)
      simp [ind, hna]
    have hgu : ind (G a u) = 1 := by simp [ind, sym u a haB.2]
    rw [hgv, hgu] at hdeg
    omega
  have hC_deg : ∀ c ∈ L, inC G v u c →
      degIn L G (inA G v u) c = degIn L G (inB G v u) c
        ∧ degIn L G (inC G v u) c + degIn L G (inA G v u) c = bk
        ∧ degIn L G (inD G v u) c + degIn L G (inA G v u) c = bk := by
    intro c hc hcC
    have hpv : pages L G v c = bk := hpages v hv c hc hcC.1
    rw [pages_partition_v (u := u) c] at hpv
    have hpu : pages L G u c = bk := hpages u hu c hc hcC.2
    rw [pages_partition_u (v := v) c] at hpu
    have hdeg := deg_partition sym irrefl hnd hv hu hne huv c
    rw [hreg c hc] at hdeg
    have hgv : ind (G c v) = 1 := by simp [ind, sym v c hcC.1]
    have hgu : ind (G c u) = 1 := by simp [ind, sym u c hcC.2]
    rw [hgv, hgu] at hdeg
    omega
  -- `Σ_c t_c = r·bk` where `t_c = degIn A c`
  have hsum_t : (L.map fun c => ind (inC G v u c)
        * degIn L G (inA G v u) c).sum
      = count L (inA G v u) * bk := by
    have h1 : cross L G (inC G v u) (inA G v u)
        = cross L G (inA G v u) (inC G v u) := cross_swap sym
    have h2 : cross L G (inA G v u) (inC G v u)
        = count L (inA G v u) * bk := cross_eq_count_mul hA_degC
    rw [h2] at h1
    exact h1
  -- `cross(C,C) + Σ_c t_c = λ·bk`
  have hcrossCC : cross L G (inC G v u) (inC G v u)
        + count L (inA G v u) * bk
      = pages L G v u * bk := by
    have hsum : cross L G (inC G v u) (inC G v u)
          + (L.map fun c => ind (inC G v u c)
              * degIn L G (inA G v u) c).sum
        = (L.map fun c => ind (inC G v u c) * bk).sum := by
      show (L.map fun c => ind (inC G v u c)
            * degIn L G (inC G v u) c).sum + _ = _
      rw [← sum_map_add]
      apply sum_map_congr
      intro c hc
      by_cases hcC : inC G v u c
      · have h1 := (hC_deg c hc hcC).2.1
        simp only [ind, hcC, ite_true, Nat.one_mul]
        omega
      · simp [ind, hcC]
    rw [hsum_t] at hsum
    rw [hsum, sum_map_mul_right]
    show count L (inC G v u) * bk = pages L G v u * bk
    rw [hcountC]
  -- the `C`-cover inequality, summed over `a ∈ A`
  have hcover_a : ∀ a ∈ L, inA G v u a →
      cross L G (inC G v u) (inC G v u)
        ≤ 2 * cross L G (inM G v u a) (inC G v u) := by
    intro a ha haA
    have hsplit : cross L G (inC G v u) (inC G v u)
        = cross L G (inM G v u a) (inC G v u)
          + cross L G (inNc G v u a) (inC G v u) := by
      have h := cross_add_source_of_ind (L := L) (G := G)
        (P := inC G v u) (Q := inC G v u)
        (S := inM G v u a) (T := inNc G v u a)
        (fun x _ => by
          by_cases hxC : inC G v u x <;> by_cases hxa : G a x <;>
            simp [ind, inM, inNc, hxC, hxa])
      exact h
    have hNc_le : cross L G (inNc G v u a) (inC G v u)
        ≤ cross L G (inM G v u a) (inC G v u) := by
      have hswap : cross L G (inNc G v u a) (inC G v u)
          = cross L G (inC G v u) (inNc G v u a) := cross_swap sym
      rw [hswap]
      show (L.map fun c => ind (inC G v u c)
            * degIn L G (inNc G v u a) c).sum
          ≤ (L.map fun c => ind (inM G v u a c)
              * degIn L G (inC G v u) c).sum
      apply sum_map_le
      intro c hc
      by_cases hcC : inC G v u c
      · by_cases hca : G a c
        · -- `c ∈ N_C(a)`: no `N_C(a)`-neighbours
          have hzero : degIn L G (inNc G v u a) c = 0 := by
            have h1 : degIn L G (inNc G v u a) c
                = (L.map fun _ => 0).sum :=
              sum_map_congr (fun y hy => by
                by_cases h : inNc G v u a y ∧ G c y
                · exfalso
                  have hnone := (hhit a ha v hv c hc y hy
                    hcC.1 h.1.1.1 h.2).1
                  exact hnone ⟨haA.1, sym a c hca, sym a y h.1.2⟩
                · simp [ind, h])
            rw [h1, sum_map_zero]
          rw [hzero]
          simp [ind, inM, hcC, hca]
        · have hle : degIn L G (inNc G v u a) c
              ≤ degIn L G (inC G v u) c :=
            degIn_le_of_subset (fun y _ hy => hy.1) c
          have hM : inM G v u a c := ⟨hcC, hca⟩
          simp only [ind, hcC, hM, ite_true, Nat.one_mul]
          exact hle
      · simp [ind, hcC, inM]
    omega
  have hcover_sum : count L (inA G v u)
        * cross L G (inC G v u) (inC G v u)
      ≤ 2 * (L.map fun a => ind (inA G v u a)
          * cross L G (inM G v u a) (inC G v u)).sum := by
    have hpoint : (L.map fun a => ind (inA G v u a)
          * cross L G (inC G v u) (inC G v u)).sum
        ≤ (L.map fun a => ind (inA G v u a)
            * (2 * cross L G (inM G v u a) (inC G v u))).sum :=
      sum_map_le (fun a ha => by
        by_cases haA : inA G v u a
        · exact Nat.mul_le_mul_left _ (hcover_a a ha haA)
        · simp [ind, haA])
    rw [sum_map_mul_right] at hpoint
    have hfactor : (L.map fun a => ind (inA G v u a)
          * (2 * cross L G (inM G v u a) (inC G v u))).sum
        = 2 * (L.map fun a => ind (inA G v u a)
            * cross L G (inM G v u a) (inC G v u)).sum := by
      rw [mul_sum_map]
      apply sum_map_congr
      intro a _
      grind
    rw [hfactor] at hpoint
    exact hpoint
  -- evaluate the cover sum as `Σ_c (r - t_c)(bk - t_c)`
  have hcover_eval : (L.map fun a => ind (inA G v u a)
        * cross L G (inM G v u a) (inC G v u)).sum
      = (L.map fun c => ind (inC G v u c)
          * ((count L (inA G v u) - degIn L G (inA G v u) c)
            * (bk - degIn L G (inA G v u) c))).sum := by
    have hswap : (L.map fun a => ind (inA G v u a)
          * cross L G (inM G v u a) (inC G v u)).sum
        = (L.map fun c => (L.map fun a => ind (inA G v u a)
            * (ind (inM G v u a c)
              * degIn L G (inC G v u) c)).sum).sum := by
      rw [sum_swap]
      apply sum_map_congr
      intro a _
      show ind (inA G v u a)
          * (L.map fun c => ind (inM G v u a c)
              * degIn L G (inC G v u) c).sum = _
      rw [mul_sum_map]
    rw [hswap]
    apply sum_map_congr
    intro c hc
    by_cases hcC : inC G v u c
    · have ht_le_r : degIn L G (inA G v u) c ≤ count L (inA G v u) :=
        degIn_le_count c
      have hdegC : degIn L G (inC G v u) c
          = bk - degIn L G (inA G v u) c := by
        have h1 := (hC_deg c hc hcC).2.1
        omega
      have hinner : (L.map fun a => ind (inA G v u a)
            * ind (¬ G a c)).sum
          + degIn L G (inA G v u) c = count L (inA G v u) := by
        have hsum : (L.map fun a => ind (inA G v u a)
              * ind (¬ G a c)).sum
            + (L.map fun a => ind (inA G v u a ∧ G c a)).sum
            = (L.map fun a => ind (inA G v u a)).sum := by
          rw [← sum_map_add]
          apply sum_map_congr
          intro a _
          by_cases haA : inA G v u a
          · by_cases hga : G a c
            · have hgc : G c a := sym a c hga
              simp [ind, haA, hga, hgc]
            · have hgc : ¬ G c a := fun h => hga (sym c a h)
              simp [ind, haA, hga, hgc]
          · simp [ind, haA]
        exact hsum
      have hfactor : (L.map fun a => ind (inA G v u a)
            * (ind (inM G v u a c)
              * degIn L G (inC G v u) c)).sum
          = (L.map fun a => ind (inA G v u a)
              * ind (¬ G a c)).sum * degIn L G (inC G v u) c := by
        have hcong : (L.map fun a => ind (inA G v u a)
              * (ind (inM G v u a c)
                * degIn L G (inC G v u) c)).sum
            = (L.map fun a => (ind (inA G v u a)
                * ind (¬ G a c)) * degIn L G (inC G v u) c).sum :=
          sum_map_congr (fun a _ => by
            by_cases hga : G a c <;>
              simp [ind, inM, hcC, hga])
        rw [hcong, sum_map_mul_right]
      rw [hfactor, hdegC]
      have h1 : (L.map fun a => ind (inA G v u a)
            * ind (¬ G a c)).sum
          = count L (inA G v u) - degIn L G (inA G v u) c := by
        omega
      rw [h1]
      simp [ind, hcC]
    · have hzero : (L.map fun a => ind (inA G v u a)
          * (ind (inM G v u a c)
            * degIn L G (inC G v u) c)).sum = 0 := by
        have h1 : (L.map fun a => ind (inA G v u a)
              * (ind (inM G v u a c)
                * degIn L G (inC G v u) c)).sum
            = (L.map fun _ => 0).sum :=
          sum_map_congr (fun a _ => by simp [ind, inM, hcC])
        rw [h1, sum_map_zero]
      rw [hzero]
      simp [ind, hcC]
  -- expand the cover sum against `Σ_c t_c²`
  have hcover_expand : (L.map fun c => ind (inC G v u c)
        * ((count L (inA G v u) - degIn L G (inA G v u) c)
          * (bk - degIn L G (inA G v u) c))).sum
        + (count L (inA G v u) + bk)
          * (count L (inA G v u) * bk)
      = (L.map fun c => ind (inC G v u c)
          * (degIn L G (inA G v u) c
            * degIn L G (inA G v u) c)).sum
        + pages L G v u * (count L (inA G v u) * bk) := by
    have hpoint : ∀ c ∈ L, ind (inC G v u c)
          * ((count L (inA G v u) - degIn L G (inA G v u) c)
            * (bk - degIn L G (inA G v u) c))
          + (count L (inA G v u) + bk)
            * (ind (inC G v u c) * degIn L G (inA G v u) c)
        = ind (inC G v u c)
            * (degIn L G (inA G v u) c * degIn L G (inA G v u) c)
          + ind (inC G v u c) * (count L (inA G v u) * bk) := by
      intro c hc
      by_cases hcC : inC G v u c
      · have ht_le_r : degIn L G (inA G v u) c
            ≤ count L (inA G v u) := degIn_le_count c
        have ht_le_bk : degIn L G (inA G v u) c ≤ bk := by
          have h1 := (hC_deg c hc hcC).2.1
          omega
        obtain ⟨i, hi⟩ : ∃ i, count L (inA G v u)
            = degIn L G (inA G v u) c + i :=
          ⟨count L (inA G v u) - degIn L G (inA G v u) c, by omega⟩
        obtain ⟨j, hj⟩ : ∃ j, bk = degIn L G (inA G v u) c + j :=
          ⟨bk - degIn L G (inA G v u) c, by omega⟩
        simp only [ind, hcC, ite_true, Nat.one_mul]
        rw [hi, hj]
        have e1 : degIn L G (inA G v u) c + i
            - degIn L G (inA G v u) c = i := by omega
        have e2 : degIn L G (inA G v u) c + j
            - degIn L G (inA G v u) c = j := by omega
        rw [e1, e2]
        grind
      · simp [ind, hcC]
    have hsum := sum_map_congr hpoint
    rw [sum_map_add, sum_map_add] at hsum
    have hfactor1 : (L.map fun c => (count L (inA G v u) + bk)
          * (ind (inC G v u c) * degIn L G (inA G v u) c)).sum
        = (count L (inA G v u) + bk)
          * (count L (inA G v u) * bk) := by
      rw [← mul_sum_map, hsum_t]
    have hfactor2 : (L.map fun c => ind (inC G v u c)
          * (count L (inA G v u) * bk)).sum
        = pages L G v u * (count L (inA G v u) * bk) := by
      rw [sum_map_mul_right]
      show count L (inC G v u) * (count L (inA G v u) * bk)
          = pages L G v u * (count L (inA G v u) * bk)
      rw [hcountC]
    rw [hfactor1, hfactor2] at hsum
    exact hsum
  -- cross counts and the `D`-degree sum
  have hcrossAB_le : cross L G (inA G v u) (inB G v u)
      ≤ count L (inA G v u) * count L (inA G v u) := by
    have h := cross_le_count_mul (L := L) (G := G)
      (P := inA G v u) (Q := inB G v u)
    rw [hcountB] at h
    exact h
  have hcrossA : cross L G (inA G v u) (inB G v u)
        + cross L G (inA G v u) (inD G v u)
      = count L (inA G v u) * (bk + 1) :=
    cross_add_eq_count_mul hA_degBD
  have hcrossB : cross L G (inB G v u) (inA G v u)
        + cross L G (inB G v u) (inD G v u)
      = count L (inA G v u) * (bk + 1) := by
    have h := cross_add_eq_count_mul (L := L) (G := G)
      (P := inB G v u) (Q := inA G v u) (R := inD G v u) hB_degAD
    rw [hcountB] at h
    exact h
  have hcrossBA : cross L G (inB G v u) (inA G v u)
      = cross L G (inA G v u) (inB G v u) := cross_swap sym
  have hcrossCD : cross L G (inC G v u) (inD G v u)
        + count L (inA G v u) * bk
      = pages L G v u * bk := by
    have hC_degBD : ∀ c ∈ L, inC G v u c →
        degIn L G (inB G v u) c + degIn L G (inD G v u) c = bk := by
      intro c hc hcC
      have h1 := hC_deg c hc hcC
      omega
    have h := cross_add_eq_count_mul (L := L) (G := G)
      (P := inC G v u) (Q := inB G v u) (R := inD G v u) hC_degBD
    rw [hcountC] at h
    have hCB : cross L G (inC G v u) (inB G v u)
        = count L (inA G v u) * bk := by
      have h1 : cross L G (inC G v u) (inB G v u)
          = cross L G (inB G v u) (inC G v u) := cross_swap sym
      have h2 : cross L G (inB G v u) (inC G v u)
          = count L (inB G v u) * bk := cross_eq_count_mul hB_degC
      rw [hcountB] at h2
      rw [h1, h2]
    omega
  have hDsum : cross L G (inD G v u) (inA G v u)
        + cross L G (inD G v u) (inB G v u)
        + cross L G (inD G v u) (inC G v u)
        + cross L G (inD G v u) (inD G v u)
      = count L (inD G v u) * d := by
    have hdegD : (L.map fun x => ind (inD G v u x) * deg L G x).sum
        = count L (inD G v u) * d := by
      calc (L.map fun x => ind (inD G v u x) * deg L G x).sum
          = (L.map fun x => ind (inD G v u x) * d).sum :=
            sum_map_congr (fun x hx => by
              by_cases hxD : inD G v u x
              · rw [hreg x hx]
              · simp [ind, hxD])
        _ = count L (inD G v u) * d := sum_map_mul_right L _ _
    have hpartD : (L.map fun x => ind (inD G v u x) * deg L G x).sum
        = cross L G (inD G v u) (inA G v u)
          + cross L G (inD G v u) (inB G v u)
          + cross L G (inD G v u) (inC G v u)
          + cross L G (inD G v u) (inD G v u) := by
      have hpoint : (L.map fun x => ind (inD G v u x) * deg L G x).sum
          = (L.map fun x => ind (inD G v u x) * degIn L G (inA G v u) x
              + ind (inD G v u x) * degIn L G (inB G v u) x
              + ind (inD G v u x) * degIn L G (inC G v u) x
              + ind (inD G v u x) * degIn L G (inD G v u) x).sum :=
        sum_map_congr (fun x _ => by
          by_cases hxD : inD G v u x
          · have hgv : ind (G x v) = 0 := by
              have hnx : ¬ G x v := fun hh => hxD.1 (sym x v hh)
              simp [ind, hnx]
            have hgu : ind (G x u) = 0 := by
              have hnx : ¬ G x u := fun hh => hxD.2.1 (sym x u hh)
              simp [ind, hnx]
            rw [deg_partition sym irrefl hnd hv hu hne huv x, hgv, hgu]
            simp [ind, hxD]
          · simp [ind, hxD])
      rw [hpoint, sum_map_add, sum_map_add, sum_map_add]
      rfl
    rw [← hdegD, hpartD]
  have hcrossDA : cross L G (inD G v u) (inA G v u)
      = cross L G (inA G v u) (inD G v u) := cross_swap sym
  have hcrossDB : cross L G (inD G v u) (inB G v u)
      = cross L G (inB G v u) (inD G v u) := cross_swap sym
  have hcrossDC : cross L G (inD G v u) (inC G v u)
      = cross L G (inC G v u) (inD G v u) := cross_swap sym
  -- pages decomposition over the four classes
  have hpages_decomp : ∀ p q : V, pages L G p q
      = pairCommon L G (inA G v u) p q
        + pairCommon L G (inB G v u) p q
        + pairCommon L G (inC G v u) p q
        + pairCommon L G (inD G v u) p q
        + ind (G p v ∧ G q v) + ind (G p u ∧ G q u) := by
    intro p q
    show (L.map fun z => ind (G p z ∧ G q z)).sum = _
    rw [pairCommon, pairCommon, pairCommon, pairCommon,
      ← sum_map_add, ← sum_map_add, ← sum_map_add]
    have hpoint : ∀ z ∈ L, ind (G p z ∧ G q z)
        = ind (inA G v u z ∧ G p z ∧ G q z)
          + ind (inB G v u z ∧ G p z ∧ G q z)
          + ind (inC G v u z ∧ G p z ∧ G q z)
          + ind (inD G v u z ∧ G p z ∧ G q z)
          + ind (z = v ∧ G p z ∧ G q z)
          + ind (z = u ∧ G p z ∧ G q z) := by
      intro z _
      by_cases hzv : z = v
      · rw [hzv]
        have huv' : ¬ G u v := fun h => huv (sym u v h)
        simp [ind, inA, inB, inC, inD, irrefl v, huv', hne]
      · by_cases hzu : z = u
        · rw [hzu]
          simp [ind, inA, inB, inC, inD, irrefl u, huv,
            Ne.symm hne]
        · by_cases hvz : G v z <;> by_cases huz : G u z <;>
            by_cases hpz : G p z <;> by_cases hqz : G q z <;>
            simp [ind, inA, inB, inC, inD, hvz, huz, hpz, hqz,
              hzv, hzu]
    rw [sum_map_congr hpoint, sum_map_add, sum_map_add,
      sum_ind_eq_and hnd hv, sum_ind_eq_and hnd hu]
  have hpagesAB : ∀ a ∈ L, inA G v u a → ∀ b ∈ L, inB G v u b →
      pages L G a b = pairCommon L G (inC G v u) a b
        + pairCommon L G (inD G v u) a b := by
    intro a ha haA b hb hbB
    rw [hpages_decomp a b]
    have hA0 : pairCommon L G (inA G v u) a b = 0 := by
      have h1 : pairCommon L G (inA G v u) a b
          = (L.map fun _ => 0).sum :=
        sum_map_congr (fun z hz => by
          by_cases h : inA G v u z ∧ G a z ∧ G b z
          · exfalso
            have hnone := (hhit u hu v hv a ha z hz
              haA.1 h.1.1 h.2.1).2
            exact hnone ⟨huv, fun hh => haA.2 (sym a u hh),
              fun hh => h.1.2 (sym z u hh)⟩
          · simp [ind, h])
      rw [h1, sum_map_zero]
    have hB0 : pairCommon L G (inB G v u) a b = 0 := by
      have h1 : pairCommon L G (inB G v u) a b
          = (L.map fun _ => 0).sum :=
        sum_map_congr (fun z hz => by
          by_cases h : inB G v u z ∧ G a z ∧ G b z
          · exfalso
            have hnone := (hhit v hv u hu b hb z hz
              hbB.2 h.1.2 h.2.2).2
            exact hnone ⟨fun hh => huv (sym u v hh),
              fun hh => hbB.1 (sym b v hh),
              fun hh => h.1.1 (sym z v hh)⟩
          · simp [ind, h])
      rw [h1, sum_map_zero]
    have hv0 : ind (G a v ∧ G b v) = 0 := by
      have hnb : ¬ G b v := fun hh => hbB.1 (sym b v hh)
      simp [ind, hnb]
    have hu0 : ind (G a u ∧ G b u) = 0 := by
      have hna : ¬ G a u := fun hh => haA.2 (sym a u hh)
      simp [ind, hna]
    rw [hA0, hB0, hv0, hu0]
    omega
  -- the `A × B` page sum equals `Σ_c t_c² + Σ_{x ∈ D} α_x β_x`
  have hpair_sum : (L.map fun a => ind (inA G v u a)
        * (L.map fun b => ind (inB G v u b) * pages L G a b).sum).sum
      = (L.map fun c => ind (inC G v u c)
          * (degIn L G (inA G v u) c
            * degIn L G (inA G v u) c)).sum
        + (L.map fun x => ind (inD G v u x)
            * degIn L G (inA G v u) x
            * degIn L G (inB G v u) x).sum := by
    have hsplit : (L.map fun a => ind (inA G v u a)
          * (L.map fun b => ind (inB G v u b) * pages L G a b).sum).sum
        = (L.map fun a => ind (inA G v u a)
            * (L.map fun b => ind (inB G v u b)
                * pairCommon L G (inC G v u) a b).sum).sum
          + (L.map fun a => ind (inA G v u a)
              * (L.map fun b => ind (inB G v u b)
                  * pairCommon L G (inD G v u) a b).sum).sum := by
      rw [← sum_map_add]
      apply sum_map_congr
      intro a ha
      by_cases haA : inA G v u a
      · rw [← Nat.mul_add, ← sum_map_add]
        congr 1
        apply sum_map_congr
        intro b hb
        by_cases hbB : inB G v u b
        · rw [hpagesAB a ha haA b hb hbB, Nat.mul_add]
        · simp [ind, hbB]
      · simp [ind, haA]
    rw [hsplit, sum_pairCommon sym, sum_pairCommon sym]
    congr 1
    apply sum_map_congr
    intro c hc
    by_cases hcC : inC G v u c
    · have h1 := (hC_deg c hc hcC).1
      rw [← h1]
      grind
    · simp [ind, hcC]
  -- lower bound for `Σ_{x ∈ D} α_x β_x`
  have hab2_lower : count L (inD G v u)
        * (count L (inA G v u) * count L (inA G v u))
      ≤ (L.map fun x => ind (inD G v u x)
            * degIn L G (inA G v u) x
            * degIn L G (inB G v u) x).sum
        + count L (inA G v u)
          * (count L (inD G v u) * count L (inA G v u)
            - cross L G (inA G v u) (inD G v u))
        + count L (inA G v u)
          * (count L (inD G v u) * count L (inA G v u)
            - cross L G (inB G v u) (inD G v u)) := by
    have hpoint : ∀ x ∈ L, ind (inD G v u x)
          * (count L (inA G v u) * count L (inA G v u))
        ≤ ind (inD G v u x) * degIn L G (inA G v u) x
            * degIn L G (inB G v u) x
          + count L (inA G v u)
            * (ind (inD G v u x)
              * (count L (inA G v u) - degIn L G (inA G v u) x))
          + count L (inA G v u)
            * (ind (inD G v u x)
              * (count L (inA G v u) - degIn L G (inB G v u) x)) := by
      intro x _
      by_cases hxD : inD G v u x
      · have hα : degIn L G (inA G v u) x ≤ count L (inA G v u) :=
          degIn_le_count x
        have hβ : degIn L G (inB G v u) x ≤ count L (inA G v u) := by
          have h1 : degIn L G (inB G v u) x ≤ count L (inB G v u) :=
            degIn_le_count x
          omega
        obtain ⟨i, hi⟩ : ∃ i, count L (inA G v u)
            = degIn L G (inA G v u) x + i :=
          ⟨count L (inA G v u) - degIn L G (inA G v u) x, by omega⟩
        obtain ⟨j, hj⟩ : ∃ j, count L (inA G v u)
            = degIn L G (inB G v u) x + j :=
          ⟨count L (inA G v u) - degIn L G (inB G v u) x, by omega⟩
        simp only [ind, hxD, ite_true, Nat.one_mul]
        rw [hi]
        have e1 : degIn L G (inA G v u) x + i
            - degIn L G (inA G v u) x = i := by omega
        have hαβ : degIn L G (inA G v u) x + i
            = degIn L G (inB G v u) x + j := by rw [← hi, ← hj]
        have e2 : degIn L G (inA G v u) x + i
            - degIn L G (inB G v u) x = j := by omega
        rw [e1, e2]
        have hkey : degIn L G (inA G v u) x * degIn L G (inB G v u) x
              + (degIn L G (inA G v u) x + i) * i
              + (degIn L G (inA G v u) x + i) * j
            = (degIn L G (inA G v u) x + i)
                * (degIn L G (inA G v u) x + i) + i * j := by
          have h1 : i * (degIn L G (inB G v u) x + j)
              = i * (degIn L G (inA G v u) x + i) := by rw [hαβ]
          grind
        omega
      · simp [ind, hxD]
    have hsum := sum_map_le hpoint
    rw [sum_map_add, sum_map_add] at hsum
    have hfactorL : (L.map fun x => ind (inD G v u x)
          * (count L (inA G v u) * count L (inA G v u))).sum
        = count L (inD G v u)
          * (count L (inA G v u) * count L (inA G v u)) :=
      sum_map_mul_right L _ _
    have hfactorA : (L.map fun x => count L (inA G v u)
          * (ind (inD G v u x)
            * (count L (inA G v u)
              - degIn L G (inA G v u) x))).sum
        = count L (inA G v u)
          * (count L (inD G v u) * count L (inA G v u)
            - cross L G (inA G v u) (inD G v u)) := by
      rw [← mul_sum_map]
      congr 1
      have hsum2 : (L.map fun x => ind (inD G v u x)
            * (count L (inA G v u) - degIn L G (inA G v u) x)).sum
          + cross L G (inD G v u) (inA G v u)
          = count L (inD G v u) * count L (inA G v u) := by
        show _ + (L.map fun x => ind (inD G v u x)
            * degIn L G (inA G v u) x).sum = _
        rw [← sum_map_add]
        have hcong : (L.map fun x => ind (inD G v u x)
              * (count L (inA G v u) - degIn L G (inA G v u) x)
              + ind (inD G v u x) * degIn L G (inA G v u) x).sum
            = (L.map fun x => ind (inD G v u x)
                * count L (inA G v u)).sum :=
          sum_map_congr (fun x _ => by
            by_cases hxD : inD G v u x
            · have hα : degIn L G (inA G v u) x
                  ≤ count L (inA G v u) := degIn_le_count x
              simp only [ind, hxD, ite_true, Nat.one_mul]
              omega
            · simp [ind, hxD])
        rw [hcong]
        exact sum_map_mul_right L _ _
      omega
    have hfactorB : (L.map fun x => count L (inA G v u)
          * (ind (inD G v u x)
            * (count L (inA G v u)
              - degIn L G (inB G v u) x))).sum
        = count L (inA G v u)
          * (count L (inD G v u) * count L (inA G v u)
            - cross L G (inB G v u) (inD G v u)) := by
      rw [← mul_sum_map]
      congr 1
      have hsum2 : (L.map fun x => ind (inD G v u x)
            * (count L (inA G v u) - degIn L G (inB G v u) x)).sum
          + cross L G (inD G v u) (inB G v u)
          = count L (inD G v u) * count L (inA G v u) := by
        show _ + (L.map fun x => ind (inD G v u x)
            * degIn L G (inB G v u) x).sum = _
        rw [← sum_map_add]
        have hcong : (L.map fun x => ind (inD G v u x)
              * (count L (inA G v u) - degIn L G (inB G v u) x)
              + ind (inD G v u x) * degIn L G (inB G v u) x).sum
            = (L.map fun x => ind (inD G v u x)
                * count L (inA G v u)).sum :=
          sum_map_congr (fun x _ => by
            by_cases hxD : inD G v u x
            · have hβ : degIn L G (inB G v u) x
                  ≤ count L (inA G v u) := by
                have h1 : degIn L G (inB G v u) x
                    ≤ count L (inB G v u) := degIn_le_count x
                omega
              simp only [ind, hxD, ite_true, Nat.one_mul]
              omega
            · simp [ind, hxD])
        rw [hcong]
        exact sum_map_mul_right L _ _
      omega
    rw [hfactorL, hfactorA, hfactorB] at hsum
    exact hsum
  -- numeric cases
  rcases hb with rfl | rfl
  · -- `bk = 4`, `λ = 7`, `r = 3`, `k = 3`
    have hlam : pages L G v u = 7 := by omega
    have hr : count L (inA G v u) = 3 := by omega
    have hk : count L (inD G v u) = 3 := by omega
    rw [hr] at hcover_sum hcover_eval hcrossAB_le hcrossA hcrossB
    rw [hr, hlam] at hcover_expand hcrossCC hcrossCD
    rw [hr, hk] at hab2_lower
    rw [hk] at hDsum
    have ht2_ge : 24 ≤ (L.map fun c => ind (inC G v u c)
        * (degIn L G (inA G v u) c
          * degIn L G (inA G v u) c)).sum := by omega
    have hw_or : cross L G (inA G v u) (inB G v u) = 8
        ∨ cross L G (inA G v u) (inB G v u) = 9 := by omega
    rcases hw_or with hw | hw
    ·
      -- `cross(A,B) = 8`: equality case of the cover, `αβ` and
      -- page-sum counts, killed at the unique missing pair
      have hDD : cross L G (inD G v u) (inD G v u) = 0 := by omega
      have hAD : cross L G (inA G v u) (inD G v u) = 7 := by omega
      have hBD : cross L G (inB G v u) (inD G v u) = 7 := by omega
      have hab2_ge : 15 ≤ (L.map fun x => ind (inD G v u x)
          * degIn L G (inA G v u) x
          * degIn L G (inB G v u) x).sum := by omega
      have hcountB3 : count L (inB G v u) = 3 := by omega
      have hpages_bound : ∀ a ∈ L, inA G v u a →
          ∀ b ∈ L, inB G v u b →
          pages L G a b ≤ 4 + 3 * ind (¬ G a b) := by
        intro a ha haA b hb hbB
        by_cases hab : G a b
        · rw [hpages a ha b hb hab]
          simp [ind, hab]
        · rw [hpagesAB a ha haA b hb hbB]
          have hpcC_le : pairCommon L G (inC G v u) a b ≤ 4 := by
            have h1 : pairCommon L G (inC G v u) a b
                ≤ degIn L G (inC G v u) a :=
              sum_map_le (fun z _ => by
                by_cases hzC : inC G v u z <;> by_cases hga : G a z <;>
                  by_cases hgb : G b z <;>
                  simp [ind, hzC, hga, hgb])
            rw [hA_degC a ha haA] at h1
            exact h1
          have hpcD_le : pairCommon L G (inD G v u) a b ≤ 3 := by
            have h1 : pairCommon L G (inD G v u) a b
                ≤ count L (inD G v u) :=
              sum_map_le (fun z _ => by
                by_cases hzD : inD G v u z <;> by_cases hga : G a z <;>
                  by_cases hgb : G b z <;>
                  simp [ind, hzD, hga, hgb])
            omega
          simp [ind, hab]
          omega
      have hbound_sum : (L.map fun a => ind (inA G v u a)
            * (L.map fun b => ind (inB G v u b)
                * (4 + 3 * ind (¬ G a b))).sum).sum = 39 := by
        have hinner : ∀ a ∈ L, inA G v u a →
            (L.map fun b => ind (inB G v u b)
                * (4 + 3 * ind (¬ G a b))).sum
              = 12 + 3 * (3 - degIn L G (inB G v u) a) := by
          intro a ha haA
          have hnot : (L.map fun b => ind (inB G v u b)
                * ind (¬ G a b)).sum
              + degIn L G (inB G v u) a = 3 := by
            show _ + (L.map fun b => ind (inB G v u b ∧ G a b)).sum
                = 3
            rw [← sum_map_add]
            have hcong : (L.map fun b => ind (inB G v u b)
                  * ind (¬ G a b)
                  + ind (inB G v u b ∧ G a b)).sum
                = (L.map fun b => ind (inB G v u b)).sum :=
              sum_map_congr (fun b _ => by
                by_cases hbB : inB G v u b <;> by_cases hgb : G a b <;>
                  simp [ind, hbB, hgb])
            rw [hcong]
            exact hcountB3
          have hdeg_le : degIn L G (inB G v u) a ≤ 3 := by
            have h1 : degIn L G (inB G v u) a
                ≤ count L (inB G v u) := degIn_le_count a
            omega
          have hsplit : (L.map fun b => ind (inB G v u b)
                * (4 + 3 * ind (¬ G a b))).sum
              = (L.map fun b => ind (inB G v u b) * 4).sum
                + 3 * (L.map fun b => ind (inB G v u b)
                    * ind (¬ G a b)).sum := by
            rw [mul_sum_map, ← sum_map_add]
            apply sum_map_congr
            intro b _
            grind
          rw [hsplit, sum_map_mul_right]
          show count L (inB G v u) * 4
              + 3 * (L.map fun b => ind (inB G v u b)
                  * ind (¬ G a b)).sum
              = 12 + 3 * (3 - degIn L G (inB G v u) a)
          omega
        have hcong : (L.map fun a => ind (inA G v u a)
              * (L.map fun b => ind (inB G v u b)
                  * (4 + 3 * ind (¬ G a b))).sum).sum
            = (L.map fun a => ind (inA G v u a)
                * (12 + 3 * (3 - degIn L G (inB G v u) a))).sum :=
          sum_map_congr (fun a ha => by
            by_cases haA : inA G v u a
            · rw [hinner a ha haA]
            · simp [ind, haA])
        rw [hcong]
        have hsum_id : (L.map fun a => ind (inA G v u a)
              * (12 + 3 * (3 - degIn L G (inB G v u) a))).sum
            + 3 * cross L G (inA G v u) (inB G v u) = 63 := by
          show _ + 3 * (L.map fun a => ind (inA G v u a)
              * degIn L G (inB G v u) a).sum = 63
          rw [mul_sum_map, ← sum_map_add]
          have hcong2 : (L.map fun a => ind (inA G v u a)
                * (12 + 3 * (3 - degIn L G (inB G v u) a))
                + 3 * (ind (inA G v u a)
                  * degIn L G (inB G v u) a)).sum
              = (L.map fun a => ind (inA G v u a) * 21).sum :=
            sum_map_congr (fun a _ => by
              by_cases haA : inA G v u a
              · have hdeg_le : degIn L G (inB G v u) a ≤ 3 := by
                  have h1 : degIn L G (inB G v u) a
                      ≤ count L (inB G v u) := degIn_le_count a
                  omega
                simp only [ind, haA, ite_true, Nat.one_mul]
                omega
              · simp [ind, haA])
          rw [hcong2, sum_map_mul_right]
          show count L (inA G v u) * 21 = 63
          omega
        omega
      have hpair_le : (L.map fun a => ind (inA G v u a)
            * (L.map fun b => ind (inB G v u b)
                * pages L G a b).sum).sum ≤ 39 := by
        have hle : (L.map fun a => ind (inA G v u a)
              * (L.map fun b => ind (inB G v u b)
                  * pages L G a b).sum).sum
            ≤ (L.map fun a => ind (inA G v u a)
                * (L.map fun b => ind (inB G v u b)
                    * (4 + 3 * ind (¬ G a b))).sum).sum :=
          sum_map_le (fun a ha => by
            by_cases haA : inA G v u a
            · apply Nat.mul_le_mul_left
              apply sum_map_le
              intro b hb
              by_cases hbB : inB G v u b
              · exact Nat.mul_le_mul_left _
                  (hpages_bound a ha haA b hb hbB)
              · simp [ind, hbB]
            · simp [ind, haA])
        omega
      have hpair_eq : (L.map fun a => ind (inA G v u a)
            * (L.map fun b => ind (inB G v u b)
                * pages L G a b).sum).sum = 39 := by omega
      have ht2_eq : (L.map fun c => ind (inC G v u c)
          * (degIn L G (inA G v u) c
            * degIn L G (inA G v u) c)).sum = 24 := by omega
      have hab2_eq : (L.map fun x => ind (inD G v u x)
          * degIn L G (inA G v u) x
          * degIn L G (inB G v u) x).sum = 15 := by omega
      -- the unique missing `A`--`B` pair
      obtain ⟨a0, ha0, ha0A, b0, hb0, hb0B, hab0⟩ :
          ∃ a ∈ L, inA G v u a ∧ ∃ b ∈ L, inB G v u b
            ∧ ¬ G a b := by
        by_cases hall : ∀ a ∈ L, inA G v u a →
            ∀ b ∈ L, inB G v u b → G a b
        · exfalso
          have hcross9 : cross L G (inA G v u) (inB G v u) = 9 := by
            have h1 : cross L G (inA G v u) (inB G v u)
                = count L (inA G v u) * 3 :=
              cross_eq_count_mul (fun a ha haA => by
                show (L.map fun b => ind (inB G v u b ∧ G a b)).sum
                    = 3
                have hcong : (L.map fun b => ind (inB G v u b
                      ∧ G a b)).sum
                    = (L.map fun b => ind (inB G v u b)).sum :=
                  sum_map_congr (fun b hb => by
                    by_cases hbB : inB G v u b
                    · simp [ind, hbB, hall a ha haA b hb hbB]
                    · simp [ind, hbB])
                rw [hcong]
                exact hcountB3)
            omega
          omega
        · refine Classical.byContradiction (fun hcon => ?_)
          apply hall
          intro a ha haA b hb hbB
          exact Classical.byContradiction
            (fun hab => hcon ⟨a, ha, haA, b, hb, hbB, hab⟩)
      have hpages_a0b0 : pages L G a0 b0 = 7 := by
        have houter_le : ∀ a ∈ L, ind (inA G v u a)
              * (L.map fun b => ind (inB G v u b)
                  * pages L G a b).sum
            ≤ ind (inA G v u a)
              * (L.map fun b => ind (inB G v u b)
                  * (4 + 3 * ind (¬ G a b))).sum := by
          intro a ha
          by_cases haA : inA G v u a
          · apply Nat.mul_le_mul_left
            apply sum_map_le
            intro b hb
            by_cases hbB : inB G v u b
            · exact Nat.mul_le_mul_left _
                (hpages_bound a ha haA b hb hbB)
            · simp [ind, hbB]
          · simp [ind, haA]
        have houter_eq := sum_eq_at_of_le_of_sum_eq hnd houter_le
          (by omega) ha0
        simp only [ind, ha0A, ite_true, Nat.one_mul] at houter_eq
        have hinner_le : ∀ b ∈ L, ind (inB G v u b) * pages L G a0 b
            ≤ ind (inB G v u b) * (4 + 3 * ind (¬ G a0 b)) := by
          intro b hb
          by_cases hbB : inB G v u b
          · exact Nat.mul_le_mul_left _
              (hpages_bound a0 ha0 ha0A b hb hbB)
          · simp [ind, hbB]
        have hinner_eq := sum_eq_at_of_le_of_sum_eq hnd hinner_le
          houter_eq hb0
        simp [ind, hb0B, hab0] at hinner_eq
        omega
      have hpcC_eq : pairCommon L G (inC G v u) a0 b0 = 4 := by
        have hdecomp := hpagesAB a0 ha0 ha0A b0 hb0 hb0B
        have hpcC_le : pairCommon L G (inC G v u) a0 b0 ≤ 4 := by
          have h1 : pairCommon L G (inC G v u) a0 b0
              ≤ degIn L G (inC G v u) a0 :=
            sum_map_le (fun z _ => by
              by_cases hzC : inC G v u z <;> by_cases hga : G a0 z <;>
                by_cases hgb : G b0 z <;>
                simp [ind, hzC, hga, hgb])
          rw [hA_degC a0 ha0 ha0A] at h1
          exact h1
        have hpcD_le : pairCommon L G (inD G v u) a0 b0 ≤ 3 := by
          have h1 : pairCommon L G (inD G v u) a0 b0
              ≤ count L (inD G v u) :=
            sum_map_le (fun z _ => by
              by_cases hzD : inD G v u z <;> by_cases hga : G a0 z <;>
                by_cases hgb : G b0 z <;>
                simp [ind, hzD, hga, hgb])
          omega
        omega
      have hpcD_eq : pairCommon L G (inD G v u) a0 b0 = 3 := by
        have hdecomp := hpagesAB a0 ha0 ha0A b0 hb0 hb0B
        omega
      have hadjD : ∀ x ∈ L, inD G v u x → G a0 x ∧ G b0 x := by
        intro x hx hxD
        have heq := sum_eq_at_of_le_of_sum_eq hnd
          (f := fun z => ind (inD G v u z ∧ G a0 z ∧ G b0 z))
          (g := fun z => ind (inD G v u z))
          (fun z _ => by
            by_cases hzD : inD G v u z <;> by_cases hga : G a0 z <;>
              by_cases hgb : G b0 z <;> simp [ind, hzD, hga, hgb])
          (by show pairCommon L G (inD G v u) a0 b0
                = count L (inD G v u); omega) hx
        simp [ind, hxD] at heq
        exact ⟨heq.1, heq.2⟩
      have hNc_eq : ∀ c ∈ L, inC G v u c → (G a0 c ↔ G b0 c) := by
        intro c hc hcC
        constructor
        · intro hga
          refine Classical.byContradiction (fun hgb => ?_)
          have hstrict := sum_le_strict_at hnd
            (f := fun z => ind (inC G v u z ∧ G a0 z ∧ G b0 z))
            (g := fun z => ind (inC G v u z ∧ G a0 z))
            (fun z _ => by
              by_cases hzC : inC G v u z <;> by_cases hga' : G a0 z <;>
                by_cases hgb' : G b0 z <;>
                simp [ind, hzC, hga', hgb'])
            hc (by
              have e1 : ind (inC G v u c ∧ G a0 c ∧ G b0 c) = 0 := by
                simp [ind, hgb]
              have e2 : ind (inC G v u c ∧ G a0 c) = 1 := by
                simp [ind, hcC, hga]
              omega)
          have hstrict : pairCommon L G (inC G v u) a0 b0 + 1
              ≤ degIn L G (inC G v u) a0 := hstrict
          rw [hA_degC a0 ha0 ha0A] at hstrict
          omega
        · intro hgb
          refine Classical.byContradiction (fun hga => ?_)
          have hstrict := sum_le_strict_at hnd
            (f := fun z => ind (inC G v u z ∧ G a0 z ∧ G b0 z))
            (g := fun z => ind (inC G v u z ∧ G b0 z))
            (fun z _ => by
              by_cases hzC : inC G v u z <;> by_cases hga' : G a0 z <;>
                by_cases hgb' : G b0 z <;>
                simp [ind, hzC, hga', hgb'])
            hc (by
              have e1 : ind (inC G v u c ∧ G a0 c ∧ G b0 c) = 0 := by
                simp [ind, hga]
              have e2 : ind (inC G v u c ∧ G b0 c) = 1 := by
                simp [ind, hcC, hgb]
              omega)
          have hstrict : pairCommon L G (inC G v u) a0 b0 + 1
              ≤ degIn L G (inC G v u) b0 := hstrict
          rw [hB_degC b0 hb0 hb0B] at hstrict
          omega
      have hdegB_a0 : degIn L G (inB G v u) a0 = 2 := by
        have hle2 : degIn L G (inB G v u) a0 ≤ 2 := by
          have hstrict := sum_le_strict_at hnd
            (f := fun z => ind (inB G v u z ∧ G a0 z))
            (g := fun z => ind (inB G v u z))
            (fun z _ => by
              by_cases hzB : inB G v u z <;> by_cases hga : G a0 z <;>
                simp [ind, hzB, hga])
            hb0 (by simp [ind, hb0B, hab0])
          have hstrict : degIn L G (inB G v u) a0 + 1
              ≤ count L (inB G v u) := hstrict
          omega
        have hge2 : 2 ≤ degIn L G (inB G v u) a0 := by
          by_cases hlt : 2 ≤ degIn L G (inB G v u) a0
          · exact hlt
          exfalso
          have hstrict := sum_add_le_at hnd
            (f := fun a => ind (inA G v u a)
              * degIn L G (inB G v u) a)
            (g := fun a => ind (inA G v u a) * 3) (k := 2)
            (fun a _ => by
              by_cases haA : inA G v u a
              · have h1 : degIn L G (inB G v u) a
                    ≤ count L (inB G v u) := degIn_le_count a
                simp only [ind, haA, ite_true, Nat.one_mul]
                omega
              · simp [ind, haA])
            ha0 (by simp [ind, ha0A]; omega)
          have hgsum : (L.map fun a => ind (inA G v u a) * 3).sum
              = 9 := by
            rw [sum_map_mul_right]
            show count L (inA G v u) * 3 = 9
            omega
          have hstrict : cross L G (inA G v u) (inB G v u) + 2
              ≤ (L.map fun a => ind (inA G v u a) * 3).sum
            := hstrict
          omega
        omega
      have hdegA_b0 : degIn L G (inA G v u) b0 = 2 := by
        have hle2 : degIn L G (inA G v u) b0 ≤ 2 := by
          have hstrict := sum_le_strict_at hnd
            (f := fun z => ind (inA G v u z ∧ G b0 z))
            (g := fun z => ind (inA G v u z))
            (fun z _ => by
              by_cases hzA : inA G v u z <;> by_cases hgb : G b0 z <;>
                simp [ind, hzA, hgb])
            ha0 (by
              have hna : ¬ G b0 a0 := fun h => hab0 (sym b0 a0 h)
              simp [ind, ha0A, hna])
          have hstrict : degIn L G (inA G v u) b0 + 1
              ≤ count L (inA G v u) := hstrict
          omega
        have hge2 : 2 ≤ degIn L G (inA G v u) b0 := by
          by_cases hlt : 2 ≤ degIn L G (inA G v u) b0
          · exact hlt
          exfalso
          have hstrict := sum_add_le_at hnd
            (f := fun b => ind (inB G v u b)
              * degIn L G (inA G v u) b)
            (g := fun b => ind (inB G v u b) * 3) (k := 2)
            (fun b _ => by
              by_cases hbB : inB G v u b
              · have h1 : degIn L G (inA G v u) b
                    ≤ count L (inA G v u) := degIn_le_count b
                simp only [ind, hbB, ite_true, Nat.one_mul]
                omega
              · simp [ind, hbB])
            hb0 (by simp [ind, hb0B]; omega)
          have hgsum : (L.map fun b => ind (inB G v u b) * 3).sum
              = 9 := by
            rw [sum_map_mul_right]
            show count L (inB G v u) * 3 = 9
            omega
          have hstrict : cross L G (inB G v u) (inA G v u) + 2
              ≤ (L.map fun b => ind (inB G v u b) * 3).sum
            := hstrict
          omega
        omega
      have hadjB : ∀ b ∈ L, inB G v u b → b ≠ b0 → G a0 b := by
        intro b hb hbB hbb0
        refine Classical.byContradiction (fun hgb => ?_)
        have hstrict := sum_add_two_le hnd
          (f := fun z => ind (inB G v u z ∧ G a0 z))
          (g := fun z => ind (inB G v u z))
          (fun z _ => by
            by_cases hzB : inB G v u z <;> by_cases hga : G a0 z <;>
              simp [ind, hzB, hga])
          hb0 hb (Ne.symm hbb0)
          (by simp [ind, hb0B, hab0])
          (by simp [ind, hbB, hgb])
        have hstrict : degIn L G (inB G v u) a0 + 2
            ≤ count L (inB G v u) := hstrict
        omega
      have hadjA : ∀ a ∈ L, inA G v u a → a ≠ a0 → G b0 a := by
        intro a ha haA haa0
        refine Classical.byContradiction (fun hga => ?_)
        have hstrict := sum_add_two_le hnd
          (f := fun z => ind (inA G v u z ∧ G b0 z))
          (g := fun z => ind (inA G v u z))
          (fun z _ => by
            by_cases hzA : inA G v u z <;> by_cases hgb : G b0 z <;>
              simp [ind, hzA, hgb])
          ha0 ha (Ne.symm haa0)
          (by
            have hna : ¬ G b0 a0 := fun h => hab0 (sym b0 a0 h)
            simp [ind, ha0A, hna])
          (by simp [ind, haA, hga])
        have hstrict : degIn L G (inA G v u) b0 + 2
            ≤ count L (inA G v u) := hstrict
        omega
      -- `α_x = β_x` for every `x ∈ D`
      have hD_indep : ∀ x ∈ L, inD G v u x →
          ∀ z ∈ L, inD G v u z → ¬ G x z := by
        intro x hx hxD z hz hzD hgz
        have hdeg_pos : 0 < degIn L G (inD G v u) x := by
          have h1 : ind (inD G v u z ∧ G x z)
              ≤ degIn L G (inD G v u) x :=
            le_sum_of_mem (f := fun z => ind (inD G v u z ∧ G x z)) hz
          simp [ind, hzD, hgz] at h1
          omega
        have hterm : ind (inD G v u x)
            * degIn L G (inD G v u) x
            ≤ cross L G (inD G v u) (inD G v u) :=
          le_sum_of_mem
            (f := fun z => ind (inD G v u z)
              * degIn L G (inD G v u) z) hx
        simp [ind, hxD] at hterm
        omega
      have hpages_a0x : ∀ x ∈ L, inD G v u x →
          pages L G a0 x = pairCommon L G (inB G v u) a0 x
            + pairCommon L G (inC G v u) a0 x := by
        intro x hx hxD
        rw [hpages_decomp a0 x]
        have hA0 : pairCommon L G (inA G v u) a0 x = 0 := by
          have h1 : pairCommon L G (inA G v u) a0 x
              = (L.map fun _ => 0).sum :=
            sum_map_congr (fun z hz => by
              by_cases h : inA G v u z ∧ G a0 z ∧ G x z
              · exfalso
                have hnone := (hhit u hu v hv a0 ha0 z hz
                  ha0A.1 h.1.1 h.2.1).2
                exact hnone ⟨huv, fun hh => ha0A.2 (sym a0 u hh),
                  fun hh => h.1.2 (sym z u hh)⟩
              · simp [ind, h])
          rw [h1, sum_map_zero]
        have hD0 : pairCommon L G (inD G v u) a0 x = 0 := by
          have h1 : pairCommon L G (inD G v u) a0 x
              = (L.map fun _ => 0).sum :=
            sum_map_congr (fun z hz => by
              by_cases h : inD G v u z ∧ G a0 z ∧ G x z
              · exfalso
                exact hD_indep x hx hxD z hz h.1 h.2.2
              · simp [ind, h])
          rw [h1, sum_map_zero]
        have hv0 : ind (G a0 v ∧ G x v) = 0 := by
          have hnx : ¬ G x v := fun hh => hxD.1 (sym x v hh)
          simp [ind, hnx]
        have hu0 : ind (G a0 u ∧ G x u) = 0 := by
          have hna : ¬ G a0 u := fun hh => ha0A.2 (sym a0 u hh)
          simp [ind, hna]
        rw [hA0, hD0, hv0, hu0]
        omega
      have hpages_b0x : ∀ x ∈ L, inD G v u x →
          pages L G b0 x = pairCommon L G (inA G v u) b0 x
            + pairCommon L G (inC G v u) b0 x := by
        intro x hx hxD
        rw [hpages_decomp b0 x]
        have hB0 : pairCommon L G (inB G v u) b0 x = 0 := by
          have h1 : pairCommon L G (inB G v u) b0 x
              = (L.map fun _ => 0).sum :=
            sum_map_congr (fun z hz => by
              by_cases h : inB G v u z ∧ G b0 z ∧ G x z
              · exfalso
                have hnone := (hhit v hv u hu b0 hb0 z hz
                  hb0B.2 h.1.2 h.2.1).2
                exact hnone ⟨fun hh => huv (sym u v hh),
                  fun hh => hb0B.1 (sym b0 v hh),
                  fun hh => h.1.1 (sym z v hh)⟩
              · simp [ind, h])
          rw [h1, sum_map_zero]
        have hD0 : pairCommon L G (inD G v u) b0 x = 0 := by
          have h1 : pairCommon L G (inD G v u) b0 x
              = (L.map fun _ => 0).sum :=
            sum_map_congr (fun z hz => by
              by_cases h : inD G v u z ∧ G b0 z ∧ G x z
              · exfalso
                exact hD_indep x hx hxD z hz h.1 h.2.2
              · simp [ind, h])
          rw [h1, sum_map_zero]
        have hv0 : ind (G b0 v ∧ G x v) = 0 := by
          have hnb : ¬ G b0 v := fun hh => hb0B.1 (sym b0 v hh)
          simp [ind, hnb]
        have hu0 : ind (G b0 u ∧ G x u) = 0 := by
          have hnx : ¬ G x u := fun hh => hxD.2.1 (sym x u hh)
          simp [ind, hnx]
        rw [hB0, hD0, hv0, hu0]
        omega
      have hαβ : ∀ x ∈ L, inD G v u x →
          degIn L G (inA G v u) x = degIn L G (inB G v u) x := by
        intro x hx hxD
        have hadj := hadjD x hx hxD
        have hpcB : pairCommon L G (inB G v u) a0 x + 1
            = degIn L G (inB G v u) x := by
          show (L.map fun z => ind (inB G v u z ∧ G a0 z ∧ G x z)).sum
              + 1 = (L.map fun z => ind (inB G v u z ∧ G x z)).sum
          have hpoint : ∀ z ∈ L, ind (inB G v u z ∧ G a0 z ∧ G x z)
              + ind (z = b0) = ind (inB G v u z ∧ G x z) := by
            intro z hz
            by_cases hzb0 : z = b0
            · rw [hzb0]
              simp [ind, hb0B, hab0, sym b0 x hadj.2]
            · by_cases hzB : inB G v u z
              · have hga : G a0 z := hadjB z hz hzB hzb0
                by_cases hgx : G x z <;>
                  simp [ind, hzB, hga, hgx, hzb0]
              · simp [ind, hzB, hzb0]
          have hsum := sum_map_congr hpoint
          rw [sum_map_add] at hsum
          have hone : (L.map fun z => ind (z = b0)).sum = 1 := by
            have h1 := sum_ind_eq_and hnd hb0 (fun _ => True)
            have hcong : (L.map fun z => ind (z = b0)).sum
                = (L.map fun z => ind (z = b0 ∧ True)).sum :=
              sum_map_congr (fun z _ => by
                by_cases hz : z = b0 <;> simp [ind, hz])
            rw [hcong, h1]
            simp [ind]
          omega
        have hpcA : pairCommon L G (inA G v u) b0 x + 1
            = degIn L G (inA G v u) x := by
          show (L.map fun z => ind (inA G v u z ∧ G b0 z ∧ G x z)).sum
              + 1 = (L.map fun z => ind (inA G v u z ∧ G x z)).sum
          have hpoint : ∀ z ∈ L, ind (inA G v u z ∧ G b0 z ∧ G x z)
              + ind (z = a0) = ind (inA G v u z ∧ G x z) := by
            intro z hz
            by_cases hza0 : z = a0
            · rw [hza0]
              have hna : ¬ G b0 a0 := fun h => hab0 (sym b0 a0 h)
              simp [ind, ha0A, hna, sym a0 x hadj.1]
            · by_cases hzA : inA G v u z
              · have hgb : G b0 z := hadjA z hz hzA hza0
                by_cases hgx : G x z <;>
                  simp [ind, hzA, hgb, hgx, hza0]
              · simp [ind, hzA, hza0]
          have hsum := sum_map_congr hpoint
          rw [sum_map_add] at hsum
          have hone : (L.map fun z => ind (z = a0)).sum = 1 := by
            have h1 := sum_ind_eq_and hnd ha0 (fun _ => True)
            have hcong : (L.map fun z => ind (z = a0)).sum
                = (L.map fun z => ind (z = a0 ∧ True)).sum :=
              sum_map_congr (fun z _ => by
                by_cases hz : z = a0 <;> simp [ind, hz])
            rw [hcong, h1]
            simp [ind]
          omega
        have hpcC : pairCommon L G (inC G v u) a0 x
            = pairCommon L G (inC G v u) b0 x :=
          sum_map_congr (fun z hz => by
            by_cases hzC : inC G v u z
            · have hiff := hNc_eq z hz hzC
              simp [ind, hzC, hiff]
            · simp [ind, hzC])
        have hp1 : pages L G a0 x = 4 :=
          hpages a0 ha0 x hx hadj.1
        have hp2 : pages L G b0 x = 4 :=
          hpages b0 hb0 x hx hadj.2
        have hd1 := hpages_a0x x hx hxD
        have hd2 := hpages_b0x x hx hxD
        omega
      -- but `Σ α_x² ≥ 17 > 15 = Σ α_x β_x`
      have hα2_ge : 17 ≤ (L.map fun x => ind (inD G v u x)
          * (degIn L G (inA G v u) x
            * degIn L G (inA G v u) x)).sum := by
        have hpoint : ∀ x ∈ L, ind (inD G v u x)
              * (degIn L G (inA G v u) x * degIn L G (inA G v u) x)
              + 6 * (ind (inD G v u x)
                * (3 - degIn L G (inA G v u) x))
            = 9 * ind (inD G v u x)
              + ind (inD G v u x)
                * ((3 - degIn L G (inA G v u) x)
                  * (3 - degIn L G (inA G v u) x)) := by
          intro x _
          by_cases hxD : inD G v u x
          · have hα_le : degIn L G (inA G v u) x ≤ 3 := by
              have h1 : degIn L G (inA G v u) x
                  ≤ count L (inA G v u) := degIn_le_count x
              omega
            obtain ⟨i, hi⟩ : ∃ i, 3 = degIn L G (inA G v u) x + i :=
              ⟨3 - degIn L G (inA G v u) x, by omega⟩
            simp only [ind, hxD, ite_true, Nat.one_mul]
            rw [hi]
            have e1 : degIn L G (inA G v u) x + i
                - degIn L G (inA G v u) x = i := by omega
            rw [e1]
            grind
          · simp [ind, hxD]
        have hsum := sum_map_congr hpoint
        rw [sum_map_add, sum_map_add, ← mul_sum_map,
          ← mul_sum_map] at hsum
        have hα_sum : (L.map fun x => ind (inD G v u x)
              * (3 - degIn L G (inA G v u) x)).sum = 2 := by
          have hsum2 : (L.map fun x => ind (inD G v u x)
                * (3 - degIn L G (inA G v u) x)).sum
              + cross L G (inD G v u) (inA G v u) = 9 := by
            show _ + (L.map fun x => ind (inD G v u x)
                * degIn L G (inA G v u) x).sum = 9
            rw [← sum_map_add]
            have hcong : (L.map fun x => ind (inD G v u x)
                  * (3 - degIn L G (inA G v u) x)
                  + ind (inD G v u x)
                    * degIn L G (inA G v u) x).sum
                = (L.map fun x => ind (inD G v u x) * 3).sum :=
              sum_map_congr (fun x _ => by
                by_cases hxD : inD G v u x
                · have hα_le : degIn L G (inA G v u) x ≤ 3 := by
                    have h1 : degIn L G (inA G v u) x
                        ≤ count L (inA G v u) := degIn_le_count x
                    omega
                  simp only [ind, hxD, ite_true, Nat.one_mul]
                  omega
                · simp [ind, hxD])
            rw [hcong, sum_map_mul_right]
            show count L (inD G v u) * 3 = 9
            omega
          omega
        have hsq_ge : (L.map fun x => ind (inD G v u x)
              * (3 - degIn L G (inA G v u) x)).sum
            ≤ (L.map fun x => ind (inD G v u x)
                * ((3 - degIn L G (inA G v u) x)
                  * (3 - degIn L G (inA G v u) x))).sum :=
          sum_map_le (fun x _ => by
            by_cases hxD : inD G v u x
            · simp only [ind, hxD, ite_true, Nat.one_mul]
              have h1 : 3 - degIn L G (inA G v u) x
                  ≤ (3 - degIn L G (inA G v u) x)
                    * (3 - degIn L G (inA G v u) x) := by
                cases h2 : 3 - degIn L G (inA G v u) x with
                | zero => simp
                | succ n =>
                  have : n + 1 ≤ (n + 1) * (n + 1) := by
                    have h3 : (n + 1) * 1 ≤ (n + 1) * (n + 1) :=
                      Nat.mul_le_mul_left _ (by omega)
                    omega
                  omega
              exact h1
            · simp [ind, hxD])
        have hcount_sum : (L.map fun x => ind (inD G v u x)).sum
            = 3 := by
          show count L (inD G v u) = 3
          omega
        omega
      have hαβ_eq : (L.map fun x => ind (inD G v u x)
            * degIn L G (inA G v u) x
            * degIn L G (inB G v u) x).sum
          = (L.map fun x => ind (inD G v u x)
              * (degIn L G (inA G v u) x
                * degIn L G (inA G v u) x)).sum :=
        sum_map_congr (fun x hx => by
          by_cases hxD : inD G v u x
          · rw [← hαβ x hx hxD]
            grind
          · simp [ind, hxD])
      omega
    · -- `cross(A,B) = 9`: a forced `D`-edge has at least
      -- five common neighbours, contradicting `pages = 4`
      have hDD : cross L G (inD G v u) (inD G v u) = 2 := by omega
      obtain ⟨x, hx, hxpos⟩ := exists_pos_of_sum_pos
        (f := fun z => ind (inD G v u z) * degIn L G (inD G v u) z)
        (by show 0 < cross L G (inD G v u) (inD G v u); omega)
      have hxD : inD G v u x := by
        by_cases h : inD G v u x
        · exact h
        · simp [ind, h] at hxpos
      have hdegDx_pos : 0 < degIn L G (inD G v u) x := by
        simp [ind, hxD] at hxpos
        omega
      obtain ⟨y, hy, hypos⟩ := exists_pos_of_sum_pos
        (f := fun z => ind (inD G v u z ∧ G x z)) hdegDx_pos
      have hyD : inD G v u y ∧ G x y := by
        by_cases h : inD G v u y ∧ G x y
        · exact h
        · simp [ind, h] at hypos
      have hxy : x ≠ y := fun h => irrefl x (h ▸ hyD.2)
      have hdegD_sum_le : degIn L G (inD G v u) x
          + degIn L G (inD G v u) y ≤ 2 := by
        have h1 := sum_ge_two_at hnd hx hy hxy
          (f := fun z => ind (inD G v u z)
            * degIn L G (inD G v u) z)
        simp only [ind, hxD, hyD.1, ite_true, Nat.one_mul] at h1
        have h2 : degIn L G (inD G v u) x + degIn L G (inD G v u) y
            ≤ cross L G (inD G v u) (inD G v u) := h1
        omega
      have hpages_xy : pages L G x y = 4 :=
        hpages x hx y hy hyD.2
      have hcommon_lower : ∀ (P : V → Prop) [DecidablePred P],
          count L P ≤ pairCommon L G P x y
            + (count L P - degIn L G P x)
            + (count L P - degIn L G P y) := by
        intro P _
        have hpoint : ∀ z ∈ L, ind (P z)
            ≤ ind (P z ∧ G x z ∧ G y z)
              + ind (P z ∧ ¬ G x z) + ind (P z ∧ ¬ G y z) := by
          intro z _
          by_cases hzP : P z <;> by_cases hxz : G x z <;>
            by_cases hyz : G y z <;> simp [ind, hzP, hxz, hyz]
        have hsum_le := sum_map_le hpoint
        rw [sum_map_add, sum_map_add] at hsum_le
        have hnotx : (L.map fun z => ind (P z ∧ ¬ G x z)).sum
            + degIn L G P x = count L P := by
          show _ + (L.map fun z => ind (P z ∧ G x z)).sum = _
          rw [← sum_map_add]
          have hcong : (L.map fun z => ind (P z ∧ ¬ G x z)
                + ind (P z ∧ G x z)).sum
              = (L.map fun z => ind (P z)).sum :=
            sum_map_congr (fun z _ => by
              by_cases hzP : P z <;> by_cases hxz : G x z <;>
                simp [ind, hzP, hxz])
          rw [hcong]
          rfl
        have hnoty : (L.map fun z => ind (P z ∧ ¬ G y z)).sum
            + degIn L G P y = count L P := by
          show _ + (L.map fun z => ind (P z ∧ G y z)).sum = _
          rw [← sum_map_add]
          have hcong : (L.map fun z => ind (P z ∧ ¬ G y z)
                + ind (P z ∧ G y z)).sum
              = (L.map fun z => ind (P z)).sum :=
            sum_map_congr (fun z _ => by
              by_cases hzP : P z <;> by_cases hyz : G y z <;>
                simp [ind, hzP, hyz])
          rw [hcong]
          rfl
        have hdegx_le : degIn L G P x ≤ count L P := degIn_le_count x
        have hdegy_le : degIn L G P y ≤ count L P := degIn_le_count y
        have hcount_sum : (L.map fun z => ind (P z)).sum
            = count L P := rfl
        have hpc : pairCommon L G P x y
            = (L.map fun z => ind (P z ∧ G x z ∧ G y z)).sum := rfl
        show count L P ≤ pairCommon L G P x y
            + (count L P - degIn L G P x)
            + (count L P - degIn L G P y)
        omega
      have hdegx : degIn L G (inA G v u) x
            + degIn L G (inB G v u) x
            + degIn L G (inC G v u) x
            + degIn L G (inD G v u) x = 10 := by
        have hdeg := deg_partition sym irrefl hnd hv hu hne huv x
        rw [hreg x hx] at hdeg
        have hgv : ind (G x v) = 0 := by
          have hnx : ¬ G x v := fun hh => hxD.1 (sym x v hh)
          simp [ind, hnx]
        have hgu : ind (G x u) = 0 := by
          have hnx : ¬ G x u := fun hh => hxD.2.1 (sym x u hh)
          simp [ind, hnx]
        rw [hgv, hgu] at hdeg
        omega
      have hdegy : degIn L G (inA G v u) y
            + degIn L G (inB G v u) y
            + degIn L G (inC G v u) y
            + degIn L G (inD G v u) y = 10 := by
        have hdeg := deg_partition sym irrefl hnd hv hu hne huv y
        rw [hreg y hy] at hdeg
        have hgv : ind (G y v) = 0 := by
          have hnx : ¬ G y v := fun hh => hyD.1.1 (sym y v hh)
          simp [ind, hnx]
        have hgu : ind (G y u) = 0 := by
          have hnx : ¬ G y u := fun hh => hyD.1.2.1 (sym y u hh)
          simp [ind, hnx]
        rw [hgv, hgu] at hdeg
        omega
      have hdecomp := hpages_decomp x y
      have hv0 : ind (G x v ∧ G y v) = 0 := by
        have hnx : ¬ G x v := fun hh => hxD.1 (sym x v hh)
        simp [ind, hnx]
      have hu0 : ind (G x u ∧ G y u) = 0 := by
        have hnx : ¬ G x u := fun hh => hxD.2.1 (sym x u hh)
        simp [ind, hnx]
      have hlowA := hcommon_lower (inA G v u)
      have hlowB := hcommon_lower (inB G v u)
      have hlowC := hcommon_lower (inC G v u)
      have hcountB3 : count L (inB G v u) = 3 := by omega
      have hcountC7 : count L (inC G v u) = 7 := by omega
      have hdegAx_le : degIn L G (inA G v u) x
          ≤ count L (inA G v u) := degIn_le_count x
      have hdegAy_le : degIn L G (inA G v u) y
          ≤ count L (inA G v u) := degIn_le_count y
      have hdegBx_le : degIn L G (inB G v u) x
          ≤ count L (inB G v u) := degIn_le_count x
      have hdegBy_le : degIn L G (inB G v u) y
          ≤ count L (inB G v u) := degIn_le_count y
      have hdegCx_le : degIn L G (inC G v u) x
          ≤ count L (inC G v u) := degIn_le_count x
      have hdegCy_le : degIn L G (inC G v u) y
          ≤ count L (inC G v u) := degIn_le_count y
      omega

  · -- `bk = 5`, `λ ∈ {8, 9}`
    have hlam : pages L G v u = 8 ∨ pages L G v u = 9 := by omega
    rcases hlam with hlam | hlam
    · have hr : count L (inA G v u) = 4 := by omega
      have hk : count L (inD G v u) = 3 := by omega
      rw [hr] at hcover_sum hcover_eval
      rw [hr, hlam] at hcover_expand hcrossCC
      have ht2_ge : 60 ≤ (L.map fun c => ind (inC G v u c)
          * (degIn L G (inA G v u) c
            * degIn L G (inA G v u) c)).sum := by omega
      have ht2_le : (L.map fun c => ind (inC G v u c)
          * (degIn L G (inA G v u) c
            * degIn L G (inA G v u) c)).sum ≤ 56 := by
        have hpoint : ∀ c ∈ L, ind (inC G v u c)
              * (degIn L G (inA G v u) c * degIn L G (inA G v u) c)
              + 8 * ind (inC G v u c)
            ≤ 6 * (ind (inC G v u c) * degIn L G (inA G v u) c) := by
          intro c hc
          by_cases hcC : inC G v u c
          · have ht_le : degIn L G (inA G v u) c ≤ 4 := by
              have h1 : degIn L G (inA G v u) c
                  ≤ count L (inA G v u) := degIn_le_count c
              omega
            have ht_ge : 2 ≤ degIn L G (inA G v u) c := by
              have h1 := (hC_deg c hc hcC).2.2
              have h2 : degIn L G (inD G v u) c
                  ≤ count L (inD G v u) := degIn_le_count c
              omega
            have ht : degIn L G (inA G v u) c = 2
                ∨ degIn L G (inA G v u) c = 3
                ∨ degIn L G (inA G v u) c = 4 := by omega
            rcases ht with ht | ht | ht <;> rw [ht] <;>
              simp [ind, hcC]
          · simp [ind, hcC]
        have hsum_le := sum_map_le hpoint
        rw [sum_map_add, ← mul_sum_map, ← mul_sum_map] at hsum_le
        rw [hr] at hsum_t
        have hcountC8 : count L (inC G v u) = 8 := by omega
        show (L.map fun c => ind (inC G v u c)
            * (degIn L G (inA G v u) c
              * degIn L G (inA G v u) c)).sum ≤ 56
        have hcount_sum : (L.map fun c => ind (inC G v u c)).sum
            = 8 := hcountC8
        omega
      omega
    · have hr : count L (inA G v u) = 3 := by omega
      have hk : count L (inD G v u) = 4 := by omega
      rw [hr] at hcover_sum hcover_eval hcrossAB_le hcrossA hcrossB
      rw [hr, hlam] at hcover_expand hcrossCC hcrossCD
      rw [hr, hk] at hab2_lower
      rw [hk] at hDsum
      have hw : cross L G (inA G v u) (inB G v u) = 9 := by omega
      have hAD : cross L G (inA G v u) (inD G v u) = 9 := by omega
      have hBD : cross L G (inB G v u) (inD G v u) = 9 := by omega
      have ht2_ge : 30 ≤ (L.map fun c => ind (inC G v u c)
          * (degIn L G (inA G v u) c
            * degIn L G (inA G v u) c)).sum := by omega
      have hab2_ge : 18 ≤ (L.map fun x => ind (inD G v u x)
          * degIn L G (inA G v u) x
          * degIn L G (inB G v u) x).sum := by omega
      have hall : ∀ a ∈ L, inA G v u a → ∀ b ∈ L, inB G v u b →
          G a b := by
        intro a ha haA b hb hbB
        by_cases hab : G a b
        · exact hab
        · exfalso
          have hdeg_le : degIn L G (inB G v u) a ≤ 2 := by
            have hstrict := sum_le_strict_at hnd
              (f := fun z => ind (inB G v u z ∧ G a z))
              (g := fun z => ind (inB G v u z))
              (fun z _ => by
                by_cases hzB : inB G v u z <;> by_cases hgz : G a z <;>
                  simp [ind, hzB, hgz])
              hb (by simp [ind, hbB, hab])
            have hcountB3 : count L (inB G v u) = 3 := by omega
            show (L.map fun z => ind (inB G v u z ∧ G a z)).sum ≤ 2
            have hgsum : (L.map fun z => ind (inB G v u z)).sum
                = 3 := hcountB3
            omega
          have hcross_le : cross L G (inA G v u) (inB G v u) ≤ 8 := by
            have hstrict := sum_le_strict_at hnd
              (f := fun a' => ind (inA G v u a')
                * degIn L G (inB G v u) a')
              (g := fun a' => ind (inA G v u a') * 3)
              (fun a' _ => by
                by_cases ha'A : inA G v u a'
                · have h1 : degIn L G (inB G v u) a'
                      ≤ count L (inB G v u) := degIn_le_count a'
                  have hcountB3 : count L (inB G v u) = 3 := by omega
                  simp only [ind, ha'A, ite_true, Nat.one_mul]
                  omega
                · simp [ind, ha'A])
              ha (by simp [ind, haA]; omega)
            have hgsum : (L.map fun a' => ind (inA G v u a') * 3).sum
                = 9 := by
              rw [sum_map_mul_right]
              show count L (inA G v u) * 3 = 9
              omega
            show (L.map fun a' => ind (inA G v u a')
                * degIn L G (inB G v u) a').sum ≤ 8
            omega
          omega
      have hpair_eq : (L.map fun a => ind (inA G v u a)
            * (L.map fun b => ind (inB G v u b)
                * pages L G a b).sum).sum = 45 := by
        have hinner : ∀ a ∈ L, inA G v u a →
            (L.map fun b => ind (inB G v u b) * pages L G a b).sum
              = 15 := by
          intro a ha haA
          have hcong : (L.map fun b => ind (inB G v u b)
                * pages L G a b).sum
              = (L.map fun b => ind (inB G v u b) * 5).sum :=
            sum_map_congr (fun b hb => by
              by_cases hbB : inB G v u b
              · rw [hpages a ha b hb (hall a ha haA b hb hbB)]
              · simp [ind, hbB])
          rw [hcong, sum_map_mul_right]
          show count L (inB G v u) * 5 = 15
          omega
        have hcong : (L.map fun a => ind (inA G v u a)
              * (L.map fun b => ind (inB G v u b)
                  * pages L G a b).sum).sum
            = (L.map fun a => ind (inA G v u a) * 15).sum :=
          sum_map_congr (fun a ha => by
            by_cases haA : inA G v u a
            · rw [hinner a ha haA]
            · simp [ind, haA])
        rw [hcong, sum_map_mul_right]
        show count L (inA G v u) * 15 = 45
        omega
      omega


/-- **`a = 2` intermediate exclusion (`bk ≥ 4`).**  For a
non-edge `vu` in an Edwards-equality graph with `d = 2·bk + 2`,
`n = 3·bk + 6` and `bk ≥ 4`, the common-neighbour count
`λ = pages v u` satisfies `λ ≤ bk + 2` or `2·bk ≤ λ`.
Combines `a2_intermediate_excluded` (`bk ≥ 6`, `D`-degree count)
with `a2_intermediate_excluded_small` (`bk ∈ {4, 5}`,
`C`-cover inequality). -/
theorem a2_intermediate_excluded_of_ge_four
    (sym : ∀ x y : V, G x y → G y x)
    (irrefl : ∀ x : V, ¬ G x x) (hnd : L.Nodup)
    (hreg : ∀ x ∈ L, deg L G x = d)
    (hpages : ∀ x ∈ L, ∀ y ∈ L, G x y → pages L G x y = bk)
    (hhit : ∀ w ∈ L, ∀ x ∈ L, ∀ y ∈ L, ∀ z ∈ L,
      G x y → G x z → G y z →
      ¬ (G x w ∧ G y w ∧ G z w) ∧ ¬ (¬ G x w ∧ ¬ G y w ∧ ¬ G z w))
    (hd : d = 2 * bk + 2) (hn : L.length = 3 * bk + 6) (hb : 4 ≤ bk)
    (hv : v ∈ L) (hu : u ∈ L) (hne : v ≠ u) (huv : ¬ G v u) :
    pages L G v u ≤ bk + 2 ∨ 2 * bk ≤ pages L G v u := by
  by_cases hb6 : 6 ≤ bk
  · exact a2_intermediate_excluded sym irrefl hnd hreg hpages hhit
      hd hn hb6 hv hu hne huv
  · have hb45 : bk = 4 ∨ bk = 5 := by omega
    exact a2_intermediate_excluded_small sym irrefl hnd hreg hpages
      hhit hd hn hb45 hv hu hne huv

/-- **`a = 2` dichotomy (`bk ≥ 4`).**  For a non-edge `vu` in an
Edwards-equality graph with `d = 2·bk + 2`, `n = 3·bk + 6`, the
common-neighbour count is exactly `bk + 1` or `2·bk` — the
residual values `bk + 2`, `2bk + 1`, `2bk + 2` never occur — and
the local distribution over `R_v` is exactly two vertices at
`bk + 1` and `bk + 1` vertices at `2bk`, as in `H_{bk+2,1}`. -/
theorem a2_lambda_dichotomy (sym : ∀ x y : V, G x y → G y x)
    (irrefl : ∀ x : V, ¬ G x x) (hnd : L.Nodup)
    (hreg : ∀ x ∈ L, deg L G x = d)
    (hpages : ∀ x ∈ L, ∀ y ∈ L, G x y → pages L G x y = bk)
    (hhit : ∀ w ∈ L, ∀ x ∈ L, ∀ y ∈ L, ∀ z ∈ L,
      G x y → G x z → G y z →
      ¬ (G x w ∧ G y w ∧ G z w) ∧ ¬ (¬ G x w ∧ ¬ G y w ∧ ¬ G z w))
    (hd : d = 2 * bk + 2) (hn : L.length = 3 * bk + 6) (hb : 4 ≤ bk)
    (hv : v ∈ L) (hu : u ∈ L) (hne : v ≠ u) (huv : ¬ G v u) :
    (pages L G v u = bk + 1 ∨ pages L G v u = 2 * bk)
      ∧ count L (inLow L G bk v) = 2
      ∧ count L (inHigh L G bk v) = bk + 1 := by
  have hbpos : 0 < bk := by omega
  -- degree partition at the single vertex `v`
  have deg_part_v : ∀ x : V, deg L G x
      = degIn L G (inN G v) x + degIn L G (inRv G v) x
        + ind (G x v) := by
    intro x
    have hpoint : deg L G x
        = (L.map fun y => ind (inN G v y ∧ G x y)
            + ind (inRv G v y ∧ G x y) + ind (y = v ∧ G x y)).sum :=
      sum_map_congr (fun y _ => by
        by_cases hyv : y = v
        · simp [ind, inN, inRv, hyv, irrefl v]
        · by_cases hvy : G v y <;> by_cases hxy : G x y <;>
            simp [ind, inN, inRv, hvy, hxy, hyv])
    rw [hpoint, sum_map_add, sum_map_add, sum_ind_eq_and hnd hv]
    rfl
  have degInN_eq : ∀ x : V, degIn L G (inN G v) x = pages L G v x :=
    fun x => rfl
  have hcountN : count L (inN G v) = d := by
    have h1 : count L (inN G v) = deg L G v := rfl
    rw [h1, hreg v hv]
  have hcountR : count L (inRv G v) = bk + 3 := by
    have hpart : count L (fun x => x ≠ v)
        = count L (inN G v) + count L (inRv G v) :=
      count_add_of_ind (fun x _ => by
        by_cases hxv : x = v
        · simp [ind, inN, inRv, hxv, irrefl v]
        · by_cases hxv2 : G v x <;> simp [ind, inN, inRv, hxv, hxv2])
    have hsum : count L (fun x => x ≠ v) + 1 = L.length :=
      sum_ind_ne hnd hv
    omega
  -- class degrees
  have hdegR_of_N : ∀ x ∈ L, inN G v x → degIn L G (inRv G v) x = bk + 1 := by
    intro x hx hxN
    have h1 := deg_part_v x
    rw [hreg x hx, degInN_eq x, hpages v hv x hx hxN] at h1
    have h2 : ind (G x v) = 1 := by simp [ind, sym v x hxN]
    rw [h2] at h1
    omega
  have hdegR_add_pages : ∀ x ∈ L, inRv G v x →
      degIn L G (inRv G v) x + pages L G v x = d := by
    intro x hx hxR
    have h1 := deg_part_v x
    rw [hreg x hx, degInN_eq x] at h1
    have h2 : ind (G x v) = 0 := by
      have hnx : ¬ G x v := fun hh => hxR.1 (sym x v hh)
      simp [ind, hnx]
    rw [h2] at h1
    omega
  -- the lambda sum over `R_v` and the `R_v`--`R_v` cross count
  have hcrossRN : cross L G (inRv G v) (inN G v) = (2 * bk + 2) * (bk + 1) := by
    have h1 : cross L G (inRv G v) (inN G v)
        = cross L G (inN G v) (inRv G v) := cross_swap sym
    have h2 : cross L G (inN G v) (inRv G v)
        = count L (inN G v) * (bk + 1) := cross_eq_count_mul hdegR_of_N
    rw [h1, h2, hcountN, hd]
  have hcrossRR : cross L G (inRv G v) (inRv G v) = 4 * bk + 4 := by
    have h1 : cross L G (inRv G v) (inRv G v)
          + cross L G (inRv G v) (inN G v)
        = count L (inRv G v) * d :=
      cross_add_eq_count_mul (fun x hx hxR => by
        rw [degInN_eq x]
        exact hdegR_add_pages x hx hxR)
    rw [hcrossRN, hcountR, hd] at h1
    have hprod : (bk + 3) * (2 * bk + 2)
        = (2 * bk + 2) * (bk + 1) + (4 * bk + 4) := by grind
    omega
  -- low/high partition of `R_v`
  have hpart_ind : ∀ x ∈ L, ind (inRv G v x)
      = ind (inLow L G bk v x) + ind (inHigh L G bk v x) := by
    intro x hx
    by_cases hxR : inRv G v x
    · have hcases := a2_intermediate_excluded_of_ge_four sym irrefl hnd hreg
        hpages hhit hd hn hb hv hx (fun h => hxR.2 h.symm) hxR.1
      rcases hcases with hlow | hhigh
      · have hL : inLow L G bk v x := ⟨hxR, hlow⟩
        have hH : ¬ inHigh L G bk v x := by
          intro h2
          have h3 : 2 * bk ≤ pages L G v x := h2.2
          omega
        simp [ind, hxR, hL, hH]
      · have hH : inHigh L G bk v x := ⟨hxR, hhigh⟩
        by_cases hL : inLow L G bk v x
        · exfalso
          have h2 := hL.2
          omega
        · simp [ind, hxR, hL, hH]
    · have hL : ¬ inLow L G bk v x := fun h => hxR h.1
      have hH : ¬ inHigh L G bk v x := fun h => hxR h.1
      simp [ind, hxR, hL, hH]
  have hcountLH : count L (inLow L G bk v) + count L (inHigh L G bk v)
      = bk + 3 := by
    have h1 := count_add_of_ind (P := inRv G v)
      (Q := inLow L G bk v) (S := inHigh L G bk v) hpart_ind
    omega
  -- low vertices: degree in `R_v` at least `bk`, lambda at least `bk + 1`
  have hlow_degR : ∀ x ∈ L, inLow L G bk v x →
      bk ≤ degIn L G (inRv G v) x := by
    intro x hx hxL
    have h1 := hdegR_add_pages x hx hxL.1
    have h2 : pages L G v x ≤ bk + 2 := hxL.2
    omega
  have hlow_pages : ∀ x ∈ L, inLow L G bk v x →
      bk + 1 ≤ pages L G v x := by
    intro x hx hxL
    exact (a2_nonedge_lambda_bounds sym irrefl hnd hreg hpages hhit
      hd hn hbpos hv hx (fun h => hxL.1.2 h.symm) hxL.1.1).1
  -- low set is independent in `R_v`
  have hdegInLow_zero : ∀ x ∈ L, inLow L G bk v x →
      degIn L G (inLow L G bk v) x = 0 := by
    intro x hx hxL
    have h1 : degIn L G (inLow L G bk v) x = (L.map fun _ => 0).sum :=
      sum_map_congr (fun y hy => by
        by_cases h : inLow L G bk v y ∧ G x y
        · exfalso
          -- adjacent lows have disjoint `R_v`-neighbourhoods
          have hdisj : degIn L G (inRv G v) x + degIn L G (inRv G v) y
              ≤ count L (inRv G v) := by
            calc degIn L G (inRv G v) x + degIn L G (inRv G v) y
                = (L.map fun z => ind (inRv G v z ∧ G x z)
                    + ind (inRv G v z ∧ G y z)).sum := by
                  rw [sum_map_add]; rfl
              _ ≤ (L.map fun z => ind (inRv G v z)).sum :=
                  sum_map_le (fun z hz => by
                    by_cases hzR : inRv G v z <;>
                      by_cases hxz : G x z <;>
                      by_cases hyz : G y z <;>
                      first
                        | (exfalso
                           exact (hhit v hv x hx y hy z hz
                             h.2 hxz hyz).2
                             ⟨fun hh => hxL.1.1 (sym x v hh),
                              fun hh => h.1.1.1 (sym y v hh),
                              fun hh => hzR.1 (sym z v hh)⟩)
                        | simp [ind, hzR, hxz, hyz])
              _ = count L (inRv G v) := rfl
          have hdx := hlow_degR x hx hxL
          have hdy := hlow_degR y hy h.1
          omega
        · simp [ind, h])
    rw [h1, sum_map_zero]
  -- cross(low, R_v) ≤ cross(high, R_v), hence `s ≤ 2`
  have hcrossLowR_le : cross L G (inLow L G bk v) (inRv G v)
      ≤ cross L G (inHigh L G bk v) (inRv G v) := by
    calc cross L G (inLow L G bk v) (inRv G v)
        = cross L G (inLow L G bk v) (inHigh L G bk v) :=
          cross_eq_of_degIn_eq (fun x hx hxL => by
            rw [degIn_add_target_of_ind hpart_ind x,
              hdegInLow_zero x hx hxL, Nat.zero_add])
      _ = cross L G (inHigh L G bk v) (inLow L G bk v) :=
          cross_swap sym
      _ ≤ cross L G (inHigh L G bk v) (inRv G v) :=
          cross_le_of_degIn_le (fun x _ _ =>
            degIn_le_of_subset (fun y _ hyL => hyL.1) x)
  have hcrossLowR_bound : cross L G (inLow L G bk v) (inRv G v)
      ≤ 2 * bk + 2 := by
    have h1 : cross L G (inRv G v) (inRv G v)
        = cross L G (inLow L G bk v) (inRv G v)
          + cross L G (inHigh L G bk v) (inRv G v) :=
      cross_add_source_of_ind hpart_ind
    omega
  have hs_le_two : count L (inLow L G bk v) ≤ 2 := by
    have h1 : count L (inLow L G bk v) * bk
        ≤ cross L G (inLow L G bk v) (inRv G v) :=
      cross_ge_count_mul hlow_degR
    by_cases hcon : count L (inLow L G bk v) ≤ 2
    · exact hcon
    · exfalso
      have h3 : 3 * bk ≤ count L (inLow L G bk v) * bk :=
        Nat.mul_le_mul_right bk (by omega)
      omega
  -- lambda-sum lower bounds, hence `s ≥ 2`
  have hcrossLowN_ge : count L (inLow L G bk v) * (bk + 1)
      ≤ cross L G (inLow L G bk v) (inN G v) :=
    cross_ge_count_mul (fun x hx hxL => by
      rw [degInN_eq x]; exact hlow_pages x hx hxL)
  have hcrossHighN_ge : count L (inHigh L G bk v) * (2 * bk)
      ≤ cross L G (inHigh L G bk v) (inN G v) :=
    cross_ge_count_mul (fun x _ hxH => by
      rw [degInN_eq x]; exact hxH.2)
  have hcrossRN_split : cross L G (inRv G v) (inN G v)
      = cross L G (inLow L G bk v) (inN G v)
        + cross L G (inHigh L G bk v) (inN G v) :=
    cross_add_source_of_ind hpart_ind
  have hs_eq_two : count L (inLow L G bk v) = 2 := by
    have hprod0 : (2 * bk + 2) * (bk + 1) < (bk + 3) * (2 * bk) := by
      obtain ⟨i, rfl⟩ : ∃ i, bk = 4 + i := ⟨bk - 4, by omega⟩
      grind
    have hprod1 : (2 * bk + 2) * (bk + 1)
        < (bk + 1) + (bk + 2) * (2 * bk) := by
      obtain ⟨i, rfl⟩ : ∃ i, bk = 4 + i := ⟨bk - 4, by omega⟩
      grind
    by_cases hs0 : count L (inLow L G bk v) = 0
    · have ht : count L (inHigh L G bk v) = bk + 3 := by omega
      rw [hs0] at hcrossLowN_ge
      rw [ht] at hcrossHighN_ge
      simp at hcrossLowN_ge
      omega
    · by_cases hs1 : count L (inLow L G bk v) = 1
      · have ht : count L (inHigh L G bk v) = bk + 2 := by omega
        rw [hs1] at hcrossLowN_ge
        rw [ht] at hcrossHighN_ge
        simp at hcrossLowN_ge
        omega
      · omega
  have ht_eq : count L (inHigh L G bk v) = bk + 1 := by omega
  -- tightness: the distinguished vertex `u`
  have huR : inRv G v u := ⟨huv, Ne.symm hne⟩
  have hprod_tight : 2 * (bk + 1) + (bk + 1) * (2 * bk)
      = (2 * bk + 2) * (bk + 1) := by grind
  have hcases := a2_intermediate_excluded_of_ge_four sym irrefl hnd hreg
    hpages hhit hd hn hb hv hu hne huv
  refine ⟨?_, hs_eq_two, ht_eq⟩
  rcases hcases with hlow | hhigh
  · left
    have huL : inLow L G bk v u := ⟨huR, hlow⟩
    have hge := hlow_pages u hu huL
    by_cases hgoal : pages L G v u = bk + 1
    · exact hgoal
    · exfalso
      have hne2 := hgoal
      have hgt : (bk + 1) + 1 ≤ degIn L G (inN G v) u := by
        rw [degInN_eq u]; omega
      have hdist := cross_ge_distinguished hnd
        (P := inLow L G bk v) (Q := inN G v) (t := bk + 1)
        (fun x hx hxL => by rw [degInN_eq x]; exact hlow_pages x hx hxL)
        hu huL hgt
      rw [hs_eq_two] at hdist
      rw [ht_eq] at hcrossHighN_ge
      omega
  · right
    have huH : inHigh L G bk v u := ⟨huR, hhigh⟩
    by_cases hgoal : pages L G v u = 2 * bk
    · exact hgoal
    · exfalso
      have hne2 := hgoal
      have hgt : 2 * bk + 1 ≤ degIn L G (inN G v) u := by
        rw [degInN_eq u]; omega
      have hdist := cross_ge_distinguished hnd
        (P := inHigh L G bk v) (Q := inN G v) (t := 2 * bk)
        (fun x _ hxH => by rw [degInN_eq x]; exact hxH.2)
        hu huH hgt
      rw [ht_eq] at hdist
      rw [hs_eq_two] at hcrossLowN_ge
      omega

/-! ## The near-twin value `λ = 2bk + 1` never occurs (`bk ≥ 2`)

For a non-edge `vu` with `λ = pages v u = 2bk + 1` the partition
sizes are `r = |A| = |B| = 1`, `k = |D| = bk + 1`.  Write
`A = {a}`, `B = {b}`.  The common neighbours of `a` and `u` are
exactly `N_C(a)` (size `bk`) plus `b` if `ab` is an edge, so
`pages a u = bk + ind (G a b)`; the lower bound `bk + 1 ≤ pages a u`
(`a2_nonedge_lambda_bounds`, `a` non-adjacent to `u`) forces the
edge `ab`.  But then `pages a b ≥ 2bk - 1`: every `c ∈ N_C(a)` is
adjacent to `b` too, because `deg_A(c) = deg_B(c)` and `A, B` are
singletons (`bk` common neighbours in `C`), and `a, b` each have
exactly `bk` neighbours in the `(bk + 1)`-set `D`, hence at least
`bk - 1` common neighbours in `D`.  For `bk ≥ 2` this exceeds
`pages a b = bk`, a contradiction.  In particular `λ = 5` does not
occur at `bk = 2` and `λ = 7` does not occur at `bk = 3`.
Residual wall: `bk = 1, λ ∈ {3, 4}`; `bk = 2, λ = 6`;
`bk = 3, λ ∈ {5, 8}` (all excluded computationally, see README;
not yet in Lean), plus row/column assembly and growth OPEN. -/

/-- **`a = 2` near-twin exclusion (`bk ≥ 2`).**  For a non-edge
`vu` in an Edwards-equality graph with `d = 2·bk + 2`,
`n = 3·bk + 6` and `bk ≥ 2`, `pages v u ≠ 2·bk + 1`. -/
theorem a2_lambda_ne_two_bk_add_one
    (sym : ∀ x y : V, G x y → G y x)
    (irrefl : ∀ x : V, ¬ G x x) (hnd : L.Nodup)
    (hreg : ∀ x ∈ L, deg L G x = d)
    (hpages : ∀ x ∈ L, ∀ y ∈ L, G x y → pages L G x y = bk)
    (hhit : ∀ w ∈ L, ∀ x ∈ L, ∀ y ∈ L, ∀ z ∈ L,
      G x y → G x z → G y z →
      ¬ (G x w ∧ G y w ∧ G z w) ∧ ¬ (¬ G x w ∧ ¬ G y w ∧ ¬ G z w))
    (hd : d = 2 * bk + 2) (hn : L.length = 3 * bk + 6) (hb : 2 ≤ bk)
    (hv : v ∈ L) (hu : u ∈ L) (hne : v ≠ u) (huv : ¬ G v u) :
    pages L G v u ≠ 2 * bk + 1 := by
  intro hlam
  have hbpos : 0 < bk := by omega
  -- class sizes: r = 1, k = bk + 1
  have hcountC : count L (inC G v u) = pages L G v u := rfl
  have hAcount : count L (inA G v u) + pages L G v u = d := by
    have h := countA_add_countC (L := L) (G := G) (v := v) (u := u)
    rw [hcountC, hreg v hv] at h
    exact h
  have hBcount : count L (inB G v u) + pages L G v u = d := by
    have h := countB_add_countC (L := L) (G := G) (v := v) (u := u)
    rw [hcountC, hreg u hu] at h
    exact h
  have hpart := count_partition sym irrefl hnd hv hu hne huv
  rw [hcountC, hn] at hpart
  have hrA : count L (inA G v u) = 1 := by omega
  have hrB : count L (inB G v u) = 1 := by omega
  have hkD : count L (inD G v u) = bk + 1 := by omega
  -- sole elements of A and B, with uniqueness
  obtain ⟨a, ha, haA⟩ : ∃ a ∈ L, inA G v u a := by
    have hpos : 0 < (L.map fun x => ind (inA G v u x)).sum := by
      show 0 < count L (inA G v u); omega
    obtain ⟨a, ha, hposa⟩ := exists_pos_of_sum_pos hpos
    refine ⟨a, ha, ?_⟩
    by_cases hna : inA G v u a
    · exact hna
    · simp [ind, hna] at hposa
  obtain ⟨b, hbmem, hbB⟩ : ∃ b ∈ L, inB G v u b := by
    have hpos : 0 < (L.map fun x => ind (inB G v u x)).sum := by
      show 0 < count L (inB G v u); omega
    obtain ⟨b, hbmem, hposb⟩ := exists_pos_of_sum_pos hpos
    refine ⟨b, hbmem, ?_⟩
    by_cases hnb : inB G v u b
    · exact hnb
    · simp [ind, hnb] at hposb
  have _huniqA : ∀ z ∈ L, inA G v u z → z = a := by
    intro z hz hzA
    by_cases hza : z = a
    · exact hza
    have hsum := sum_ge_two_at hnd hz ha hza
      (f := fun x => ind (inA G v u x))
    simp [ind, hzA, haA] at hsum
    have hsum' : (1 : Nat) + 1 ≤ count L (inA G v u) := hsum
    omega
  have huniqB : ∀ z ∈ L, inB G v u z → z = b := by
    intro z hz hzB
    by_cases hzb : z = b
    · exact hzb
    have hsum := sum_ge_two_at hnd hz hbmem hzb
      (f := fun x => ind (inB G v u x))
    simp [ind, hzB, hbB] at hsum
    have hsum' : (1 : Nat) + 1 ≤ count L (inB G v u) := hsum
    omega
  -- per-vertex class degrees (as in the small-cases proof)
  have hA_degC : degIn L G (inC G v u) a = bk := by
    have h1 : pages L G v a = bk := hpages v hv a ha haA.1
    rw [pages_partition_v (u := u) a,
      degInA_self_zero sym hhit hv hu huv ha haA] at h1
    omega
  have hB_degC : degIn L G (inC G v u) b = bk := by
    have h1 : pages L G u b = bk := hpages u hu b hbmem hbB.2
    rw [pages_partition_u (v := v) b,
      degInB_self_zero sym hhit hv hu huv hbmem hbB] at h1
    omega
  have hC_degAB : ∀ c ∈ L, inC G v u c →
      degIn L G (inA G v u) c = degIn L G (inB G v u) c := by
    intro c hc hcC
    have hpv : pages L G v c = bk := hpages v hv c hc hcC.1
    rw [pages_partition_v (u := u) c] at hpv
    have hpu : pages L G u c = bk := hpages u hu c hc hcC.2
    rw [pages_partition_u (v := v) c] at hpu
    omega
  -- `pages a u = bk + ind (G a b)`, hence `ab` is an edge
  have hpages_au : pages L G a u = bk + ind (G a b) := by
    have hpoint : ∀ z ∈ L, ind (G a z ∧ G u z)
        = ind (inC G v u z ∧ G a z) + ind (z = b ∧ G a b) := by
      intro z hz
      by_cases hzb : z = b
      · rw [hzb]
        have hnbC : ¬ inC G v u b := fun h => hbB.1 h.1
        simp [ind, hnbC, hbB.2]
      · by_cases hvz : G v z <;> by_cases huz : G u z <;>
          by_cases haz : G a z <;>
          simp [ind, inC, hvz, huz, haz, hzb]
        · -- `z ∈ B`, `z ≠ b`: impossible by uniqueness
          exfalso
          exact hzb (huniqB z hz ⟨hvz, huz⟩)
    show (L.map fun z => ind (G a z ∧ G u z)).sum = _
    rw [sum_map_congr hpoint, sum_map_add, sum_ind_eq_and hnd hbmem]
    show degIn L G (inC G v u) a + ind (G a b) = bk + ind (G a b)
    rw [hA_degC]
  have hau : ¬ G a u := fun h => haA.2 (sym a u h)
  have hbound := (a2_nonedge_lambda_bounds sym irrefl hnd hreg hpages
    hhit hd hn hbpos ha hu (by intro h; subst h; exact huv haA.1) hau).1
  rw [hpages_au] at hbound
  have hab : G a b := by
    by_cases hnab : G a b
    · exact hnab
    · simp [ind, hnab] at hbound
      omega
  -- every `c ∈ N_C(a)` is adjacent to `b`
  have hC_adj_b : ∀ c ∈ L, inC G v u c → G a c → G b c := by
    intro c hc hcC hac
    have hdegA1 : degIn L G (inA G v u) c = 1 := by
      have hge : 1 ≤ degIn L G (inA G v u) c := by
        have hterm := le_sum_of_mem ha
          (f := fun z => ind (inA G v u z ∧ G c z))
        have hca : G c a := sym a c hac
        simp [ind, haA, hca] at hterm
        exact hterm
      have hle : degIn L G (inA G v u) c ≤ 1 := by
        have h := degIn_le_count (L := L) (G := G)
          (Q := inA G v u) c
        omega
      omega
    have hdegB1 : degIn L G (inB G v u) c = 1 := by
      rw [← hC_degAB c hc hcC]; exact hdegA1
    by_cases hnbc : G b c
    · exact hnbc
    have hzero : degIn L G (inB G v u) c = 0 := by
      have h1 : degIn L G (inB G v u) c
          = (L.map fun _ => 0).sum :=
        sum_map_congr (fun z hz => by
          by_cases h : inB G v u z ∧ G c z
          · exfalso
            have hzb : z = b := huniqB z hz h.1
            rw [hzb] at h
            exact hnbc (sym c b h.2)
          · simp [ind, h])
      rw [h1, sum_map_zero]
    omega
  -- `a, b` each have exactly `bk` neighbours in `D`
  have hdegInB_a : degIn L G (inB G v u) a = 1 := by
    have hge : 1 ≤ degIn L G (inB G v u) a := by
      have hterm := le_sum_of_mem hbmem
        (f := fun z => ind (inB G v u z ∧ G a z))
      simp [ind, hbB, hab] at hterm
      exact hterm
    have hle : degIn L G (inB G v u) a ≤ 1 := by
      have h := degIn_le_count (L := L) (G := G) (Q := inB G v u) a
      omega
    omega
  have hdegInA_b : degIn L G (inA G v u) b = 1 := by
    have hge : 1 ≤ degIn L G (inA G v u) b := by
      have hterm := le_sum_of_mem ha
        (f := fun z => ind (inA G v u z ∧ G b z))
      have hba : G b a := sym a b hab
      simp [ind, haA, hba] at hterm
      exact hterm
    have hle : degIn L G (inA G v u) b ≤ 1 := by
      have h := degIn_le_count (L := L) (G := G) (Q := inA G v u) b
      omega
    omega
  have ha_degD : degIn L G (inD G v u) a = bk := by
    have hdeg := deg_partition sym irrefl hnd hv hu hne huv a
    rw [hreg a ha, degInA_self_zero sym hhit hv hu huv ha haA,
      hdegInB_a, hA_degC] at hdeg
    have hgv : ind (G a v) = 1 := by simp [ind, sym v a haA.1]
    have hgu : ind (G a u) = 0 := by simp [ind, hau]
    rw [hgv, hgu] at hdeg
    omega
  have hb_degD : degIn L G (inD G v u) b = bk := by
    have hdeg := deg_partition sym irrefl hnd hv hu hne huv b
    rw [hreg b hbmem, hdegInA_b,
      degInB_self_zero sym hhit hv hu huv hbmem hbB, hB_degC] at hdeg
    have hbv : ¬ G b v := fun h => hbB.1 (sym b v h)
    have hgv : ind (G b v) = 0 := by simp [ind, hbv]
    have hgu : ind (G b u) = 1 := by simp [ind, sym u b hbB.2]
    rw [hgv, hgu] at hdeg
    omega
  -- common neighbours of `a, b` in `D`: at least `bk - 1`
  have hpairD : bk - 1 ≤ pairCommon L G (inD G v u) a b := by
    have hpoint : ∀ z ∈ L, ind (inD G v u z ∧ G a z)
          + ind (inD G v u z ∧ G b z)
        ≤ ind (inD G v u z ∧ G a z ∧ G b z) + ind (inD G v u z) := by
      intro z _
      by_cases hzD : inD G v u z <;> by_cases haz : G a z <;>
        by_cases hbz : G b z <;> simp [ind, hzD, haz, hbz]
    have hsum := sum_map_le hpoint
    rw [sum_map_add, sum_map_add] at hsum
    have hsum' : degIn L G (inD G v u) a + degIn L G (inD G v u) b
        ≤ pairCommon L G (inD G v u) a b + count L (inD G v u) := hsum
    omega
  -- `pages a b ≥ bk + (bk - 1) > bk`, contradiction
  have hpages_ab_ge : bk + (bk - 1) ≤ pages L G a b := by
    have hpoint : ∀ z ∈ L, ind (inC G v u z ∧ G a z)
          + ind (inD G v u z ∧ G a z ∧ G b z)
        ≤ ind (G a z ∧ G b z) := by
      intro z hz
      by_cases h1 : inC G v u z ∧ G a z
      · have hbz : G b z := hC_adj_b z hz h1.1 h1.2
        have hnD : ¬ inD G v u z := fun hD => hD.1 h1.1.1
        simp [ind, h1, hbz, hnD]
      · by_cases h2 : inD G v u z ∧ G a z ∧ G b z
        · have hnC : ¬ inC G v u z := fun hC => h2.1.1 hC.1
          simp [ind, h2, hnC]
        · simp [ind, h1, h2]
    have hsum := sum_map_le hpoint
    rw [sum_map_add] at hsum
    have hsum' : degIn L G (inC G v u) a
        + pairCommon L G (inD G v u) a b ≤ pages L G a b := hsum
    omega
  have hpages_ab : pages L G a b = bk := hpages a ha b hbmem hab
  omega

/-- **`a = 2`, `bk = 2`:** `λ ∈ {3, 4, 6}` — the value `5 = 2bk + 1`
is excluded; `λ = 6 = 2bk + 2` is the remaining wall. -/
theorem a2_bk_two_lambda
    (sym : ∀ x y : V, G x y → G y x)
    (irrefl : ∀ x : V, ¬ G x x) (hnd : L.Nodup)
    (hreg : ∀ x ∈ L, deg L G x = d)
    (hpages : ∀ x ∈ L, ∀ y ∈ L, G x y → pages L G x y = bk)
    (hhit : ∀ w ∈ L, ∀ x ∈ L, ∀ y ∈ L, ∀ z ∈ L,
      G x y → G x z → G y z →
      ¬ (G x w ∧ G y w ∧ G z w) ∧ ¬ (¬ G x w ∧ ¬ G y w ∧ ¬ G z w))
    (hd : d = 2 * bk + 2) (hn : L.length = 3 * bk + 6) (hb : bk = 2)
    (hv : v ∈ L) (hu : u ∈ L) (hne : v ≠ u) (huv : ¬ G v u) :
    pages L G v u = 3 ∨ pages L G v u = 4 ∨ pages L G v u = 6 := by
  subst hb
  have hbounds := a2_nonedge_lambda_bounds sym irrefl hnd hreg hpages
    hhit hd hn (by omega) hv hu hne huv
  have hne5 := a2_lambda_ne_two_bk_add_one sym irrefl hnd hreg hpages
    hhit hd hn (by omega) hv hu hne huv
  omega

/-- **`a = 2`, `bk = 3`:** `λ ∈ {4, 5, 6, 8}` — the value
`7 = 2bk + 1` is excluded; `λ ∈ {5, 8}` is the remaining wall
(`5 = bk + 2`, `8 = 2bk + 2`). -/
theorem a2_bk_three_lambda
    (sym : ∀ x y : V, G x y → G y x)
    (irrefl : ∀ x : V, ¬ G x x) (hnd : L.Nodup)
    (hreg : ∀ x ∈ L, deg L G x = d)
    (hpages : ∀ x ∈ L, ∀ y ∈ L, G x y → pages L G x y = bk)
    (hhit : ∀ w ∈ L, ∀ x ∈ L, ∀ y ∈ L, ∀ z ∈ L,
      G x y → G x z → G y z →
      ¬ (G x w ∧ G y w ∧ G z w) ∧ ¬ (¬ G x w ∧ ¬ G y w ∧ ¬ G z w))
    (hd : d = 2 * bk + 2) (hn : L.length = 3 * bk + 6) (hb : bk = 3)
    (hv : v ∈ L) (hu : u ∈ L) (hne : v ≠ u) (huv : ¬ G v u) :
    pages L G v u = 4 ∨ pages L G v u = 5 ∨ pages L G v u = 6
      ∨ pages L G v u = 8 := by
  subst hb
  have hbounds := a2_nonedge_lambda_bounds sym irrefl hnd hreg hpages
    hhit hd hn (by omega) hv hu hne huv
  have hne7 := a2_lambda_ne_two_bk_add_one sym irrefl hnd hreg hpages
    hhit hd hn (by omega) hv hu hne huv
  omega

#print axioms a2_nonedge_lambda_bounds
#print axioms a2_intermediate_excluded
#print axioms a2_intermediate_excluded_small
#print axioms a2_intermediate_excluded_of_ge_four
#print axioms a2_lambda_dichotomy
#print axioms a2_lambda_ne_two_bk_add_one
#print axioms a2_bk_two_lambda
#print axioms a2_bk_three_lambda

end Erdos80A2
