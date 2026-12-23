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
file kills `λ = bk + 2` and `λ ∈ {2bk+1, 2bk+2}` for `bk ≥ 6` via
the local distribution of `λ` over one non-neighbourhood, leaving
`bk ≤ 5` and the row/column assembly.  Lean core only, same list
encoding as `Equality.lean`.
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

/-! ## The `a = 2` dichotomy (`bk ≥ 6`): `λ ∈ {bk+1, 2bk}`

Fix `v` and let `R_v` be its non-neighbourhood (`|R_v| = bk + 3`),
`λ_u = pages v u` for `u ∈ R_v`.  Summing over `R_v`:
`Σ λ_u = 2(bk+1)²`, since each `x ∈ N(v)` has exactly `bk + 1`
neighbours in `R_v` (degree `2bk+2`, one neighbour `v`, `bk`
neighbours in `N(v)` by the book on `vx`).  Call `u` *low* if
`λ_u ≤ bk + 2` and *high* if `λ_u ≥ 2bk`; by
`a2_intermediate_excluded` every `u ∈ R_v` is one or the other.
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
for `bk ≥ 6`, and the local distribution is exactly
`[bk+1, bk+1, 2bk × (bk+1)]`, as in `H_{bk+2,1}`.  Residual:
`bk ≤ 5`, and the row/column assembly from the dichotomy. -/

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


/-- **`a = 2` dichotomy (`bk ≥ 6`).**  For a non-edge `vu` in an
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
    (hd : d = 2 * bk + 2) (hn : L.length = 3 * bk + 6) (hb : 6 ≤ bk)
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
    · have hcases := a2_intermediate_excluded sym irrefl hnd hreg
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
      obtain ⟨i, rfl⟩ : ∃ i, bk = 6 + i := ⟨bk - 6, by omega⟩
      grind
    have hprod1 : (2 * bk + 2) * (bk + 1)
        < (bk + 1) + (bk + 2) * (2 * bk) := by
      obtain ⟨i, rfl⟩ : ∃ i, bk = 6 + i := ⟨bk - 6, by omega⟩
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
  have hcases := a2_intermediate_excluded sym irrefl hnd hreg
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

#print axioms a2_nonedge_lambda_bounds
#print axioms a2_intermediate_excluded
#print axioms a2_lambda_dichotomy

end Erdos80A2
