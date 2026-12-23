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
(`r ∈ {1, 0}`, near-twins), and `bk ≤ 5` are not excluded here;
killing them is the next flip (local distribution of `λ` over the
non-neighbourhood of one vertex), after which the row/column
classification `H_{bk+2,1}` would follow.  Lean core only, same
list encoding as `Equality.lean`.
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

#print axioms a2_nonedge_lambda_bounds
#print axioms a2_intermediate_excluded

end Erdos80A2
