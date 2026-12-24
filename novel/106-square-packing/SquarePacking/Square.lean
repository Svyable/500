/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquarePacking.AxisParallel

/-!
# Erdős #106: squares in the unit square

A square is given by its centre `o`, a unit orientation `(c, s)` (`c² + s² = 1`) and
its side `d ≥ 0`; its two rotated coordinates are `u, v`. A packing of `n` squares
puts every closed square inside `[0,1]²` with pairwise disjoint interiors.
Erdős's `f(n)` is the supremum of the totals `∑ dᵢ`; `totals n` is the set of
achievable totals, and `axisTotals n` the same set for axis-parallel packings.

* `Erdos106.Conjecture`: Erdős #106, `f(k² + 1) = k` for every `k ≥ 1` (open).
* `Erdos106.axis_total_le`: Baek–Koizumi–Ueoro, every axis-parallel packing of at most
  `k² + 1` squares has total at most `k`.
* `Erdos106.axis_isGreatest`: hence `g(k² + 1) = k` exactly.
* `Erdos106.k_mem_totals`: the classical lower bound `f(k² + 1) ≥ k`.
-/

namespace Erdos106

open Finset

/-- A square with centre `o`, unit orientation `(c, s)` and side `d`. -/
structure Sq where
  o : ℝ × ℝ
  c : ℝ
  s : ℝ
  d : ℝ
  unit : c ^ 2 + s ^ 2 = 1
  nonneg : 0 ≤ d

namespace Sq

/-- First rotated coordinate relative to the centre. -/
def u (q : Sq) (p : ℝ × ℝ) : ℝ := q.c * (p.1 - q.o.1) + q.s * (p.2 - q.o.2)

/-- Second rotated coordinate relative to the centre. -/
def v (q : Sq) (p : ℝ × ℝ) : ℝ := -q.s * (p.1 - q.o.1) + q.c * (p.2 - q.o.2)

/-- The open square. -/
def inner (q : Sq) : Set (ℝ × ℝ) := {p | |q.u p| < q.d / 2 ∧ |q.v p| < q.d / 2}

/-- The closed square. -/
def closed (q : Sq) : Set (ℝ × ℝ) := {p | |q.u p| ≤ q.d / 2 ∧ |q.v p| ≤ q.d / 2}

/-- Sides parallel to the axes. -/
def AxisParallel (q : Sq) : Prop := q.c * q.s = 0

theorem axis_abs {q : Sq} (h : q.AxisParallel) (p : ℝ × ℝ) :
    (|q.u p| = |p.1 - q.o.1| ∧ |q.v p| = |p.2 - q.o.2|) ∨
    (|q.u p| = |p.2 - q.o.2| ∧ |q.v p| = |p.1 - q.o.1|) := by
  have hu := q.unit
  have one_of : ∀ t : ℝ, t ^ 2 = 1 → |t| = 1 := by
    intro t ht
    have h0 : (|t| - 1) * (|t| + 1) = 0 := by nlinarith [sq_abs t]
    rcases mul_eq_zero.mp h0 with h1 | h1
    · linarith
    · linarith [abs_nonneg t]
  rcases mul_eq_zero.mp h with hc | hs
  · right
    have hs1 : |q.s| = 1 := one_of _ (by rw [hc] at hu; linarith)
    simp [u, v, hc, abs_mul, hs1]
  · left
    have hc1 : |q.c| = 1 := one_of _ (by rw [hs] at hu; linarith)
    simp [u, v, hs, abs_mul, hc1]

theorem mem_inner_iff {q : Sq} (h : q.AxisParallel) (p : ℝ × ℝ) :
    p ∈ q.inner ↔ |p.1 - q.o.1| < q.d / 2 ∧ |p.2 - q.o.2| < q.d / 2 := by
  simp only [inner, Set.mem_ofPred_eq]
  rcases axis_abs h p with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  exact and_comm

theorem mem_closed_iff {q : Sq} (h : q.AxisParallel) (p : ℝ × ℝ) :
    p ∈ q.closed ↔ |p.1 - q.o.1| ≤ q.d / 2 ∧ |p.2 - q.o.2| ≤ q.d / 2 := by
  simp only [closed, Set.mem_ofPred_eq]
  rcases axis_abs h p with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  exact and_comm

end Sq

/-- The closed unit square. -/
def unitSquare : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1}

/-- `n` squares in the unit square with pairwise disjoint interiors. -/
structure Packing (n : ℕ) where
  sq : Fin n → Sq
  inside : ∀ i, (sq i).closed ⊆ unitSquare
  disjoint : Pairwise fun i j => Disjoint (sq i).inner (sq j).inner

namespace Packing

variable {n : ℕ}

/-- Total side length. -/
def total (P : Packing n) : ℝ := ∑ i, (P.sq i).d

/-- Every square is axis-parallel. -/
def AxisParallel (P : Packing n) : Prop := ∀ i, (P.sq i).AxisParallel

end Packing

/-- Achievable totals for `n` squares; Erdős's `f(n)` is their supremum. -/
def totals (n : ℕ) : Set ℝ := {t | ∃ P : Packing n, P.total = t}

/-- Achievable totals for `n` axis-parallel squares. -/
def axisTotals (n : ℕ) : Set ℝ := {t | ∃ P : Packing n, P.AxisParallel ∧ P.total = t}

/-- **Erdős #106** (open): `f(k² + 1) = k` for every `k ≥ 1`. -/
def Conjecture : Prop := ∀ k : ℕ, 1 ≤ k → IsGreatest (totals (k ^ 2 + 1)) k

/-- **Baek–Koizumi–Ueoro.** An axis-parallel packing of at most `k² + 1` squares has
total side length at most `k`. -/
theorem axis_total_le {k n : ℕ} (hk : 1 ≤ k) (hn : n ≤ k ^ 2 + 1) (P : Packing n)
    (hP : P.AxisParallel) : P.total ≤ k := by
  set x : Fin n → ℝ := fun i => (P.sq i).o.1 - (P.sq i).d / 2
  set y : Fin n → ℝ := fun i => (P.sq i).o.2 - (P.sq i).d / 2
  have lo : ∀ i, (x i, y i) ∈ unitSquare := by
    intro i
    apply P.inside i
    rw [Sq.mem_closed_iff (hP i)]
    have := (P.sq i).nonneg
    simp only [x, y, sub_sub_cancel_left, abs_neg]
    rw [abs_of_nonneg (by linarith)]
    exact ⟨le_rfl, le_rfl⟩
  have hi : ∀ i, (x i + (P.sq i).d, y i + (P.sq i).d) ∈ unitSquare := by
    intro i
    apply P.inside i
    rw [Sq.mem_closed_iff (hP i)]
    have := (P.sq i).nonneg
    simp only [x, y]
    rw [show (P.sq i).o.1 - (P.sq i).d / 2 + (P.sq i).d - (P.sq i).o.1 = (P.sq i).d / 2 by ring,
      show (P.sq i).o.2 - (P.sq i).d / 2 + (P.sq i).d - (P.sq i).o.2 = (P.sq i).d / 2 by ring,
      abs_of_nonneg (by linarith)]
    exact ⟨le_rfl, le_rfl⟩
  refine axis_core k n hk hn x y (fun i => (P.sq i).d) (fun i => (lo i).1) (fun i => (hi i).2.1)
    (fun i => (lo i).2.2.1) (fun i => (hi i).2.2.2) ?_
  intro i j hne a b a1 a2 b1 b2 c1 c2 e1 e2
  set ε := min (min (x i + (P.sq i).d - a) (y i + (P.sq i).d - b))
    (min (x j + (P.sq j).d - a) (y j + (P.sq j).d - b)) / 2 with hε
  have m1 := min_le_left (min (x i + (P.sq i).d - a) (y i + (P.sq i).d - b))
    (min (x j + (P.sq j).d - a) (y j + (P.sq j).d - b))
  have m2 := min_le_right (min (x i + (P.sq i).d - a) (y i + (P.sq i).d - b))
    (min (x j + (P.sq j).d - a) (y j + (P.sq j).d - b))
  have m3 := min_le_left (x i + (P.sq i).d - a) (y i + (P.sq i).d - b)
  have m4 := min_le_right (x i + (P.sq i).d - a) (y i + (P.sq i).d - b)
  have m5 := min_le_left (x j + (P.sq j).d - a) (y j + (P.sq j).d - b)
  have m6 := min_le_right (x j + (P.sq j).d - a) (y j + (P.sq j).d - b)
  have hpos : 0 < ε := by
    rw [hε]
    apply half_pos
    simp only [lt_min_iff]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hεle : ε < min (min (x i + (P.sq i).d - a) (y i + (P.sq i).d - b))
      (min (x j + (P.sq j).d - a) (y j + (P.sq j).d - b)) := by rw [hε]; linarith
  have memi : (a + ε, b + ε) ∈ (P.sq i).inner := by
    rw [Sq.mem_inner_iff (hP i)]
    simp only [x, y] at a1 a2 b1 b2 m3 m4
    exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  have memj : (a + ε, b + ε) ∈ (P.sq j).inner := by
    rw [Sq.mem_inner_iff (hP j)]
    simp only [x, y] at c1 c2 e1 e2 m5 m6
    exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  exact Set.disjoint_left.mp (P.disjoint hne) memi memj

/-! ## The classical lower bound `f(k² + 1) ≥ k` -/

section Lower

variable (k : ℕ)

/-- The `k × k` grid with the corner cell split into two half-size squares.
Index `0` and index `k²` are the two halves; index `i` otherwise sits in cell
`(i / k, i % k)`. -/
noncomputable def lowerSq (i : Fin (k ^ 2 + 1)) : Sq :=
  if i.val = 0 then
    ⟨(1 / (4 * k), 1 / (4 * k)), 1, 0, 1 / (2 * k), by norm_num, by positivity⟩
  else if i.val = k ^ 2 then
    ⟨(3 / (4 * k), 1 / (4 * k)), 1, 0, 1 / (2 * k), by norm_num, by positivity⟩
  else
    ⟨((((i.val / k : ℕ) : ℝ) + 1 / 2) / k, (((i.val % k : ℕ) : ℝ) + 1 / 2) / k), 1, 0, 1 / k,
      by norm_num, by positivity⟩

/-- The cell of index `i`. -/
def cellA (i : Fin (k ^ 2 + 1)) : ℕ := if i.val = k ^ 2 then 0 else i.val / k

/-- The cell of index `i`. -/
def cellB (i : Fin (k ^ 2 + 1)) : ℕ := if i.val = k ^ 2 then 0 else i.val % k

theorem lowerSq_axis (i : Fin (k ^ 2 + 1)) : (lowerSq k i).AxisParallel := by
  unfold lowerSq Sq.AxisParallel
  split_ifs <;> simp

theorem lowerSq_d (hk : 1 ≤ k) (i : Fin (k ^ 2 + 1)) : (lowerSq k i).d =
    (1 : ℝ) / k - (if i.val = 0 then (1 : ℝ) / (2 * k) else 0) -
      (if i.val = k ^ 2 then (1 : ℝ) / (2 * k) else 0) := by
  have hk0 : (k : ℝ) ≠ 0 := by
    have : (0 : ℝ) < k := by exact_mod_cast hk
    exact this.ne'
  have h0 : k ^ 2 ≠ 0 := (pow_pos (by omega : 0 < k) 2).ne'
  unfold lowerSq
  by_cases a : i.val = 0
  · have b : i.val ≠ k ^ 2 := by omega
    simp only [ite_eq_left a, ite_eq_right b]
    field_simp
    ring
  · by_cases b : i.val = k ^ 2
    · simp only [ite_eq_right a, ite_eq_left b]
      field_simp
      ring
    · simp only [ite_eq_right a, ite_eq_right b, sub_zero]

theorem cellA_lt (hk : 1 ≤ k) (i : Fin (k ^ 2 + 1)) : cellA k i < k := by
  unfold cellA
  split_ifs with h
  · omega
  · have hk2 : k ^ 2 = k * k := sq k
    have := i.isLt
    have : i.val < k * k := by omega
    exact Nat.div_lt_of_lt_mul this

theorem cellB_lt (hk : 1 ≤ k) (i : Fin (k ^ 2 + 1)) : cellB k i < k := by
  unfold cellB
  split_ifs with h
  · omega
  · exact Nat.mod_lt _ (by omega)

/-- Every open square lies in the open cell of its index; the two halves are further
separated by the line `x = 1/(2k)`. -/
theorem inner_cell (hk : 1 ≤ k) (i : Fin (k ^ 2 + 1)) (p : ℝ × ℝ) (hp : p ∈ (lowerSq k i).inner) :
    ((cellA k i : ℝ) < k * p.1 ∧ k * p.1 < cellA k i + 1 ∧
      (cellB k i : ℝ) < k * p.2 ∧ k * p.2 < cellB k i + 1) ∧
    (i.val = 0 → k * p.1 < 1 / 2) ∧ (i.val = k ^ 2 → 1 / 2 < k * p.1) := by
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  rw [Sq.mem_inner_iff (lowerSq_axis k i)] at hp
  obtain ⟨h1, h2⟩ := hp
  rw [abs_lt] at h1 h2
  have hne : (0 : ℕ) ≠ k ^ 2 := (pow_pos (by omega : 0 < k) 2).ne
  unfold lowerSq at h1 h2
  unfold cellA cellB
  by_cases a : i.val = 0
  · have b : i.val ≠ k ^ 2 := by omega
    simp only [ite_eq_left a, ite_eq_right b] at h1 h2 ⊢
    simp only [a, Nat.zero_div, Nat.zero_mod, Nat.cast_zero] at h1 h2 ⊢
    have e1 : (k : ℝ) * (1 / (4 * k)) = 1 / 4 := by field_simp
    have e2 : (k : ℝ) * (1 / (2 * k) / 2) = 1 / 4 := by field_simp; ring
    refine ⟨⟨?_, ?_, ?_, ?_⟩, fun _ => ?_, fun h => absurd h hne⟩ <;> nlinarith
  · by_cases b : i.val = k ^ 2
    · simp only [ite_eq_right a, ite_eq_left b, Nat.cast_zero] at h1 h2 ⊢
      have e1 : (k : ℝ) * (3 / (4 * k)) = 3 / 4 := by field_simp
      have e3 : (k : ℝ) * (1 / (4 * k)) = 1 / 4 := by field_simp
      have e2 : (k : ℝ) * (1 / (2 * k) / 2) = 1 / 4 := by field_simp; ring
      refine ⟨⟨?_, ?_, ?_, ?_⟩, fun h => absurd h a, fun _ => ?_⟩ <;> nlinarith
    · simp only [ite_eq_right a, ite_eq_right b] at h1 h2 ⊢
      have e1 : (k : ℝ) * ((((i.val / k : ℕ) : ℝ) + 1 / 2) / k) = ((i.val / k : ℕ) : ℝ) + 1 / 2 := by
        field_simp
      have e3 : (k : ℝ) * ((((i.val % k : ℕ) : ℝ) + 1 / 2) / k) = ((i.val % k : ℕ) : ℝ) + 1 / 2 := by
        field_simp
      have e2 : (k : ℝ) * (1 / k / 2) = 1 / 2 := by field_simp
      refine ⟨⟨?_, ?_, ?_, ?_⟩, fun h => absurd h a, fun h => absurd h b⟩ <;> nlinarith

theorem cell_eq {a a' : ℕ} {t : ℝ} (h1 : (a : ℝ) < t) (h2 : t < a + 1) (h3 : (a' : ℝ) < t)
    (h4 : t < a' + 1) : a = a' := by
  have : (a : ℝ) < a' + 1 := by linarith
  have : (a' : ℝ) < a + 1 := by linarith
  have : a < a' + 1 := by exact_mod_cast ‹(a : ℝ) < a' + 1›
  have : a' < a + 1 := by exact_mod_cast ‹(a' : ℝ) < a + 1›
  omega

theorem lowerSq_disjoint (hk : 1 ≤ k) : Pairwise fun i j =>
    Disjoint (lowerSq k i).inner (lowerSq k j).inner := by
  intro i j hne
  rw [Set.disjoint_left]
  intro p hpi hpj
  obtain ⟨⟨a1, a2, a3, a4⟩, a5, a6⟩ := inner_cell k hk i p hpi
  obtain ⟨⟨b1, b2, b3, b4⟩, b5, b6⟩ := inner_cell k hk j p hpj
  have hA := cell_eq a1 a2 b1 b2
  have hB := cell_eq a3 a4 b3 b4
  have hi := i.isLt
  have hj := j.isLt
  have hval : i.val ≠ j.val := fun h => hne (Fin.ext h)
  unfold cellA at hA
  unfold cellB at hB
  have hk2 : k ^ 2 = k * k := sq k
  by_cases ia : i.val = k ^ 2 <;> by_cases ja : j.val = k ^ 2
  · exact hval (by omega)
  · simp only [ite_eq_left ia, ite_eq_right ja] at hA hB
    have := Nat.div_add_mod j.val k
    have hj0 : j.val = 0 := by rw [← hA, ← hB] at this; omega
    linarith [a6 ia, b5 hj0]
  · simp only [ite_eq_right ia, ite_eq_left ja] at hA hB
    have := Nat.div_add_mod i.val k
    have hi0 : i.val = 0 := by rw [hA, hB] at this; omega
    linarith [a5 hi0, b6 ja]
  · simp only [ite_eq_right ia, ite_eq_right ja] at hA hB
    have := Nat.div_add_mod i.val k
    have := Nat.div_add_mod j.val k
    apply hval
    rw [← Nat.div_add_mod i.val k, ← Nat.div_add_mod j.val k, hA, hB]

theorem lowerSq_inside (hk : 1 ≤ k) (i : Fin (k ^ 2 + 1)) : (lowerSq k i).closed ⊆ unitSquare := by
  intro p hp
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hA := cellA_lt k hk i
  have hB := cellB_lt k hk i
  have hA' : (cellA k i : ℝ) + 1 ≤ k := by exact_mod_cast hA
  have hB' : (cellB k i : ℝ) + 1 ≤ k := by exact_mod_cast hB
  rw [Sq.mem_closed_iff (lowerSq_axis k i)] at hp
  obtain ⟨h1, h2⟩ := hp
  rw [abs_le] at h1 h2
  unfold lowerSq at h1 h2
  unfold cellA at hA'
  unfold cellB at hB'
  have hcA : (0 : ℝ) ≤ cellA k i := Nat.cast_nonneg _
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    by_cases a : i.val = 0
    · have b : i.val ≠ k ^ 2 := by
        have : 0 < k ^ 2 := pow_pos (by omega : 0 < k) 2
        omega
      simp only [ite_eq_left a, ite_eq_right b] at h1 h2 hA' hB'
      have e1 : (1 / (4 * k) : ℝ) = (1 / k) / 4 := by field_simp
      have e2 : (1 / (2 * k) / 2 : ℝ) = (1 / k) / 4 := by field_simp; ring
      have : (1 / k : ℝ) ≤ 1 := by rw [div_le_one hkr]; exact_mod_cast hk
      have : (0 : ℝ) < 1 / k := by positivity
      nlinarith
    · by_cases b : i.val = k ^ 2
      · simp only [ite_eq_right a, ite_eq_left b] at h1 h2 hA' hB'
        have e1 : (3 / (4 * k) : ℝ) = 3 * ((1 / k) / 4) := by field_simp
        have e3 : (1 / (4 * k) : ℝ) = (1 / k) / 4 := by field_simp
        have e2 : (1 / (2 * k) / 2 : ℝ) = (1 / k) / 4 := by field_simp; ring
        have : (1 / k : ℝ) ≤ 1 := by rw [div_le_one hkr]; exact_mod_cast hk
        have : (0 : ℝ) < 1 / k := by positivity
        nlinarith
      · simp only [ite_eq_right a, ite_eq_right b] at h1 h2 hA' hB'
        have : (0 : ℝ) ≤ ((i.val / k : ℕ) : ℝ) := Nat.cast_nonneg _
        have : (0 : ℝ) ≤ ((i.val % k : ℕ) : ℝ) := Nat.cast_nonneg _
        have e1 : ((((i.val / k : ℕ) : ℝ) + 1 / 2) / k) - 1 / k / 2 = ((i.val / k : ℕ) : ℝ) / k := by
          field_simp; ring
        have e2 : ((((i.val / k : ℕ) : ℝ) + 1 / 2) / k) + 1 / k / 2 =
            (((i.val / k : ℕ) : ℝ) + 1) / k := by field_simp; ring
        have e3 : ((((i.val % k : ℕ) : ℝ) + 1 / 2) / k) - 1 / k / 2 = ((i.val % k : ℕ) : ℝ) / k := by
          field_simp; ring
        have e4 : ((((i.val % k : ℕ) : ℝ) + 1 / 2) / k) + 1 / k / 2 =
            (((i.val % k : ℕ) : ℝ) + 1) / k := by field_simp; ring
        have f1 : (((i.val / k : ℕ) : ℝ) + 1) / k ≤ 1 := by rw [div_le_one hkr]; linarith
        have f2 : (((i.val % k : ℕ) : ℝ) + 1) / k ≤ 1 := by rw [div_le_one hkr]; linarith
        have f3 : (0 : ℝ) ≤ ((i.val / k : ℕ) : ℝ) / k := by positivity
        have f4 : (0 : ℝ) ≤ ((i.val % k : ℕ) : ℝ) / k := by positivity
        linarith

/-- The lower-bound packing. -/
noncomputable def lowerPacking (hk : 1 ≤ k) : Packing (k ^ 2 + 1) where
  sq := lowerSq k
  inside := lowerSq_inside k hk
  disjoint := lowerSq_disjoint k hk

theorem lowerPacking_total (hk : 1 ≤ k) : (lowerPacking k hk).total = k := by
  have hk0 : (k : ℝ) ≠ 0 := by have : (0 : ℝ) < k := by exact_mod_cast hk
                               exact this.ne'
  unfold Packing.total lowerPacking
  simp only [lowerSq_d k hk]
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin]
  have e0 : ∀ i : Fin (k ^ 2 + 1), i.val = 0 ↔ i = 0 := fun i => by
    rw [Fin.ext_iff]; simp
  have e1 : ∀ i : Fin (k ^ 2 + 1), i.val = k ^ 2 ↔ i = Fin.last _ := fun i => by
    rw [Fin.ext_iff]; simp
  simp only [e0, e1, sum_ite_eq', mem_univ, nsmul_eq_mul]
  push_cast
  field_simp
  ring

theorem lowerPacking_axis (hk : 1 ≤ k) : (lowerPacking k hk).AxisParallel := lowerSq_axis k

end Lower

/-- The classical lower bound: `k ∈ totals (k² + 1)`, so `f(k² + 1) ≥ k`. -/
theorem k_mem_totals {k : ℕ} (hk : 1 ≤ k) : (k : ℝ) ∈ totals (k ^ 2 + 1) :=
  ⟨lowerPacking k hk, lowerPacking_total k hk⟩

/-- **Erdős #106 for axis-parallel squares** (Baek–Koizumi–Ueoro): `g(k² + 1) = k`. -/
theorem axis_isGreatest {k : ℕ} (hk : 1 ≤ k) : IsGreatest (axisTotals (k ^ 2 + 1)) k :=
  ⟨⟨lowerPacking k hk, lowerPacking_axis k hk, lowerPacking_total k hk⟩,
    fun _ ⟨P, hP, ht⟩ => ht ▸ axis_total_le hk le_rfl P hP⟩

end Erdos106
