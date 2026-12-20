module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.End
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

/-!
# A six-tile obstruction and all its common periodic complements

At tile size 3990, the six explicit tiles share a lattice complement.
Every proper subfamily admits a common complement of least period
P = 3990 × 3991. The full family excludes this least period.
We classify every common complement with P as an ordinary period.
The two graph descriptions may overlap. No optimality is asserted.
-/
@[expose] public section
namespace Atlas426.Newman

/-- Every integer has a unique tile point, which also determines its complement point. -/
def Tiles (A : Finset ℤ) (C : Set ℤ) : Prop :=
  ∀ t : ℤ, ∃! a : ℤ, a ∈ A ∧ t - a ∈ C

/-- An exact positive generator of the group of periods. -/
def Fundamental (C : Set ℤ) (P : ℤ) : Prop :=
  0 < P ∧ ∀ t : ℤ, (∀ x : ℤ, x + t ∈ C ↔ x ∈ C) ↔ P ∣ t

namespace Dilation

abbrev E (q : ℕ) := Module.End (ZMod q) (ℤ → ZMod q)

def shift (q : ℕ) (a : ℤ) : E q where
  toFun f := fun t => f (t - a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem shift_mul (q : ℕ) (a b : ℤ) :
    shift q a * shift q b = shift q (a + b) := by
  ext f t
  change f (t - a - b) = f (t - (a + b))
  rw [sub_sub]

theorem shift_commute (q : ℕ) (a b : ℤ) : Commute (shift q a) (shift q b) := by
  show shift q a * shift q b = shift q b * shift q a
  rw [shift_mul, shift_mul, add_comm a b]

theorem shift_pow (q : ℕ) (a : ℤ) (n : ℕ) :
    shift q a ^ n = shift q ((n : ℤ) * a) := by
  induction n with
  | zero =>
    ext f t
    change f t = f (t - (0 : ℤ) * a)
    simp
  | succ n ih =>
    rw [pow_succ, ih, shift_mul, Int.natCast_succ, Int.add_mul, Int.one_mul]

local instance endCharP (q : ℕ) : CharP (E q) q where
  cast_eq_zero_iff n := by
    constructor
    · intro h
      have hh := congrArg (fun (L : E q) => L (fun _ => 1) 0) h
      have hz : (n : ZMod q) = 0 := by simpa using hh
      exact (ZMod.natCast_eq_zero_iff n q).mp hz
    · intro h
      have hz : (n : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff n q).mpr h
      ext f t
      simp [hz]

theorem frobenius (q : ℕ) [Fact q.Prime] (A : Finset ℤ) (v : ℤ → ℤ) :
    (∑ a ∈ A, shift q (v a)) ^ q = ∑ a ∈ A, shift q ((q : ℤ) * v a) := by
  induction A using Finset.induction_on with
  | empty => simp [zero_pow (Fact.out : q.Prime).ne_zero]
  | @insert a A ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hc : Commute (shift q (v a)) (∑ b ∈ A, shift q (v b)) :=
      Commute.sum_right A (fun b => shift q (v b)) _ (fun b _ => shift_commute q (v a) (v b))
    rw [add_pow_char_of_commute q hc, shift_pow, ih]

/-- The single-prime step for any natural-number-valued complement. -/
theorem prime_step {q : ℕ} (hq : q.Prime) {A : Finset ℤ} (hc : ¬ q ∣ A.card)
    {v : ℤ → ℤ} {c : ℤ → ℕ} (ht : ∀ t, (∑ a ∈ A, c (t - v a)) = 1) :
    ∀ t, (∑ a ∈ A, c (t - (q : ℤ) * v a)) = 1 := by
  let : Fact q.Prime := ⟨hq⟩
  let T : E q := ∑ a ∈ A, shift q (v a)
  let f : ℤ → ZMod q := fun t => (c t : ZMod q)
  have hTf : T f = fun _ => 1 := by
    funext t
    have h := congrArg (fun n : ℕ => (n : ZMod q)) (ht t)
    simp only [Nat.cast_sum, Nat.cast_one] at h
    simpa [T, f, LinearMap.sum_apply, shift] using h
  have hpow (n : ℕ) : (T ^ (n + 1)) f = fun _ => (A.card : ZMod q) ^ n := by
    induction n with
    | zero => simpa only [Nat.zero_add, pow_one, pow_zero] using hTf
    | succ n ih =>
      rw [pow_succ' T (n + 1), mul_apply_eq_comp, ih]
      funext t
      simp [T, LinearMap.sum_apply, shift, pow_succ']
  let count (t : ℤ) := ∑ a ∈ A, c (t - (q : ℤ) * v a)
  have hpos (t : ℤ) : 1 ≤ count t := by
    have h := hpow (q - 1)
    rw [Nat.sub_add_cancel hq.pos, show T ^ q = _ from frobenius q A v] at h
    have hh : (count t : ZMod q) = (A.card : ZMod q) ^ (q - 1) := by
      simpa [count, f, LinearMap.sum_apply, shift] using congrFun h t
    have hcard : (A.card : ZMod q) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp hc
    have hne : count t ≠ 0 := by
      intro he
      rw [he, Nat.cast_zero] at hh
      exact pow_ne_zero _ hcard hh.symm
    exact Nat.pos_of_ne_zero hne
  have hsum (s : ℤ) : (∑ _ ∈ A, (1 : ℕ)) = ∑ b ∈ A, count (s - v b) := by
    unfold count
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp_rw [sub_right_comm s _ ((q : ℤ) * v a)]
    exact (ht _).symm
  obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr (show A ≠ ∅ by
    intro he
    simpa only [he, Finset.sum_empty, Nat.zero_ne_one] using ht 0)
  intro t
  have he := (Finset.sum_eq_sum_iff_of_le (s := A) (f := fun _ => (1 : ℕ))
    (g := fun a => count (t + v b - v a)) (fun a _ => hpos _)).mp (hsum (t + v b)) b hb
  rw [add_sub_cancel_right] at he
  exact he.symm

theorem coprime_step {A : Finset ℤ} {c : ℤ → ℕ}
    (ht : ∀ t, (∑ a ∈ A, c (t - a)) = 1)
    (m : ℕ) (hm : 0 < m) (hc : m.Coprime A.card) :
    ∀ t, (∑ a ∈ A, c (t - (m : ℤ) * a)) = 1 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h1 : m = 1
    · simpa [h1] using ht
    obtain ⟨q, hq, d, rfl⟩ := Nat.exists_prime_and_dvd h1
    have hd : 0 < d := Nat.pos_of_ne_zero (fun h => by simp [h] at hm)
    have hlt : d < q * d := by simpa using Nat.mul_lt_mul_of_pos_right hq.one_lt hd
    have hq' := hq.coprime_iff_not_dvd.mp (hc.coprime_dvd_left (dvd_mul_right q d))
    have hi := ih d hlt hd (hc.coprime_dvd_left (dvd_mul_left d q))
    simpa only [Nat.cast_mul, mul_assoc] using
      prime_step (v := fun a => (d : ℤ) * a) hq hq' hi

end Dilation

/-- Multiplying every tile point by a positive integer coprime to the tile
cardinality preserves the original complement, with tile points still labelled by A. -/
theorem tiles_dilate {A : Finset ℤ} {C : Set ℤ} (ht : Tiles A C)
    (m : ℕ) (hm : 0 < m) (hc : m.Coprime A.card) :
    ∀ t : ℤ, ∃! a : ℤ, a ∈ A ∧ t - (m : ℤ) * a ∈ C := by
  classical
  let c (t : ℤ) : ℕ := if t ∈ C then 1 else 0
  have h : ∀ t, (∑ a ∈ A, c (t - a)) = 1 := by
    simpa only [Tiles, c, Finset.sum_boole, Nat.cast_id,
      Finset.card_eq_one_iff_existsUnique, Finset.mem_filter] using ht
  simpa only [c, Finset.sum_boole, Nat.cast_id,
    Finset.card_eq_one_iff_existsUnique, Finset.mem_filter] using Dilation.coprime_step h m hm hc

end Atlas426.Newman

namespace Atlas426.Newman.Grid

/-- Row indices for the two prime labels. -/
abbrev Row := Fin 2
/-- Column indices for the three prime labels. -/
abbrev Col := Fin 3
/-- An index for one of the six tiles. -/
abbrev Cell := Row × Col

/-- The row primes 2 and 3. -/
def row (i : Row) : ℤ := if i = 0 then 2 else 3
/-- The column primes 5, 7 and 19. -/
def col (j : Col) : ℤ := if j = 0 then 5 else if j = 1 then 7 else 19
def left (i : Row) : ℤ := if i = 0 then 1995 else 1330
def right (j : Col) : ℤ := if j = 0 then 798 else if j = 1 then 570 else 210

-- The two offsets are 1 on the indicated coordinate and 0 on all others.
/-- The row offset is zero on multiples of the row prime. Otherwise it is 1 modulo 13 and 0 modulo 3990 and 307. -/
def a (i : Row) (x : ℤ) := if row i ∣ x then (0 : ℤ) else 9799440
/-- The column offset is zero on multiples of the column prime. Otherwise it is 1 modulo 307 and 0 modulo 3990 and 13. -/
def b (j : Col) (x : ℤ) := if col j ∣ x then (0 : ℤ) else 6120660
/-- Tile point with residue x modulo 3990. -/
def pt (e : Cell) (x : ℤ) := 3991*x + a e.1 x + b e.2 x
/-- The integer tile for a single grid cell, with indices from 0 through 3989. -/
def tile (e : Cell) := (Finset.range 3990).image fun x : ℕ => pt e x

def u (i : Row) (z : ℤ) := if 307 ∣ z then (0 : ℤ) else left i
def v (j : Col) (z : ℤ) := if 13 ∣ z then (0 : ℤ) else right j
def witness (d : Cell) : Set ℤ := {z | 3990 ∣ z - u d.1 z - v d.2 z}

private theorem coord (e : Cell) (x : ℤ) :
    3990 ∣ pt e x - x ∧ 13 ∣ pt e x - a e.1 x ∧ 307 ∣ pt e x - b e.2 x := by
  unfold pt a b
  split <;> split <;> omega

theorem size (e : Cell) : (tile e).card = 3990 := by
  unfold tile
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro x hx y hy eq
  have h := (coord e x).1
  have k := (coord e y).1
  simp only [Finset.mem_coe, Finset.mem_range] at hx hy
  change pt e x = pt e y at eq
  rw [eq] at h
  omega

private theorem per (d : Cell) (z t : ℤ) (ht : 15924090 ∣ t) :
    z+t ∈ witness d ↔ z ∈ witness d := by
  have e : 307 ∣ z+t ↔ 307 ∣ z := by omega
  have f : 13 ∣ z+t ↔ 13 ∣ z := by omega
  simp only [witness, Set.mem_ofPred_eq, u, v, e, f]
  omega

private theorem uniqueZero (d : Cell) (z : ℤ) (hz : z ∈ witness d) (h : 3990 ∣ z) :
    15924090 ∣ z := by
  change 3990 ∣ z - u d.1 z - v d.2 z at hz
  have small : 0 < left d.1 ∧ left d.1 ≤ 1995 ∧ 0 < right d.2 ∧ right d.2 ≤ 798 := by
    rcases d with ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> decide
  unfold u v at hz
  split at hz <;> split at hz <;> omega

theorem least (d : Cell) : Fundamental (witness d) 15924090 := by
  refine ⟨by decide,fun t => ⟨fun h => ?_,fun ht z => per d z t ht⟩⟩
  have h0 : 0 ∈ witness d := by simp [witness,u,v]
  have step (k : ℕ) : (k : ℤ)*t ∈ witness d := by
    induction k with
    | zero => simpa using h0
    | succ k ih => rw [Nat.cast_succ,add_mul,one_mul]; exact (h _).mpr ih
  have ht := step 3991
  change 3990 ∣ 3991*t - u d.1 (3991*t) - v d.2 (3991*t) at ht
  have x : 307 ∣ 3991*t := by omega
  have y : 13 ∣ 3991*t := by omega
  simp only [u,v,ite_eq_left x,ite_eq_left y,sub_zero] at ht
  exact uniqueZero d t (by simpa using (h 0).mpr h0) (by omega)

private def F (d e : Cell) (t x : ℤ) :=
  (t - u d.1 (t - pt e x) - v d.2 (t - pt e x)) % 3990

private theorem fix_iff (d e : Cell) (t x : ℤ) (lo : 0 ≤ x) (hi : x < 3990) :
    t - pt e x ∈ witness d ↔ F d e t x = x := by
  have h := (coord e x).1
  change 3990 ∣ t - pt e x - u d.1 (t - pt e x) - v d.2 (t - pt e x) ↔ _
  unfold F
  omega

private theorem dvd_sub_iff_right {k a b : ℤ} (h : k ∣ b) :
    k ∣ a-b ↔ k ∣ a := by
  exact ⟨fun ha => by simpa only [sub_add_cancel] using dvd_add ha h,
    fun ha => dvd_sub ha h⟩

private theorem transfer (d e : Cell) (t x y : ℤ) :
    (e.1 ≠ d.1 ∨ b e.2 x = b e.2 y → a e.1 (F d e t x) = a e.1 (F d e t y)) ∧
    (e.2 ≠ d.2 ∨ a e.1 x = a e.1 y → b e.2 (F d e t x) = b e.2 (F d e t y)) := by
  have hx := (coord e x).2
  have hy := (coord e y).2
  have hr : ∀ i : Row, row i ∣ 3990 ∧ (∀ j : Col, row i ∣ right j) ∧
      ∀ k : Row, i ≠ k → row i ∣ left k := by decide
  have hc : ∀ j : Col, col j ∣ 3990 ∧ (∀ i : Row, col j ∣ left i) ∧
      ∀ k : Col, j ≠ k → col j ∣ right k := by decide
  have dv (j : Col) (z : ℤ) : row e.1 ∣ v j z := by
    unfold v; split; exact dvd_zero _; exact (hr _).2.1 _
  have du (i : Row) (z : ℤ) : col e.2 ∣ u i z := by
    unfold u; split; exact dvd_zero _; exact (hc _).2.1 _
  have reduce (k z : ℤ) (h : k ∣ 3990) : k ∣ z % 3990 ↔ k ∣ z := by
    rw [Int.emod_def,dvd_sub_iff_right (dvd_mul_of_dvd_left h _)]
  constructor
  · intro h
    have hu : row e.1 ∣ u d.1 (t - pt e x) - u d.1 (t - pt e y) := by
      rcases h with h|h
      · have hh (z : ℤ) : row e.1 ∣ u d.1 z := by
          unfold u; split; exact dvd_zero _; exact (hr _).2.2 _ h
        exact dvd_sub (hh _) (hh _)
      · have eq : 307 ∣ t - pt e x ↔ 307 ∣ t - pt e y := by omega
        simp [u,eq]
    have he : row e.1 ∣ F d e t x ↔ row e.1 ∣ F d e t y := by
      unfold F
      rw [reduce _ _ (hr _).1,reduce _ _ (hr _).1,dvd_sub_iff_right (dv _ _),
        dvd_sub_iff_right (dv _ _)]
      apply dvd_iff_dvd_of_dvd_sub
      convert dvd_neg.mpr hu using 1
      ring
    simp only [a,he]
  · intro h
    have hv : col e.2 ∣ v d.2 (t - pt e x) - v d.2 (t - pt e y) := by
      rcases h with h|h
      · have hh (z : ℤ) : col e.2 ∣ v d.2 z := by
          unfold v; split; exact dvd_zero _; exact (hc _).2.2 _ h
        exact dvd_sub (hh _) (hh _)
      · have eq : 13 ∣ t - pt e x ↔ 13 ∣ t - pt e y := by omega
        simp [v,eq]
    have he : col e.2 ∣ F d e t x ↔ col e.2 ∣ F d e t y := by
      unfold F
      rw [reduce _ _ (hc _).1,reduce _ _ (hc _).1]
      apply dvd_iff_dvd_of_dvd_sub
      convert dvd_sub (dvd_sub (du d.1 (t - pt e y)) (du d.1 (t - pt e x))) hv using 1
      ring
    simp only [b,he]

private theorem constant (d e : Cell) (ne : e ≠ d) (t x y : ℤ) :
    F d e t (F d e t (F d e t x)) = F d e t (F d e t (F d e t y)) := by
  have h := transfer d e t x y
  have k := transfer d e t (F d e t x) (F d e t y)
  have same : a e.1 (F d e t (F d e t x)) = a e.1 (F d e t (F d e t y)) ∧
      b e.2 (F d e t (F d e t x)) = b e.2 (F d e t (F d e t y)) := by
    by_cases r : e.1 = d.1
    · have c : e.2 ≠ d.2 := fun eq => ne (Prod.ext r eq)
      exact ⟨k.1 (.inr (h.2 (.inl c))),k.2 (.inl c)⟩
    · exact ⟨k.1 (.inl r),k.2 (.inr (h.1 (.inl r)))⟩
  generalize F d e t (F d e t x) = X at *
  generalize F d e t (F d e t y) = Y at *
  have hx := (coord e X).2
  have hy := (coord e Y).2
  have eu : 307 ∣ t - pt e X ↔ 307 ∣ t - pt e Y := by omega
  have ev : 13 ∣ t - pt e X ↔ 13 ∣ t - pt e Y := by omega
  simp only [F,u,v,eu,ev]

theorem deletion (d e : Cell) (ne : e ≠ d) : Tiles (tile e) (witness d) := by
  intro t
  let f := F d e t
  let x := f (f (f 0))
  have lo : 0 ≤ x := Int.emod_nonneg _ (by decide : (3990 : ℤ) ≠ 0)
  have hi : x < 3990 := Int.emod_lt_of_pos _ (by decide : (0 : ℤ) < 3990)
  refine ⟨pt e x,⟨Finset.mem_image.mpr ⟨x.toNat,Finset.mem_range.mpr (by omega),
    by rw [Int.toNat_of_nonneg lo]⟩,(fix_iff d e t x lo hi).mpr (constant d e ne t (f 0) 0)⟩,?_⟩
  rintro z ⟨hz,hc⟩
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
  have yl := Finset.mem_range.mp hy
  have eq := (fix_iff d e t y (by omega) (by omega)).mp hc
  have h := constant d e ne t y 0
  rw [eq,eq,eq] at h
  exact congrArg (pt e) h

private theorem row_dvd (i : Row) (x : ℤ) : row i ∣ x % 3990 ↔ row i ∣ x := by
  unfold row; split <;> omega

private theorem col_dvd (j : Col) (x : ℤ) : col j ∣ x % 3990 ↔ col j ∣ x := by
  have h : ∀ j : Col, col j ∣ (3990 : ℤ) := by decide
  rw [Int.emod_def,dvd_sub_iff_right (dvd_mul_of_dvd_left (h j) _)]

-- If both conditional divisibilities hold, a coprime dilation takes a
-- tile difference onto x-y modulo the prescribed period.
private theorem collisionCRT (D : ℤ) (r : 3990 ∣ D) (s : 13 ∣ D)
    (w : 307 ∣ D) : 15924090 ∣ D := by
  obtain ⟨a,ha⟩ := r
  obtain ⟨b,hb⟩ := s
  obtain ⟨c,hc⟩ := w
  have h' : D = 3991 * (5*b-118*c) := by linarith
  exact ⟨a-(5*b-118*c), by linarith⟩

private theorem dilation3990 (d k : ℤ)
    (hk : k = 1 + 3990 * ((1-d) % 3991)) : k ≡ 1 [ZMOD 3990] := by
  rw [Int.modEq_iff_dvd,hk]
  exact ⟨-((1-d) % 3991), by ring⟩

private theorem dilation3991 (d k : ℤ)
    (hk : k = 1 + 3990 * ((1-d) % 3991)) : k ≡ d [ZMOD 3991] := by
  rw [Int.modEq_iff_dvd,hk]
  exact ⟨-((1-d) % 3991) - ((1-d) / 3991), by omega⟩

private theorem collisionRow (e : Cell) (d k z : ℤ) (hz : z = d % 3990)
    (p : k ≡ d [ZMOD 13]) (hr : row e.1 ∣ d → 13 ∣ d) :
    k * pt e z ≡ d [ZMOD 13] := by
  have h₁ := (coord e z).2.1
  by_cases h : row e.1 ∣ d
  · have eq : a e.1 z = 0 := ite_eq_left (by rw [hz]; exact (row_dvd _ _).mpr h)
    have q : pt e z ≡ 0 [ZMOD 13] := Int.modEq_iff_dvd.mpr (by omega)
    have hh := hr h
    exact (p.mul q).trans (Int.modEq_iff_dvd.mpr (by simp [hh]))
  · have eq : a e.1 z = 9799440 := ite_eq_right (fun h' => h ((row_dvd _ _).mp (by rw [hz] at h'; exact h')))
    have q : pt e z ≡ 1 [ZMOD 13] := Int.modEq_iff_dvd.mpr (by omega)
    simpa only [mul_one] using p.mul q

private theorem collisionCol (e : Cell) (d k z : ℤ) (hz : z = d % 3990)
    (p : k ≡ d [ZMOD 307]) (hc : col e.2 ∣ d → 307 ∣ d) :
    k * pt e z ≡ d [ZMOD 307] := by
  have h₂ := (coord e z).2.2
  by_cases h : col e.2 ∣ d
  · have eq : b e.2 z = 0 := ite_eq_left (by rw [hz]; exact (col_dvd _ _).mpr h)
    have q : pt e z ≡ 0 [ZMOD 307] := Int.modEq_iff_dvd.mpr (by omega)
    have hh := hc h
    exact (p.mul q).trans (Int.modEq_iff_dvd.mpr (by simp [hh]))
  · have eq : b e.2 z = 6120660 := ite_eq_right (fun h' => h ((col_dvd _ _).mp (hz ▸ h')))
    have q : pt e z ≡ 1 [ZMOD 307] := Int.modEq_iff_dvd.mpr (by omega)
    simpa only [mul_one] using p.mul q

private theorem collisionBase (e : Cell) (d k z : ℤ) (hz : z = d % 3990)
    (p : k ≡ 1 [ZMOD 3990]) : k * pt e z ≡ d [ZMOD 3990] := by
  have h₀ := (coord e z).1
  have q : pt e z ≡ d [ZMOD 3990] := Int.modEq_iff_dvd.mpr (by omega)
  simpa only [one_mul] using p.mul q

private theorem collisionUnique {C : Set ℤ} (hp : ∀ t : ℤ, 15924090 ∣ t → ∀ x, x+t ∈ C ↔ x ∈ C)
    (e : Cell) (ht : Tiles (tile e) C) {x y : ℤ} (hx : x ∈ C) (hy : y ∈ C)
    (k : ℕ) (hk0 : 0 < k) (hk : k.Coprime (tile e).card) (z : ℤ)
    (lo : 0 ≤ z) (hi : z < 3990)
    (shift : 15924090 ∣ x-y-(k : ℤ)*pt e z) : pt e z = 0 := by
  have mem := (hp _ shift y).mpr hy
  rw [show y+(x-y-(k : ℤ)*pt e z) = x-(k : ℤ)*pt e z by ring] at mem
  have ez : pt e z ∈ tile e := Finset.mem_image.mpr
    ⟨z.toNat,Finset.mem_range.mpr (by omega),by rw [Int.toNat_of_nonneg lo]⟩
  have e0 : (0 : ℤ) ∈ tile e := Finset.mem_image.mpr
    ⟨0,Finset.mem_range.mpr (by decide),by simp [pt,a,b]⟩
  exact (tiles_dilate ht k hk0 hk x).unique ⟨ez,mem⟩ ⟨e0,by simpa using hx⟩

private theorem collisionConclude (d z : ℤ) (hz : z = d % 3990)
    (h : 3990 ∣ -z) : 3990 ∣ d := by omega

private theorem collide {C : Set ℤ} (hp : ∀ t : ℤ, 15924090 ∣ t → ∀ x, x+t ∈ C ↔ x ∈ C)
    (e : Cell) (ht : Tiles (tile e) C) {x y : ℤ} (hx : x ∈ C) (hy : y ∈ C)
    (hr : row e.1 ∣ x-y → 13 ∣ x-y) (hc : col e.2 ∣ x-y → 307 ∣ x-y) :
    3990 ∣ x-y := by
  let d := x-y
  let z := d % 3990
  let k := 1 + 3990 * ((1-d) % 3991).toNat
  have hk : k.Coprime (tile e).card := by
    rw [size]
    exact (Nat.coprime_add_mul_left_left _ _ _).mpr (Nat.coprime_one_left _)
  have ks : (k : ℤ) = 1 + 3990 * ((1-d) % 3991) := by
    simp only [k,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide : (3991 : ℤ) ≠ 0))]
  have p := dilation3991 d (k : ℤ) ks
  have r := collisionBase e d (k : ℤ) z rfl (dilation3990 d (k : ℤ) ks)
  have s := collisionRow e d (k : ℤ) z rfl (p.of_dvd (by decide)) hr
  have w := collisionCol e d (k : ℤ) z rfl (p.of_dvd (by decide)) hc
  have shift := collisionCRT _ r.dvd s.dvd w.dvd
  have eq := collisionUnique hp e ht hx hy k (by unfold k; omega) hk z
    (Int.emod_nonneg _ (by decide)) (Int.emod_lt_of_pos _ (by decide)) shift
  exact collisionConclude d z rfl (by simpa only [eq,zero_sub] using (coord e z).1)

private theorem alternatives {C : Set ℤ} (hp : ∀ t : ℤ, 15924090 ∣ t → ∀ x, x+t ∈ C ↔ x ∈ C)
    (ht : ∀ e, Tiles (tile e) C) {x y : ℤ} (hx : x ∈ C) (hy : y ∈ C)
    (bad : ¬ 3990 ∣ x-y) :
    (6 ∣ x-y ∧ ¬ 13 ∣ x-y) ∨ (665 ∣ x-y ∧ ¬ 307 ∣ x-y) := by
  by_contra no
  have r : (2 ∣ x-y → 13 ∣ x-y) ∨ (3 ∣ x-y → 13 ∣ x-y) := by omega
  have c : (5 ∣ x-y → 307 ∣ x-y) ∨ (7 ∣ x-y → 307 ∣ x-y) ∨
      (19 ∣ x-y → 307 ∣ x-y) := by
    by_cases h : 307 ∣ x-y
    · exact .inl (fun _ => h)
    · by_cases h5 : 5 ∣ x-y
      · by_cases h7 : 7 ∣ x-y
        · right; right
          intro h19
          apply False.elim
          apply no
          exact .inr ⟨by
            obtain ⟨a,ha⟩ := h5
            obtain ⟨b,hb⟩ := h7
            obtain ⟨c,hc⟩ := h19
            have h' : x-y = 35 * (3*b-2*a) := by linarith
            exact ⟨6*c-11*(3*b-2*a), by linarith⟩,h⟩
        · exact .inr (.inl (fun h => (h7 h).elim))
      · exact .inl (fun h => (h5 h).elim)
  obtain ⟨i,hi⟩ : ∃ i : Row, row i ∣ x-y → 13 ∣ x-y := by
    rcases r with h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
  obtain ⟨j,hj⟩ : ∃ j : Col, col j ∣ x-y → 307 ∣ x-y := by
    rcases c with h|h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  exact bad (collide hp (i,j) (ht _) hx hy hi hj)

/-- A graph modulo 3990 depending only on the input modulo q, with all
outputs in one residue class modulo r. Representatives can be arbitrary. -/
def Graph (C : Set ℤ) (q r : ℤ) : Prop :=
  ∃ f : ℤ → ℤ, (∀ x y, q ∣ x-y → 3990 ∣ f x - f y) ∧
    (∀ x y, r ∣ f x - f y) ∧ ∀ z, z ∈ C ↔ 3990 ∣ z - f z

private theorem graph_of_fibers {C : Set ℤ} (ht : Tiles (tile (0,0)) C)
    (q r : ℤ) (hq : q = 13 ∨ q = 307)
    (fixed : ∀ x ∈ C, ∀ y ∈ C, r ∣ x-y)
    (h : ∀ x ∈ C, ∀ y ∈ C, q ∣ x-y → 3990 ∣ x-y) : Graph C q r := by
  have hc : Nat.Coprime 3991 (tile (0,0)).card := by rw [size]; decide
  have cover := tiles_dilate ht 3991 (by decide) hc
  have exists_rep (z : ℤ) : ∃ c ∈ C, q ∣ z-c := by
    obtain ⟨w,⟨_,hw⟩,_⟩ := cover z
    exact ⟨z-3991*w,hw,by rcases hq with rfl|rfl <;> omega⟩
  choose f hf hqf using exists_rep
  refine ⟨f,fun x y he => h _ (hf x) _ (hf y) ?_,
    fun x y => fixed _ (hf x) _ (hf y),fun z => ⟨fun hz => h _ hz _ (hf z) (hqf z),?_⟩⟩
  · have hx := hqf x
    have hy := hqf y
    rcases hq with rfl|rfl <;> omega
  intro hz
  obtain ⟨w,⟨hw,hw'⟩,_⟩ := cover z
  change z-3991*w ∈ C at hw'
  have hd := h _ hw' _ (hf z) (by have := hqf z; rcases hq with rfl|rfl <;> omega)
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hw
  have jl := Finset.mem_range.mp hj
  have h0 := (coord (0,0) j).1
  have je : j = 0 := by omega
  simpa [je,pt,a,b] using hw'

private theorem necessary {C : Set ℤ} (hp : ∀ t : ℤ, 15924090 ∣ t → ∀ x, x+t ∈ C ↔ x ∈ C)
    (ht : ∀ e, Tiles (tile e) C) : Graph C 13 6 ∨ Graph C 307 665 := by
  have pair (x : ℤ) (hx : x ∈ C) (y : ℤ) (hy : y ∈ C) : 6 ∣ x-y ∨ 665 ∣ x-y := by
    by_cases h : 3990 ∣ x-y
    · omega
    · have := alternatives hp ht hx hy h; omega
  by_cases all : ∀ x ∈ C, ∀ y ∈ C, 6 ∣ x-y
  · left
    apply graph_of_fibers (ht _) 13 6 (.inl rfl) all
    intro x hx y hy hd
    by_contra bad
    have := alternatives hp ht hx hy bad
    have := all x hx y hy
    omega
  · push Not at all
    obtain ⟨x,hx,y,hy,ne⟩ := all
    have same (z : ℤ) (hz : z ∈ C) : 665 ∣ x-z := by
      have := pair x hx y hy
      have := pair x hx z hz
      have := pair y hy z hz
      omega
    right
    apply graph_of_fibers (ht _) 307 665 (.inr rfl)
    · intro v hv w hw
      have := same v hv
      have := same w hw
      omega
    intro v hv w hw hd
    by_contra bad
    have := alternatives hp ht hv hw bad
    have := same v hv
    have := same w hw
    omega


private theorem step_coord (e : Cell) (q r : ℤ)
    (qr : (q = 13 ∧ r = 6) ∨ (q = 307 ∧ r = 665))
    {x y : ℤ} (h : r ∣ x-y) : q ∣ pt e x - pt e y := by
  have hx := (coord e x).2
  have hy := (coord e y).2
  rcases qr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have he : row e.1 ∣ x ↔ row e.1 ∣ y := by unfold row; split <;> omega
    have : a e.1 x = a e.1 y := by simp only [a,he]
    omega
  · have he : col e.2 ∣ x ↔ col e.2 ∣ y := by
      unfold col
      split
      · omega
      · split <;> omega
    have : b e.2 x = b e.2 y := by simp only [b,he]
    omega

private theorem sufficient {C : Set ℤ} (q r : ℤ)
    (qr : (q = 13 ∧ r = 6) ∨ (q = 307 ∧ r = 665))
    (hg : Graph C q r) (e : Cell) : Tiles (tile e) C := by
  obtain ⟨f,hq,hr,mem⟩ := hg
  intro t
  let g := fun x => (t - f (t - pt e x)) % 3990
  have test (x : ℤ) (lo : 0 ≤ x) (hi : x < 3990) : t - pt e x ∈ C ↔ g x = x := by
    rw [mem]
    have := (coord e x).1
    unfold g
    omega
  have const (x y : ℤ) : g (g x) = g (g y) := by
    have h : r ∣ g x - g y := by
      have := hr (t - pt e x) (t - pt e y)
      unfold g
      rcases qr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega
    have eq := step_coord e q r qr h
    have hd := hq (t - pt e (g x)) (t - pt e (g y)) (by
      rw [sub_sub_sub_cancel_left]
      exact dvd_sub_comm.mp eq)
    exact Int.modEq_iff_dvd.mpr (by rw [sub_sub_sub_cancel_left]; exact hd)
  let x := g (g 0)
  have lo : 0 ≤ x := Int.emod_nonneg _ (by decide : (3990 : ℤ) ≠ 0)
  have hi : x < 3990 := Int.emod_lt_of_pos _ (by decide : (0 : ℤ) < 3990)
  refine ⟨pt e x,⟨Finset.mem_image.mpr ⟨x.toNat,Finset.mem_range.mpr (by omega),
    by rw [Int.toNat_of_nonneg lo]⟩,(test x lo hi).mpr (const (g 0) 0)⟩,?_⟩
  rintro z ⟨hz,hc⟩
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
  have yl := Finset.mem_range.mp hy
  have eq := (test y (by omega) (by omega)).mp hc
  have h := const y 0
  rw [eq,eq] at h
  exact congrArg (pt e) h

/-- Classification of all simultaneous complements with the specified period,
without requiring that it be their least period. -/
theorem classify (C : Set ℤ) :
    ((∀ t : ℤ, 15924090 ∣ t → ∀ x, x+t ∈ C ↔ x ∈ C) ∧
      ∀ e, Tiles (tile e) C) ↔ Graph C 13 6 ∨ Graph C 307 665 := by
  refine ⟨fun h => necessary h.1 h.2,fun h => ⟨?_,?_⟩⟩
  · intro t ht x
    rcases h with ⟨f,hq,_,mem⟩ | ⟨f,hq,_,mem⟩ <;>
      rw [mem,mem] <;> have := hq (x+t) x (by omega) <;> omega
  · exact h.elim (sufficient _ _ (.inl ⟨rfl,rfl⟩)) (sufficient _ _ (.inr ⟨rfl,rfl⟩))

theorem failure : ¬ ∃ C, (∀ e, Tiles (tile e) C) ∧ Fundamental C 15924090 := by
  rintro ⟨C,ht,hp⟩
  have h := necessary (C := C) (fun t => (hp.2 t).mpr) ht
  rcases h with ⟨f,hq,_,mem⟩ | ⟨f,hq,_,mem⟩
  · have div := (hp.2 51870).mp (by
      intro x
      rw [mem,mem]
      have := hq (x+51870) x (by omega)
      omega)
    exact (by decide : ¬ (15924090 : ℤ) ∣ 51870) div
  · have div := (hp.2 1224930).mp (by
      intro x
      rw [mem,mem]
      have := hq (x+1224930) x (by omega)
      omega)
    exact (by decide : ¬ (15924090 : ℤ) ∣ 1224930) div

/-- Compatibility at least period 3990 times 3991. -/
def Works (S : Finset (Finset ℤ)) : Prop :=
  ∃ C, (∀ A ∈ S, Tiles A C) ∧ Fundamental C (3990 * (3990 + 1))

/-- There are five distinct prime factors. -/
theorem count : (3990 : ℕ).primeFactors.card = 5 := by decide +kernel

/-- Every subfamily of at most ω(3990) tiles works, but the family does not. -/
theorem lattice_counterexample :
    ∃ S : Finset (Finset ℤ), S = Finset.univ.image tile ∧ S.card = 6 ∧ (∀ A ∈ S, A.card = 3990 ∧ Tiles A {z | (3990 : ℤ) ∣ z}) ∧
      (∀ T ⊆ S, T.card ≤ (3990 : ℕ).primeFactors.card → Works T) ∧ ¬ Works S := by
  classical
  let S := Finset.univ.image tile
  have bad : ¬ Works S := by
    rintro ⟨C,ht,hp⟩
    exact failure ⟨C,fun e => ht _ (Finset.mem_image.mpr ⟨e,Finset.mem_univ _,rfl⟩),hp⟩
  have inj : Function.Injective tile := by
    intro d e eq
    by_contra h
    apply failure
    refine ⟨witness d,fun i => ?_,least d⟩
    by_cases hi : i = d
    · rw [hi,eq]
      exact deletion d e (Ne.symm h)
    exact deletion d i hi
  have card : S.card = 6 := by
    unfold S
    rw [Finset.card_image_of_injective _ inj, Finset.card_univ]
    decide
  refine ⟨S,rfl,card,?_,?_,bad⟩
  · intro A h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    refine ⟨size i,sufficient 13 6 (.inl ⟨rfl,rfl⟩) ?_ i⟩
    exact ⟨fun _ => 0,by simp,by simp,by simp⟩
  · intro T sub bound
    have count : (3990 : ℕ).primeFactors.card = 5 := by decide +kernel
    obtain ⟨A,hA,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show T.card < S.card by omega)
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hA
    refine ⟨witness d,?_,least d⟩
    intro B hB
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp (sub hB)
    exact deletion d e (fun h => hn (h ▸ hB))

/-- A family violating the distinct-prime bound. -/
theorem counterexample :
    ∃ S : Finset (Finset ℤ), S.card = 6 ∧ (∀ A ∈ S, A.card = 3990) ∧
      (∀ T ⊆ S, T.card ≤ (3990 : ℕ).primeFactors.card → Works T) ∧ ¬ Works S := by
  obtain ⟨S,_,h,hA,small,bad⟩ := lattice_counterexample
  exact ⟨S,h,fun A ha => (hA A ha).1,small,bad⟩

end Atlas426.Newman.Grid

#print axioms Atlas426.Newman.Grid.count
#print axioms Atlas426.Newman.Grid.lattice_counterexample
#print axioms Atlas426.Newman.Grid.deletion
#print axioms Atlas426.Newman.Grid.least
#print axioms Atlas426.Newman.Grid.failure
#print axioms Atlas426.Newman.Grid.counterexample

#print axioms Atlas426.Newman.Grid.classify

namespace SixTiles

open Atlas426.Newman

private theorem bijective_iff (A : Finset ℤ) (C : Set ℤ) :
    Function.Bijective (fun p : ↥A × C => (p.1 : ℤ) + (p.2 : ℤ)) ↔ Tiles A C := by
  constructor
  · rintro ⟨inj,surj⟩ t
    obtain ⟨⟨⟨a,ha⟩,⟨c,hc⟩⟩,eq⟩ := surj t
    change a+c = t at eq
    refine ⟨a,⟨ha,by rwa [show t-a = c by omega]⟩,?_⟩
    rintro b ⟨hb,hd⟩
    have e : ((⟨b,hb⟩,⟨t-b,hd⟩) : ↥A × C) = (⟨a,ha⟩,⟨c,hc⟩) := inj
      (show b+(t-b) = a+c by omega)
    exact congrArg (fun p : ↥A × C => (p.1 : ℤ)) e
  · intro ht
    constructor
    · rintro ⟨⟨a,ha⟩,⟨c,hc⟩⟩ ⟨⟨b,hb⟩,⟨d,hd⟩⟩ eq
      change a+c = b+d at eq
      have ab := (ht (a+c)).unique (y₁ := a) (y₂ := b)
        ⟨ha,by simpa using hc⟩ ⟨hb,by rw [eq]; simpa using hd⟩
      exact Prod.ext (Subtype.ext ab) (Subtype.ext (show c = d by omega))
    · intro t
      obtain ⟨a,⟨ha,hc⟩,_⟩ := ht t
      exact ⟨(⟨a,ha⟩,⟨t-a,hc⟩),show a+(t-a) = t by omega⟩

/-- A common complement of prescribed least period, using the addition bijection. -/
def Compatible (S : Finset (Finset ℤ)) (P : ℤ) : Prop :=
  ∃ C : Set ℤ, (∀ A ∈ S, Function.Bijective (fun p : ↥A × C => (p.1 : ℤ) + (p.2 : ℤ))) ∧
    0 < P ∧ ∀ t : ℤ, (∀ x : ℤ, x+t ∈ C ↔ x ∈ C) ↔ P ∣ t

/-- Six integer tiles share a lattice complement. Every proper subfamily
admits the prescribed least period, but the full family excludes it. -/
theorem obstruction :
    ∃ (m : ℕ) (S : Finset (Finset ℤ)), m = 3990 ∧ S.card = 6 ∧
      m.primeFactors.card < S.card ∧
      (∀ A ∈ S, A.card = m ∧ Function.Bijective
        (fun p : ↥A × {z : ℤ // (m : ℤ) ∣ z} => (p.1 : ℤ) + (p.2 : ℤ))) ∧
      (∀ T ⊂ S, Compatible T ((m : ℤ) * (m+1))) ∧
      ¬ Compatible S ((m : ℤ) * (m+1)) := by
  classical
  have trans (T : Finset (Finset ℤ)) :
      Compatible T (3990 * (3990+1)) ↔ Grid.Works T := by
    simp only [Compatible,bijective_iff,Grid.Works,Fundamental]
  have eq : (3990 : ℕ).primeFactors.card = 5 := by decide +kernel
  obtain ⟨S,_,card,sz,small,bad⟩ := Grid.lattice_counterexample
  refine ⟨3990,S,rfl,card,by rw [eq,card]; decide,?_,?_,fun h => bad ((trans S).mp h)⟩
  · intro A hA
    exact ⟨(sz A hA).1,(bijective_iff A {z | (3990 : ℤ) ∣ z}).mpr (sz A hA).2⟩
  · intro T hT
    have := Finset.card_lt_card hT
    exact (trans T).mpr (small T hT.1 (by omega))

end SixTiles

#print axioms SixTiles.obstruction
