import Orbits

namespace ThreeMarks.DP
open Equiv Finset
abbrev Row := D → D
abbrev Grid := D → Row
def sg1 (p : Perm D) : ℤ := Perm.sign p
def bit (x y : D) : ℤ := if x = y then 1 else 0
def agrees (q : Board D) (i : D) (r : Row) : ℤ := ∏ j, bit (r j) (q j i)
def put (i : D) (v : Row) (p : Row) : Row :=
  fun j => if hole i j then v i else p j
def gate (i : D) (u : Row) (p : Row) : ℤ :=
  if i < 3 then bit (p i) (u i) else 1
def term (u v : Row) (q : Board D) (i : D) (p : Perm D) : ℤ :=
  sg1 p * gate i u p * agrees q i (put i v p)
def valAt (k : ℕ) (A : Grid) (u v : Row) (q : Board D) (i : D) : ℤ :=
  if i.val < k then agrees q i (A i) else ∑ p, term u v q i p
def F (k : ℕ) (A : Grid) (u v : Row) : ℤ :=
  ∑ q, sg ℤ q * ∏ i, valAt k A u v q i

def tr (u : Row) : Triple := (u 0,u 1,u 2)

lemma gates (p : Board D) (u : Row) :
    ∏ i, gate i u (p i) = if key p = tr u then 1 else 0 := by
  simp [gate, bit, Fin.prod_univ_succ, key, tr, ite_and]
  split_ifs <;> rfl

lemma factor (p q : Board D) (v : Row) (i : D) :
    agrees q i (put i v (p i)) =
    gate i v (fun j => q j i) *
    ∏ j, if hole i j then 1 else (1 : M ℤ) (p i j) (q j i) := by
  have e (j : D) : bit (put i v (p i) j) (q j i) =
      (if j = i then gate i v (fun t => q t i) else 1) *
      (if hole i j then 1 else (1 : M ℤ) (p i j) (q j i)) := by
    by_cases eq : j = i
    · subst j
      by_cases h : i < 3 <;> simp [put, bit, gate, Matrix.one_apply, hole, h, eq_comm]
    · simp [put, bit, Matrix.one_apply, hole, eq, Ne.symm eq]
  simp only [agrees, e, prod_mul_distrib]
  simp

theorem start (A : Grid) (u v : Row) :
    F 0 A u v = coeff (tr u) (tr v) := by
  simp only [F, valAt, Nat.not_lt_zero, ite_false, prod_univ_sum, Fintype.piFinset_univ,
    mul_sum, coeff]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  have eq : ∏ i, gate i v (fun j => q j i) = ∏ i, gate i v (q i) := by
    apply prod_congr rfl
    intro i _
    simp [gate]
  simp only [term, factor, prod_mul_distrib, eq, gates, sg1, weight, sg, Int.cast_id]
  by_cases a : key p = tr u <;> by_cases b : key q = tr v <;> simp only [a, b, and_self, and_false, false_and, ite_true, ite_false] <;> ring

theorem step (k : D) (A : Grid) (u v : Row) :
    F k.val A u v =
      ∑ p : Perm D, sg1 p * gate k u p *
        F (k.val+1) (Function.update A k (put k v p)) u v := by
  unfold F
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [← mul_prod_erase _ _ (mem_univ k), valAt, ite_eq_right (lt_irrefl _),
    sum_mul, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [← mul_prod_erase _ (valAt _ _ _ _ _ ) (mem_univ k), valAt,
    ite_eq_left (Nat.lt_succ_self _), Function.update_self]
  have h : ∏ i ∈ univ.erase k, valAt (k.val+1) (Function.update A k (put k v p)) u v q i =
      ∏ i ∈ univ.erase k, valAt k.val A u v q i := by
    refine prod_congr rfl fun i hi => ?_
    have ne := (mem_erase.mp hi).1
    have iff : i.val < k.val+1 ↔ i.val < k.val := by have hne : i.val ≠ k.val := fun h => ne (Fin.ext h); omega
    simp [valAt, iff, ne]
  rw [h, term]
  ring

theorem zero (k : ℕ) (A : Grid) (u v : Row) (i r j : D)
    (hi : i.val < k) (hr : r.val < k) (hne : i ≠ r) (eq : A i j = A r j) :
    F k A u v = 0 := by
  apply sum_eq_zero
  intro q _
  have zap (t : D) (ht : t.val < k) (ne : A t j ≠ q j t) : valAt k A u v q t = 0 := by
    rw [valAt, ite_eq_left ht, agrees]
    exact prod_eq_zero (mem_univ j) (by simp [bit, ne])
  by_cases h : A i j = q j i
  · have hh : A r j ≠ q j r := fun e => hne ((q j).injective (h.symm.trans (eq.trans e)))
    rw [prod_eq_zero (mem_univ r) (zap r hr hh), mul_zero]
  · rw [prod_eq_zero (mem_univ i) (zap i hi h), mul_zero]

theorem terminal (A : Grid) (u v : Row) (p : Board D) (hp : ∀ i j, A i j = p j i) :
    F 6 A u v = sg ℤ p := by
  unfold F
  rw [sum_eq_single p]
  · simp [valAt, show ∀ i : D, i.val < 6 from fun i => i.isLt, agrees, bit, hp]
  · intro q _ hn
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
    obtain ⟨i,hi⟩ := not_forall.mp (mt Equiv.ext hj)
    have h : valAt 6 A u v q i = 0 := by
      rw [valAt, ite_eq_left i.isLt, agrees]
      exact prod_eq_zero (mem_univ j) (by simp [bit, hp, Ne.symm hi])
    rw [prod_eq_zero (mem_univ i) h, mul_zero]
  · simp
end ThreeMarks.DP
