module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-! A two-layer identity at degree four. Inputs are supports of Boolean vectors. -/
namespace FourBias
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A real multilinear polynomial of degree at most d evaluated on the cube.
The squarefree monomial indexed by s is 1 exactly when s ⊆ x. -/
def Degree (d : ℕ) (f : Finset ι → Bool) : Prop :=
  ∃ p : Finset ι → ℝ, (∀ s, d < s.card → p s = 0) ∧
    ∀ x, (if f x then (1 : ℝ) else 0) = ∑ s ∈ x.powerset, p s

/-- Zero at the empty input, one on every singleton. -/
def Full (f : Finset ι → Bool) := f ∅ = false ∧ ∀ i, f {i} = true

/-- Number of inputs where the value is true. -/
def mass (f : Finset ι → Bool) : ℤ := ∑ x, if f x then 1 else 0

def defects (f : Finset ι → Bool) : ℤ :=
  (∑ i, ∑ j, if i ≠ j ∧ f {i,j} = false then 1 else 0) +
  2 * ∑ i, if f (univ.erase i) = false then 1 else 0

-- Target: full degree ≤ 4 implies n ≤ 9. At n = 9 the antipode is zero,
-- and 2 * mass + 32 * defects = 576, with 0 ≤ defects ≤ 6.
def g (f : Finset ι → Bool) (x : Finset ι) : ℤ := if f x then -8 else 8

def sign (s : Finset ι) (i : ι) : ℤ := if i ∈ s then -1 else 1

def chi (s x : Finset ι) : ℤ := ∏ i ∈ x, sign s i

omit [Fintype ι] in
theorem swap (s x : Finset ι) : chi s x = chi x s := by
  unfold chi sign
  rw [prod_ite_mem,prod_ite_mem,inter_comm]

omit [Fintype ι] in
theorem integral {f : Finset ι → Bool} (h : Degree 4 f) :
    ∃ p : Finset ι → ℤ, (∀ s, 4 < s.card → p s = 0) ∧
      ∀ x, (if f x then (1 : ℤ) else 0) = ∑ s ∈ x.powerset, p s := by
  obtain ⟨p,hp,e⟩ := h
  have each (s : Finset ι) : ∃ z : ℤ, (z : ℝ) = p s := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      have a (t : Finset ι) : ∃ z : ℤ, (z : ℝ) = if t ⊂ s then p t else 0 := by
        by_cases b : t ⊂ s
        · rw [ite_eq_left b]; exact ih t b
        · exact ⟨0, by simp [b]⟩
      choose u hu using a
      refine ⟨(if f s then 1 else 0) - ∑ t ∈ s.powerset.erase s, u t, ?_⟩
      push_cast
      rw [e, ← sum_erase_add _ p (show s ∈ s.powerset by simp)]
      have r : ∑ t ∈ s.powerset.erase s, (u t : ℝ) = ∑ t ∈ s.powerset.erase s, p t := by
        apply sum_congr rfl
        intro t ht
        obtain ⟨hne,hm⟩ := mem_erase.mp ht
        rw [hu, ite_eq_left (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hm,hne⟩)]
      rw [r]
      ring
  choose a ha using each
  refine ⟨a,fun s hs => ?_,fun x => ?_⟩
  · apply Int.cast_injective (α := ℝ)
    rw [ha,hp s hs,Int.cast_zero]
  · apply Int.cast_injective (α := ℝ)
    push_cast
    simp only [ha,e]

omit [Fintype ι] in
theorem mono (s x : Finset ι) :
    (∑ t ∈ s.powerset, (-1 : ℤ)^t.card * chi t x) =
      if s ⊆ x then (2 : ℤ)^s.card else 0 := by
  have eq : (∑ t ∈ s.powerset, (-1 : ℤ)^t.card * chi t x) =
      ∏ i ∈ s, (1 + (-1 : ℤ)*sign x i) := by
    rw [prod_one_add]
    apply sum_congr rfl
    intro t _
    rw [prod_mul_distrib,prod_const,swap]
    rfl
  rw [eq]
  by_cases h : s ⊆ x
  · rw [ite_eq_left h,← prod_const]
    apply prod_congr rfl
    intro i hi
    norm_num [sign,h hi]
  · rw [ite_eq_right h]
    obtain ⟨i,hi,hx⟩ := not_subset.mp h
    exact prod_eq_zero hi (by norm_num [sign,hx])

theorem spectrum {f : Finset ι → Bool} (h : Degree 4 f) :
    ∃ w : Finset ι → ℤ, (∀ s, 4 < s.card → w s = 0) ∧
      ∀ x, g f x = ∑ s, w s * chi s x := by
  obtain ⟨p,hp,e⟩ := integral h
  let a (s : Finset ι) := p s * (2 : ℤ)^(4-s.card)
  let v (s t : Finset ι) := if t ∈ s.powerset then a s * (-1 : ℤ)^t.card else 0
  refine ⟨fun t => (if t = ∅ then 8 else 0) - ∑ s, v s t, ?_, ?_⟩
  · intro t ht
    have ne : t ≠ ∅ := by intro r; simp [r] at ht
    dsimp only
    rw [ite_eq_right ne, sum_eq_zero, sub_zero]
    intro s _
    unfold v
    split
    · rename_i m
      have l := card_le_card (mem_powerset.mp m)
      simp [a,hp s (by omega)]
    · rfl
  intro x
  have row (s : Finset ι) : (∑ t, v s t * chi t x) =
      if s ∈ x.powerset then 16 * p s else 0 := by
    simp only [v,ite_mul,zero_mul,← sum_filter]
    rw [show univ.filter (fun t => t ∈ s.powerset) = s.powerset by ext; simp]
    simp only [mul_assoc,← mul_sum]
    simp only [mono,mem_powerset]
    split
    · by_cases l : 4 < s.card
      · simp [a,hp s l]
      · unfold a
        rw [mul_assoc,← pow_add,show 4-s.card+s.card=4 by omega]
        ring
    · simp
  simp only [sub_mul,sum_sub_distrib,ite_mul,zero_mul,sum_mul]
  rw [sum_comm (f := fun t s => v s t * chi t x)]
  simp only [row,← sum_filter]
  rw [show univ.filter (fun s => s ∈ x.powerset) = x.powerset by ext; simp,
      ← mul_sum x.powerset p,← e]
  rw [show univ.filter (fun s : Finset ι => s = ∅) = {∅} by ext; simp, sum_singleton, swap]
  simp [g,chi]
  split <;> norm_num

theorem orth (s t : Finset ι) :
    (∑ x, chi s x * chi t x) = if s = t then (2 : ℤ)^Fintype.card ι else 0 := by
  have eq : (∑ x, chi s x * chi t x) = ∏ i, (1 + sign s i * sign t i) := by
    rw [prod_one_add,powerset_univ]
    simp only [prod_mul_distrib,chi]
  rw [eq]
  split
  · subst t
    rw [← card_univ, ← prod_const]
    apply prod_congr rfl
    intro i _
    unfold sign
    split <;> norm_num
  · rename_i h
    have m : ∃ i, ¬ (i ∈ s ↔ i ∈ t) := by
      by_contra! c
      exact h (Finset.ext c)
    obtain ⟨i,hi⟩ := m
    apply prod_eq_zero (mem_univ i)
    unfold sign
    split <;> split <;> first | norm_num; done | tauto

variable {f : Finset ι → Bool} {w : Finset ι → ℤ}

theorem coeff (e : ∀ x, g f x = ∑ s, w s * chi s x) (t : Finset ι) :
    ∑ x, g f x * chi t x = w t * 2^Fintype.card ι := by
  simp only [e,sum_mul,mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum,orth,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]

theorem energy (e : ∀ x, g f x = ∑ s, w s * chi s x) :
    ∑ s, w s ^ 2 = 64 := by
  have a : ∑ x, g f x * g f x = 64 * 2^Fintype.card ι := by
    have j (x) : g f x * g f x = 64 := by unfold g; split <;> norm_num
    simp [j,Fintype.card_finset,mul_comm]
  have eq (x) : g f x * g f x = ∑ s, w s * (g f x * chi s x) := by
    conv => lhs; rhs; rw [e]
    rw [mul_sum]
    apply sum_congr rfl
    intros
    ring
  simp only [eq] at a
  rw [sum_comm] at a
  simp only [← mul_sum,coeff e] at a
  simp only [← mul_assoc,← sq,← sum_mul] at a
  exact mul_right_cancel₀ (by positivity : (2:ℤ)^Fintype.card ι ≠ 0) a

theorem total (e : ∀ x, g f x = ∑ s, w s * chi s x) :
    (8 - w ∅) * 2^Fintype.card ι = 16 * mass f := by
  have a := coeff e ∅
  have b (x) : g f x * chi ∅ x = 8 - 16 * (if f x then (1:ℤ) else 0) := by
    rw [swap]
    simp [chi,g]
    split <;> norm_num
  simp only [b,sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_finset,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat] at a
  unfold mass
  linarith

def K (s : Finset ι) : ℤ := Fintype.card ι - 2 * (s.card : ℤ)
def eps (s : Finset ι) : ℤ := (-1 : ℤ)^s.card

theorem oneSum (s : Finset ι) : ∑ i, chi s {i} = K s := by
  have e (i : ι) : chi s {i} = 1 - 2 * (if i ∈ s then (1:ℤ) else 0) := by
    simp only [chi,prod_singleton,sign]
    split <;> norm_num
  simp only [e,sum_sub_distrib,← mul_sum,sum_boole,sum_const,card_univ,nsmul_eq_mul,mul_one,K]
  rw [show univ.filter (fun i => i ∈ s) = s by ext; simp]

theorem last (s : Finset ι) : chi s univ = eps s := by
  rw [swap]
  simp [chi,sign,eps]

theorem penult (s : Finset ι) (i : ι) : chi s (univ.erase i) = eps s * chi s {i} := by
  rw [← last]
  unfold chi
  rw [prod_singleton,← prod_erase_mul _ _ (mem_univ i),mul_assoc]
  have a : sign s i * sign s i = 1 := by unfold sign; split <;> norm_num
  rw [a,mul_one]

theorem firstMoment (h : Full f) (e : ∀ x, g f x = ∑ s, w s * chi s x) :
    ∑ s, w s * K s = -8 * Fintype.card ι := by
  have r : ∑ i, g f {i} = -8 * Fintype.card ι := by simp [g,h.2,mul_comm]
  simp only [e] at r
  rw [sum_comm] at r
  simpa only [← mul_sum, oneSum] using r

theorem oppMoment (e : ∀ x, g f x = ∑ s, w s * chi s x) :
    ∑ s, w s * (eps s * K s) = -8 * Fintype.card ι +
      16 * ∑ i, if f (univ.erase i) = false then (1:ℤ) else 0 := by
  have eq (i : ι) : g f (univ.erase i) =
      -8 + 16 * (if f (univ.erase i) = false then (1:ℤ) else 0) := by
    cases t : f (univ.erase i) <;> norm_num [g,t]
  have a := sum_congr (s₁ := univ) rfl (fun i _ => eq i)
  simp only [e,penult,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at a
  rw [sum_comm] at a
  simpa only [← mul_sum,oneSum, mul_comm (Fintype.card ι : ℤ)] using a

def two (i j : ι) : Finset ι := if i = j then ∅ else {i,j}

theorem secondMoment (h : Full f) (e : ∀ x, g f x = ∑ s, w s * chi s x) :
    ∑ s, w s * (K s)^2 = 16 * Fintype.card ι - 8 * (Fintype.card ι : ℤ)^2 +
      16 * ∑ i, ∑ j, if i ≠ j ∧ f {i,j} = false then (1:ℤ) else 0 := by
  have eq (s : Finset ι) (i j : ι) : chi s (two i j) = chi s {i} * chi s {j} := by
    by_cases t : i = j
    · subst j
      simp only [two,ite_true,chi,prod_empty,prod_singleton,sign]
      split <;> norm_num
    · simp only [two,ite_eq_right t,chi,prod_insert (show i ∉ ({j} : Finset ι) by simpa),prod_singleton]
  have a (i j : ι) : g f (two i j) = (if i = j then 16 else 0) - 8 +
      16 * (if i ≠ j ∧ f {i,j} = false then (1:ℤ) else 0) := by
    by_cases t : i = j
    · subst j; norm_num [g,two,h.1]
    · cases v : f {i,j} <;> norm_num [g,two,t,v]
  have r : (∑ i, ∑ j, g f (two i j)) = ∑ s, w s * (K s)^2 := by
    simp only [e,eq]
    conv => lhs; arg 2; ext i; rw [sum_comm]
    rw [sum_comm]
    simp only [← mul_sum, oneSum,← sum_mul,sq]
  rw [← r]
  simp only [a,sum_add_distrib,sum_sub_distrib,sum_ite_eq,mem_univ,ite_true,sum_const,card_univ,
    nsmul_eq_mul,← mul_sum]
  ring

theorem atZero (h : Full f) (e : ∀ x, g f x = ∑ s, w s * chi s x) :
    ∑ s, w s = 8 := by simpa [chi,g,h.1] using (e ∅).symm

theorem atTop (e : ∀ x, g f x = ∑ s, w s * chi s x) :
    ∑ s, w s * eps s = 8 - 16 * (if f univ then 1 else 0) := by
  have t := e univ
  simp only [last] at t
  rw [← t]
  unfold g
  split <;> norm_num

set_option maxHeartbeats 1200000

/-- Interpolation on the five possible levels. -/
theorem identity (h : Full f) (e : ∀ x, g f x = ∑ s, w s * chi s x)
    (d : ∀ s, 4 < s.card → w s = 0) :
    let n : ℤ := Fintype.card ι
    2*w ∅ = n^2 - 11*n + 16 + 2*(n-5)*(if f univ then 1 else 0) + defects f := by
  let n : ℤ := Fintype.card ι
  have eq (s : Finset ι) :
      w s * (K s)^2 + 2 * (w s * (eps s * K s)) + (10-2*n)*(w s * K s) +
      (n^2-10*n+22)*w s + (10-2*n)*(w s * eps s) =
      if s = ∅ then 32 * w ∅ else 0 := by
    by_cases b : s = ∅
    · subst s
      simp [K,eps,n]
      ring
    rw [ite_eq_right b]
    by_cases t : 4 < s.card
    · simp [d s t]
    have u := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr b)
    have cases : s.card = 1 ∨ s.card = 2 ∨ s.card = 3 ∨ s.card = 4 := by omega
    rcases cases with q|q|q|q <;> simp [K,eps,n,q] <;> ring
  have a := sum_congr (s₁ := univ) rfl (fun s _ => eq s)
  simp only [sum_add_distrib,← mul_sum,secondMoment h e,oppMoment e,firstMoment h e,
    atZero h e,atTop e,sum_ite_eq',mem_univ,ite_true] at a
  dsimp only [n] at a
  dsimp only [defects]
  linarith only [a]

theorem budget (h : Full f) (e : ∀ x, g f x = ∑ s, w s * chi s x)
    (d : ∀ s, 4 < s.card → w s = 0) :
    w ∅ ^ 2 + 3 * w ∅ + 8 * (Fintype.card ι : ℤ) + 8 * (if f univ then 1 else 0) ≤ 88 := by
  let n : ℤ := Fintype.card ι
  have q (v : ℤ) : v ≤ v^2 ∧ -v ≤ v^2 := by
    rcases le_or_gt 0 v with l|l
    · by_cases a : v = 0
      · simp [a]
      have : 1 ≤ v := by omega
      constructor <;> nlinarith
    · have : v ≤ -1 := by omega
      constructor <;> nlinarith
  have eq (s : Finset ι) : (n-5)*w s - w s * K s - w s * eps s +
      (if s = ∅ then 2*(w ∅ ^ 2 + 3*w ∅) else 0) ≤ 2*w s ^ 2 := by
    by_cases b : s = ∅
    · subst s
      simp [K,eps,n]
      exact le_of_eq (by ring)
    rw [ite_eq_right b]
    by_cases t : 4 < s.card
    · simp [d s t]
    have u := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr b)
    have cases : s.card = 1 ∨ s.card = 2 ∨ s.card = 3 ∨ s.card = 4 := by omega
    rcases cases with z|z|z|z <;> simp [K,eps,n,z] <;> linarith only [(q (w s)).1,(q (w s)).2]
  have a := sum_le_sum (s := univ) (fun s _ => eq s)
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,firstMoment h e,atZero h e,atTop e,
    sum_ite_eq',mem_univ,ite_true,energy e] at a
  dsimp only [n] at a
  linarith only [a]

theorem defect_nonneg (f : Finset ι → Bool) : 0 ≤ defects f := by
  unfold defects
  apply add_nonneg
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num
  · exact mul_nonneg (by decide) (sum_nonneg fun _ _ => by split <;> norm_num)

/-- Two boundary layers determine the entire Hamming weight at dimension nine.
The defect count uses ordered pairs and twice the number of missing neighbors
of the antipode. -/
theorem nine (h : Full f) (p : Degree 4 f) (n : Fintype.card ι = 9) :
    f univ = false ∧ mass f + 16 * defects f = 288 ∧
    (mass f = 192 ∨ mass f = 224 ∨ mass f = 256 ∨ mass f = 288) := by
  obtain ⟨w,d,e⟩ := spectrum p
  have u := identity h e d
  have v := budget h e d
  have a := defect_nonneg f
  have r := total e
  dsimp only at u
  rw [n] at u v r
  norm_num at u v r
  have b : 0 ≤ (if f univ then (8:ℤ) else 0) := by split <;> decide
  have l : w ∅ ≤ 2 := by
    by_contra! k
    have : 3 ≤ w ∅ := by omega
    nlinarith only [v,this,b]
  cases t : f univ <;> simp [t] at u ⊢ <;> omega

end FourBias

namespace FourBias
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The number of ordered pairs of different coordinates that give zero. -/
def pairs (f : Finset ι → Bool) : ℤ :=
  ∑ i, ∑ j, if i ≠ j ∧ f {i,j} = false then 1 else 0

/-- Minus the fourth mixed difference at zero on s, for s of size four. -/
def top (f : Finset ι → Bool) (s : Finset ι) : ℤ :=
  -∑ x ∈ s.powerset, (-1 : ℤ)^x.card * (if f x then 1 else 0)

/-- Number of sets of size four with nonzero fourth mixed difference. -/
def count (f : Finset ι → Bool) : ℤ :=
  ∑ s, if s.card = 4 ∧ top f s ≠ 0 then 1 else 0

variable {f : Finset ι → Bool} {w : Finset ι → ℤ}

omit [Fintype ι] in
theorem alternating (s t : Finset ι) :
    ∑ x ∈ s.powerset, (-1 : ℤ)^x.card * chi t x =
    if s ⊆ t then (2:ℤ)^s.card else 0 := by
  simpa only [swap t] using mono s t

theorem top_eq (e : ∀ x, g f x = ∑ t, w t * chi t x)
    (d : ∀ t, 4 < t.card → w t = 0) (s : Finset ι) (k : s.card = 4) :
    top f s = w s := by
  have a : ∑ x ∈ s.powerset, (-1:ℤ)^x.card * g f x = 16 * top f s := by
    have z := alternating s ∅
    have l : ¬ s ⊆ ∅ := by simp; intro r; simp [r] at k
    rw [ite_eq_right l] at z
    have eq (x : Finset ι) : (-1:ℤ)^x.card * g f x =
        8*((-1:ℤ)^x.card * chi ∅ x) -
          16*((-1:ℤ)^x.card * (if f x then 1 else 0)) := by
      rw [swap,show chi x ∅ = 1 by simp [chi]]
      unfold g
      split <;> ring
    simp only [eq,sum_sub_distrib,← mul_sum,z,top]
    ring
  have r (x : Finset ι) : (-1:ℤ)^x.card * g f x =
      ∑ t, w t * ((-1:ℤ)^x.card * chi t x) := by
    rw [e,mul_sum]
    apply sum_congr rfl
    intros
    ring
  simp only [r] at a
  rw [sum_comm] at a
  simp only [← mul_sum,alternating] at a
  rw [sum_eq_single s] at a
  · rw [ite_eq_left (Subset.refl _),k] at a
    linarith
  · intro t _ ne
    split
    · rename_i h
      have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h,Ne.symm ne⟩)
      rw [d t (by omega),zero_mul]
    · ring
  · simp

theorem fourthSum (h : Full f) (e : ∀ x, g f x = ∑ t, w t * chi t x)
    (d : ∀ t, 4 < t.card → w t = 0) (n : Fintype.card ι = 9) (b : f univ = false) :
    (∑ s, if s.card = 4 then w s else 0) = 26 - w ∅ + pairs f := by
  have eq (s : Finset ι) :
      w s * K s ^ 2 - 10 * (w s * K s) + 23 * w s + 2 * (w s * eps s) =
      16 * (if s = ∅ then w ∅ else 0) + 16 * (if s.card = 4 then w s else 0) := by
    by_cases u : s = ∅
    · subst s
      norm_num [K,eps,n]
      ring
    rw [ite_eq_right u]
    by_cases t : 4 < s.card
    · simp [d s t]
    have pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr u)
    have cases : s.card = 1 ∨ s.card = 2 ∨ s.card = 3 ∨ s.card = 4 := by omega
    rcases cases with z|z|z|z <;> norm_num [K,eps,n,z] <;> ring
  have v := sum_congr (s₁ := univ) rfl (fun s _ => eq s)
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,secondMoment h e,
    firstMoment h e,atZero h e,atTop e,sum_ite_eq',mem_univ,ite_true] at v
  rw [n,b] at v
  norm_num at v
  norm_num [pairs]
  linarith only [v]

end FourBias

namespace FourBias
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Not all equal. -/
def gate (a b c : Bool) := !((a == b) && (b == c))

def Poly (d : ℕ) (f : Finset ι → ℝ) : Prop :=
  ∃ p : Finset ι → ℝ, (∀ s, d < s.card → p s = 0) ∧
    ∀ x, f x = ∑ s ∈ x.powerset, p s

variable {a b : Finset ι → ℝ} {d e : ℕ}

omit [Fintype ι] [DecidableEq ι] in
theorem plus (ha : Poly d a) (hb : Poly d b) :
    Poly d (fun x => a x + b x) := by
  obtain ⟨p,hp,u⟩ := ha
  obtain ⟨q,hq,v⟩ := hb
  exact ⟨fun s => p s + q s,fun s h => by simp [hp s h,hq s h],
    fun x => by simp only [sum_add_distrib,u,v]⟩

omit [Fintype ι] [DecidableEq ι] in
theorem minus (ha : Poly d a) (hb : Poly d b) :
    Poly d (fun x => a x - b x) := by
  obtain ⟨p,hp,u⟩ := ha
  obtain ⟨q,hq,v⟩ := hb
  exact ⟨fun s => p s - q s,fun s h => by simp [hp s h,hq s h],
    fun x => by simp only [sum_sub_distrib,u,v]⟩

omit [Fintype ι] [DecidableEq ι] in
private theorem twice (ha : Poly d a) : Poly (d+d) a := by
  obtain ⟨p,hp,u⟩ := ha
  exact ⟨p,fun s h => hp s (by omega),u⟩

theorem times (ha : Poly d a) (hb : Poly e b) :
    Poly (d+e) (fun x => a x * b x) := by
  obtain ⟨p,hp,u⟩ := ha
  obtain ⟨q,hq,v⟩ := hb
  refine ⟨fun s => ∑ i, ∑ j, if i ∪ j = s then p i * q j else 0,?_,?_⟩
  · intro s l
    apply sum_eq_zero
    intro i _
    apply sum_eq_zero
    intro j _
    split
    · subst s
      have := card_union_le i j
      by_cases t : d < i.card
      · simp [hp i t]
      · simp [hq j (by omega)]
    · rfl
  intro x
  dsimp only
  rw [u,v,sum_mul_sum,sum_comm (s := x.powerset) (t := univ)]
  conv => rhs; arg 2; ext i; rw [sum_comm]
  simp only [sum_ite_eq,mem_powerset,union_subset_iff]
  rw [← show univ.filter (fun i => i ⊆ x) = x.powerset by ext; simp]
  simp only [sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases t : i ⊆ x <;> simp [t]

def bit (i : ι) (x : Finset ι) := decide (i ∈ x)

omit [Fintype ι] in
theorem coordinate (i : ι) : Degree 1 (bit i) := by
  refine ⟨fun s => if s = {i} then 1 else 0,?_,?_⟩
  · intro s hs
    dsimp only
    split
    · subst s; simp at hs
    · rfl
  · intro x
    rw [sum_ite_eq']
    simp [bit]

theorem compose {f g h : Finset ι → Bool} (a' : Degree d f) (b' : Degree d g) (c' : Degree d h) :
    Degree (d+d) (fun x => gate (f x) (g x) (h x)) := by
  let v (u : Finset ι → Bool) (x : Finset ι) : ℝ := if u x then 1 else 0
  have F : Poly d (v f) := a'
  have G : Poly d (v g) := b'
  have H : Poly d (v h) := c'
  have p := minus (twice (plus (plus F G) H))
    (plus (plus (times F G) (times G H)) (times F H))
  obtain ⟨q,hq,r⟩ := p
  refine ⟨q,hq,fun x => ?_⟩
  rw [← r]
  unfold v
  dsimp only
  by_cases hf : f x = true <;> by_cases hg : g x = true <;> by_cases hh : h x = true <;>
    simp only [Bool.not_eq_true] at * <;> norm_num [gate,hf,hg,hh]

def triple (i j k : Fin 9) (x : Finset (Fin 9)) := gate (bit i x) (bit j x) (bit k x)
def example9 (x : Finset (Fin 9)) :=
  gate (triple 0 1 2 x) (triple 3 4 5 x) (triple 6 7 8 x)

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

theorem exampleFull : Full example9 := by unfold Full; decide +kernel

theorem exampleDegree : Degree 4 example9 :=
  compose (compose (coordinate 0) (coordinate 1) (coordinate 2))
    (compose (coordinate 3) (coordinate 4) (coordinate 5))
    (compose (coordinate 6) (coordinate 7) (coordinate 8))

end FourBias

namespace FourBias
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {f : Finset ι → Bool} {w : Finset ι → ℤ}

def slack (w : Finset ι → ℤ) (s : Finset ι) : ℤ :=
  2*w s ^ 2 + 4*(if s.card = 4 ∧ w s ≠ 0 then 1 else 0) -
  (4*w s - w s * K s - w s * eps s +
    (if s = ∅ then 2*(w ∅ ^ 2 + 3*w ∅) else 0) +
    4*(if s.card = 4 then w s else 0))

theorem zeroShape (d : ∀ s, 4 < s.card → w s = 0) (n : Fintype.card ι = 9)
    (s : Finset ι) :
    0 ≤ slack w s ∧ (slack w s = 0 →
      (s.card = 1 ∨ s.card = 2 → w s = -1 ∨ w s = 0) ∧
      (s.card = 3 → w s = 0 ∨ w s = 1) ∧
      (s.card = 4 → w s = 0 ∨ w s = 1 ∨ w s = 2)) := by
  by_cases u : s = ∅
  · subst s; norm_num [slack,K,eps,n]; linarith
  by_cases t : 4 < s.card
  · simp [slack,d s t,u]
  have pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr u)
  have int (a : ℤ) : 0 ≤ 2*a^2+2*a ∧ (2*a^2+2*a=0 → a = -1 ∨ a=0) := by
    rcases le_or_gt 0 a with l|l
    · constructor
      · nlinarith
      · intro eq; right; nlinarith
    · have : a ≤ -1 := by omega
      constructor
      · nlinarith
      · intro eq; left; nlinarith
  have cases : s.card = 1 ∨ s.card = 2 ∨ s.card = 3 ∨ s.card = 4 := by omega
  rcases cases with z|z|z|z <;> norm_num [slack,K,eps,n,z,u]
  · obtain ⟨a,b⟩ := int (w s); exact ⟨by linarith,fun g => b (by linarith)⟩
  · obtain ⟨a,b⟩ := int (w s); exact ⟨by linarith,fun g => b (by linarith)⟩
  · obtain ⟨a,b⟩ := int (w s-1)
    exact ⟨by linarith,fun h => by specialize b (by linarith); omega⟩
  · by_cases h : w s = 0
    · simp [h]
    simp only [h,ite_false]
    obtain ⟨a,b⟩ := int (w s-2)
    exact ⟨by linarith,fun g => by specialize b (by linarith); omega⟩

theorem ledger (h : Full f) (e : ∀ x, g f x = ∑ t, w t * chi t x)
    (d : ∀ t, 4 < t.card → w t = 0) (n : Fintype.card ι = 9) (b : f univ = false) :
    ∑ s, slack w s = 4 * count f - 72 - 4*pairs f - 2*w ∅ * (w ∅ + 1) := by
  have c : count f = ∑ s, if s.card = 4 ∧ w s ≠ 0 then 1 else 0 := by
    apply sum_congr rfl
    intro s _
    by_cases k : s.card = 4
    · rw [top_eq e d s k]
    · simp [k]
  simp only [slack,sum_add_distrib,sum_sub_distrib,← mul_sum,firstMoment h e,atZero h e,atTop e,
    sum_ite_eq',mem_univ,ite_true,energy e,fourthSum h e d n b,← c]
  rw [n,b]
  norm_num
  ring

def oddTerm (w : Finset ι → ℤ) (s : Finset ι) := if s.card = 3 then w s else 0

theorem odds (h : Full f) (e : ∀ x, g f x = ∑ t, w t * chi t x)
    (d : ∀ t, 4 < t.card → w t = 0) (n : Fintype.card ι = 9) (b : f univ = false) :
    ∑ s, oddTerm w s = 2 * ∑ i, if f (univ.erase i) = false then (1:ℤ) else 0 := by
  have eq (s : Finset ι) :
      8*oddTerm w s = 7*w s - 7*(w s * eps s) - w s * K s + w s * (eps s * K s) := by
    by_cases t : 4 < s.card
    · simp [oddTerm,d s t]
    have cases : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 ∨ s.card = 3 ∨ s.card = 4 := by omega
    rcases cases with z|z|z|z|z <;> norm_num [oddTerm,K,eps,n,z] <;> ring
  have r := sum_congr (s₁:=univ) rfl (fun s _ => eq s)
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,atZero h e,atTop e,firstMoment h e,
    oppMoment e,b,Bool.false_eq_true,ite_false] at r
  linarith

set_option maxHeartbeats 800000

theorem evenSpectrum (h : Full f) (e : ∀ x, g f x = ∑ t, w t * chi t x)
    (d : ∀ t, 4 < t.card → w t = 0) (n : Fintype.card ι = 9) (b : f univ = false)
    (q : count f ≤ 18) :
    pairs f = 0 ∧ w ∅ = -1 ∧
    (∀ s, s ≠ ∅ → w s ≠ 0 → (s.card = 2 ∧ w s = -1) ∨
      (s.card = 4 ∧ (w s = 1 ∨ w s = 2))) := by
  have eq := ledger h e d n b
  have pn : 0 ≤ pairs f := sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> decide
  have zn : 0 ≤ w ∅ * (w ∅+1) := by
    rcases le_or_gt 0 (w ∅) with a|a
    · exact mul_nonneg a (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have nn := fun s (_ : s ∈ (univ : Finset (Finset ι))) => (zeroShape d n s).1
  have tot := sum_nonneg nn
  have pf : pairs f = 0 := by linarith
  have sz : ∑ s, slack w s = 0 := by linarith
  have shape (s) := (zeroShape d n s).2 ((sum_eq_zero_iff_of_nonneg nn).mp sz s (mem_univ s))
  have v := identity h e d
  dsimp only at v
  rw [n,b] at v
  norm_num [defects,show (∑ i, ∑ j, if i ≠ j ∧ f {i,j} = false then (1:ℤ) else 0) = pairs f from rfl] at v
  have pf2 := pf
  norm_num [pairs] at pf2
  rw [pf2] at v
  have od := odds h e d n b
  have bound : w ∅ ≤ 0 := by
    by_contra! a
    have : 1 ≤ w ∅ := by omega
    nlinarith
  have no (i : ι) : f (univ.erase i) = true := by
    by_contra! a
    have test (s : Finset ι) :
        w s * chi s (univ.erase i) - w s * chi s {i} ≤
        4 * oddTerm w s - (w s - w s * eps s) := by
      rw [penult]
      by_cases r : 4 < s.card
      · simp [d s r,oddTerm]
      have cases : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 ∨ s.card = 3 ∨ s.card = 4 := by omega
      have ch : chi s {i} = 1 ∨ chi s {i} = -1 := by
        rw [chi,prod_singleton,sign]; split <;> simp
      have a1 := shape s
      rcases ch with c|c <;> rcases cases with z|z|z|z|z <;>
        norm_num [c,eps,z,oddTerm] at a1 ⊢ <;> omega
    have r := sum_le_sum (s:=univ) (fun s _ => test s)
    simp only [sum_sub_distrib,← mul_sum,← e,atZero h e,atTop e,od] at r
    norm_num [g,h.2,a,b] at r
    omega
  simp [no] at od v
  have nonneg (s : Finset ι) (_ : s ∈ (univ : Finset (Finset ι))) : 0 ≤ oddTerm w s := by
    unfold oddTerm
    split
    · have := (shape s).2.1 (by assumption); omega
    · exact le_rfl
  have three (s : Finset ι) (k : s.card = 3) : w s = 0 := by
    simpa [oddTerm,k] using (sum_eq_zero_iff_of_nonneg nonneg).mp od s (mem_univ s)
  have test (s : Finset ι) (_ : s ∈ (univ : Finset (Finset ι))) :
      w s ≤ w s * eps s := by
    by_cases r : 4 < s.card
    · simp [d s r]
    have cases : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 ∨ s.card = 3 ∨ s.card = 4 := by omega
    rcases cases with z|z|z|z|z <;> norm_num [eps,z]
    · have := (shape s).1 (.inl z); omega
    · rw [three s z]
  have equal := (sum_eq_sum_iff_of_le test).mp (by rw [atZero h e,atTop e,b]; decide)
  refine ⟨pf,by omega,?_⟩
  intro s ne u
  have pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr ne)
  have up : s.card ≤ 4 := by by_contra! r; exact u (d s r)
  have cases : s.card = 1 ∨ s.card = 2 ∨ s.card = 3 ∨ s.card = 4 := by omega
  have a := equal s (mem_univ s)
  have r := shape s
  rcases cases with z|z|z|z <;> norm_num [eps,z] at a r ⊢ <;> omega
end FourBias


namespace FourBias
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def star (H : Finset (Finset ι)) (i : ι) := H.filter (i ∈ ·)
def near (H : Finset (Finset ι)) (i : ι) := (star H i).biUnion id

omit [Fintype ι] in
theorem near_iff {H : Finset (Finset ι)} {i j : ι} :
    j ∈ near H i ↔ ∃ s ∈ H, i ∈ s ∧ j ∈ s := by
  simp [near,star,and_assoc]

/- In an even triple cover every vertex in an edge meets at least four
edges. Equality fixes its entire star. -/
omit [Fintype ι] in
theorem coverStar {H : Finset (Finset ι)}
    (size : ∀ s ∈ H, s.card = 4)
    (extend : ∀ s ∈ H, ∀ j ∈ s, ∃ t ∈ H, t ≠ s ∧ s.erase j ⊆ t)
    (i : ι) (s : Finset ι) (hs : s ∈ H) (hi : i ∈ s) :
    4 ≤ (star H i).card ∧ ((star H i).card = 4 →
      ∀ t ∈ star H i, 3 ≤ (s ∩ t).card) := by
  classical
  have ex (j : ι) : ∃ t, j ∈ s → t ∈ H ∧ t ≠ s ∧ s.erase j ⊆ t := by
    by_cases h : j ∈ s
    · obtain ⟨t,r⟩ := extend s hs j h
      exact ⟨t,fun _ => r⟩
    exact ⟨∅,by simp [h]⟩
  choose T spec using ex
  have absent (j : ι) (hj : j ∈ s) : j ∉ T j := by
    obtain ⟨a,b,c⟩ := spec j hj
    intro r
    have sub : s ⊆ T j := by
      rw [← insert_erase hj]
      exact insert_subset r c
    exact b (eq_of_subset_of_card_le sub (by rw [size _ a,size _ hs])).symm
  have inj : Set.InjOn T ↑(s.erase i) := by
    intro j hj k hk eq
    obtain ⟨_,hj⟩ := mem_erase.mp hj
    obtain ⟨_,hk⟩ := mem_erase.mp hk
    by_contra ne
    exact absent j hj (eq.symm ▸ (spec k hk).2.2 (mem_erase.mpr ⟨ne,hj⟩))
  let X := insert s ((s.erase i).image T)
  have sub : X ⊆ star H i := by
    refine insert_subset (mem_filter.mpr ⟨hs,hi⟩) ?_
    intro t ht
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    obtain ⟨ne,hj⟩ := mem_erase.mp hj
    exact mem_filter.mpr ⟨(spec j hj).1,(spec j hj).2.2 (mem_erase.mpr ⟨ne.symm,hi⟩)⟩
  have card : X.card = 4 := by
    have no : s ∉ (s.erase i).image T := by
      intro h
      obtain ⟨j,hj,r⟩ := mem_image.mp h
      exact (spec j (mem_erase.mp hj).2).2.1 r
    rw [show X = _ from rfl,card_insert_of_notMem no, card_image_of_injOn inj,
      card_erase_of_mem hi,size _ hs]
  refine ⟨card ▸ card_le_card sub,fun he t ht => ?_⟩
  rw [← eq_of_subset_of_card_le sub (by omega)] at ht
  rcases mem_insert.mp ht with rfl|ht
  · simp [size _ hs]
  obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
  have hj := (mem_erase.mp hj).2
  have w := card_le_card (inter_subset_inter (erase_subset j s) (spec j hj).2.2)
  simpa [card_erase_of_mem hj,size _ hs] using w

theorem noNine {H : Finset (Finset ι)}
    (size : ∀ s ∈ H, s.card = 4)
    (extend : ∀ s ∈ H, ∀ j ∈ s, ∃ t ∈ H, t ≠ s ∧ s.erase j ⊆ t)
    (all : ∀ i, ∃ s ∈ H, i ∈ s)
    (n : Fintype.card ι = 9) (m : H.card ≤ 9) : False := by
  have low (i : ι) : 4 ≤ (star H i).card := by
    obtain ⟨s,hs,hi⟩ := all i
    exact (coverStar size extend i s hs hi).1
  have total : ∑ i, (star H i).card = 4*H.card := by
    simp only [star,card_filter]
    rw [sum_comm]
    have a (s : Finset ι) (hs : s ∈ H) : (∑ i, if i ∈ s then 1 else 0) = 4 := by
      rw [sum_boole,show univ.filter (· ∈ s) = s by ext; simp,size s hs]; norm_num
    rw [sum_congr rfl a]
    simp [mul_comm]
  have exact4 (i : ι) : (star H i).card = 4 := by
    by_contra ne
    have r := sum_lt_sum (s:=univ) (fun j _ => low j) ⟨i,mem_univ _,lt_of_le_of_ne (low i) (Ne.symm ne)⟩
    simp only [sum_const,card_univ,n,smul_eq_mul,total] at r
    omega
  have overlap (s t : Finset ι) (hs : s ∈ H) (ht : t ∈ H)
      (i : ι) (a : i ∈ s) (b : i ∈ t) : 3 ≤ (s ∩ t).card :=
    (coverStar size extend i s hs a).2 (exact4 i) t (mem_filter.mpr ⟨ht,b⟩)
  have trans (i j k : ι) (ij : j ∈ near H i) (jk : k ∈ near H j) : k ∈ near H i := by
    obtain ⟨s,hs,a,b⟩ := near_iff.mp ij
    obtain ⟨t,ht,c,d⟩ := near_iff.mp jk
    by_cases u : i ∈ t
    · exact near_iff.mpr ⟨t,ht,u,d⟩
    by_cases v : k ∈ s
    · exact near_iff.mpr ⟨s,hs,a,v⟩
    obtain ⟨r,hr,ne,sub⟩ := extend s hs j b
    have h1 := overlap s t hs ht j b c
    have hx : (s ∩ t).erase j ⊆ r ∩ t := by
      intro z hz
      obtain ⟨neq,w⟩ := mem_erase.mp hz
      exact mem_inter.mpr ⟨sub (mem_erase.mpr ⟨neq,(mem_inter.mp w).1⟩),(mem_inter.mp w).2⟩
    have g := card_le_card hx
    rw [card_erase_of_mem (mem_inter.mpr ⟨b,c⟩)] at g
    obtain ⟨l,hl⟩ := card_pos.mp (show 0 < (r ∩ t).card by omega)
    have big := overlap r t hr ht l (mem_inter.mp hl).1 (mem_inter.mp hl).2
    have ir := sub (mem_erase.mpr ⟨show i ≠ j from fun e => u (e.symm ▸ c),a⟩)
    have jr : j ∉ r := by
      intro p
      have sb : s ⊆ r := by rw [← insert_erase b]; exact insert_subset p sub
      exact ne (eq_of_subset_of_card_le sb (by rw [size _ hr,size _ hs])).symm
    refine near_iff.mpr ⟨r,hr,ir,?_⟩
    by_contra kr
    have z : r ∩ t ⊆ (t.erase j).erase k := by
      intro x hx
      obtain ⟨p,q⟩ := mem_inter.mp hx
      exact mem_erase.mpr ⟨by rintro rfl; contradiction,mem_erase.mpr ⟨by rintro rfl; contradiction,q⟩⟩
    have l := card_le_card z
    rw [card_erase_of_mem (mem_erase.mpr ⟨show k ≠ j from fun e => v (e.symm ▸ b),d⟩),
        card_erase_of_mem c,size t ht] at l
    omega
  have many (i : ι) : 5 ≤ (near H i).card := by
    obtain ⟨s,hs,a⟩ := all i
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (s.erase i).card by
      rw [card_erase_of_mem a,size s hs]; decide)
    obtain ⟨ne,hj⟩ := mem_erase.mp hj
    obtain ⟨t,ht,ts,sub⟩ := extend s hs j hj
    have u : s ⊆ near H i := fun k m => near_iff.mpr ⟨s,hs,a,m⟩
    have v : t ⊆ near H i := fun k m =>
      near_iff.mpr ⟨t,ht,sub (mem_erase.mpr ⟨ne.symm,a⟩),m⟩
    by_contra! lt
    exact ts ((eq_of_subset_of_card_le v (by rw [size _ ht]; omega)).trans
      (eq_of_subset_of_card_le u (by rw [size _ hs]; omega)).symm)
  have any (i j : ι) : j ∈ near H i := by
    have r := card_union_add_card_inter (near H i) (near H j)
    have k := card_le_univ (near H i ∪ near H j)
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (near H i ∩ near H j).card by
      have := many i; have := many j; omega)
    obtain ⟨a,b⟩ := mem_inter.mp hx
    obtain ⟨s,hs,hj,hx⟩ := near_iff.mp b
    exact trans i x j a (near_iff.mpr ⟨s,hs,hx,hj⟩)
  obtain ⟨i,_⟩ := card_pos.mp (show 0 < (univ : Finset ι).card by simp [n])
  obtain ⟨s,hs,hi⟩ := all i
  have small : (near H i).card ≤ 8 := by
    have sub : near H i ⊆ s ∪ (star H i).biUnion (fun t => t \ s) := by
      intro x hx
      obtain ⟨t,ht,a,b⟩ := near_iff.mp hx
      by_cases v : x ∈ s
      · exact mem_union_left _ v
      exact mem_union_right _ (mem_biUnion.mpr ⟨t,mem_filter.mpr ⟨ht,a⟩,mem_sdiff.mpr ⟨b,v⟩⟩)
    have b (t) (ht : t ∈ star H i) : (t \ s).card ≤ 1 := by
      obtain ⟨p,q⟩ := mem_filter.mp ht
      have := overlap t s p hs i q hi
      have := card_sdiff_add_card_inter t s
      have := size t p
      omega
    have r := card_biUnion_le (s:=star H i) (t:=fun t => t \ s)
    have k := sum_le_sum b
    simp [exact4] at k
    exact le_trans (card_le_card sub) (le_trans (card_union_le _ _) (by rw [size _ hs]; omega))
  have w : near H i = univ := eq_univ_of_forall (any i)
  rw [w,card_univ,n] at small
  omega
end FourBias

namespace FourBias
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {f : Finset ι → Bool} {w : Finset ι → ℤ}

/-- Walsh incidence sums at positive levels below four are even. -/
theorem incidence (e : ∀ x, g f x = ∑ t, w t * chi t x) (s : Finset ι)
    (l : 2 ≤ s.card) (u : s.card ≤ 3) :
    (2:ℤ) ∣ ∑ t, if s ⊆ t then w t else 0 := by
  have z := alternating s ∅
  rw [ite_eq_right (show ¬ s ⊆ ∅ by simp; intro h; simp [h] at l)] at z
  have eq (x : Finset ι) : (-1:ℤ)^x.card * g f x =
      8*((-1:ℤ)^x.card * chi ∅ x) -
        16*((-1:ℤ)^x.card * (if f x then 1 else 0)) := by
    rw [swap,show chi x ∅ = 1 by simp [chi]]
    unfold g
    split <;> ring
  have r := sum_congr (s₁ := s.powerset) rfl (fun x _ => eq x)
  simp only [sum_sub_distrib,← mul_sum,z] at r
  simp only [e,mul_sum] at r
  have p (x t : Finset ι) : (-1:ℤ)^x.card * (w t * chi t x) =
      w t * ((-1:ℤ)^x.card * chi t x) := by ring
  simp only [p] at r
  rw [sum_comm] at r
  simp only [← mul_sum,alternating] at r
  have j (t) : w t * (if s ⊆ t then (2:ℤ)^s.card else 0) =
      (2:ℤ)^s.card * (if s ⊆ t then w t else 0) := by split <;> ring
  simp only [j,← mul_sum] at r
  rcases show s.card = 2 ∨ s.card = 3 by omega with a|a <;> rw [a] at r <;> norm_num at r <;> omega

theorem lowerLevel (h : Full f) (e : ∀ x, g f x = ∑ t, w t * chi t x)
    (n : Fintype.card ι = 9) (i : ι) :
    ¬ ∀ s, i ∈ s → w s ≠ 0 → s.card = 4 := by
  intro p
  have fact (s : Finset ι) :
      w s * K s - w s * chi s {i} * K s = w s - w s * chi s {i} := by
    by_cases a : i ∈ s
    · by_cases b : w s = 0
      · simp [b]
      norm_num [K,p s a b,n]
    rw [chi,prod_singleton,sign,ite_eq_right a]; ring
  have atI := sum_congr (s₁:=univ) rfl (fun s _ => fact s)
  simp only [sum_sub_distrib,firstMoment h e,atZero h e,← e] at atI
  have bound (j : ι) : -8 ≤ ∑ s, w s * chi s {i} * chi s {j} := by
    have val (s : Finset ι) : chi s (two i j) = chi s {i} * chi s {j} := by
      by_cases t : i = j
      · subst j
        simp only [two,ite_true,chi,prod_empty,prod_singleton,sign]
        split <;> norm_num
      simp only [two,ite_eq_right t,chi,prod_insert (show i ∉ ({j} : Finset ι) by simpa),
        prod_singleton]
    have a := e (two i j)
    simp only [val,← mul_assoc] at a
    rw [← a,g]; split <;> decide
  have r := sum_le_sum (s:=univ) (fun j _ => bound j)
  rw [sum_comm] at r
  simp only [← mul_sum,oneSum] at r
  norm_num [n,g,h.2] at r atI
  linarith

set_option maxHeartbeats 800000

/-- Exclude equality in the energy bound using the odd quartic coefficients. -/
theorem improved (h : Full f) (p : Degree 4 f) (n : Fintype.card ι = 9) : 19 ≤ count f := by
  by_contra! lt
  obtain ⟨w,d,e⟩ := spectrum p
  have b := (nine h p n).1
  obtain ⟨pf,w0,shape⟩ := evenSpectrum h e d n b (by omega)
  let H := univ.filter fun s => s.card = 4 ∧ w s = 1
  have mem (s) : s ∈ H ↔ s.card = 4 ∧ w s = 1 := by simp [H]
  have eq (s : Finset ι) : (if s ∈ H then (1:ℤ) else 0) =
      2 * (if s.card = 4 ∧ top f s ≠ 0 then 1 else 0) - (if s.card = 4 then w s else 0) := by
    simp only [mem]
    by_cases k : s.card = 4
    · rw [top_eq e d s k]
      by_cases q : w s = 0
      · simp [k,q]
      have a := shape s (by intro z; simp [z] at k) q
      rcases a with r|⟨_,r|r⟩
      · omega
      · norm_num [k,r]
      · norm_num [k,r]
    simp [k]
  have m := sum_congr (s₁:=univ) rfl (fun s _ => eq s)
  rw [sum_boole,show univ.filter (· ∈ H) = H by ext; simp,sum_sub_distrib,← mul_sum,
    fourthSum h e d n b,pf,w0] at m
  unfold count at lt
  have small : H.card ≤ 9 := by omega
  have parity (s : Finset ι) (l : 2 ≤ s.card) (u : s.card ≤ 3) :
      (2:ℤ) ∣ ((H.filter (s ⊆ ·)).card : ℤ) + w s := by
    have each (t : Finset ι) (_ : t ∈ (univ : Finset (Finset ι))) :
        (2:ℤ) ∣ (if s ⊆ t then w t else 0) -
          ((if t ∈ H ∧ s ⊆ t then 1 else 0) + if t = s then w s else 0) := by
      simp only [mem]
      by_cases st : s ⊆ t
      · by_cases same : t = s
        · subst t; simp [show s.card ≠ 4 by omega]
        by_cases z : w t = 0
        · simp [z,same]
        have a := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨st,Ne.symm same⟩)
        rcases shape t (by intro r; simp [r] at a) z with r|⟨k,r|r⟩
        · omega
        · norm_num [same,st,k,r]
        · norm_num [same,st,k,r]
      · have ne : t ≠ s := by rintro rfl; exact st (Subset.refl _)
        simp [st,ne]
    have a := dvd_sum each
    rw [sum_sub_distrib,sum_add_distrib,sum_boole,sum_ite_eq',ite_eq_left (mem_univ s),
      show univ.filter (fun t => t ∈ H ∧ s ⊆ t) = H.filter (s ⊆ ·) by ext; simp] at a
    have := incidence e s l u
    omega
  refine noNine (H:=H) (fun s hs => ((mem s).mp hs).1) ?_ ?_ n small
  · intro s hs j hj
    have z := card_erase_of_mem hj
    rw [((mem s).mp hs).1] at z
    have a := parity (s.erase j) (by omega) (by omega)
    have zero : w (s.erase j) = 0 := by
      by_contra ne
      have := shape _ (by intro r; simp [r] at z) ne
      omega
    by_contra! no
    have only : H.filter (s.erase j ⊆ ·) = {s} := by
      ext t
      simp only [mem_filter,mem_singleton]
      exact ⟨fun h => by by_contra ne; exact no t h.1 ne h.2,
        by rintro rfl; exact ⟨hs,erase_subset _ _⟩⟩
    rw [only,card_singleton,zero] at a
    norm_num at a
  · intro i
    by_contra! miss
    apply lowerLevel h e n i
    intro s hi ne
    rcases shape s (by rintro rfl; simp at hi) ne with ⟨k,r⟩|r
    · have v := parity s (by omega) (by omega)
      have empty : H.filter (s ⊆ ·) = ∅ := by
        apply filter_eq_empty_iff.mpr
        exact fun t ht sub => miss t ht (sub hi)
      rw [empty,card_empty,r] at v
      norm_num at v
    · exact r.1

#print axioms improved
end FourBias

namespace FourBias
open Finset
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
theorem exampleCount : count example9 = 27 := by
  unfold count
  decide +kernel
#print axioms exampleCount
end FourBias


namespace FourBias
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {f : Finset ι → Bool}

/-- Fully sensitive also at the opposite corner, in the normalization of 'nine'. -/
def Returns (f : Finset ι → Bool) : Prop := ∀ i, f (univ.erase i) = true

/-- One-sided cap on the negative fourth differences. Negative values are allowed. -/
def Capped (f : Finset ι → Bool) : Prop := ∀ s, s.card = 4 → top f s ≤ 1

/-- A sharp restricted minimum, including the exact equality criterion. -/
theorem restricted (h : Full f) (p : Degree 4 f) (n : Fintype.card ι = 9)
    (u : Returns f) (r : Capped f) :
    27 ≤ count f ∧
    (count f = 27 ↔ mass f = 288 ∧ ∀ s, s.card = 4 → top f s = 0 ∨ top f s = 1) := by
  have a := (nine h p n).2.1
  have t : defects f = pairs f := by simp [defects,pairs,show ∀ i, f (univ.erase i) = true from u]
  rw [t] at a
  obtain ⟨w,d,e⟩ := spectrum p
  have b := fourthSum h e d n (nine h p n).1
  have link : (∑ s, if s.card = 4 then top f s else 0) = ∑ s, if s.card = 4 then w s else 0 := by
    apply sum_congr rfl
    intro s _
    split
    · exact top_eq e d s (by assumption)
    · rfl
  rw [← link] at b
  have v := identity h e d
  dsimp only at v
  rw [n,t,(nine h p n).1] at v
  norm_num at v
  have pn : 0 ≤ pairs f := sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> decide
  have l (s : Finset ι) (_ : s ∈ (univ : Finset (Finset ι))) :
      (if s.card = 4 then top f s else 0) ≤
      (if s.card = 4 ∧ top f s ≠ 0 then (1:ℤ) else 0) := by
    by_cases k : s.card = 4
    · by_cases z : top f s = 0
      · simp [z]
      simpa [k,z] using r s k
    simp [k]
  have low := sum_le_sum l
  unfold count
  refine ⟨by omega,?_⟩
  constructor
  · intro c
    have m : mass f = 288 := by omega
    refine ⟨m,fun s k => ?_⟩
    have e := (sum_eq_sum_iff_of_le l).mp (by omega) s (mem_univ _)
    by_cases z : top f s = 0
    · exact .inl z
    exact .inr (by simpa [k,z] using e)
  · rintro ⟨m,v⟩
    rw [← show (∑ s, if s.card = 4 then top f s else 0) =
        ∑ s, if s.card = 4 ∧ top f s ≠ 0 then (1:ℤ) else 0 from by
      apply sum_congr rfl
      intro s _
      by_cases k : s.card = 4
      · rcases v s k with j|j <;> simp [j,k]
      simp [k]]
    omega

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem witness :
    ∃ f : Finset (Fin 9) → Bool, Full f ∧ Degree 4 f ∧ Returns f ∧ Capped f ∧ count f = 27 := by
  refine ⟨example9,exampleFull,exampleDegree,?_,?_,exampleCount⟩
  · unfold Returns; decide +kernel
  · unfold Capped; decide +kernel

#print axioms restricted
#print axioms witness
end FourBias


/-! A parity obstruction for eleven blocks. A small star has exactly four
neighbors. Two adjacent small stars remove a complete five-vertex boundary. -/
namespace FourBias
open Finset
variable {ι : Type} [DecidableEq ι] {H : Finset (Finset ι)}

def Cycle4 (H : Finset (Finset ι)) : Prop :=
  (∀ s ∈ H, s.card = 4) ∧ ∀ t : Finset ι, t.card = 3 → 2 ∣ (H.filter (t ⊆ ·)).card

theorem Cycle4.next (h : Cycle4 H) (s : Finset ι) (hs : s ∈ H) (a : ι) (ha : a ∈ s) :
    ∃ t ∈ H, t ≠ s ∧ s.erase a ⊆ t := by
  have r := h.2 (s.erase a) (by rw [card_erase_of_mem ha,h.1 s hs])
  by_contra! no
  have one : H.filter (s.erase a ⊆ ·) = {s} := by
    ext t
    simp only [mem_filter,mem_singleton]
    exact ⟨fun p => by by_contra ne; exact no t p.1 ne p.2,
      by rintro rfl; exact ⟨hs,erase_subset _ _⟩⟩
  rw [one,card_singleton] at r
  omega

theorem star_sum (B : Finset (Finset ι)) (U : Finset ι) :
    ∑ i ∈ U, (star B i).card = ∑ s ∈ B, (s ∩ U).card := by
  simp only [star,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [sum_boole,show U.filter (· ∈ s) = s ∩ U by ext; simp [and_comm]]
  simp

theorem Cycle4.pair (h : Cycle4 H) {i j : ι} (ij : i ≠ j) (m : j ∈ near H i) :
    3 ≤ (star H i ∩ star H j).card ∧ star H i ≠ star H j := by
  obtain ⟨s,hs,hi,hj⟩ := near_iff.mp m
  have size : ((s.erase i).erase j).card = 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨ij.symm,hj⟩),card_erase_of_mem hi,h.1 _ hs]
  obtain ⟨a,b,ab,e⟩ := card_eq_two.mp size
  have step (x) (hx : x ∈ (s.erase i).erase j) :
      ∃ u ∈ star H i ∩ star H j, u ≠ s ∧ x ∉ u ∧ s.erase x ⊆ u := by
    obtain ⟨xj,m⟩ := mem_erase.mp hx
    obtain ⟨xi,m⟩ := mem_erase.mp m
    obtain ⟨u,p,q,r⟩ := h.next _ hs _ m
    refine ⟨u,mem_inter.mpr ⟨mem_filter.mpr ⟨p,r (mem_erase.mpr ⟨xi.symm,hi⟩)⟩,
      mem_filter.mpr ⟨p,r (mem_erase.mpr ⟨xj.symm,hj⟩)⟩⟩,q,?_,r⟩
    intro ux
    have z : s ⊆ u := by rw [← insert_erase m]; exact insert_subset ux r
    exact q (eq_of_subset_of_card_le z (by rw [h.1 _ hs,h.1 _ p])).symm
  have ha : a ∈ (s.erase i).erase j := by rw [e]; simp
  obtain ⟨u,p,q,r,_⟩ := step a ha
  obtain ⟨v,l,k,_,sub⟩ := step b (by rw [e]; simp)
  have uv : u ≠ v := by
    intro eq
    apply r
    rw [eq]
    exact sub (mem_erase.mpr ⟨ab, (mem_erase.mp (mem_erase.mp ha).2).2⟩)
  constructor
  · have m : ({u,v,s} : Finset (Finset ι)) ⊆ star H i ∩ star H j :=
      insert_subset p (insert_subset l (singleton_subset_iff.mpr (mem_inter.mpr
        ⟨mem_filter.mpr ⟨hs,hi⟩,mem_filter.mpr ⟨hs,hj⟩⟩)))
    simpa [uv,q,k] using card_le_card m
  · obtain ⟨t,ht,ne,sub⟩ := h.next _ hs _ hj
    intro g
    have b : t ∈ star H i := mem_filter.mpr ⟨ht,sub (mem_erase.mpr ⟨ij,hi⟩)⟩
    rw [g] at b
    have z : s ⊆ t := by rw [← insert_erase hj]; exact insert_subset (mem_filter.mp b).2 sub
    exact ne (eq_of_subset_of_card_le z (by rw [h.1 _ hs,h.1 _ ht])).symm

theorem Cycle4.neighbors (h : Cycle4 H) {i : ι} (k : (star H i).card = 4) :
    (near H i).card ≤ 5 := by
  let U := (near H i).erase i
  have v (j) (hj : j ∈ U) : 3 ≤ (star (star H i) j).card := by
    have eq : star (star H i) j = star H i ∩ star H j := by ext; simp [star,and_assoc]; tauto
    rw [eq]
    exact (h.pair (mem_erase.mp hj).1.symm (mem_erase.mp hj).2).1
  have w (s) (hs : s ∈ star H i) : (s ∩ U).card ≤ 3 := by
    have sub : s ∩ U ⊆ s.erase i := fun _ a =>
      mem_erase.mpr ⟨(mem_erase.mp (mem_inter.mp a).2).1,(mem_inter.mp a).1⟩
    apply (card_le_card sub).trans
    rw [card_erase_of_mem (mem_filter.mp hs).2,h.1 _ (mem_filter.mp hs).1]
  have r := (sum_le_sum v).trans ((star_sum _ _).le.trans (sum_le_sum w))
  simp only [sum_const,smul_eq_mul,k] at r
  have z := card_le_card (show near H i ⊆ insert i U by simp [U])
  have l := card_insert_le i U
  omega

theorem Cycle4.boundary (h : Cycle4 H) {i j : ι} (ij : i ≠ j) (m : j ∈ near H i)
    (a : (star H i).card = 4) (b : (star H j).card = 4) :
    ∃ C : Finset ι, C.card = 5 ∧ C.powersetCard 4 ⊆ H := by
  let D := star H i ∩ star H j
  let C := D.biUnion id
  obtain ⟨lo,ne⟩ := h.pair ij m
  have face (s) (hs : s ∈ D) : s ⊆ C := fun _ u => mem_biUnion.mpr ⟨s,hs,u⟩
  have big : 5 ≤ C.card := by
    by_contra! z
    have r : D.card ≤ 1 := card_le_one.mpr fun s hs t ht => by
      have eq (u) (hu : u ∈ D) : u = C :=
        eq_of_subset_of_card_le (face u hu) (by
          rw [h.1 _ (mem_filter.mp (mem_inter.mp hu).1).1]; omega)
      exact (eq s hs).trans (eq t ht).symm
    change 3 ≤ D.card at lo
    omega
  have left : C ⊆ near H i := by
    intro x hx
    obtain ⟨s,hs,r⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨s,(mem_inter.mp hs).1,r⟩
  have right : C ⊆ near H j := by
    intro x hx
    obtain ⟨s,hs,r⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨s,(mem_inter.mp hs).2,r⟩
  have ci := eq_of_subset_of_card_le left ((h.neighbors a).trans big)
  have cj := eq_of_subset_of_card_le right ((h.neighbors b).trans big)
  have sz := le_antisymm (ci ▸ h.neighbors a : C.card ≤ 5) big
  have sub : star H i ∪ star H j ⊆ C.powersetCard 4 := by
    intro s hs
    rcases mem_union.mp hs with hs|hs
    · rw [ci]
      exact mem_powersetCard.mpr ⟨fun x hx => mem_biUnion.mpr ⟨s,hs,hx⟩,h.1 _ (mem_filter.mp hs).1⟩
    · rw [cj]
      exact mem_powersetCard.mpr ⟨fun x hx => mem_biUnion.mpr ⟨s,hs,hx⟩,h.1 _ (mem_filter.mp hs).1⟩
  have card : (C.powersetCard 4).card = 5 := by rw [card_powersetCard,sz]; decide
  have big' : 5 ≤ (star H i ∪ star H j).card := by
    by_contra! l
    exact ne ((eq_of_subset_of_card_le subset_union_left (by omega)).trans
      (eq_of_subset_of_card_le subset_union_right (by omega)).symm)
  refine ⟨C,sz,?_⟩
  rw [← eq_of_subset_of_card_le sub (by omega)]
  exact union_subset (filter_subset _ _) (filter_subset _ _)

theorem Cycle4.strip (h : Cycle4 H) {C : Finset ι} (sz : C.card = 5)
    (sub : C.powersetCard 4 ⊆ H) : Cycle4 (H \ C.powersetCard 4) := by
  refine ⟨fun s hs => h.1 s (mem_sdiff.mp hs).1, fun t ht => ?_⟩
  let B := C.powersetCard 4
  have r : 2 ∣ (B.filter (t ⊆ ·)).card := by
    by_cases a : t ⊆ C
    · have eq : B.filter (t ⊆ ·) = (C \ t).image (fun i => insert i t) := by
        ext s
        constructor
        · intro p
          obtain ⟨hs,ts⟩ := mem_filter.mp p
          obtain ⟨sc,k⟩ := mem_powersetCard.mp hs
          have j : (s \ t).card = 1 := by rw [card_sdiff_of_subset ts,k,ht]
          obtain ⟨i,hi⟩ := card_eq_one.mp j
          have m := mem_sdiff.mp (show i ∈ s \ t by rw [hi]; simp)
          refine mem_image.mpr ⟨i,mem_sdiff.mpr ⟨sc m.1,m.2⟩,?_⟩
          simpa [hi] using sdiff_union_of_subset ts
        · intro p
          obtain ⟨i,m,rfl⟩ := mem_image.mp p
          obtain ⟨u,v⟩ := mem_sdiff.mp m
          exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset u a,by
            rw [card_insert_of_notMem v,ht]⟩,subset_insert _ _⟩
      have inj : Set.InjOn (fun i => insert i t) ↑(C \ t) := by
        intro i m j _ e
        change insert i t = insert j t at e
        have r : i ∈ insert j t := by rw [← e]; simp
        exact (mem_insert.mp r).resolve_right (mem_sdiff.mp m).2
      rw [eq,card_image_of_injOn inj,card_sdiff_of_subset a,sz,ht]
    · rw [filter_eq_empty_iff.mpr (show ∀ s ∈ B, ¬ t ⊆ s from fun s hs ts =>
        a (ts.trans (mem_powersetCard.mp hs).1)),card_empty]
      exact dvd_zero _
  have l : B.filter (t ⊆ ·) ⊆ H.filter (t ⊆ ·) := filter_subset_filter _ sub
  have eq : ((H \ B).filter (t ⊆ ·)) = H.filter (t ⊆ ·) \ B.filter (t ⊆ ·) := by
    ext; simp; tauto
  rw [eq,card_sdiff_of_subset l]
  have := h.2 _ ht
  omega

theorem Cycle4.findBoundary (h : Cycle4 H) (U : Finset ι) (inside : ∀ s ∈ H, s ⊆ U)
    (all : ∀ i ∈ U, ∃ s ∈ H, i ∈ s)
    (k : ℕ) (rate : ∀ i ∈ U, (star H i).card ≠ 4 → k ≤ (star H i).card)
    (bound : 4*H.card + (k-4)*(H.card/4) < k*U.card) :
    ∃ C : Finset ι, C.card = 5 ∧ C.powersetCard 4 ⊆ H := by
  by_contra none
  let L := U.filter fun i => (star H i).card = 4
  have alone (s) (hs : s ∈ H) : (s ∩ L).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    by_contra ne
    obtain ⟨a,b⟩ := mem_inter.mp hi
    obtain ⟨c,d⟩ := mem_inter.mp hj
    exact none (h.boundary ne (near_iff.mpr ⟨s,hs,a,c⟩) (mem_filter.mp b).2 (mem_filter.mp d).2)
  have few := sum_le_sum alone
  rw [← star_sum,sum_congr rfl (show ∀ i ∈ L, (star H i).card = 4 from
    fun _ u => (mem_filter.mp u).2)] at few
  simp at few
  have lower (i) (hi : i ∈ U) : k ≤ (star H i).card + if i ∈ L then k-4 else 0 := by
    obtain ⟨s,hs,m⟩ := all i hi
    have v := (coverStar h.1 h.next i s hs m).1
    by_cases w : (star H i).card = 4
    · rw [ite_eq_left (show i ∈ L from mem_filter.mpr ⟨hi,w⟩)]
      omega
    exact le_trans (rate i hi w) (Nat.le_add_right _ _)
  have r := sum_le_sum lower
  have a (s) (hs : s ∈ H) : (s ∩ U).card = 4 := by
    rw [inter_eq_left.mpr (inside s hs),h.1 s hs]
  rw [sum_add_distrib,star_sum,sum_congr rfl a,← sum_filter,
    show U.filter (· ∈ L) = L by ext; simp [L]] at r
  simp only [sum_const,smul_eq_mul] at r
  have q := Nat.mul_le_mul_left (k-4) (show L.card ≤ H.card/4 by omega)
  rw [Nat.mul_comm U.card, Nat.mul_comm H.card, Nat.mul_comm L.card] at r
  omega

theorem noSix (h : Cycle4 H) (m : H.card = 6) : False := by
  let U := H.biUnion id
  have inside (s) (hs : s ∈ H) : s ⊆ U := fun _ a => mem_biUnion.mpr ⟨s,hs,a⟩
  have all (i) (hi : i ∈ U) : ∃ s ∈ H, i ∈ s := mem_biUnion.mp hi
  have big : 6 ≤ U.card := by
    have r := card_le_card (show H ⊆ U.powersetCard 4 from fun s hs =>
      mem_powersetCard.mpr ⟨inside s hs,h.1 s hs⟩)
    rw [m,card_powersetCard] at r
    by_contra! l
    interval_cases U.card <;> contradiction
  have rate (i) (hi : i ∈ U) (ne : (star H i).card ≠ 4) : 5 ≤ (star H i).card := by
    obtain ⟨s,hs,v⟩ := all i hi
    have := (coverStar h.1 h.next i s hs v).1
    omega
  obtain ⟨C,k,sub⟩ := h.findBoundary U inside all 5 rate (by omega)
  have r := h.strip k sub
  have one : (H \ C.powersetCard 4).card = 1 := by
    rw [card_sdiff_of_subset sub,m,card_powersetCard,k]; decide
  obtain ⟨s,hs⟩ := card_eq_one.mp one
  rw [hs] at r
  have c := r.1 s (mem_singleton_self _)
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < s.card by omega)
  obtain ⟨t,ht,ne,_⟩ := r.next s (mem_singleton_self _) i hi
  exact ne (mem_singleton.mp ht)

/-- An even triple cover of nine vertices with all degrees positive and even
cannot have eleven edges. -/
theorem noEleven [Fintype ι] (h : Cycle4 H) (m : H.card = 11)
    (n : Fintype.card ι = 9) (all : ∀ i, ∃ s ∈ H, i ∈ s)
    (ev : ∀ i, 2 ∣ (star H i).card) : False := by
  have rate (i) (_ : i ∈ univ) (ne : (star H i).card ≠ 4) : 6 ≤ (star H i).card := by
    obtain ⟨s,hs,v⟩ := all i
    have := (coverStar h.1 h.next i s hs v).1
    have := ev i
    omega
  obtain ⟨C,k,sub⟩ := h.findBoundary univ (fun _ _ => subset_univ _) (fun i _ => all i) 6 rate
    (by rw [card_univ,n,m]; decide)
  exact noSix (h.strip k sub) (by rw [card_sdiff_of_subset sub,m,card_powersetCard,k]; decide)

#print axioms noEleven
end FourBias


/-! Odd Walsh levels under a one-unit excess in the support bound. -/
namespace FourBias
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {f : Finset ι → Bool} {w : Finset ι → ℤ}

def gap (w : Finset ι → ℤ) (x s : Finset ι) :=
  w s * chi s x - (w s * eps s) * chi s x

def allowance (w : Finset ι → ℤ) (s : Finset ι) :=
  4 * oddTerm w s - w s + w s * eps s + slack w s

def single (w : Finset ι → ℤ) (s : Finset ι) := if s.card = 1 then w s else 0

omit [Fintype ι] in
theorem signChi (s x : Finset ι) : chi s x = 1 ∨ chi s x = -1 := by
  have sq : chi s x * chi s x = 1 := by
    unfold chi
    rw [← prod_mul_distrib]
    exact prod_eq_one fun _ _ => by unfold sign; split <;> norm_num
  have z : (chi s x - 1) * (chi s x + 1) = 0 := by linarith
  rcases mul_eq_zero.mp z with a|a <;> omega

theorem gapSum (e : ∀ x, g f x = ∑ t, w t * chi t x) (x : Finset ι) :
    ∑ s, gap w x s = g f x - g f (univ \ x) := by
  have eq (s : Finset ι) : chi s (univ \ x) = eps s * chi s x := by
    have a : chi s (univ \ x) * chi s x = eps s := by
      rw [← last,chi,chi,← prod_union sdiff_disjoint,sdiff_union_of_subset (subset_univ _)]
      rfl
    rw [← a,mul_assoc]
    rcases signChi s x with t|t <;> rw [t] <;> ring
  simp only [gap,sum_sub_distrib,e,eq,mul_assoc]

theorem gapMod (e : ∀ x, g f x = ∑ t, w t * chi t x) (x : Finset ι) :
    (16:ℤ) ∣ ∑ s, gap w x s := by
  rw [gapSum e]
  unfold g
  split <;> split <;> norm_num

set_option maxHeartbeats 1200000

theorem gapBound (d : ∀ s, 4 < s.card → w s = 0) (n : Fintype.card ι = 9)
    (x s : Finset ι) : -gap w x s ≤ allowance w s := by
  have hn := (zeroShape d n s).1
  by_cases k : 4 < s.card
  · simpa [gap,allowance,oddTerm,d s k] using hn
  have vv (u : ℤ) : u ≤ u^2 ∧ -u ≤ u^2 := by
    by_cases z : u = 0
    · simp [z]
    rcases lt_or_gt_of_ne z with a|a
    · have : u ≤ -1 := by omega
      constructor <;> nlinarith
    · have : u ≥ 1 := by omega
      constructor <;> nlinarith
  have levels : s.card = 0 ∨ s.card = 2 ∨ s.card = 4 ∨ (s.card = 1 ∨ s.card = 3) := by omega
  rcases levels with k|k|k|k
  · simpa [gap,allowance,eps,k,oddTerm] using hn
  · simpa [gap,allowance,eps,k,oddTerm] using hn
  · simpa [gap,allowance,eps,k,oddTerm] using hn
  have ne : s ≠ ∅ := by intro r; simp [r] at k
  rcases signChi s x with v|v <;> rcases k with a|a <;>
    norm_num [gap,allowance,oddTerm,slack,ne,a,eps,K,v,n] <;>
    linarith only [(vv (w s)).1,(vv (w s)).2]

omit [Fintype ι] [DecidableEq ι] in
theorem oddSplit (d : ∀ s, 4 < s.card → w s = 0) (s : Finset ι) :
    w s - w s * eps s = 2*single w s + 2*oddTerm w s := by
  by_cases k : 4 < s.card
  · simp [d s k,single,oddTerm]
  have levels : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 ∨ s.card = 3 ∨ s.card = 4 := by omega
  rcases levels with z|z|z|z|z <;> norm_num [eps,z,single,oddTerm] <;> ring

theorem noSaturation (e : ∀ x, g f x = ∑ t, w t * chi t x)
    (d : ∀ s, 4 < s.card → w s = 0) (n : Fintype.card ι = 9)
    (zero : ∀ s, slack w s = 0) (mass1 : ∑ s, single w s = -4)
    (i : ι) (sat : ∀ s, -gap w {i} s = allowance w s) : False := by
  have test (j : ι) (s : Finset ι) :
      gap w {j} s + gap w (two i j) s = 4 * (single w s * chi s {j}) := by
    have val : chi s (two i j) = chi s {i} * chi s {j} := by
      by_cases t : i = j
      · subst j
        simp only [two,ite_true,chi,prod_empty,prod_singleton,sign]
        split <;> norm_num
      simp only [two,ite_eq_right t,chi,prod_insert (show i ∉ ({j} : Finset ι) by simpa),
        prod_singleton]
    have v := sat s
    unfold allowance gap at v
    rw [zero] at v
    unfold gap
    rw [val]
    rcases signChi s {j} with q|q <;> rw [q] <;> linarith only [v,oddSplit d s]
  have all (j : ι) : w {j} = 0 := by
    have r := sum_congr (s₁:=univ) rfl (fun s _ => test j s)
    rw [sum_add_distrib,← mul_sum] at r
    have eq (s : Finset ι) : single w s * chi s {j} =
        single w s - 2*(if s = {j} then w {j} else 0) := by
      by_cases a : s = {j}
      · subst s; simp [single,chi,sign]; ring
      rw [ite_eq_right a]
      by_cases b : s.card = 1
      · have l : j ∉ s := by
          intro k
          exact a (eq_of_subset_of_card_le (singleton_subset_iff.mpr k) (by simp [b])).symm
        simp only [chi,prod_singleton,sign,ite_eq_right l,mul_one,mul_zero,sub_zero]
      simp [single,b]
    simp only [eq,sum_sub_distrib,← mul_sum,sum_ite_eq',mem_univ,ite_true,mass1] at r
    have a := gapMod e {j}
    have b := gapMod e (two i j)
    have c := ((zeroShape d n {j}).2 (zero _)).1 (.inl (card_singleton _))
    omega
  have r : ∑ s, single w s = 0 := by
    apply sum_eq_zero
    intro s _
    unfold single
    split
    · obtain ⟨j,rfl⟩ := card_eq_one.mp (by assumption : s.card = 1)
      exact all j
    · rfl
  omega

/-- At most nineteen quartics force antipodal symmetry. -/
theorem nineteenSpectrum (h : Full f) (e : ∀ x, g f x = ∑ t, w t * chi t x)
    (d : ∀ s, 4 < s.card → w s = 0) (n : Fintype.card ι = 9)
    (b : f univ = false) (cnt : count f = 19) :
    pairs f = 0 ∧ w ∅ = -1 ∧ (∑ s, slack w s) = 4 ∧
      ∀ s, s.card = 1 ∨ s.card = 3 → w s = 0 := by
  let Z : ℤ := ∑ i, if f (univ.erase i) = false then 1 else 0
  have id := identity h e d
  dsimp only at id
  rw [n,b,show defects f = pairs f + 2*Z from rfl] at id
  norm_num only [Nat.cast_ofNat,Bool.false_eq_true,ite_false] at id
  have sl := ledger h e d n b
  rw [cnt,mul_assoc 2 (w ∅) (w ∅ + 1)] at sl
  have pn : 0 ≤ pairs f := sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> decide
  have zn : 0 ≤ Z := sum_nonneg fun _ _ => by split <;> decide
  have nn := fun s (_ : s ∈ (univ : Finset (Finset ι))) => (zeroShape d n s).1
  have tot := sum_nonneg nn
  have non : 0 ≤ w ∅ * (w ∅+1) := by
    rcases le_or_gt 0 (w ∅) with a|a
    · exact mul_nonneg a (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have pf : pairs f = 0 := by omega
  have up : w ∅ ≤ 1 := by
    by_contra! r
    have : 2 ≤ w ∅ := by omega
    nlinarith
  have od : ∑ s, oddTerm w s = 2*Z := odds h e d n b
  have bound : ∑ s, allowance w s = 8*Z + ∑ s, slack w s := by
    simp only [allowance,sum_add_distrib,sum_sub_distrib,← mul_sum,od,atZero h e,atTop e,b,
      Bool.false_eq_true,ite_false]
    ring
  have test (x : Finset ι) := sum_le_sum (s:=univ) (fun s _ => gapBound d n x s)
  have z0 : Z = 0 := by
    by_contra nz
    obtain ⟨i,m⟩ : ∃ i, f (univ.erase i) = false := by
      by_contra! no
      exact nz (sum_eq_zero fun i _ => ite_eq_right (no i))
    have r := test {i}
    have eq : ∑ s, -gap w {i} s = 16 := by
      rw [sum_neg_distrib,gapSum e,sdiff_singleton_eq_erase]
      norm_num [g,m,h.2]
    rw [eq,bound] at r
    have one : w ∅ = 1 := by omega
    rw [one] at sl
    have zero := (sum_eq_zero_iff_of_nonneg nn).mp (by omega)
    have sat := (sum_eq_sum_iff_of_le (s:=univ) (fun s _ => gapBound d n {i} s)).mp (by omega)
    have o := sum_congr (s₁:=univ) rfl (fun s _ => oddSplit d s)
    simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,atZero h e,atTop e,od,b,
      Bool.false_eq_true,ite_false] at o
    exact noSaturation e d n (fun s => zero s (mem_univ _)) (by omega) i
      (fun s => sat s (mem_univ _))
  have z : w ∅ = -1 := by omega
  rw [z] at sl
  have down (x : Finset ι) : g f (univ \ x) ≤ g f x := by
    have r := test x
    have v := gapMod e x
    rw [sum_neg_distrib,gapSum e,bound] at r
    rw [gapSum e] at v
    omega
  have vanish (x : Finset ι) : ∑ s, gap w x s = 0 := by
    have v := down (univ \ x)
    rw [show univ \ (univ \ x) = x by ext; simp] at v
    rw [gapSum e,le_antisymm v (down x),sub_self]
  refine ⟨pf,z,by omega,?_⟩
  intro s k
  have a : ∑ x, (∑ t, gap w x t) * chi s x = 0 := by simp [vanish]
  simp only [sum_mul] at a
  rw [sum_comm] at a
  simp only [gap,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum,orth,mul_ite,mul_zero,
    sum_ite_eq',mem_univ,ite_true] at a
  rcases k with l|l <;> norm_num [eps,n,l] at a <;> omega
#print axioms nineteenSpectrum
end FourBias

namespace FourBias
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {f : Finset ι → Bool} {w : Finset ι → ℤ}

theorem allPairs (pf : pairs f = 0) (i j : ι) (ne : i ≠ j) : f {i,j} = true := by
  unfold pairs at pf
  have each (x y : ι) (_ : y ∈ (univ : Finset ι)) :
      0 ≤ (if x ≠ y ∧ f {x,y} = false then (1:ℤ) else 0) := by split <;> decide
  have r := (sum_eq_zero_iff_of_nonneg (fun x _ => sum_nonneg (each x))).mp pf i (mem_univ _)
  have t := (sum_eq_zero_iff_of_nonneg (each i)).mp r j (mem_univ _)
  simpa [ne] using t

theorem topCap (pf : pairs f = 0) (s : Finset ι) (k : s.card = 4) : top f s ≤ 2 := by
  let val (t : Finset ι) : ℤ := (-1:ℤ)^t.card * (if f t then 1 else 0)
  let low (m : ℕ) : ℤ := if m = 2 then 1 else if m = 1 ∨ m = 3 then -1 else 0
  have each (m) (hm : m ∈ range (s.card+1)) (t) (ht : t ∈ s.powersetCard m) :
      low m ≤ val t := by
    have sz := (mem_powersetCard.mp ht).2
    rw [mem_range,k] at hm
    by_cases a : m = 2
    · rw [a] at sz ⊢
      obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp sz
      norm_num [val,allPairs pf i j ne,sz,low]
    unfold val
    rw [sz]
    interval_cases m <;> first | contradiction | (split <;> norm_num [low])
  have r := sum_le_sum (fun m hm => sum_le_sum (each m hm))
  rw [← sum_powerset] at r
  simp only [sum_const,card_powersetCard,k,nsmul_eq_mul] at r
  have a : ∑ m ∈ range (4+1), ((4:ℕ).choose m : ℤ) * low m = -2 := by decide +kernel
  rw [a] at r
  change -(∑ t ∈ s.powerset, val t) ≤ 2
  omega

def row (w : Finset ι → ℤ) (i : ι) (m : ℕ) (s : Finset ι) : ℤ :=
  if i ∈ s ∧ s.card = m then w s else 0

set_option maxHeartbeats 900000

theorem rowSums (h : Full f) (e : ∀ x, g f x = ∑ t, w t * chi t x)
    (d : ∀ s, 4 < s.card → w s = 0) (n : Fintype.card ι = 9) (pf : pairs f = 0)
    (odd : ∀ s, s.card = 1 ∨ s.card = 3 → w s = 0) (i : ι) :
    (∑ s, row w i 2 s) = -4 ∧ (∑ s, row w i 4 s) = 12 := by
  have step (j : ι) : (∑ s, w s * chi s {i} * chi s {j}) =
      (if i = j then (16:ℤ) else 0) - 8 := by
    have val (s : Finset ι) : chi s (two i j) = chi s {i} * chi s {j} := by
      by_cases t : i = j
      · subst j
        simp only [two,ite_true,chi,prod_empty,prod_singleton,sign]
        split <;> norm_num
      simp only [two,ite_eq_right t,chi,prod_insert (show i ∉ ({j} : Finset ι) by simpa),
        prod_singleton]
    have a := e (two i j)
    simp only [val,← mul_assoc] at a
    rw [← a,g,two]
    by_cases t : i = j
    · norm_num [t,h.1]
    norm_num [t,allPairs pf i j t]
  have v := sum_congr (s₁:=univ) rfl (fun j _ => step j)
  rw [sum_comm] at v
  simp only [← mul_sum,oneSum,sum_sub_distrib,sum_ite_eq,mem_univ,ite_true,sum_const,
    card_univ,n,nsmul_eq_mul] at v
  have faces (s : Finset ι) :
      w s - w s * chi s {i} = 2 * row w i 2 s + 2 * row w i 4 s ∧
      w s * K s - w s * chi s {i} * K s = 10 * row w i 2 s + 2 * row w i 4 s := by
    by_cases a : i ∈ s
    · have pos := card_pos.mpr (show s.Nonempty from ⟨i,a⟩)
      by_cases z : w s = 0
      · simp [row,z]
      have l : s.card ≤ 4 := by by_contra! r; exact z (d s r)
      have u : ¬(s.card = 1 ∨ s.card = 3) := fun r => z (odd s r)
      rcases show s.card = 2 ∨ s.card = 4 by omega with q|q <;>
        constructor <;> simp only [row,chi,prod_singleton,sign,K,n,q] <;> norm_num [a] <;> ring
    simp only [row,chi,prod_singleton,sign,ite_eq_right a]
    simp [a]
  have a := sum_congr (s₁:=univ) rfl (fun s _ => (faces s).1)
  have c := sum_congr (s₁:=univ) rfl (fun s _ => (faces s).2)
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,atZero h e,← e,firstMoment h e,n,v] at a c
  norm_num [g,h.2] at a c
  constructor <;> linarith

end FourBias


namespace FourBias
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {f : Finset ι → Bool}

set_option maxHeartbeats 1600000

/-- On nine fully sensitive coordinates, at least twenty quartic terms survive. -/
theorem twenty (h : Full f) (p : Degree 4 f) (n : Fintype.card ι = 9) :
    20 ≤ count f := by
  have prev := improved h p n
  by_contra! lt
  have cnt : count f = 19 := by omega
  obtain ⟨w,d,e⟩ := spectrum p
  have b := (nine h p n).1
  obtain ⟨pf,w0,sl,odd⟩ := nineteenSpectrum h e d n b cnt
  have nn (s : Finset ι) (_ : s ∈ (univ : Finset (Finset ι))) := (zeroShape d n s).1
  have shape (s : Finset ι) (u : s ≠ ∅) (v : w s ≠ 0) :
      s.card = 2 ∨ s.card = 4 ∧ (w s = 1 ∨ w s = 2) := by
    have low := card_pos.mpr (nonempty_iff_ne_empty.mpr u)
    have high : s.card ≤ 4 := by by_contra! k; exact v (d s k)
    have ev : ¬(s.card = 1 ∨ s.card = 3) := fun k => v (odd s k)
    by_cases k : s.card = 2
    · exact .inl k
    have k4 : s.card = 4 := by omega
    have t := topCap pf s k4
    rw [top_eq e d s k4] at t
    have r := single_le_sum nn (mem_univ s)
    rw [sl] at r
    norm_num [slack,K,eps,u,v,k4,n] at r
    refine .inr ⟨k4,?_⟩
    by_contra! no
    have : w s ≤ -1 := by omega
    nlinarith
  let H := univ.filter fun s => s.card = 4 ∧ w s = 1
  have mem (s) : s ∈ H ↔ s.card = 4 ∧ w s = 1 := by simp [H]
  have eq (s : Finset ι) : (if s ∈ H then (1:ℤ) else 0) =
      2 * (if s.card = 4 ∧ top f s ≠ 0 then 1 else 0) - (if s.card = 4 then w s else 0) := by
    simp only [mem]
    by_cases k : s.card = 4
    · rw [top_eq e d s k]
      by_cases q : w s = 0
      · simp [k,q]
      have a := shape s (by intro z; simp [z] at k) q
      rcases a with r|⟨_,r|r⟩
      · omega
      · norm_num [k,r]
      · norm_num [k,r]
    simp [k]
  have m := sum_congr (s₁:=univ) rfl (fun s _ => eq s)
  rw [sum_boole,show univ.filter (· ∈ H) = H by ext; simp,sum_sub_distrib,← mul_sum,
    fourthSum h e d n b,pf,w0] at m
  unfold count at cnt
  have small : H.card = 11 := by omega
  have parity (s : Finset ι) (l : 2 ≤ s.card) (u : s.card ≤ 3) :
      (2:ℤ) ∣ ((H.filter (s ⊆ ·)).card : ℤ) + w s := by
    have each (t : Finset ι) (_ : t ∈ (univ : Finset (Finset ι))) :
        (2:ℤ) ∣ (if s ⊆ t then w t else 0) -
          ((if t ∈ H ∧ s ⊆ t then 1 else 0) + if t = s then w s else 0) := by
      simp only [mem]
      by_cases st : s ⊆ t
      · by_cases same : t = s
        · subst t; simp [show s.card ≠ 4 by omega]
        by_cases z : w t = 0
        · simp [z,same]
        have a := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨st,Ne.symm same⟩)
        rcases shape t (by intro r; simp [r] at a) z with r|⟨k,r|r⟩
        · omega
        · norm_num [same,st,k,r]
        · norm_num [same,st,k,r]
      · have ne : t ≠ s := by rintro rfl; exact st (Subset.refl _)
        simp [st,ne]
    have a := dvd_sum each
    rw [sum_sub_distrib,sum_add_distrib,sum_boole,sum_ite_eq',ite_eq_left (mem_univ s),
      show univ.filter (fun t => t ∈ H ∧ s ⊆ t) = H.filter (s ⊆ ·) by ext; simp] at a
    have := incidence e s l u
    omega
  have cyc : Cycle4 H := by
    refine ⟨fun s hs => ((mem s).mp hs).1,?_⟩
    intro s k
    have v := parity s (by omega) (by omega)
    rw [odd s (.inr k),add_zero] at v
    exact Int.natCast_dvd_natCast.mp v
  refine noEleven cyc small n ?_ ?_
  · intro i
    by_contra! miss
    have pt (s : Finset ι) (_ : s ∈ (univ : Finset (Finset ι))) :
        -2 * row w i 2 s ≤ slack w s := by
      unfold row
      split
      · rename_i k
        have v := parity s (by omega) (by omega)
        have empty : H.filter (s ⊆ ·) = ∅ := by
          apply filter_eq_empty_iff.mpr
          exact fun t ht sub => miss t ht (sub k.1)
        rw [empty,card_empty] at v
        have ne : s ≠ ∅ := by intro z; simp [z] at k
        norm_num [slack,K,eps,k.2,n,ne]
        rcases le_or_gt 0 (w s) with a|a
        · nlinarith
        · have : w s ≤ -2 := by omega
          nlinarith
      · simpa only [mul_zero] using nn s (mem_univ s)
    have z := sum_le_sum pt
    rw [← mul_sum,(rowSums h e d n pf odd i).1,sl] at z
    omega
  · intro i
    have pt (s : Finset ι) (_ : s ∈ (univ : Finset (Finset ι))) :
        (2:ℤ) ∣ (if s ∈ star H i then (1:ℤ) else 0) + row w i 4 s := by
      simp only [star,mem_filter,mem,row]
      by_cases k : s.card = 4
      · by_cases v : w s = 0
        · simp [v]
        have a := shape s (by intro r; simp [r] at k) v
        rcases a with r|⟨_,r|r⟩
        · omega
        · by_cases hi : i ∈ s <;> norm_num [hi,k,r]
        · by_cases hi : i ∈ s <;> norm_num [hi,k,r]
      simp [k]
    have z := dvd_sum pt
    rw [sum_add_distrib,sum_boole,show univ.filter (· ∈ star H i) = star H i by ext; simp,
       (rowSums h e d n pf odd i).2] at z
    omega

#print axioms twenty
end FourBias

namespace FourBias
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {f : Finset ι → Bool}

/-- Count an opposite failure and each failed pair through this coordinate. -/
def marks (f : Finset ι → Bool) (i : ι) : ℤ :=
  (∑ j, if i ≠ j ∧ f {i,j} = false then (1:ℤ) else 0) +
    if f (univ.erase i) = false then 1 else 0

/-- Four times the local cost. Each level-k term contributes 12/k times
its slack to each of its k coordinates. -/
def load (w : Finset ι → ℤ) (i : ι) : ℤ :=
  ∑ s, if i ∈ s then (12 / (s.card : ℤ)) * slack w s else 0

theorem loads {w : Finset ι → ℤ} (d : ∀ s, 4 < s.card → w s = 0)
    (n : Fintype.card ι = 9) : ∑ i, load w i = 12 * ∑ s, slack w s := by
  unfold load
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro s _
  rw [← sum_filter, show univ.filter (· ∈ s) = s by ext; simp, sum_const,nsmul_eq_mul]
  by_cases a : s.card = 0
  · obtain rfl := card_eq_zero.mp a
    norm_num [slack,K,eps,n]; ring
  by_cases b : 4 < s.card
  · simp [slack,d s b,show s ≠ ∅ by intro t; simp [t] at b,show s.card ≠ 4 by omega]
  have cases : s.card = 1 ∨ s.card = 2 ∨ s.card = 3 ∨ s.card = 4 := by omega
  rcases cases with k|k|k|k <;> norm_num [k] <;> ring

set_option maxHeartbeats 800000

/-- The exhaustive search only needs a coordinate with no defects and
local cost at most 12 times the total budget divided by the guaranteed
number of clean coordinates. The bound is valid for every support size. -/
theorem anchor (h : Full f) (p : Degree 4 f) (n : Fintype.card ι = 9)
    {w : Finset ι → ℤ} (d : ∀ s, 4 < s.card → w s = 0)
    (e : ∀ x, g f x = ∑ t, w t * chi t x) :
    ∃ i, marks f i = 0 ∧
      (9 - ∑ j, marks f j) * load w i ≤
        12 * (4 * count f - 72 - 4*pairs f - 2*w ∅ * (w ∅ + 1)) := by
  have m (i : ι) : 0 ≤ marks f i := by
    refine add_nonneg (sum_nonneg fun _ _ => ?_) ?_ <;> split <;> decide
  have up : ∑ j, marks f j ≤ defects f := by
    simp only [marks,defects,sum_add_distrib]
    have : 0 ≤ ∑ i, if f (univ.erase i) = false then (1:ℤ) else 0 :=
      sum_nonneg fun _ _ => by split <;> decide
    omega
  obtain ⟨b,s,t⟩ := nine h p n
  have pos : 0 < 9 - ∑ j, marks f j := by omega
  have nz : ∃ i, marks f i = 0 := by
    by_contra! bad
    have q := sum_le_sum (s:=univ) (fun i _ => show (1:ℤ) ≤ marks f i by
      have := m i; have := bad i; omega)
    simp only [sum_const,card_univ,n,nsmul_eq_mul] at q
    omega
  obtain ⟨x,hx⟩ := nz
  obtain ⟨i,hi,least⟩ := exists_min_image (univ.filter fun j => marks f j = 0)
    (load w) ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  refine ⟨i,(mem_filter.mp hi).2,?_⟩
  have nn (j : ι) : 0 ≤ load w j := by
    apply sum_nonneg
    intro y _
    split
    · exact mul_nonneg (Int.ediv_nonneg (by decide) (Int.natCast_nonneg _)) (zeroShape d n y).1
    · exact le_rfl
  have pt (j : ι) (_ : j ∈ (univ : Finset ι)) :
      (1 - marks f j) * load w i ≤ load w j := by
    by_cases z : marks f j = 0
    · simpa [z] using least j (mem_filter.mpr ⟨mem_univ _,z⟩)
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by have := m j; omega) (nn i)) (nn j)
  have r := sum_le_sum pt
  rw [← sum_mul,sum_sub_distrib,sum_const,card_univ,n,loads d n,ledger h e d n b] at r
  simpa using r

#print axioms anchor
end FourBias


/-!
# Four inequivalent 27-term examples at sensitivity nine

Bit j in a table represents the value on the support whose binary mask is j.
Each positive or negative coefficient is also encoded by one bit. The kernel
checks every input of the resulting real polynomial via its integral lift.
-/

namespace FourBias
open Finset

abbrev Input9 := Finset (Fin 9)

def code9 (x : Input9) : ℕ := ∑ i ∈ x, 2 ^ (i : ℕ)

def tableFn (n : ℕ) (x : Input9) : Bool := n.testBit (code9 x)

def polyEntry (a b : ℕ) (x : Input9) : ℤ :=
  (if tableFn a x then 1 else 0) - (if tableFn b x then 1 else 0)

def sens9 (f : Input9 → Bool) (x : Input9) : ℕ :=
  (univ.filter fun i : Fin 9 => f (symmDiff x {i}) ≠ f x).card

def ones9 (f : Input9 → Bool) : ℕ :=
  (univ.filter fun x : Input9 => sens9 f x = 1).card

set_option maxHeartbeats 16000000
set_option maxRecDepth 32768

theorem tableDegree {n a b : ℕ}
    (hz : ∀ s, 4 < s.card → polyEntry a b s = 0)
    (he : ∀ x, (if tableFn n x then (1 : ℤ) else 0) =
      ∑ s ∈ x.powerset, polyEntry a b s) : Degree 4 (tableFn n) := by
  refine ⟨fun s => (polyEntry a b s : ℝ), fun s hs => ?_, fun x => ?_⟩
  · simp [hz s hs]
  · have h := congrArg (fun t : ℤ => (t : ℝ)) (he x)
    push_cast at h
    simpa using h
def table0 : ℕ := 0x75e0ffaae0e0c000f5c0808aa000801f31a133af01a103afb181b38fb1b1b3bfad018d11a1018111a5038513a50f851fa8010055010103ffa003f757f5fff7fe
def plus0 : ℕ := 0x16000000010001010600010106011012290000000100010110000101120106240900010014010002690002164114696196
def minus0 : ℕ := 0x29000100040100020900020601100121160001001001000001000212010409011600000041000121960001411641961668
def table1 : ℕ := 0x75e0ffaae0e0c000ffc08a8aaa008a1f31a133af01a103af1181138f11b113bfad018d11a1018111af038f13af0f8f1fa8010055010103ff0003575755ff57fe
def plus1 : ℕ := 0x16000000010001010600010106011012290000000100010110000101120106260900010014010002690002164114694196
def minus1 : ℕ := 0x29000100040100020900020601100121160001001001000201000212010409011600000041000101960001411641961668
def table2 : ℕ := 0x5dcd888850c08080cdcd8111cccc8515fda1a0a000a3a7a7cd01a333ccffa737a8a1881100a380b3a1a1811105af85bfa8a1005500a3f7f70101035f55fff7fe
def plus2 : ℕ := 0x100000114000000000001010600010112001606210000000100010012000101100106042900010014000216610120024914696196
def minus2 : ℕ := 0x11000000421000000000006060100120201002101160001001000020021010000010409011600000041000161160001019661961668
def table3 : ℕ := 0x7effffffff818181ff818181ff818181ffffff7e818181ff818181ff818181ffff818181ff818181ff8181817effffff818181ff818181ff818181ffffffff7e
def plus3 : ℕ := 0x10000000100010100000000000001011600010116010000690000000100010100000101000016166900010116010000690100006916696916
def minus3 : ℕ := 0x101000001010000000001000000000100006901000069000101160001010000000001000000010069691601000069000101160001011669161668


/-- An input bijection matching single-coordinate changes preserves this statistic.
This also allows output complementation and translations of the cube. -/
theorem ones9_invariant {f g : Input9 → Bool}
    (e : Input9 ≃ Input9) (d : Fin 9 ≃ Fin 9)
    (h : ∀ x i, f (symmDiff x {i}) ≠ f x ↔ g (symmDiff (e x) {d i}) ≠ g (e x)) :
    ones9 f = ones9 g := by
  have r (x : Input9) : sens9 f x = sens9 g (e x) := by
    unfold sens9
    rw [card_filter,card_filter]
    conv_rhs => rw [← d.sum_comp]
    exact sum_congr rfl (fun i _ => if_congr (h x i) rfl rfl)
  unfold ones9
  rw [card_filter,card_filter]
  conv_rhs => rw [← e.sum_comp]
  exact sum_congr rfl (fun x _ => by rw [r])


def Profile27 (f : Input9 → Bool) (m : ℤ) (s : ℕ) : Prop :=
  Full f ∧ Degree 4 f ∧ count f = 27 ∧ mass f = m ∧ ones9 f = s

theorem profile0 : Profile27 (tableFn table0) 224 33 := by
  refine ⟨?_, tableDegree (a := plus0) (b := minus0) ?_ ?_, ?_, ?_, ?_⟩
  · unfold Full
    decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold count
    decide +kernel
  · unfold mass
    decide +kernel
  · unfold ones9
    decide +kernel

theorem profile1 : Profile27 (tableFn table1) 224 29 := by
  refine ⟨?_, tableDegree (a := plus1) (b := minus1) ?_ ?_, ?_, ?_, ?_⟩
  · unfold Full
    decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold count
    decide +kernel
  · unfold mass
    decide +kernel
  · unfold ones9
    decide +kernel

theorem profile2 : Profile27 (tableFn table2) 224 30 := by
  refine ⟨?_, tableDegree (a := plus2) (b := minus2) ?_ ?_, ?_, ?_, ?_⟩
  · unfold Full
    decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold count
    decide +kernel
  · unfold mass
    decide +kernel
  · unfold ones9
    decide +kernel

theorem profile3 : Profile27 (tableFn table3) 288 72 := by
  refine ⟨?_, tableDegree (a := plus3) (b := minus3) ?_ ?_, ?_, ?_, ?_⟩
  · unfold Full
    decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold count
    decide +kernel
  · unfold mass
    decide +kernel
  · unfold ones9
    decide +kernel

/-- Distinct sensitivity counts separate all four examples under any
coordinate permutation, bit flips and output complementation. -/
theorem fourProfiles :
    ∃ f g h k : Input9 → Bool, Profile27 f 224 33 ∧ Profile27 g 224 29 ∧
      Profile27 h 224 30 ∧ Profile27 k 288 72 :=
  ⟨_, _, _, _, profile0, profile1, profile2, profile3⟩

#print axioms fourProfiles
#print axioms ones9_invariant
end FourBias
