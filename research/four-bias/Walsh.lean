import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-! A two-layer identity at degree four. Inputs are supports of Boolean vectors. -/
namespace FourBias
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A real multilinear polynomial of degree at most d evaluated on the cube.
The squarefree monomial indexed by s is 1 exactly when s ⊆ x. -/
def Degree (d : ℕ) (f : Finset ι → Bool) : Prop :=
  ∃ p : Finset ι → ℝ, (∀ s, d < s.card → p s = 0) ∧
    ∀ x, (if f x then (1 : ℝ) else 0) = ∑ s ∈ x.powerset, p s

def Full (f : Finset ι → Bool) := f ∅ = false ∧ ∀ i, f {i} = true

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

/-- No fully sensitive ten-cube, and no larger one either. -/
theorem cap (h : Full f) (p : Degree 4 f) : Fintype.card ι ≤ 9 := by
  obtain ⟨w,d,e⟩ := spectrum p
  have u := identity h e d
  have v := budget h e d
  have a := defect_nonneg f
  dsimp only at u
  by_contra! t
  have n : (10:ℤ) ≤ Fintype.card ι := by omega
  have b : 0 ≤ (if f univ then (1:ℤ) else 0) := by split <;> decide
  have l : 3 ≤ w ∅ := by
    nlinarith only [u,a,n,mul_nonneg (show 0 ≤ (Fintype.card ι : ℤ)-5 by omega) b]
  nlinarith only [v,l,n,b]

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

#print axioms cap
#print axioms nine
end FourBias
