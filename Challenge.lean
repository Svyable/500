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

/-- Normalization at a fully sensitive zero vertex. -/
def Full (f : Finset ι → Bool) := f ∅ = false ∧ ∀ i, f {i} = true

/-- Number of positive outputs. -/
def mass (f : Finset ι → Bool) : ℤ := ∑ x, if f x then 1 else 0

/-- Twice the number of zeros on the pair and penultimate layers, counted together. -/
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
theorem verified_cap (h : Full f) (p : Degree 4 f) : Fintype.card ι ≤ 9 := by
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
theorem verified_nine (h : Full f) (p : Degree 4 f) (n : Fintype.card ι = 9) :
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

theorem exampleDefects : defects example9 = 0 := by
  have a : ∀ i j : Fin 9, i ≠ j → example9 {i,j} = true := by decide +kernel
  have b : ∀ i : Fin 9, example9 (univ.erase i) = true := by decide +kernel
  have t (i j : Fin 9) : ¬ (i ≠ j ∧ example9 {i,j} = false) := by
    rintro ⟨l,r⟩
    rw [a i j l] at r
    contradiction
  simp [defects,t,b]

theorem verified_sharpMass :
    (∀ f : Finset (Fin 9) → Bool, Full f → Degree 4 f → mass f ≤ 288) ∧
    ∃ f : Finset (Fin 9) → Bool, Full f ∧ Degree 4 f ∧ mass f = 288 := by
  constructor
  · intro f h p
    have r := (verified_nine h p (Fintype.card_fin 9)).2.1
    have := defect_nonneg f
    omega
  · refine ⟨example9,exampleFull,exampleDegree,?_⟩
    have r := (verified_nine exampleFull exampleDegree (Fintype.card_fin 9)).2.1
    rw [exampleDefects] at r
    omega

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

/-- Number of nonzero fourth mixed differences at zero. -/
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

theorem sparse (h : Full f) (e : ∀ x, g f x = ∑ t, w t * chi t x)
    (d : ∀ t, 4 < t.card → w t = 0) (n : Fintype.card ι = 9) (b : f univ = false) :
    36 + 2*pairs f + w ∅ * (w ∅ + 1) ≤ 2 * count f := by
  have q (v : ℤ) : v ≤ v^2 ∧ -v ≤ v^2 := by
    rcases le_or_gt 0 v with l|l
    · by_cases a : v = 0
      · simp [a]
      have : 1 ≤ v := by omega
      constructor <;> nlinarith
    · have : v ≤ -1 := by omega
      constructor <;> nlinarith
  have eq (s : Finset ι) : 4*w s - w s * K s - w s * eps s +
      (if s = ∅ then 2*(w ∅ ^ 2 + 3*w ∅) else 0) +
      4*(if s.card = 4 then w s else 0) ≤
      2*w s ^ 2 + 4*(if s.card = 4 ∧ top f s ≠ 0 then 1 else 0) := by
    by_cases u : s = ∅
    · subst s
      norm_num [K,eps,n]
      exact le_of_eq (by ring)
    rw [ite_eq_right u]
    by_cases t : 4 < s.card
    · simp [d s t,show s.card ≠ 4 by omega]
    by_cases k : s.card = 4
    · rw [top_eq e d s k]
      by_cases j : w s = 0
      · simp [j]
      norm_num [n,K,eps,k,j]
      rcases le_or_gt (w s) 1 with a|a
      · nlinarith
      · have : 2 ≤ w s := by omega
        nlinarith
    have pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr u)
    have cases : s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := by omega
    rcases cases with z|z|z <;> norm_num [K,eps,n,z] <;> linarith only [(q (w s)).1,(q (w s)).2]
  have v := sum_le_sum (s := univ) (fun s _ => eq s)
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,firstMoment h e,atZero h e,atTop e,
    sum_ite_eq',mem_univ,ite_true,energy e,fourthSum h e d n b] at v
  rw [n,b] at v
  norm_num at v
  norm_num [count]
  linarith only [v]

/-- The two defect counts determine both the Hamming weight and the signed
quartic sum, and give an unconditional lower bound on the quartic support. -/
theorem verified_quartic (h : Full f) (p : Degree 4 f) (n : Fintype.card ι = 9) :
    let z : ℤ := 8 - mass f / 32
    (∑ s, if s.card = 4 then top f s else 0) = 26 - z + pairs f ∧
    36 + 2*pairs f + z*(z+1) ≤ 2 * count f ∧ 18 ≤ count f := by
  obtain ⟨w,d,e⟩ := spectrum p
  have b := (verified_nine h p n).1
  have a := total e
  rw [n] at a
  norm_num at a
  dsimp only
  rw [show 8 - mass f / 32 = w ∅ by omega]
  have t := sparse h e d n b
  refine ⟨?_,t,?_⟩
  · rw [← fourthSum h e d n b]
    apply sum_congr rfl
    intro s _
    split
    · exact top_eq e d s (by assumption)
    · rfl
  · have pos : 0 ≤ pairs f := sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => by split <;> decide
    have u : 0 ≤ w ∅ * (w ∅ + 1) := by
      rcases le_or_gt 0 (w ∅) with l|l
      · exact mul_nonneg l (by omega)
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    omega

end FourBias


/-! ## Statements compared with the solution -/
namespace FourBias
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {f : Finset ι → Bool}

/-- The established degree-four ceiling in normalized coordinates. -/
theorem cap (h : Full f) (p : Degree 4 f) : Fintype.card ι ≤ 9 :=
  verified_cap h p

/-- At nine bits the opposite corner is zero. Two layers determine the weight. -/
theorem nine (h : Full f) (p : Degree 4 f) (n : Fintype.card ι = 9) :
    f univ = false ∧ mass f + 16 * defects f = 288 ∧
    (mass f = 192 ∨ mass f = 224 ∨ mass f = 256 ∨ mass f = 288) :=
  verified_nine h p n

/-- The maximum number of positive outputs is attained. -/
theorem sharpMass :
    (∀ f : Finset (Fin 9) → Bool, Full f → Degree 4 f → mass f ≤ 288) ∧
    ∃ f : Finset (Fin 9) → Bool, Full f ∧ Degree 4 f ∧ mass f = 288 :=
  verified_sharpMass

/-- The negative fourth differences satisfy an exact sum and a support bound. -/
theorem quartic (h : Full f) (p : Degree 4 f) (n : Fintype.card ι = 9) :
    let z : ℤ := 8 - mass f / 32
    (∑ s, if s.card = 4 then top f s else 0) = 26 - z + pairs f ∧
    36 + 2*pairs f + z*(z+1) ≤ 2 * count f ∧ 18 ≤ count f :=
  verified_quartic h p n
end FourBias

/-! Transport the two-layer identities to disjoint block flips in any finite cube. -/
namespace FourBias
open Finset

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Toggle the union of the selected blocks. -/
def toggle (x : Finset ι) (B : κ → Finset ι) (s : Finset κ) :=
  symmDiff x (s.biUnion B)

/-- A positive output means that the simultaneous flip changes the value at x. -/
def changes (f : Finset ι → Bool) (x : Finset ι) (B : κ → Finset ι) (s : Finset κ) :=
  decide (f (toggle x B s) ≠ f x)

def Separate (B : κ → Finset ι) : Prop := ∀ i j, i ≠ j → Disjoint (B i) (B j)

variable {B : κ → Finset ι} {f : Finset ι → Bool} {x : Finset ι} {d : ℕ}

omit [Fintype ι] [DecidableEq ι] in
theorem constant (r : ℝ) (n : ℕ) : Poly n (fun _ : Finset ι => r) := by
  classical
  refine ⟨fun s => if s = ∅ then r else 0,?_,?_⟩
  · intro s hs
    dsimp only
    split
    · subst s; simp at hs
    · rfl
  · intro t
    rw [sum_ite_eq']
    simp

omit [Fintype ι] [Fintype κ] in
theorem affine (x : Finset ι) (h : Separate B) (i : ι) :
    Poly 1 (fun s => if i ∈ toggle x B s then (1:ℝ) else 0) := by
  by_cases m : ∃ j, i ∈ B j
  · obtain ⟨j,hj⟩ := m
    have eq (s : Finset κ) : i ∈ s.biUnion B ↔ j ∈ s := by
      constructor
      · intro p
        obtain ⟨k,hk,t⟩ := mem_biUnion.mp p
        have z : j = k := by
          by_contra ne
          exact disjoint_left.mp (h j k ne) hj t
        exact z.symm ▸ hk
      · intro p; exact mem_biUnion.mpr ⟨j,p,hj⟩
    have v : Poly 1 (fun s : Finset κ => if j ∈ s then (1:ℝ) else 0) := by
      have a : Poly 1 (fun s => if bit j s then (1:ℝ) else 0) := coordinate j
      simpa [bit] using a
    by_cases t : i ∈ x
    · convert minus (constant 1 1) v using 1
      funext s
      by_cases r : j ∈ s <;> simp [toggle,mem_symmDiff,t,eq,r]
    · simpa [toggle,mem_symmDiff,t,eq] using v
  · have a (s : Finset κ) : i ∉ s.biUnion B := fun p => by
      obtain ⟨j,_,r⟩ := mem_biUnion.mp p
      exact m ⟨j,r⟩
    simpa [toggle,mem_symmDiff,a] using
      (constant (ι:=κ) (if i ∈ x then 1 else 0) 1)

omit [Fintype ι] in
theorem liftedTerm (x : Finset ι) (h : Separate B) (t : Finset ι) (c : ℝ) :
    Poly t.card (fun s => c * ∏ i ∈ t, if i ∈ toggle x B s then (1:ℝ) else 0) := by
  induction t using Finset.induction_on with
  | empty => simpa using (constant (ι:=κ) c 0)
  | @insert i t hi ih =>
    rw [card_insert_of_notMem hi]
    convert times ih (affine x h i) using 1
    funext s
    rw [prod_insert hi]
    ring

theorem blockDegree (p : Degree d f) (x : Finset ι) (h : Separate B) :
    Degree d (changes f x B) := by
  obtain ⟨a,ha,e⟩ := p
  let term (t : Finset ι) (s : Finset κ) : ℝ :=
    a t * ∏ i ∈ t, if i ∈ toggle x B s then (1:ℝ) else 0
  have good (t : Finset ι) : Poly d (term t) := by
    by_cases r : d < t.card
    · simpa [term,ha t r] using (constant (ι:=κ) 0 d)
    obtain ⟨u,v,k⟩ := liftedTerm x h t (a t)
    exact ⟨u,fun s hs => v s (by omega),k⟩
  have val (s : Finset κ) : (if f (toggle x B s) then (1:ℝ) else 0) = ∑ t, term t s := by
    rw [e,← show univ.filter (fun t => t ⊆ toggle x B s) =
      (toggle x B s).powerset by ext; simp, sum_filter]
    apply sum_congr rfl
    intro t _
    simp only [term,prod_boole,mul_ite,mul_one,mul_zero]
    apply if_congr (show t ⊆ toggle x B s ↔ ∀ i ∈ t, i ∈ toggle x B s from Iff.rfl) rfl rfl
  have all (u : Finset (Finset ι)) : Poly d (fun s => ∑ t ∈ u, term t s) := by
    induction u using Finset.induction_on with
    | empty => simpa using (constant (ι:=κ) 0 d)
    | @insert t ts ht ih => simpa only [sum_insert ht] using plus (good t) ih
  have v : Poly d (fun s => if f (toggle x B s) then (1:ℝ) else 0) := by
    simp only [val]
    exact all univ
  change Poly d (fun s => if changes f x B s then (1:ℝ) else 0)
  cases u : f x with
  | false => simpa [changes,u] using v
  | true =>
    convert minus (constant 1 d) v using 1
    funext s
    cases r : f (toggle x B s) <;> simp [changes,u,r]

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
theorem blockFull (u : ∀ i, f (symmDiff x (B i)) ≠ f x) : Full (changes f x B) := by
  constructor
  · have e : symmDiff x ∅ = x := by ext; simp [mem_symmDiff]
    simp [changes,toggle,e]
  · intro i; simpa [changes,toggle] using u i

/-- The full joint response to nine disjoint sensitive blocks. -/
theorem nineBlocks (p : Degree 4 f) (h : Separate B) (u : ∀ i, f (symmDiff x (B i)) ≠ f x)
    (n : Fintype.card κ = 9) :
    let r := changes f x B
    f (toggle x B univ) = f x ∧
    mass r + 16 * defects r = 288 ∧
    (mass r = 192 ∨ mass r = 224 ∨ mass r = 256 ∨ mass r = 288) ∧
    18 ≤ count r := by
  have d' := blockDegree p x h
  obtain ⟨op,eq,values⟩ := nine (blockFull u) d' n
  exact ⟨by simpa [changes] using op,eq,values,(quartic (blockFull u) d' n).2.2⟩

/- Removing one selector really toggles the same block at the opposite corner. -/
omit [Fintype ι] in
theorem returnFlip (x : Finset ι) (h : Separate B) (i : κ) :
    symmDiff (toggle x B univ) (B i) = toggle x B (univ.erase i) := by
  ext a
  have iff : a ∈ (univ.erase i).biUnion B ↔ a ∈ univ.biUnion B ∧ a ∉ B i := by
    constructor
    · intro t
      obtain ⟨j,hj,r⟩ := mem_biUnion.mp t
      exact ⟨mem_biUnion.mpr ⟨j,mem_univ _,r⟩,disjoint_left.mp (h j i (mem_erase.mp hj).1) r⟩
    · rintro ⟨t,u⟩
      obtain ⟨j,hj,r⟩ := mem_biUnion.mp t
      exact mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨by rintro rfl; contradiction,hj⟩,r⟩
  have sub : a ∈ B i → a ∈ univ.biUnion B := fun t => mem_biUnion.mpr ⟨i,mem_univ _,t⟩
  simp only [toggle,mem_symmDiff,iff]
  tauto

/-- In particular the opposite corner still responds to at least six of the
same nine blocks. A failed double flip reduces the allowance of three misses. -/
theorem missedReturns (p : Degree 4 f) (h : Separate B) (u : ∀ i, f (symmDiff x (B i)) ≠ f x)
    (n : Fintype.card κ = 9) :
    pairs (changes f x B) +
      2 * ((univ.filter fun i => f (symmDiff (toggle x B univ) (B i)) = f (toggle x B univ)).card : ℤ)
      ≤ 6 := by
  obtain ⟨r,t,v,_⟩ := nineBlocks p h u n
  have l : defects (changes f x B) ≤ 6 := by omega
  simp only [returnFlip x h, r]
  unfold defects at l
  unfold pairs
  simpa only [changes,decide_eq_false_iff_not,not_not,sum_boole] using l

theorem disjointCap (p : Degree 4 f) (h : Separate B) (u : ∀ i, f (symmDiff x (B i)) ≠ f x) :
    Fintype.card κ ≤ 9 :=
  cap (blockFull u) (blockDegree p x h)

end FourBias
