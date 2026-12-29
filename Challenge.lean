module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod

/-!
# The worst regular effective-depth certificate
For every h ≥ 16 the largest score on at most 128 h² 2^h variables lies between
2h − 1 and 2h + 16. The lower examples are minimally unsatisfiable and have one
more clause than variables. The exact theorem is Fair.regular_resolution_envelope
at the end of this file. The definitions it needs are in the first section.
This file includes full proofs so that the statement also checks in isolation.
-/

@[expose] public section

/-! Ordinary regular tree resolution, recording the law of the input label
of a uniformly branched path. The index A lists unavailable pivots. -/
namespace Fair
open Finset
noncomputable section
/-- A clause is a finite disjunction. A literal (v,b) holds when v has value b. -/
abbrev Clause (V : Type) := Finset (V × Bool)
/-- The variables of either polarity in a clause. -/
def supp {V : Type} [DecidableEq V] (L : Clause V) := L.image Prod.fst
/-- The input label of a one-leaf proof has unit mass. -/
def point {C : Type} [DecidableEq C] (c : C) (i : C) : ℝ := if i = c then 1 else 0
/-- The label law after choosing each child with probability one half. -/
def avg {C : Type} (p q : C → ℝ) (c : C) : ℝ := (p c + q c) / 2

/-- A finite ordinary resolution proof of L with input law p and forbidden pivots A.
A leaf is an input clause. Each step removes the pivot from two opposite premises,
unites their remainders and forbids that pivot in both subtrees. Thus empty A and
empty L give a regular tree refutation, allowing repeated input labels. -/
inductive Derives {V C : Type} [DecidableEq V] [DecidableEq C] (F : C → Clause V) :
    Finset V → Clause V → (C → ℝ) → Prop where
  | leaf (A : Finset V) (c : C) : Derives F A (F c) (point c)
  | step {A : Finset V} {v : V} {L R : Clause V} {p q : C → ℝ}
      (fresh : v ∉ A) (clean : v ∉ supp (L ∪ R))
      (left : Derives F (insert v A) (insert (v,true) L) p)
      (right : Derives F (insert v A) (insert (v,false) R) q) :
      Derives F A (L ∪ R) (avg p q)

/-- The right-hand expression in Kunisky (41) with clause mass p. -/
def score {V C : Type} [DecidableEq V] [Fintype V] [Fintype C]
    (F : C → Clause V) (p : C → ℝ) : ℝ :=
  (1 + ∑ v : V, Real.sqrt (∑ i : C, if v ∈ supp (F i) then p i else 0)) /
    (∑ i, Real.sqrt (p i))

/-- Every assignment falsifies a clause, and deletion of any single clause permits a satisfying assignment. -/
def Minimal {V C : Type} (F : C → Clause V) : Prop :=
  (∀ a : V → Bool, ∃ c : C, ∀ l ∈ F c, a l.1 ≠ l.2) ∧
  ∀ c : C, ∃ a : V → Bool, ∀ d : C, d ≠ c → ∃ l ∈ F d, a l.1 = l.2

/-- Selector variables and the private variables of m blocks of size k. -/
abbrev Var (m k : ℕ) := Fin m ⊕ (Fin m × Fin k)
/-- One outer clause and one clause per variable. -/
abbrev Idx (m k : ℕ) := Option (Var m k)
variable {m k : ℕ}
/-- The selector of a block. -/
abbrev y (i : Fin m) : Var m k := .inl i
/-- Column j of block i. -/
abbrev x (i : Fin m) (j : Fin k) : Var m k := .inr (i,j)
/-- The positive disjunction for a block. -/
abbrev big (i : Fin m) : Idx m k := some (.inl i)
/-- The binary clause forbidding a selected entry from being true. -/
abbrev edge (i : Fin m) (j : Fin k) : Idx m k := some (.inr (i,j))
/-- The outer disjunction, all positive block clauses, and all selector implications. -/
def blocks (m k : ℕ) : Idx m k → Clause (Var m k)
  | none => univ.image fun i => (y i, true)
  | some (.inl i) => univ.image fun j => (x i j, true)
  | some (.inr (i,j)) => {(y i,false), (x i j,false)}
end
end Fair

/-! Fair branching in a regular resolution tree yields a probability law on
input clauses. All literals on already used pivots must survive to the
current clause, so any variable of an input clause halves the possible mass
when it is first queried. -/
namespace Fair
open Finset

variable {V C : Type} [DecidableEq V] [DecidableEq C]
  {F : C → Clause V} {A : Finset V} {L : Clause V} {p : C → ℝ}

/-- A literal on an unavailable pivot cannot be removed in this subtree. -/
private theorem survive (d : Derives F A L p) (c : C) (hp : p c ≠ 0)
    (l : V × Bool) (hl : l ∈ F c) (ha : l.1 ∈ A) : l ∈ L := by
  induction d with
  | leaf A i =>
    by_cases h : c = i
    · simpa [h] using hl
    · simp [point,h] at hp
  | @step A v L R p q fresh _ _ _ ihp ihq =>
    have ne : l.1 ≠ v := fun e => fresh (e ▸ ha)
    by_cases h : p c = 0
    · have hq : q c ≠ 0 := by
        intro e
        simp [avg,h,e] at hp
      refine mem_union.mpr (.inr ?_)
      exact (mem_insert.mp (ihq hq (mem_insert_of_mem ha))).resolve_left
        (fun e => ne (congrArg Prod.fst e))
    · refine mem_union.mpr (.inl ?_)
      exact (mem_insert.mp (ihp h (mem_insert_of_mem ha))).resolve_left
        (fun e => ne (congrArg Prod.fst e))

/-- A leaf label mentioning the pivot can occur on only one side. -/
private theorem exclusive {v : V} {R : Clause V} {q : C → ℝ}
    (clean : v ∉ supp (L ∪ R))
    (left : Derives F (insert v A) (insert (v,true) L) p)
    (right : Derives F (insert v A) (insert (v,false) R) q)
    (c : C) (hc : v ∈ supp (F c)) : p c = 0 ∨ q c = 0 := by
  obtain ⟨l,hl,he⟩ := mem_image.mp hc
  have hm : l.1 ∈ insert v A := mem_insert.mpr (.inl he)
  have no : l ∉ L ∪ R := fun u => clean (mem_image.mpr ⟨l,u,he⟩)
  by_contra! h
  have le := (mem_insert.mp (survive left c h.1 l hl hm)).resolve_right
    (fun m => no (mem_union.mpr (.inl m)))
  have re := (mem_insert.mp (survive right c h.2 l hl hm)).resolve_right
    (fun m => no (mem_union.mpr (.inr m)))
  have bad : true = false := congrArg Prod.snd (le.symm.trans re)
  contradiction

private theorem childSupp {v : V} {b : Bool} (h : supp L ⊆ A) :
    supp (insert (v,b) L) ⊆ insert v A := by
  intro w hw
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hw
  rcases mem_insert.mp hl with rfl | m
  · exact mem_insert_self _ _
  · exact mem_insert_of_mem (h (mem_image_of_mem Prod.fst m))

/-- A regular proof evaluated at a node where all literals have been queried
gives an input probability law. At an empty root its cap is 2^(-width). -/
theorem Derives.laws [Fintype C] (d : Derives F A L p) (h : supp L ⊆ A) :
    (∀ c, 0 ≤ p c) ∧ (∑ c, p c = 1) ∧
    (∀ c, p c * 2 ^ (supp (F c) \ A).card ≤ 1) := by
  induction d with
  | leaf A i =>
    refine ⟨fun c => by simp [point]; split <;> norm_num, by simp [point], ?_⟩
    intro c
    by_cases e : c = i
    · subst c
      simp [point,sdiff_eq_empty_iff_subset.mpr h]
    · simp [point,e]
  | @step A v L R p q fresh clean left right ihp ihq =>
    have subL : supp L ⊆ A := fun _ m =>
      h (image_subset_image (subset_union_left (s₁ := L) (s₂ := R)) m)
    have subR : supp R ⊆ A := fun _ m =>
      h (image_subset_image (subset_union_right (s₁ := L) (s₂ := R)) m)
    obtain ⟨np,sp,bp⟩ := ihp (childSupp subL)
    obtain ⟨nq,sq,bq⟩ := ihq (childSupp subR)
    refine ⟨fun c => div_nonneg (add_nonneg (np c) (nq c)) (by norm_num), ?_, ?_⟩
    · simp only [avg,div_eq_mul_inv,← sum_mul,sum_add_distrib,sp,sq]
      norm_num
    intro c
    specialize bp c
    specialize bq c
    unfold avg
    by_cases e : v ∈ supp (F c)
    · have eq : (supp (F c) \ insert v A).card + 1 = (supp (F c) \ A).card := by
        rw [sdiff_insert]
        exact card_erase_add_one (mem_sdiff.mpr ⟨e,fresh⟩)
      rw [← eq,pow_succ]
      rcases exclusive clean left right c e with h | h
      · rw [h]
        linarith only [bq]
      · rw [h]
        linarith only [bp]
    · rw [sdiff_insert_of_notMem e] at bp bq
      linarith only [bp,bq]
end Fair

namespace Fair
open Finset

/-- Removing the outer clause permits all groups to be inactive.
Removing a group clause or an edge clause permits that group alone
to be active. In the edge case only the exempted coordinate is true
in the active group. -/
theorem minimal_blocks {m k : ℕ} (hk : 0 < k) : Minimal (blocks m k) := by
  let j₀ : Fin k := ⟨0, hk⟩
  constructor
  · intro a
    by_cases h : ∃ i : Fin m, a (y i) = true
    · obtain ⟨i, hi⟩ := h
      by_cases g : ∃ j : Fin k, a (x i j) = true
      · obtain ⟨j, hj⟩ := g
        refine ⟨edge i j, ?_⟩
        intro l hl
        rcases mem_insert.mp hl with rfl | hl
        · simpa only [hi] using (by decide : true ≠ false)
        · obtain rfl := mem_singleton.mp hl
          simpa only [hj] using (by decide : true ≠ false)
      · refine ⟨big i, ?_⟩
        intro l hl
        obtain ⟨j, _, rfl⟩ := mem_image.mp hl
        exact fun e => g ⟨j,e⟩
    · refine ⟨none, ?_⟩
      intro l hl
      obtain ⟨i, _, rfl⟩ := mem_image.mp hl
      exact fun e => h ⟨i,e⟩
  · rintro (_ | (i | ⟨i,j⟩))
    · refine ⟨Sum.elim (fun _ => false) (fun _ => true), ?_⟩
      rintro (_ | (r | ⟨r,s⟩)) ne
      · exact (ne rfl).elim
      · exact ⟨(x r j₀, true), mem_image.mpr ⟨j₀, mem_univ _, rfl⟩, rfl⟩
      · exact ⟨(y r, false), mem_insert_self _ _, rfl⟩
    · let a : Var m k → Bool := Sum.elim (fun r => decide (r = i))
        (fun z => decide (z.1 ≠ i))
      refine ⟨a, ?_⟩
      rintro (_ | (r | ⟨r,s⟩)) ne
      · exact ⟨(y i, true), mem_image.mpr ⟨i, mem_univ _, rfl⟩, by simp [a]⟩
      · have h : r ≠ i := fun e => ne (by rw [e])
        exact ⟨(x r j₀, true), mem_image.mpr ⟨j₀, mem_univ _, rfl⟩, by simp [a,h]⟩
      · by_cases h : r = i
        · exact ⟨(x r s, false), mem_insert_of_mem (mem_singleton_self _), by simp [a,h]⟩
        · exact ⟨(y r, false), mem_insert_self _ _, by simp [a,h]⟩
    · let a : Var m k → Bool := Sum.elim (fun r => decide (r = i))
        (fun z => decide (z.1 ≠ i ∨ z.2 = j))
      refine ⟨a, ?_⟩
      rintro (_ | (r | ⟨r,s⟩)) ne
      · exact ⟨(y i, true), mem_image.mpr ⟨i, mem_univ _, rfl⟩, by simp [a]⟩
      · exact ⟨(x r j, true), mem_image.mpr ⟨j, mem_univ _, rfl⟩, by simp [a]⟩
      · by_cases h : r = i
        · have g : s ≠ j := fun e => ne (by rw [h,e])
          exact ⟨(x r s, false), mem_insert_of_mem (mem_singleton_self _), by simp [a,h,g]⟩
        · exact ⟨(y r, false), mem_insert_self _ _, by simp [a,h]⟩

/-- Two identical indexed clauses would contradict deletion minimality. -/
theorem injective_blocks {m k : ℕ} (hk : 0 < k) : Function.Injective (blocks m k) := by
  have h : Minimal (blocks m k) := minimal_blocks hk
  intro c d eq
  by_contra ne
  obtain ⟨a, ha⟩ := h.2 c
  obtain ⟨b, hb⟩ := h.1 a
  by_cases e : b = c
  · obtain ⟨l, hl, sat⟩ := ha d (Ne.symm ne)
    exact hb l (by rw [e,eq]; exact hl) sat
  · obtain ⟨l, hl, sat⟩ := ha b e
    exact hb l hl sat

end Fair

open Finset
noncomputable section
namespace Fair

private lemma exp_sq {n : ℕ} (hn : 4 ≤ n) : (n : ℝ)^2 ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have four : (4 : ℝ) ≤ n := by exact_mod_cast hn
    rw [Nat.cast_succ, pow_succ (2 : ℝ) n]
    nlinarith

private lemma exp_all (d : ℕ) : (d : ℝ)^2 ≤ 4 * 2^d := by
  by_cases h : 4 ≤ d
  · linarith [exp_sq h, show (0 : ℝ) ≤ 2^d by positivity]
  · have small : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases small with rfl | rfl | rfl | rfl <;> norm_num

/- Beyond width 2t, the excess times the square root of the weight
is bounded by 2 / 2^t, uniformly in the width. -/
private lemma width_bound {t w : ℕ} {p : ℝ} (hp : 0 ≤ p)
    (hc : p * 2^w ≤ 1) {δ : ℝ} (hd : 0 < δ) (he : δ * ((t:ℝ) * 2^t) = 1) :
    (w:ℝ) * Real.sqrt p ≤ 2*(t:ℝ) * (Real.sqrt p + δ) := by
  by_cases small : w ≤ 2*t
  · have e : (w:ℝ) ≤ 2*(t:ℝ) := by exact_mod_cast small
    exact mul_le_mul e (le_add_of_nonneg_right hd.le) (Real.sqrt_nonneg _) (by positivity)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge small)
  have sq : ((d:ℝ) * Real.sqrt p * 2^t)^2 ≤ (2:ℝ)^2 := by
    calc
      _ = (d:ℝ)^2 * p * (2^t)^2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hp]
      _ ≤ (4 * 2^d) * p * (2^t)^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (exp_all d) hp) (by positivity)
      _ = 4 * (p * 2^(2*t+d)) := by
        rw [pow_add, Nat.mul_comm 2 t, pow_mul]
        ring
      _ ≤ 4 * 1 := mul_le_mul_of_nonneg_left hc (by norm_num)
      _ = _ := by norm_num
  have hsmall : (d:ℝ) * Real.sqrt p * 2^t ≤ 2 := le_of_sq_le_sq sq (by norm_num)
  have gap : (d:ℝ) * Real.sqrt p ≤ 2 * (t:ℝ) * δ := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^t)
    linarith only [he,hsmall]
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  linarith only [gap]

/- Charge each incidence p/(√p+δ). The saved t p per input pays
for the uniform allowance δ per variable. -/
private lemma column_budget {t w : ℕ} (ht : 16 ≤ t) {p : ℝ} (hp : 0 ≤ p)
    (hp1 : p ≤ 1) (hc : p * 2^w ≤ 1) {δ : ℝ} (hd : 0 < δ)
    (he : δ * ((t:ℝ) * 2^t) = 1) :
    (w:ℝ) * (p / (Real.sqrt p + δ)) + (t:ℝ) * p ≤
      (2*(t:ℝ)+1) * Real.sqrt p := by
  have pos : 0 < Real.sqrt p + δ := by positivity
  have r := Real.sqrt_nonneg p
  by_cases h : w ≤ t
  · have charge : p / (Real.sqrt p + δ) ≤ Real.sqrt p := by
      apply (div_le_iff₀ pos).mpr
      nlinarith only [Real.sq_sqrt hp, mul_nonneg r hd.le]
    have mass : p ≤ Real.sqrt p := Real.le_sqrt_of_sq_le (by nlinarith)
    have le : (w:ℝ) ≤ t := by exact_mod_cast h
    have one := mul_le_mul le charge (div_nonneg hp pos.le) (by positivity)
    have two := mul_le_mul_of_nonneg_left mass (show 0 ≤ (t:ℝ) by positivity)
    linarith only [one, two, r]
  · have e : (t:ℝ)^2 ≤ 2^w :=
      (exp_sq (show 4 ≤ t by omega)).trans
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (le_of_not_ge h))
    have a : (t:ℝ) * Real.sqrt p ≤ 1 := by
      apply le_of_sq_le_sq _ (by norm_num)
      rw [mul_pow, Real.sq_sqrt hp, one_pow, mul_comm]
      exact (mul_le_mul_of_nonneg_left e hp).trans hc
    have one : (t:ℝ) * p ≤ Real.sqrt p := by
      have z := mul_le_mul_of_nonneg_right a r
      rw [mul_assoc, Real.mul_self_sqrt hp, one_mul] at z
      exact z
    have two : (w:ℝ) * (p / (Real.sqrt p + δ)) ≤ 2*(t:ℝ) * Real.sqrt p := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ pos).mpr
      have z := mul_le_mul_of_nonneg_right (width_bound hp hc hd he) r
      rw [mul_assoc, Real.mul_self_sqrt hp] at z
      linarith only [z]
    linarith only [one,two]

private lemma row_budget {V C : Type} [Fintype C] [DecidableEq V]
    (S : C → Finset V) (p : C → ℝ) (hp : ∀ i, 0 ≤ p i)
    {δ : ℝ} (hd : 0 < δ) (v : V) :
    Real.sqrt (∑ i : C, if v ∈ S i then p i else 0) ≤
      δ + ∑ i : C, if v ∈ S i then p i / (Real.sqrt (p i) + δ) else 0 := by
  let q (i : C) : ℝ := if v ∈ S i then p i else 0
  let c (i : C) : ℝ := if v ∈ S i then p i / (Real.sqrt (p i) + δ) else 0
  have hq (i : C) : 0 ≤ q i := by
    unfold q
    split
    · exact hp i
    · exact le_rfl
  let r := Real.sqrt (∑ i, q i)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have each (i : C) : q i ≤ c i * (r + δ) := by
    by_cases a : v ∈ S i
    · have qr : p i ≤ ∑ j, q j := by
        have e : q i ≤ ∑ j, q j :=
          single_le_sum (f := q) (fun j _ => hq j) (mem_univ i)
        simpa only [q, ite_eq_left a] using e
      have pos : 0 < Real.sqrt (p i) + δ := by positivity
      simp only [q, c, ite_eq_left a]
      calc
        _ = p i / (Real.sqrt (p i) + δ) * (Real.sqrt (p i) + δ) :=
          (div_mul_cancel₀ _ pos.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (Real.sqrt_le_sqrt qr) le_rfl)
          (div_nonneg (hp i) pos.le)
    · simp [q, c, a]
  have e : r^2 ≤ (∑ i, c i) * (r + δ) := by
    rw [sum_mul]
    exact (Real.sq_sqrt (sum_nonneg fun i _ => hq i)).le.trans
      (sum_le_sum fun i _ => each i)
  change r ≤ δ + ∑ i, c i
  apply le_of_mul_le_mul_right _ (show 0 < r + δ by positivity)
  nlinarith only [e, sq_nonneg δ, mul_nonneg hr hd.le]

theorem sharpUpper {V C : Type} [Fintype V] [Fintype C] [DecidableEq V]
    (S : C → Finset V) (p : C → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hc : ∀ i, p i * 2 ^ (S i).card ≤ 1) (t : ℕ) (ht : 16 ≤ t)
    (hn : Fintype.card V ≤ t^2 * 2^t) :
    1 + (∑ v : V, Real.sqrt (∑ i : C, if v ∈ S i then p i else 0)) ≤
      (2*(t:ℝ)+2) * (∑ i, Real.sqrt (p i)) := by
  have ht0 : 0 < t := by omega
  let δ := 1 / ((t:ℝ) * 2^t)
  have hd : 0 < δ := by unfold δ; positivity
  have he : δ * ((t:ℝ) * 2^t) = 1 := div_mul_cancel₀ _ (by positivity)
  have hi1 (i : C) : p i ≤ 1 :=
    (single_le_sum (f := p) (fun j _ => hp j) (mem_univ i)).trans hs.le
  have mass : 1 ≤ ∑ i, Real.sqrt (p i) := by
    rw [← hs]
    apply sum_le_sum
    intro i _
    exact Real.le_sqrt_of_sq_le (by nlinarith [hp i,hi1 i])
  have flat : (∑ _v : V, δ) ≤ t := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    have hn' : (Fintype.card V : ℝ) ≤ (t:ℝ)^2 * 2^t := by exact_mod_cast hn
    calc
      _ ≤ (t:ℝ)^2 * 2^t * δ := mul_le_mul_of_nonneg_right hn' hd.le
      _ = (t:ℝ) * (δ * ((t:ℝ) * 2^t)) := by ring
      _ = _ := by rw [he, mul_one]
  have col (i : C) :
      (∑ v : V, if v ∈ S i then p i / (Real.sqrt (p i) + δ) else 0) + (t:ℝ) * p i ≤
        (2*(t:ℝ)+1) * Real.sqrt (p i) := by
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    exact column_budget ht (hp i) (hi1 i) (hc i) hd he
  have rows := sum_le_sum (s := univ) (fun v _ => row_budget S p hp hd v)
  rw [sum_add_distrib, sum_comm (s := univ) (t := univ)] at rows
  have cols := sum_le_sum (s := univ) (fun i _ => col i)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, hs, mul_one] at cols
  linarith only [flat, rows, cols, mass]

end Fair
end

namespace Fair
open Finset

/-- The private variables of each large clause buy one copy of its square-root
mass each. The small clauses together contribute at most nine in total
in the denominator. -/
theorem lower {m k : ℕ} {p : Idx m k → ℝ} (hp : ∀ c, 0 ≤ p c) (hn : p none ≤ 1)
    (a : Fin m → ℝ) (u : Fin k → ℝ) (an : ∀ i, 0 ≤ a i)
    (hu : (∑ j, Real.sqrt (u j)) ≤ 3) (ha : (∑ i, Real.sqrt (a i)) ≤ 3)
    (he : ∀ i j, p (edge i j) ≤ a i * u j) (t : ℕ) (hk : k = 2*t)
    (hb : ∀ i, (1/2 : ℝ)^k / 2 ≤ p (big i)) (hm : 2 * 10 * k * 2^t ≤ m)
    (ht : 0 < t) : (k : ℝ) - 1 ≤ score (blocks m k) p := by
  let D := ∑ i : Fin m, Real.sqrt (p (big i))
  let Z := ∑ c, Real.sqrt (p c)
  let E := ∑ i : Fin m, ∑ j : Fin k, Real.sqrt (p (edge i j))
  have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hD : 10 * k ≤ D := by
    have hmi : (2:ℝ) * 10 * k * 2^t ≤ m := by exact_mod_cast hm
    calc
      _ ≤ (m:ℝ) / (2 * 2^t) := by
        rw [le_div_iff₀ (by positivity : (0:ℝ) < 2 * 2^t)]
        linarith only [hmi]
      _ = ∑ _i : Fin m, 1 / (2 * (2:ℝ)^t) := by
        simp [div_eq_mul_inv]
      _ ≤ D := by
        apply sum_le_sum
        intro i _
        apply Real.le_sqrt_of_sq_le
        refine le_trans ?_ (hb i)
        rw [hk, Nat.mul_comm 2 t, pow_mul, div_pow (1:ℝ) 2 t, one_pow]
        field_simp
        norm_num
  have hE : E ≤ 9 := by
    calc
      E ≤ ∑ i : Fin m, ∑ j : Fin k, Real.sqrt (a i * u j) :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => Real.sqrt_le_sqrt (he i j)
      _ = (∑ i, Real.sqrt (a i)) * ∑ j, Real.sqrt (u j) := by
        rw [sum_mul]
        apply sum_congr rfl
        intro i _
        simp only [Real.sqrt_mul (an i), mul_sum]
      _ ≤ 3 * 3 := mul_le_mul ha hu (sum_nonneg fun _ _ => Real.sqrt_nonneg _) (by norm_num)
      _ = 9 := by norm_num
  have hZ : Z = Real.sqrt (p none) + (D + E) := by
    unfold Z
    rw [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hZpos : 0 < Z := by
    have hDpos : 0 < D := lt_of_lt_of_le (by positivity) hD
    have hEn : 0 ≤ E := sum_nonneg fun _ _ => sum_nonneg fun _ _ => Real.sqrt_nonneg _
    rw [hZ]
    positivity
  have hZu : Z ≤ D + 10 := by
    have h := Real.sqrt_le_sqrt hn
    rw [Real.sqrt_one] at h
    rw [hZ]
    linarith only [h,hE]
  let r (v : Var m k) :=
    Real.sqrt (∑ c, if v ∈ supp (blocks m k c) then p c else 0)
  have hX (i : Fin m) (j : Fin k) : Real.sqrt (p (big i)) ≤ r (x i j) := by
    have hi : x i j ∈ supp (blocks m k (big i)) := by
      apply mem_image.mpr
      refine ⟨(x i j, true), ?_, rfl⟩
      exact mem_image.mpr ⟨j, mem_univ j, rfl⟩
    apply Real.sqrt_le_sqrt
    let f (c : Idx m k) := if x i j ∈ supp (blocks m k c) then p c else 0
    have hf (c : Idx m k) (_ : c ∈ univ) : 0 ≤ f c := by
      unfold f
      split
      · exact hp c
      · exact le_rfl
    have h := single_le_sum (f := f) hf (mem_univ (big i))
    have heq : f (big i) = p (big i) := ite_eq_left hi
    rw [heq] at h
    exact h
  have hNum : (k:ℝ) * D ≤ ∑ v, r v := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    apply le_add_of_nonneg_of_le (sum_nonneg fun _ _ => Real.sqrt_nonneg _)
    unfold D
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    calc
      _ = ∑ _j : Fin k, Real.sqrt (p (big i)) := by simp
      _ ≤ _ := sum_le_sum fun j _ => hX i j
  change (k:ℝ) - 1 ≤ (1 + ∑ v, r v) / Z
  apply (le_div_iff₀ hZpos).mpr
  refine le_trans (mul_le_mul_of_nonneg_left hZu (sub_nonneg.mpr hk1)) ?_
  linarith only [hNum,hD,hk1]

end Fair

/-! A regular refutation which tests blocks before resolving selectors. -/
namespace Fair
open Finset
noncomputable section
variable {m k : ℕ}

private def negs (s : Finset (Fin m)) (f : Fin m → Fin k) : Clause (Var m k) :=
  s.image fun i => (x i (f i), false)
private def ys (s : Finset (Fin m)) : Clause (Var m k) :=
  (univ \ s).image fun i => (y i, true)
private def xs (i : Fin m) (s : Finset (Fin k)) : Clause (Var m k) :=
  (univ \ s).image fun j => (x i j, true)

private lemma compl_add {α : Type} [DecidableEq α] [Fintype α]
    {s : Finset α} {i : α} (hi : i ∉ s) :
    univ \ s = insert i (univ \ insert i s) := by
  ext z
  by_cases hz : z = i <;> simp [hz, hi]

private lemma root_half {u : ℝ} (hu : 0 ≤ u) :
    Real.sqrt (u/2) ≤ 3/4 * Real.sqrt u := by
  have h := Real.sqrt_nonneg u
  nlinarith [Real.sq_sqrt hu, Real.sq_sqrt (show 0 ≤ u/2 by positivity)]

private lemma selector (s : Finset (Fin m)) :
    ∃ a : Fin m → ℝ, (∀ r, 0 ≤ a r) ∧ (∀ r ∉ s, a r = 0) ∧
      (∑ r, Real.sqrt (a r)) ≤ 3 ∧
      ∀ (A : Finset (Var m k)) (f : Fin m → Fin k), (∀ i ∈ s, y i ∉ A) →
        ∃ p, Derives (blocks m k) A (ys s ∪ negs s f) p ∧
          (∀ i j, p (edge i j) ≤ a i * point (f i) j) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, fun _ => le_rfl, fun _ _ => rfl, by simp, ?_⟩
    intro A f _
    refine ⟨point none, ?_, by simp [point,edge]⟩
    simpa [ys, negs, blocks] using (Derives.leaf (F := blocks m k) A none)
  | @insert i s hi ih =>
    obtain ⟨a, ha, hz, hb, ih⟩ := ih
    let b := fun r => (a r + point i r) / 2
    refine ⟨b, ?_, ?_, ?_, ?_⟩
    · intro r
      have := ha r
      unfold b point
      split <;> positivity
    · intro r hr
      simp only [mem_insert, not_or] at hr
      simp [b, point, hr.1, hz r hr.2]
    · calc
        _ ≤ ∑ r, (3/4 * Real.sqrt (a r) + 3/4 * point i r) := by
          apply sum_le_sum
          intro r _
          by_cases h : r = i
          · subst r
            simpa [b, point, hz i hi] using root_half (u := 1) (by norm_num)
          · simpa [b, point, h] using root_half (ha r)
        _ ≤ 3 := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]
          simp only [point, sum_ite_eq', mem_univ, ite_true]
          linarith
    · intro A f hf
      have hA : y i ∉ A := hf i (by simp)
      obtain ⟨p, dp, ep⟩ := ih (insert (y i) A) f (by
        intro r hr
        have hri : r ≠ i := by rintro rfl; contradiction
        simp [y, hri, show (Sum.inl r : Var m k) ∉ A from hf r (by simp [hr])])
      refine ⟨avg p (point (edge i (f i))), ?_, ?_⟩
      · let L : Clause (Var m k) := ys (insert i s) ∪ negs s f
        let R : Clause (Var m k) := {(x i (f i),false)}
        have eq : ys (insert i s) ∪ negs (insert i s) f = L ∪ R := by
          simp [L, R, negs, union_comm]
        rw [eq]
        apply Derives.step hA
        · simp [supp,L,R,ys,negs,x,y]
        · have e : ys (k := k) s = insert (y i, true) (ys (insert i s)) := by
            unfold ys
            rw [compl_add hi, image_insert]
          rw [e, insert_union] at dp
          exact dp
        · exact Derives.leaf _ (edge i (f i))
      · intro r j
        have h : point (edge i (f i)) (edge r j) = point i r * point (f r) j := by
          by_cases h : r = i
          · subst r
            simp [point,edge]
          · simp [point,edge,h]
        unfold avg b
        rw [h]
        linarith only [ep r j]


private def free (s : Finset (Fin m)) (A : Finset (Var m k)) : Prop :=
  (∀ r, y r ∉ A) ∧ (∀ r ∈ s, ∀ j, x r j ∉ A)

private lemma free_add {s : Finset (Fin m)} {i : Fin m} {A : Finset (Var m k)}
    (hi : i ∉ s) (hf : free s A) (j : Fin k) : free s (insert (x i j) A) := by
  constructor
  · intro r
    simp [show y r ≠ x i j by simp [y,x], hf.1 r]
  · intro r hr t
    have ne : r ≠ i := by rintro rfl; contradiction
    simp [show x r t ≠ x i j by simp [x, ne], hf.2 r hr t]

private def caps (a : Fin m → ℝ) (i : Fin m) (G : Fin m → Fin k → ℝ)
    (u : Fin k → ℝ) (r : Fin m) (j : Fin k) : ℝ :=
  if r = i then a i * u j else G r j

private def Tests (m : ℕ) (J : Finset (Fin k)) (u : Fin k → ℝ) : Prop :=
  ∀ (a : Fin m → ℝ) (_ha : ∀ r, 0 ≤ a r) (G : Fin m → Fin k → ℝ)
    (_hG : ∀ r j, 0 ≤ G r j)
    (s : Finset (Fin m)) (i : Fin m) (_hi : i ∉ s) (B : Clause (Var m k))
    (_clean : ∀ j, x i j ∉ supp B) (b : ℝ)
    (_next : ∀ (A : Finset (Var m k)) (j : Fin k), free s A →
      ∃ p, Derives (blocks m k) A (insert (x i j,false) B) p ∧
        (∀ r t, p (edge r t) ≤ caps a i G (point j) r t) ∧
        (∀ r ∈ s, b ≤ p (big r)) ∧ 0 ≤ p (big i))
    (A : Finset (Var m k)) (_hf : free s A)
    (_hj : ∀ j ∈ J, x i j ∉ A),
    ∃ p, Derives (blocks m k) A (xs i J ∪ (if J = ∅ then ∅ else B)) p ∧
      (∀ r t, p (edge r t) ≤ caps a i G u r t) ∧
      (∀ r ∈ s, (1 - (1/2 : ℝ)^J.card)*b ≤ p (big r)) ∧
      (1/2 : ℝ)^J.card ≤ p (big i)

/-- A fixed order of the remaining tests supplies a common bound on the
first failure probabilities, regardless of the earlier outcomes. -/
private lemma test (m : ℕ) (J : Finset (Fin k)) :
    ∃ u : Fin k → ℝ, (∀ j, 0 ≤ u j) ∧ (∀ j ∉ J, u j = 0) ∧
      (∑ j, Real.sqrt (u j)) ≤ 3 ∧ Tests m J u := by
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, fun _ => le_rfl, fun _ _ => rfl, by simp, ?_⟩
    intro a ha G hG s i hi B clean b next A hf hj
    refine ⟨point (big i), ?_, ?_, ?_, ?_⟩
    · simpa [xs, big, blocks] using Derives.leaf (F := blocks m k) A (big i)
    · intro r t
      by_cases h : r = i
      · simp [point, edge, big, caps, h]
      · simpa [point, edge, big, caps, h] using hG r t
    · intro r _
      simp [point, big]
      split <;> norm_num
    · simp [point]
  | @insert j J nj ih =>
    obtain ⟨u, hu, hz, hb, ih⟩ := ih
    let v := fun r => (u r + point j r) / 2
    refine ⟨v, ?_, ?_, ?_, ?_⟩
    · intro r
      have := hu r
      unfold v point
      split <;> positivity
    · intro r hr
      simp only [mem_insert, not_or] at hr
      simp [v, point, hr.1, hz r hr.2]
    · calc
        _ ≤ ∑ r, (3/4 * Real.sqrt (u r) + 3/4 * point j r) := by
          apply sum_le_sum
          intro r _
          by_cases h : r = j
          · subst r
            simpa [v, point, hz j nj] using root_half (u := 1) (by norm_num)
          · simpa [v, point, h] using root_half (hu r)
        _ ≤ 3 := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]
          simp only [point, sum_ite_eq', mem_univ, ite_true]
          linarith
    intro a ha G hG s i hi B clean b next A hf hj
    have hf' := free_add hi hf j
    obtain ⟨p, dp, ep, bp, ip⟩ := ih a ha G hG s i hi B clean b next _ hf' (by
      intro t ht
      have nt : t ≠ j := by rintro rfl; contradiction
      simp [show x i t ≠ x i j by simp [x,nt], hj t (by simp [ht])])
    obtain ⟨q, dq, eq, bq, iq⟩ := next _ j hf'
    refine ⟨avg p q, ?_, ?_, ?_, ?_⟩
    · let L := xs i (insert j J) ∪ (if J = ∅ then ∅ else B)
      have e : xs i (insert j J) ∪ (if insert j J = ∅ then ∅ else B) = L ∪ B := by
        by_cases h : J = ∅ <;> simp [L, h]
      rw [e]
      have xl : xs i J = insert (x i j,true) (xs i (insert j J)) := by
        unfold xs
        rw [compl_add nj, image_insert]
      rw [xl, insert_union] at dp
      apply Derives.step (hj j (by simp)) _ dp dq
      change x i j ∉ supp (L ∪ B)
      rw [← e]
      simp only [insert_ne_empty, ↓reduceIte, supp, image_union, mem_union, not_or]
      exact ⟨by simp [xs,x], clean j⟩
    · intro r t
      have l := ep r t
      have rr := eq r t
      unfold avg v
      by_cases hr : r = i <;> simp only [caps,hr,↓reduceIte] at l rr ⊢ <;> linarith only [l,rr]
    · intro r hr
      rw [card_insert_of_notMem nj, pow_succ]
      unfold avg
      linarith [bp r hr, bq r hr]
    · rw [card_insert_of_notMem nj, pow_succ]
      unfold avg
      linarith

private lemma nn {A : Finset (Var m k)} {L : Clause (Var m k)} {p : Idx m k → ℝ}
    (d : Derives (blocks m k) A L p) (c : Idx m k) : 0 ≤ p c := by
  induction d with
  | leaf => unfold point; split <;> norm_num
  | step _ _ _ _ ih1 ih2 => exact div_nonneg (add_nonneg ih1 ih2) (by norm_num)

private def envelope (a : Fin m → ℝ) (u : Fin k → ℝ) (s : Finset (Fin m))
    (f : Fin m → Fin k) (r : Fin m) (t : Fin k) :=
  a r * (if r ∈ s then u t else point (f r) t)

private lemma run (u : Fin k → ℝ) (hu : ∀ j, 0 ≤ u j) (tests : Tests m univ u)
    (hk : 0 < k) (a : Fin m → ℝ) (ha : ∀ r, 0 ≤ a r)
    (terminal : ∀ (A : Finset (Var m k)) (f : Fin m → Fin k), (∀ i, y i ∉ A) →
      ∃ p, Derives (blocks m k) A (negs univ f) p ∧ (∀ i j, p (edge i j) ≤ a i * point (f i) j))
    (s : Finset (Fin m)) (A : Finset (Var m k)) (f : Fin m → Fin k) (hf : free s A) :
    ∃ p, Derives (blocks m k) A (negs (univ \ s) f) p ∧
      (∀ i j, p (edge i j) ≤ envelope a u s f i j) ∧
      ∀ r ∈ s, (1 - (1/2 : ℝ)^k)^s.card * (1/2 : ℝ)^k ≤ p (big r) := by
  induction s using Finset.induction_on generalizing A f with
  | empty =>
    obtain ⟨p,dp,ep⟩ := terminal A f hf.1
    exact ⟨p, by simpa using dp, by simpa [envelope] using ep, by simp⟩
  | @insert i s hi ih =>
    let B := negs (univ \ insert i s) f
    let q := (1/2 : ℝ)^k
    have clean : ∀ j, x i j ∉ supp B := by
      intro j
      simp [B, supp, negs, x]
    have sub : free s A :=
      ⟨hf.1, fun r hr => hf.2 r (mem_insert_of_mem hr)⟩
    let G := envelope a u s f
    have hg (r : Fin m) (t : Fin k) : 0 ≤ G r t := by
      unfold G envelope
      apply mul_nonneg (ha r)
      split
      · exact hu t
      · unfold point; split <;> norm_num
    have next : ∀ (A' : Finset (Var m k)) (j : Fin k), free s A' →
        ∃ p, Derives (blocks m k) A' (insert (x i j,false) B) p ∧
          (∀ r t, p (edge r t) ≤ caps a i G (point j) r t) ∧ (∀ r ∈ s, (1-q)^s.card*q ≤ p (big r)) ∧
          0 ≤ p (big i) := by
      intro A' j hf'
      let g := fun r => if r = i then j else f r
      obtain ⟨p, dp, ep, bp⟩ := ih A' g hf'
      have ep' (r : Fin m) (t : Fin k) : p (edge r t) ≤ caps a i G (point j) r t := by
        by_cases hr : r = i
        · subst r
          simpa [envelope,caps,g,hi] using ep i t
        · simpa [G,envelope,caps,g,hr] using ep r t
      refine ⟨p, ?_, ep', bp, nn dp _⟩
      have e : negs (univ \ insert i s) g = B := by
        apply Finset.image_congr
        intro r hr
        have hri : r ≠ i := by rintro rfl; simp at hr
        simp [g,hri]
      rw [compl_add hi] at dp
      unfold negs at dp e
      rw [image_insert, e, show g i = j by simp [g]] at dp
      exact dp
    obtain ⟨p,dp,ep,bp,ip⟩ := tests a ha G hg s i hi B clean ((1-q)^s.card*q)
      next A sub (fun j _ => hf.2 i (mem_insert_self ..) j)
    have un : (univ : Finset (Fin k)) ≠ ∅ := Finset.nonempty_iff_ne_empty.mp
      ⟨⟨0,hk⟩, mem_univ _⟩
    simp [xs, un] at dp
    rw [card_univ, Fintype.card_fin] at bp ip
    refine ⟨p, dp, ?_, ?_⟩
    · intro r t
      by_cases hr : r = i
      · subst r
        simpa [envelope,caps] using ep i t
      · simpa [G,envelope,caps,hr] using ep r t
    intro r hr
    rw [card_insert_of_notMem hi]
    rcases mem_insert.mp hr with rfl | hr
    · have hq : q ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      exact le_trans (mul_le_of_le_one_left (by positivity)
        (pow_le_one₀ (sub_nonneg.mpr hq) (sub_le_self 1 (by positivity)))) ip
    · rw [pow_succ', mul_assoc]
      exact bp r hr


/-- The full tree with a lower bound on every block mass and a common
summable envelope for the binary clauses. -/
theorem scan (m k : ℕ) (hk : 0 < k) (hm : 2*m ≤ 2^k) :
    ∃ (p : Idx m k → ℝ) (a : Fin m → ℝ) (u : Fin k → ℝ), Derives (blocks m k) ∅ ∅ p ∧
      (∀ i, 0 ≤ a i) ∧ (∑ i, Real.sqrt (a i)) ≤ 3 ∧ (∑ j, Real.sqrt (u j)) ≤ 3 ∧
      (∀ i j, p (edge i j) ≤ a i * u j) ∧
      (∀ i, (1/2 : ℝ)^k / 2 ≤ p (big i)) := by
  obtain ⟨a,ha,_,h3,hend⟩ := selector (k := k) (univ : Finset (Fin m))
  have terminal : ∀ (A : Finset (Var m k)) (f : Fin m → Fin k), (∀ i, y i ∉ A) →
      ∃ p, Derives (blocks m k) A (negs univ f) p ∧ (∀ i j, p (edge i j) ≤ a i * point (f i) j) := by
    intro A f h
    simpa [ys] using hend A f (fun i _ => h i)
  obtain ⟨u,hu,_,u3,tests⟩ := test m (univ : Finset (Fin k))
  obtain ⟨p,dp,ep,bp⟩ := run u hu tests hk a ha terminal univ ∅ (fun _ => ⟨0,hk⟩) (by simp [free])
  refine ⟨p,a,u,by simpa [negs] using dp,ha,h3,u3,by simpa [envelope] using ep,?_⟩
  intro i
  specialize bp i (mem_univ i)
  rw [card_univ, Fintype.card_fin] at bp
  let q := (1/2 : ℝ)^k
  have hq : 0 ≤ q := by unfold q; positivity
  have hq1 : q ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hmq : (m:ℝ)*q ≤ 1/2 := by
    have h : (2:ℝ)*m ≤ 2^k := by exact_mod_cast hm
    unfold q
    rw [div_pow,one_pow]
    field_simp
    linarith
  have bern (n : ℕ) : 1 - (n:ℝ)*q ≤ (1-q)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, pow_succ]
      have t := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hq1)
      linarith [show 0 ≤ (n:ℝ)*q^2 by positivity]
  have b : 1/2 ≤ (1-q)^m := by linarith [bern m]
  exact le_trans (show q/2 ≤ (1-q)^m*q by linarith [mul_le_mul_of_nonneg_right b hq]) bp

end
end Fair

namespace Fair
open Finset

theorem ceiling {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (h : ℕ) (hh : 16 ≤ h) (hn : Fintype.card V ≤ 128*h^2*2^h) (F : C → Clause V)
    (p : C → ℝ) (d : Derives F ∅ ∅ p) : score F p ≤ 2*(h:ℝ) + 16 := by
  obtain ⟨np,sp,cap⟩ := d.laws (by simp [supp])
  simp only [sdiff_empty] at cap
  have hpos : 0 < ∑ c, Real.sqrt (p c) := by
    by_contra! hle
    have eq := le_antisymm hle (sum_nonneg fun c _ => Real.sqrt_nonneg (p c))
    have z := (sum_eq_zero_iff_of_nonneg (fun c _ => Real.sqrt_nonneg (p c))).mp eq
    have hp (c : C) : p c = 0 := by
      have hz := Real.sq_sqrt (np c)
      rw [z c (mem_univ c)] at hz
      linarith
    simp [hp] at sp
  have big : Fintype.card V ≤ (h+7)^2*2^(h+7) := by
    rw [pow_add]
    calc
      _ ≤ 128*h^2*2^h := hn
      _ = h^2*(2^h*2^7) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
  have b := sharpUpper (fun c => supp (F c)) p np sp cap (h+7) (by omega) big
  have e : 2*((h+7 : ℕ):ℝ)+2 = 2*(h:ℝ)+16 := by push_cast; ring
  rw [e] at b
  exact (div_le_iff₀ hpos).mpr b

private lemma fit (t : ℕ) (ht : 16 ≤ t) :
    2 * (2 * 10 * (2*t) * 2^t) ≤ 2^(2*t) := by
  have h : 2 * (2 * 10 * (2*t)) ≤ 2^t := by
    induction t, ht using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      rw [pow_succ]
      nlinarith
  rw [two_mul t] at h
  rw [two_mul t, pow_add, ← mul_assoc]
  exact Nat.mul_le_mul_right _ h

private lemma size_bound (h : ℕ) (hh : 16 ≤ h) :
    Fintype.card (Var (2*10*(2*h)*2^h) (2*h)) ≤ 128*h^2*2^h := by
  dsimp only [Var]
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  calc
    _ = (40*h + 80*h^2) * 2^h := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by nlinarith)

theorem witness (h : ℕ) (hh : 16 ≤ h) :
    ∃ (m k : ℕ) (p : Idx m k → ℝ),
      Fintype.card (Var m k) ≤ 128*h^2*2^h ∧
      Fintype.card (Idx m k) = Fintype.card (Var m k) + 1 ∧
      Function.Injective (blocks m k) ∧ Minimal (blocks m k) ∧
      Derives (blocks m k) ∅ ∅ p ∧
      2*(h:ℝ) - 1 ≤ score (blocks m k) p := by
  let k := 2*h
  let m := 2 * 10 * k * 2^h
  have hk : 0 < k := by unfold k; omega
  obtain ⟨p,a,u,d,an,h3,u3,he,hb⟩ := scan m k hk (fit h hh)
  obtain ⟨np,sp,_⟩ := d.laws (by simp [supp])
  have hn : p none ≤ 1 := (single_le_sum (f := p) (fun c _ => np c)
    (mem_univ none)).trans_eq sp
  refine ⟨m,k,p,size_bound h hh, by simp [Idx], injective_blocks hk,
    minimal_blocks hk, d, ?_⟩
  have bound := lower np hn a u an u3 h3 he h rfl hb (le_refl m) (by omega)
  simpa [k] using bound

end Fair

namespace Fair
/-- Universal upper bound and matching deficiency-one witnesses up to a fixed additive gap. -/
theorem regular_resolution_envelope (h : ℕ) (hh : 16 ≤ h) :
    (∀ (V C : Type) [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C],
      Fintype.card V ≤ 128*h^2*2^h → ∀ (F : C → Clause V) (p : C → ℝ),
      Derives F ∅ ∅ p → score F p ≤ 2*(h:ℝ) + 16) ∧
    (∃ (m k : ℕ) (p : Idx m k → ℝ),
      Fintype.card (Var m k) ≤ 128*h^2*2^h ∧
      Fintype.card (Idx m k) = Fintype.card (Var m k) + 1 ∧
      Function.Injective (blocks m k) ∧ Minimal (blocks m k) ∧
      Derives (blocks m k) ∅ ∅ p ∧
      2*(h:ℝ) - 1 ≤ score (blocks m k) p) :=
  ⟨fun _ _ _ _ _ _ hn F p d => ceiling h hh hn F p d, witness h hh⟩
end Fair
