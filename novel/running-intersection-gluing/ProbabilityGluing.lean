/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the repository LICENSE.
Classical finite probability gluing / conditional product, using Mathlib PMF.
-/
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic

/-!
# Normalized finite probability gluing

Compatible pushforwards to a shared separator yield an exact joint law
with both original marginals and support confined to matching separators.
The construction is a conditional product of the two masses divided by
their common separator mass. Zero-mass fibers are dealt with explicitly.

For actual finite overlapping scopes the resulting law is pushed to tuples
on the union, and both local tuple marginals are recovered exactly.
-/

open scoped ENNReal BigOperators Classical
open Finset

namespace ProbabilityGluing

noncomputable section

variable {α β γ δ : Type*}

/-- Pushforwards agree if their maps agree on every positive-mass point. -/
theorem map_eq_on_support (p : PMF α) (f g : α → β)
    (h : ∀ a ∈ p.support, f a = g a) : p.map f = p.map g := by
  classical
  ext b
  rw [PMF.map_apply,PMF.map_apply]
  apply tsum_congr
  intro a
  by_cases ha : p a = 0
  · simp [ha]
  · rw [h a ((p.mem_support_iff a).2 ha)]

section Finite

variable [Fintype α] [Fintype β]

/-- Each original atom is bounded by its separator marginal. -/
theorem atom_le_separator (p : PMF α) (f : α → γ) (a : α) :
    p a ≤ (p.map f) (f a) := by
  classical
  rw [PMF.map_apply,tsum_fintype]
  have hs : (if f a = f a then p a else 0) ≤ ∑ b : α, if f a = f b then p b else 0 :=
    Finset.single_le_sum (f := fun b : α => if f a = f b then p b else 0)
      (fun _ _ => bot_le) (mem_univ a)
  simpa using hs

/-- Conditional product weight; on a null common fiber every contributing
atom is zero, and Mathlib's nonnegative extended-real division is total. -/
def glueWeight (p : PMF α) (q : PMF β) (f : α → γ) (g : β → γ)
    (ab : α × β) : ℝ≥0∞ :=
  if f ab.1 = g ab.2 then p ab.1 * q ab.2 / (p.map f) (f ab.1) else 0

omit [Fintype β] in
/-- A null separator has no positive joint cell. -/
theorem glueWeight_zero_separator (p : PMF α) (q : PMF β) (f : α → γ) (g : β → γ)
    (a : α) (b : β) (hz : (p.map f) (f a) = 0) :
    glueWeight p q f g (a,b) = 0 := by
  have hp : p a = 0 := le_antisymm ((atom_le_separator p f a).trans hz.le) bot_le
  simp [glueWeight,hp]

/-- Summing over the right tuple recovers the left mass exactly, including
the zero-mass separator case. -/
theorem glueWeight_sum_right (p : PMF α) (q : PMF β) (f : α → γ) (g : β → γ)
    (h : p.map f = q.map g) (a : α) :
    ∑ b, glueWeight p q f g (a,b) = p a := by
  classical
  calc
    _ = ∑ b, p a * (if f a = g b then q b else 0) / (p.map f) (f a) := by
      apply sum_congr rfl
      intro b _
      by_cases hb : f a = g b <;> simp [glueWeight,hb]
    _ = p a * (∑ b, if f a = g b then q b else 0) / (p.map f) (f a) := by
      rw [← ENNReal.sum_div,← Finset.mul_sum]
    _ = p a * (q.map g) (f a) / (p.map f) (f a) := by rw [PMF.map_apply g q,tsum_fintype]
    _ = p a := by
      rw [← h]
      apply ENNReal.mul_div_cancel_right'
      · intro hz
        exact le_antisymm ((atom_le_separator p f a).trans hz.le) bot_le
      · intro hz
        exact False.elim ((p.map f).apply_ne_top (f a) hz)

omit [Fintype α] [Fintype β] in
/-- The conditional product is symmetric on matching separator marginals. -/
theorem glueWeight_swap (p : PMF α) (q : PMF β) (f : α → γ) (g : β → γ)
    (h : p.map f = q.map g) (a : α) (b : β) :
    glueWeight p q f g (a,b) = glueWeight q p g f (b,a) := by
  classical
  by_cases he : f a = g b
  · simp [glueWeight,he,← h,mul_comm]
  · simp [glueWeight,he,Ne.symm he]

/-- Summing over the left tuple recovers the right mass too. -/
theorem glueWeight_sum_left (p : PMF α) (q : PMF β) (f : α → γ) (g : β → γ)
    (h : p.map f = q.map g) (b : β) :
    ∑ a, glueWeight p q f g (a,b) = q b := by
  simp_rw [glueWeight_swap p q f g h]
  exact glueWeight_sum_right q p g f h.symm b

/-- The conditional product normalizes without discarding any probability mass. -/
theorem glueWeight_sum_one (p : PMF α) (q : PMF β) (f : α → γ) (g : β → γ)
    (h : p.map f = q.map g) : ∑ ab, glueWeight p q f g ab = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [glueWeight_sum_right p q f g h]
  simpa only [tsum_fintype] using p.tsum_coe

/-- Native Mathlib probability law on the product of the two local spaces. -/
def glue (p : PMF α) (q : PMF β) (f : α → γ) (g : β → γ)
    (h : p.map f = q.map g) : PMF (α × β) :=
  PMF.ofFintype (glueWeight p q f g) (glueWeight_sum_one p q f g h)

/-- The first marginal is the original left probability law. -/
theorem glue_map_fst (p : PMF α) (q : PMF β) (f : α → γ) (g : β → γ)
    (h : p.map f = q.map g) : (glue p q f g h).map Prod.fst = p := by
  classical
  ext a
  calc
    _ = ∑ x : α, ∑ y : β, if a=x then glueWeight p q f g (x,y) else 0 := by
      rw [PMF.map_apply,tsum_fintype,Fintype.sum_prod_type]
      rfl
    _ = ∑ x : α, if a=x then ∑ y : β, glueWeight p q f g (x,y) else 0 := by
      apply sum_congr rfl
      intro x _
      by_cases hx : a=x <;> simp [hx]
    _ = ∑ y : β, glueWeight p q f g (a,y) := by simp
    _ = p a := glueWeight_sum_right p q f g h a

/-- The second marginal is the original right probability law. -/
theorem glue_map_snd (p : PMF α) (q : PMF β) (f : α → γ) (g : β → γ)
    (h : p.map f = q.map g) : (glue p q f g h).map Prod.snd = q := by
  classical
  ext b
  calc
    _ = ∑ x : α, ∑ y : β, if b=y then glueWeight p q f g (x,y) else 0 := by
      rw [PMF.map_apply,tsum_fintype,Fintype.sum_prod_type]
      rfl
    _ = ∑ y : β, ∑ x : α, if b=y then glueWeight p q f g (x,y) else 0 := sum_comm
    _ = ∑ y : β, if b=y then ∑ x : α, glueWeight p q f g (x,y) else 0 := by
      apply sum_congr rfl
      intro y _
      by_cases hy : b=y <;> simp [hy]
    _ = ∑ x : α, glueWeight p q f g (x,b) := by simp
    _ = q b := glueWeight_sum_left p q f g h b

/-- No mismatched separator pair is charged positive joint mass. -/
theorem glue_support_agrees (p : PMF α) (q : PMF β) (f : α → γ) (g : β → γ)
    (h : p.map f = q.map g) (ab : α × β) (ha : ab ∈ (glue p q f g h).support) :
    f ab.1 = g ab.2 := by
  by_contra he
  exact ((glue p q f g h).mem_support_iff ab).1 ha (by simp [glue,glueWeight,he])

/-- The separator equality is exactly the necessary and sufficient condition
for an agreement-supported coupling with the prescribed marginals. -/
theorem exists_agreement_glue_iff (p : PMF α) (q : PMF β) (f : α → γ) (g : β → γ) :
    (∃ r : PMF (α × β), r.map Prod.fst = p ∧ r.map Prod.snd = q ∧
      ∀ ab ∈ r.support, f ab.1 = g ab.2) ↔ p.map f = q.map g := by
  constructor
  · rintro ⟨r,hp,hq,hs⟩
    rw [← hp,← hq,PMF.map_comp,PMF.map_comp]
    exact map_eq_on_support r (f ∘ Prod.fst) (g ∘ Prod.snd) hs
  · intro h
    exact ⟨glue p q f g h,glue_map_fst p q f g h,glue_map_snd p q f g h,
      glue_support_agrees p q f g h⟩

end Finite

section Scopes

variable {V A : Type*} [DecidableEq V]

/-- Restriction of an actual scope tuple to a smaller finite scope. -/
def restrictTuple (S T : Finset V) (h : S ⊆ T) (u : ↥T → A) : ↥S → A :=
  fun x => u ⟨x.val,h x.property⟩

/-- Patch two local tuples into a tuple on the union; the left tuple takes
precedence exactly on the shared scope. -/
def mergeTuple (S T : Finset V) (uv : (↥S → A) × (↥T → A)) : ↥(S∪T) → A :=
  fun x => if hx : x.val ∈ S then uv.1 ⟨x.val,hx⟩
    else uv.2 ⟨x.val,(mem_union.1 x.property).resolve_left hx⟩

theorem mergeTuple_left (S T : Finset V) (uv : (↥S → A) × (↥T → A)) :
    restrictTuple S (S∪T) subset_union_left (mergeTuple S T uv) = uv.1 := by
  funext x
  simp [restrictTuple,mergeTuple,x.property]

theorem mergeTuple_right (S T : Finset V) (uv : (↥S → A) × (↥T → A))
    (h : restrictTuple (S∩T) S inter_subset_left uv.1 =
      restrictTuple (S∩T) T inter_subset_right uv.2) :
    restrictTuple T (S∪T) subset_union_right (mergeTuple S T uv) = uv.2 := by
  funext x
  change (if hx : x.val ∈ S then uv.1 ⟨x.val,hx⟩ else uv.2 ⟨x.val,_⟩) = uv.2 x
  split
  · rename_i hx
    exact congrFun h ⟨x.val,mem_inter.2 ⟨hx,x.property⟩⟩
  · rfl

variable [Fintype A]

/-- A normalized PMF on actual union-scope tuples with exactly the original
left and right marginals. Agreement is required only on their separator. -/
theorem scope_probability_gluing (S T : Finset V) (p : PMF (↥S → A)) (q : PMF (↥T → A))
    (h : p.map (restrictTuple (S∩T) S inter_subset_left) =
      q.map (restrictTuple (S∩T) T inter_subset_right)) :
    ∃ r : PMF (↥(S∪T) → A),
      r.map (restrictTuple S (S∪T) subset_union_left) = p ∧
      r.map (restrictTuple T (S∪T) subset_union_right) = q := by
  let f := restrictTuple (S∩T) S inter_subset_left (A := A)
  let g := restrictTuple (S∩T) T inter_subset_right (A := A)
  let j := glue p q f g h
  refine ⟨j.map (mergeTuple S T),?_,?_⟩
  · rw [PMF.map_comp,← glue_map_fst p q f g h]
    exact map_eq_on_support j _ _ fun uv _ => mergeTuple_left S T uv
  · rw [PMF.map_comp,← glue_map_snd p q f g h]
    exact map_eq_on_support j _ _ fun uv huv =>
      mergeTuple_right S T uv (glue_support_agrees p q f g h uv huv)

end Scopes

/-- Different deterministic separator laws cannot be glued even though both
are individually normalized. -/
theorem incompatible_pure_control :
    ¬ ∃ r : PMF (Bool × Bool),
      r.map Prod.fst = PMF.pure false ∧ r.map Prod.snd = PMF.pure true ∧
      ∀ ab ∈ r.support, ab.1 = ab.2 := by
  intro h
  have he := (exists_agreement_glue_iff (PMF.pure false) (PMF.pure true) id id).1 h
  rw [PMF.map_id,PMF.map_id] at he
  have := congrArg (fun p : PMF Bool => p false) he
  simp at this

/-- A null true separator in a deterministic false law contributes zero
even though the conditional product denominator vanishes. -/
theorem null_separator_control :
    glueWeight (PMF.pure false) (PMF.pure false) id id (true,true) = 0 := by
  apply glueWeight_zero_separator
  rw [PMF.map_id]
  simp

end
end ProbabilityGluing

#print axioms ProbabilityGluing.map_eq_on_support
#print axioms ProbabilityGluing.atom_le_separator
#print axioms ProbabilityGluing.glueWeight_zero_separator
#print axioms ProbabilityGluing.glueWeight_sum_right
#print axioms ProbabilityGluing.glueWeight_swap
#print axioms ProbabilityGluing.glueWeight_sum_left
#print axioms ProbabilityGluing.glueWeight_sum_one
#print axioms ProbabilityGluing.glue_map_fst
#print axioms ProbabilityGluing.glue_map_snd
#print axioms ProbabilityGluing.glue_support_agrees
#print axioms ProbabilityGluing.exists_agreement_glue_iff
#print axioms ProbabilityGluing.mergeTuple_left
#print axioms ProbabilityGluing.mergeTuple_right
#print axioms ProbabilityGluing.scope_probability_gluing
#print axioms ProbabilityGluing.incompatible_pure_control
#print axioms ProbabilityGluing.null_separator_control
