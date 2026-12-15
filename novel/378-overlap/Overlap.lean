import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Joint alteration for trifference. See the accompanying note for the
external counting inputs from Bhandari and Khetan, arXiv:2611.33212v1. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Overlap
variable {A : Type}

def score (V : Finset A) (E : Finset (Finset A)) (f : A → ℝ) :=
  (∑ x ∈ V, f x) - ∑ e ∈ E, ∏ x ∈ e, f x

private theorem splitProd (s : Finset A) (f : A → ℝ) (a : A) :
    (∏ x ∈ s, f x) = (1-f a) * (∏ x ∈ s, Function.update f a 0 x) +
      f a * (∏ x ∈ s, Function.update f a 1 x) := by
  by_cases h : a ∈ s
  · have eq (v : ℝ) : (∏ x ∈ s, Function.update f a v x) =
        (∏ x ∈ s.erase a, f x) * v := by
      rw [← prod_erase_mul s (Function.update f a v) h, Function.update_self]
      exact congrArg (· * v) (prod_congr rfl fun x hx =>
        Function.update_of_ne (mem_erase.mp hx).1 _ _)
    rw [eq, eq, ← prod_erase_mul s f h]
    ring
  · have eq (v : ℝ) : (∏ x ∈ s, Function.update f a v x) = ∏ x ∈ s, f x :=
      prod_congr rfl fun x hx => Function.update_of_ne (by rintro rfl; contradiction) _ _
    rw [eq,eq]
    ring

private theorem roundScore (V : Finset A) (E : Finset (Finset A)) (s : Finset A)
    (f : A → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    ∃ g : A → ℝ, score V E f ≤ score V E g ∧
      (∀ x ∈ s, g x = 0 ∨ g x = 1) ∧ ∀ x ∉ s, g x = f x := by
  induction s using Finset.induction_on generalizing f with
  | empty => exact ⟨f,le_rfl,by simp,by simp⟩
  | @insert a s ha ih =>
    have eq : score V E f = (1-f a)*score V E (Function.update f a 0) +
        f a*score V E (Function.update f a 1) := by
      unfold score
      rw [mul_sub,mul_sub,sub_add_sub_comm, mul_sum,mul_sum,mul_sum,mul_sum,
        ← sum_add_distrib, ← sum_add_distrib]
      exact congrArg₂ (· - ·)
        (sum_congr rfl fun x _ => by simpa using splitProd {x} f a)
        (sum_congr rfl fun e _ => splitProd e f a)
    obtain ⟨v,hv,hle⟩ : ∃ v : ℝ, (v = 0 ∨ v = 1) ∧
        score V E f ≤ score V E (Function.update f a v) := by
      rcases le_total (score V E (Function.update f a 0))
        (score V E (Function.update f a 1)) with h|h
      · exact ⟨1,Or.inr rfl,by nlinarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (hf a).2)]⟩
      · exact ⟨0,Or.inl rfl,by nlinarith [mul_le_mul_of_nonneg_left h (hf a).1]⟩
    obtain ⟨g,hg,hs,ho⟩ := ih (Function.update f a v) (by
      intro x
      by_cases hx : x = a
      · subst x; rw [Function.update_self]; rcases hv with rfl|rfl <;> norm_num
      · rw [Function.update_of_ne hx]; exact hf x)
    refine ⟨g,hle.trans hg,?_,?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl|h
      · rw [ho _ ha,Function.update_self]; exact hv
      exact hs x h
    · intro x hx
      simp only [mem_insert,not_or] at hx
      rw [ho _ hx.2,Function.update_of_ne hx.1]

theorem alteration (V : Finset A) (E : Finset (Finset A))
    (edges : ∀ e ∈ E, e.Nonempty ∧ e ⊆ V) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    ∃ S ⊆ V, (∀ e ∈ E, ¬ e ⊆ S) ∧
      (V.card : ℝ)*p - ∑ e ∈ E, p^e.card ≤ S.card := by
  obtain ⟨g,hg,hg',_⟩ := roundScore V E V (fun _ => p) (fun _ => ⟨hp,hp'⟩)
  let W := V.filter fun x => g x = 1
  let B := E.filter fun e => e ⊆ W
  have eq : score V E g = (W.card : ℝ) - B.card := by
    unfold score W B
    rw [card_filter,card_filter]
    push_cast
    congr 1
    · apply sum_congr rfl
      intro x hx
      rcases hg' x hx with h|h <;> simp [h]
    · apply sum_congr rfl
      intro e he
      split_ifs with h
      · exact prod_eq_one fun x hx => (mem_filter.mp (h hx)).2
      · obtain ⟨x,hx,hn⟩ := not_subset.mp h
        exact prod_eq_zero hx ((hg' x ((edges e he).2 hx)).resolve_right
          fun h1 => hn (mem_filter.mpr ⟨(edges e he).2 hx,h1⟩))
  have hb (e : ↥B) := (edges _ (mem_filter.mp e.property).1).1
  let R := B.attach.image fun e => (hb e).choose
  refine ⟨W \ R,subset_trans sdiff_subset (filter_subset _ _),?_,?_⟩
  · intro e he h
    have hB : e ∈ B := mem_filter.mpr ⟨he,subset_trans h sdiff_subset⟩
    let b : ↥B := ⟨e,hB⟩
    exact (mem_sdiff.mp (h (hb b).choose_spec)).2 (mem_image.mpr ⟨b,mem_attach _ _,rfl⟩)
  · rw [eq] at hg
    simp only [score,sum_const,nsmul_eq_mul,prod_const] at hg
    have hr : R.card ≤ B.card := card_image_le.trans (le_of_eq card_attach)
    have hh : W.card ≤ (W \ R).card + B.card :=
      card_le_card_sdiff_add_card.trans (Nat.add_le_add_left hr _)
    exact hg.trans (sub_le_iff_le_add.mpr (by exact_mod_cast hh))

abbrev Word (n : ℕ) := Fin n → Fin 3

def Rainbow {n : ℕ} (x y z : Word n) : Prop :=
  ∃ i, x i ≠ y i ∧ x i ≠ z i ∧ y i ≠ z i

def Good {n : ℕ} (S : Finset (Word n)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z → Rainbow x y z

/-- The close relation can be computed before encoding. A trial may use
arbitrarily dependent constraints. Only far failures require triple edges. -/
structure Trial (n : ℕ) where
  V : Finset (Word n)
  close : Word n → Word n → Prop
  P : Finset (Finset (Word n))
  T : Finset (Finset (Word n))
  pairs : ∀ e ∈ P, e.card = 2 ∧ e ⊆ V
  triples : ∀ e ∈ T, e.card = 3 ∧ e ⊆ V
  near : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → close x y → {x,y} ∈ P
  far : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, x ≠ y → x ≠ z → y ≠ z →
    ¬ close x y → ¬ close x z → ¬ close y z → ¬ Rainbow x y z → {x,y,z} ∈ T

variable {n : ℕ}

def net (t : Trial n) (p : ℝ) : ℝ :=
  t.V.card*p - (t.P.card*p^2 + t.T.card*p^3)

theorem delete (t : Trial n) {p : ℝ} (h : 0 ≤ p) (h' : p ≤ 1) :
    ∃ S : Finset (Word n), Good S ∧ net t p ≤ S.card := by
  have dis : Disjoint t.P t.T := disjoint_left.mpr fun e a b => by
    have := (t.pairs e a).1
    have := (t.triples e b).1
    omega
  obtain ⟨S,hs,free,sz⟩ := alteration t.V (t.P ∪ t.T) (by
    intro e he
    rcases mem_union.mp he with a|b
    · exact ⟨card_pos.mp (by rw [(t.pairs e a).1]; decide), (t.pairs e a).2⟩
    · exact ⟨card_pos.mp (by rw [(t.triples e b).1]; decide), (t.triples e b).2⟩) p h h'
  have away (x) (hx : x ∈ S) (y) (hy : y ∈ S) (hne : x ≠ y) : ¬ t.close x y :=
    fun hc => free _ (mem_union_left _ (t.near x (hs hx) y (hs hy) hne hc))
      (by rw [insert_subset_iff,singleton_subset_iff]; exact ⟨hx,hy⟩)
  refine ⟨S,?_,?_⟩
  · intro x hx y hy z hz a b c
    by_contra bad
    exact free _ (mem_union_right _ (t.far x (hs hx) y (hs hy) z (hs hz) a b c
      (away x hx y hy a) (away x hx z hz b) (away y hy z hz c) bad)) (by rw [insert_subset_iff,insert_subset_iff,singleton_subset_iff]; exact ⟨hx,hy,hz⟩)
  · rw [sum_union dis, sum_congr (s₂ := t.P) (g := fun _ => p^2) rfl
        (fun e he => by rw [(t.pairs e he).1]),
        sum_congr (s₂ := t.T) (g := fun _ => p^3) rfl
        (fun e he => by rw [(t.triples e he).1])] at sz
    simpa only [net,sum_const,nsmul_eq_mul] using sz

/-- Average over the random wiring and independent port permutations.
M is the mean accepted size, R the target before deletions. -/
theorem ensemble {I : Type} [Fintype I] [Nonempty I] (t : I → Trial n)
    {M R : ℝ} (hR : 0 < R) (hm : R ≤ M)
    (mean : (Fintype.card I : ℝ)*M ≤ ∑ i, ((t i).V.card : ℝ))
    (pair : (∑ i, ((t i).P.card : ℝ))*R ≤ Fintype.card I*M^2/4)
    (triple : (∑ i, ((t i).T.card : ℝ))*R^2 ≤ Fintype.card I*M^3/4) :
    ∃ S : Finset (Word n), Good S ∧ R/2 ≤ S.card := by
  have hM := hR.trans_le hm
  let p := R/M
  have hp : 0 ≤ p := by unfold p; positivity
  have avg : ∑ _i : I, R/2 ≤ ∑ i, net (t i) p := by
    simp only [net,sum_const,card_univ,nsmul_eq_mul,sum_sub_distrib,sum_add_distrib,← sum_mul]
    have h1 := mul_le_mul_of_nonneg_right mean hp
    have h2 := mul_le_mul_of_nonneg_right pair (show 0 ≤ R/M^2 by positivity)
    have h3 := mul_le_mul_of_nonneg_right triple (show 0 ≤ R/M^3 by positivity)
    unfold p at *
    field_simp at h1 h2 h3 ⊢
    nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg M),
      mul_le_mul_of_nonneg_right h2 hM.le]
  obtain ⟨i,_,hi⟩ := exists_le_of_sum_le univ_nonempty avg
  obtain ⟨S,hS,hsize⟩ := delete (t i) hp ((div_le_one hM).mpr hm)
  exact ⟨S,hS,hi.trans hsize⟩
#print axioms alteration
#print axioms delete
#print axioms ensemble
end Overlap
