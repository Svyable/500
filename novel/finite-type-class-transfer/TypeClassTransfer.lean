import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Logic.Equiv.Basic

/-! Finite exact type classes and their projections. Fixed multiplicities are
represented by any one word with those multiplicities. Classical finite
type-counting, used by Ruzsa and Lemm (arXiv:1404.3745, Proposition 1.1). -/

open scoped BigOperators
open Nat

namespace TypeClassTransfer
variable {I A B : Type*} [Fintype I] [DecidableEq A]

def count (w : I → A) (a : A) : ℕ := Fintype.card {i : I // w i = a}

def TypeClass (w : I → A) := {v : I → A // ∀ a, count v a = count w a}

instance [Fintype A] [DecidableEq I] (w : I → A) : Fintype (TypeClass w) := by
  unfold TypeClass
  infer_instance

def fiberTransport (w : I → A) (e : Equiv.Perm I) (a : A) :
    {i : I // w i = a} ≃ {i : I // w (e.symm i) = a} where
  toFun i := ⟨e i, by simpa using i.property⟩
  invFun i := ⟨e.symm i, i.property⟩
  left_inv i := by ext; simp
  right_inv i := by ext; simp

theorem count_reindex (w : I → A) (e : Equiv.Perm I) (a : A) :
    count (w ∘ e.symm) a = count w a :=
  (Fintype.card_congr (fiberTransport w e a)).symm

noncomputable def matchWords {w v : I → A} (h : ∀ a, count v a = count w a) : Equiv.Perm I :=
  Equiv.ofFiberEquiv (fun a => Fintype.equivOfCardEq (h a).symm)

theorem matchWords_spec {w v : I → A} (h : ∀ a, count v a = count w a) (i : I) :
    v (matchWords h i) = w i :=
  Equiv.ofFiberEquiv_map _ _

theorem typeClass_iff_reindex (w v : I → A) :
    (∀ a, count v a = count w a) ↔ ∃ e : Equiv.Perm I, v = w ∘ e.symm := by
  constructor
  · intro h
    refine ⟨matchWords h, ?_⟩
    funext i
    simpa using matchWords_spec h ((matchWords h).symm i)
  · rintro ⟨e, rfl⟩
    exact count_reindex w e

section Project
variable [DecidableEq B]

theorem project_preserves (p : A → B) {w v : I → A} (h : ∀ a, count v a = count w a) :
    ∀ b, count (p ∘ v) b = count (p ∘ w) b := by
  obtain ⟨e, rfl⟩ := (typeClass_iff_reindex w v).mp h
  exact count_reindex (p ∘ w) e

theorem project_lifts (p : A → B) (w : I → A) (u : I → B)
    (hu : ∀ b, count u b = count (p ∘ w) b) :
    ∃ v : I → A, (∀ a, count v a = count w a) ∧ p ∘ v = u := by
  obtain ⟨e, rfl⟩ := (typeClass_iff_reindex (p ∘ w) u).mp hu
  exact ⟨w ∘ e.symm, count_reindex w e, rfl⟩

theorem project_image (p : A → B) (w : I → A) :
    Set.image (fun v : I → A => p ∘ v) {v | ∀ a, count v a = count w a} =
      {u | ∀ b, count u b = count (p ∘ w) b} := by
  ext u
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact project_preserves p hv
  · intro hu
    obtain ⟨v, hv, rfl⟩ := project_lifts p w u hu
    exact ⟨v, hv, rfl⟩

end Project

omit [Fintype I] [DecidableEq A] in
theorem coordinate_injection (p : A → B) (hp : Function.Injective p) :
    Function.Injective (fun v : I → A => p ∘ v) := by
  intro v u h
  funext i
  exact hp (congrFun h i)

section Counting
def permData (w : I → A) (e : Equiv.Perm I) :
    Σ v : TypeClass w, ∀ a, {i : I // w i = a} ≃ {i : I // v.val i = a} :=
  ⟨⟨w ∘ e.symm, count_reindex w e⟩, fiberTransport w e⟩

def dataPerm (w : I → A)
    (d : Σ v : TypeClass w, ∀ a, {i : I // w i = a} ≃ {i : I // v.val i = a}) :
    Equiv.Perm I := Equiv.ofFiberEquiv d.2

theorem dataPerm_spec (w : I → A)
    (d : Σ v : TypeClass w, ∀ a, {i : I // w i = a} ≃ {i : I // v.val i = a}) (i : I) :
    d.1.val (dataPerm w d i) = w i :=
  Equiv.ofFiberEquiv_map _ _

theorem dataPerm_injective (w : I → A) : Function.Injective (dataPerm w) := by
  rintro ⟨v, f⟩ ⟨u, g⟩ h
  have huv : v = u := by
    apply Subtype.ext
    funext i
    let j := (dataPerm w ⟨v, f⟩).symm i
    have h1 := dataPerm_spec w ⟨v, f⟩ j
    have h2 := dataPerm_spec w ⟨u, g⟩ j
    rw [← h] at h2
    exact (by simpa [j] using h1.trans h2.symm)
  subst u
  congr 1
  funext a
  ext i
  rcases i with ⟨i, hi⟩
  subst a
  exact congrArg (fun e : Equiv.Perm I => e i) h

theorem dataPerm_surjective (w : I → A) : Function.Surjective (dataPerm w) := by
  intro e
  refine ⟨permData w e, ?_⟩
  ext i
  rfl

noncomputable def permEquiv (w : I → A) :
    (Σ v : TypeClass w, ∀ a, {i : I // w i = a} ≃ {i : I // v.val i = a}) ≃ Equiv.Perm I :=
  Equiv.ofBijective (dataPerm w) ⟨dataPerm_injective w, dataPerm_surjective w⟩

variable [Fintype A] [DecidableEq I]

theorem card_factorial (w : I → A) :
    Fintype.card (TypeClass w) * (∏ a, (count w a)!) = (Fintype.card I)! := by
  classical
  have h := Fintype.card_congr (permEquiv w)
  rw [Fintype.card_sigma, Fintype.card_perm] at h
  simp_rw [Fintype.card_pi] at h
  have he (v : TypeClass w) (a : A) :
      Fintype.card ({i : I // w i = a} ≃ {i : I // v.val i = a}) = (count w a)! :=
    Fintype.card_equiv (Fintype.equivOfCardEq (v.property a).symm)
  simp_rw [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact h

omit [DecidableEq I] in
theorem count_sum (w : I → A) : ∑ a, count w a = Fintype.card I := by
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv w)
  rw [Fintype.card_sigma] at h
  exact h

theorem card_multinomial (w : I → A) :
    Fintype.card (TypeClass w) = Nat.multinomial Finset.univ (count w) := by
  have h := card_factorial w
  have hm := Nat.multinomial_spec (s := Finset.univ) (f := count w)
  rw [count_sum] at hm
  have hp : 0 < ∏ a, (count w a)! := Finset.prod_pos (fun a ha => Nat.factorial_pos _)
  apply Nat.eq_of_mul_eq_mul_right hp
  rw [h, Nat.mul_comm, hm]

end Counting

section IntegralCounts
variable [Fintype A]

/-- Every nonnegative integral histogram of total M is realized by an actual word. -/
theorem exists_word_of_counts (M : ℕ) (c : A → ℕ) (hc : ∑ a, c a = M) :
    ∃ w : Fin M → A, ∀ a, count w a = c a := by
  classical
  have he : Fintype.card (Fin M) = Fintype.card (Σ a : A, Fin (c a)) := by
    simp [Fintype.card_sigma, hc]
  let e := Fintype.equivOfCardEq he
  refine ⟨fun i => (e i).1, fun a => ?_⟩
  exact (Fintype.card_congr (e.subtypeEquiv (fun _ => Iff.rfl))).trans
    ((Fintype.card_congr (Equiv.sigmaSubtype (β := fun a => Fin (c a)) a)).trans
      (Fintype.card_fin _))

variable [DecidableEq B]

def projectionFiber (p : A → B) (w : I → A) (b : B) :
    {i : I // p (w i) = b} ≃ Σ a : {a : A // p a = b}, {i : I // w i = a.val} where
  toFun i := ⟨⟨w i, i.property⟩, ⟨i, rfl⟩⟩
  invFun s := ⟨s.2, (congrArg p s.2.property).trans s.1.property⟩
  left_inv _ := rfl
  right_inv s := by
    rcases s with ⟨⟨a, ha⟩, ⟨i, hi⟩⟩
    change w i = a at hi
    subst a
    rfl

theorem count_projection (p : A → B) (w : I → A) (b : B) :
    count (p ∘ w) b = ∑ a : {a : A // p a = b}, count w a.val := by
  have h := Fintype.card_congr (projectionFiber p w b)
  rw [Fintype.card_sigma] at h
  exact h

variable [Fintype B] [DecidableEq I]

/-- The target image has precisely the pushed multinomial, for each individual map. -/
theorem card_projection_class (p : A → B) (w : I → A) :
    Fintype.card (TypeClass (p ∘ w)) =
      Nat.multinomial Finset.univ (fun b => ∑ a : {a : A // p a = b}, count w a.val) := by
  rw [card_multinomial]
  congr 1
  funext b
  exact count_projection p w b

end IntegralCounts

#print axioms exists_word_of_counts
#print axioms count_projection
#print axioms card_projection_class
#print axioms count_reindex
#print axioms matchWords_spec
#print axioms typeClass_iff_reindex
#print axioms project_preserves
#print axioms project_lifts
#print axioms project_image
#print axioms coordinate_injection
#print axioms dataPerm_injective
#print axioms dataPerm_surjective
#print axioms card_factorial
#print axioms count_sum
#print axioms card_multinomial

end TypeClassTransfer
