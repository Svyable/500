import RawMoment
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A sparse family of ordered pairs cannot cover an additive array with two exceptions. -/
namespace PrimeRota.Sparse
open Finset
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] {K : Type*} [Field K]

lemma quantitative (two : (2:K) ≠ 0)
    (E : I → K) (S : Finset (I × I))
    (cover : ∀ x y, x ≠ y → E x + E y ≠ 0 → (x,y) ∈ S) :
    let t := (univ.filter fun x => E x ≠ 0).card
    4 * Fintype.card I * t ≤ 2*S.card + 2*t + 3*t*t := by
  classical
  dsimp only
  let T := univ.filter fun x => E x ≠ 0
  let Z := univ.filter fun x => E x = 0
  let n := Fintype.card I
  have tn : T.card ≤ n := by simpa [n] using T.card_le_univ
  have zn : Z.card = n - T.card := by
    have v : Z.card + T.card = n := by
      simpa only [card_univ] using (card_filter_add_card_filter_not
        (s := (univ : Finset I)) (fun x => E x = 0))
    omega
  by_cases hzero : T.card = 0
  · change 4*n*T.card ≤ 2*S.card + 2*T.card + 3*T.card*T.card
    simp [hzero]
  let A := fun x => univ.filter fun y => E y = E x
  obtain ⟨x,hx,maxi⟩ := exists_max_image T (fun x => (A x).card)
    (card_pos.mp (by omega))
  have nx := (mem_filter.mp hx).2
  have ax : A x ⊆ T := by
    intro y hy
    exact mem_filter.mpr ⟨mem_univ _,by rw [(mem_filter.mp hy).2]; exact nx⟩
  let R := T \ A x
  have cr : R.card = T.card - (A x).card := card_sdiff_of_subset ax
  have subset : (univ : Finset (I × I)) ⊆
      S ∪ T.diag ∪ (Z ×ˢ Z) ∪ ((A x) ×ˢ R) ∪
      R.biUnion (fun y => ({y} : Finset I) ×ˢ (univ.filter fun z => E z = - E y)) := by
    rintro ⟨y,z⟩ _
    by_cases h : (y,z) ∈ S
    · simp [h]
    by_cases yz : y = z
    · subst z
      by_cases hy : E y = 0 <;> simp [T,Z,hy]
    have ez : E z = -E y := eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact of_not_not (fun t => h (cover y z yz t)))
    by_cases hy : E y = 0
    · simp [Z,hy,ez]
    by_cases e : E y = E x
    · have nz : E z ≠ E x := by
        intro z'
        apply two
        exact (mul_eq_zero.mp (show (2:K)*E x = 0 by rw [two_mul]; grind)).resolve_right nx
      simp [A,R,T,e,nx,nz,show E z ≠ 0 by rw [ez]; exact neg_ne_zero.mpr hy]
    · apply mem_union_right
      exact mem_biUnion.mpr ⟨y,by simp [R,T,A,e,hy],by simp [ez]⟩
  have lim : (R.biUnion (fun y => ({y} : Finset I) ×ˢ
      (univ.filter fun z => E z = - E y))).card ≤ R.card * (A x).card := by
    refine card_biUnion_le.trans ?_
    rw [← sum_const_nat (s := R) (f := fun _ => (A x).card) (m := (A x).card)
      (fun _ _ => rfl)]
    refine sum_le_sum fun y hy => ?_
    rw [card_product,card_singleton,one_mul]
    have ny := (mem_filter.mp (mem_sdiff.mp hy).1).2
    by_cases ex : ∃ z, E z = -E y
    · obtain ⟨z,hz⟩ := ex
      rw [← hz]
      exact maxi z (by simp [T,hz,ny])
    · push Not at ex
      simp [ex]
  have count := card_le_card subset
  have un (a b : Finset (I × I)) := card_union_le a b
  have flat (a b c d e : Finset (I × I)) :
      (a ∪ b ∪ c ∪ d ∪ e).card ≤ a.card+b.card+c.card+d.card+e.card := by
    have := un a b
    have := un (a ∪ b) c
    have := un (a ∪ b ∪ c) d
    have := un (a ∪ b ∪ c ∪ d) e
    omega
  have val := count.trans (flat _ _ _ _ _)
  simp only [card_univ,Fintype.card_prod,diag_card,card_product,zn,cr] at val
  rw [cr] at lim
  have goal : n*n ≤ S.card + T.card + (n-T.card)*(n-T.card) +
      2*(A x).card*(T.card-(A x).card) := by
    unfold n at *
    nlinarith only [val,lim]
  have qt := card_le_card ax
  have sq : 2*(A x).card*(T.card-(A x).card) + 2*(A x).card*(T.card-(A x).card)
      ≤ T.card*T.card := by
    have z := Nat.sub_add_cancel qt
    nlinarith only [congrArg (fun w : ℕ => w*w) z,
      show 2*(A x).card*(T.card-(A x).card) ≤
        (A x).card*(A x).card+(T.card-(A x).card)*(T.card-(A x).card) by
          rcases le_total (A x).card (T.card-(A x).card) with le|le
          · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le le
            nlinarith only [congrArg (fun w : ℕ => w*w) hk,congrArg (fun w : ℕ => (A x).card*w) hk]
          · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le le
            nlinarith only [congrArg (fun w : ℕ => w*w) hk,congrArg (fun w : ℕ => w*(T.card-(A x).card)) hk]]
  change 4*n*T.card ≤ 2*S.card + 2*T.card + 3*T.card*T.card
  have eq := Nat.sub_add_cancel tn
  nlinarith only [goal,sq,congrArg (fun w : ℕ => w*w) eq,congrArg (fun w : ℕ => w*T.card) eq]

lemma single (two : (2:K) ≠ 0) (hn : 8 ≤ Fintype.card I)
    (E : I → K) (S : Finset (I × I)) (few : S.card + 8 < 4 * Fintype.card I)
    (cover : ∀ x y, x ≠ y → E x + E y ≠ 0 → (x,y) ∈ S) :
    (univ.filter fun x => E x ≠ 0).card ≤ 1 := by
  have pay := quantitative two E S cover
  dsimp only at pay
  let t := (univ.filter fun x => E x ≠ 0).card
  change t ≤ 1
  change 4*Fintype.card I*t ≤ 2*S.card + 2*t + 3*t*t at pay
  have tn : t ≤ Fintype.card I := card_le_univ _
  by_contra! bad
  have g := Nat.mul_le_mul_left (t-2) (show 3*t + 8 ≤ 4*Fintype.card I by omega)
  have z := Nat.sub_add_cancel (show 2 ≤ t by omega)
  nlinarith only [pay,g,congrArg (fun x : ℕ => x*Fintype.card I) z,
    congrArg (fun x : ℕ => x*t) z,z,few]
end PrimeRota.Sparse
