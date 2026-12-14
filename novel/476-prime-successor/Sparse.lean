import RawMoment
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A sparse family of ordered pairs cannot cover an additive array with two exceptions. -/
namespace PrimeRota.Sparse
open Finset
open scoped Classical

private lemma arithmetic (n t q m : ℕ) (hn : 8 ≤ n) (ht : 2 ≤ t) (tn : t ≤ n)
    (e : n*n ≤ m + t + (n-t)*(n-t) + 2*q*(t-q)) (qt : q ≤ t) :
    4*n ≤ m+8 := by
  have u : 2*q*(t-q) + 2*q*(t-q) ≤ t*t := by
    have eq := Nat.add_sub_of_le qt
    have le : 2*q*(t-q) ≤ q*q+(t-q)*(t-q) := by
      suffices ∀ a b : ℕ, a ≤ b → 2*a*b ≤ a*a+b*b by
        rcases le_total q (t-q) with l | l
        · exact this _ _ l
        · nlinarith only [this _ _ l]
      intro a b h
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
      nlinarith
    nlinarith only [le,congrArg (fun a : ℕ => a*a) eq]
  have v : 2*n*n ≤ 2*m + 2*t + 2*(n-t)*(n-t) + t*t := by
    nlinarith only [e,u]
  have eq := Nat.add_sub_of_le tn
  have g := Nat.mul_le_mul_left (t-2) (show 3*t + 8 ≤ 4*n by omega)
  have z := Nat.sub_add_cancel ht
  have g1 := congrArg (fun x : ℕ => x*n) z
  have g2 := congrArg (fun x : ℕ => x*t) z
  nlinarith only [v,g,g1,g2,z,congrArg (fun a : ℕ => a*a) eq,
    congrArg (fun a : ℕ => a*t) eq]

variable {I : Type} [Fintype I] [DecidableEq I] {K : Type*} [Field K]

lemma density (two : (2:K) ≠ 0)
    (E : I → K) (S : Finset (I × I))
    (cover : ∀ x y, x ≠ y → E x + E y ≠ 0 → (x,y) ∈ S) :
    (Fintype.card I - 2) * (univ.filter fun x => E x ≠ 0).card ≤ 2*S.card ∧
    (2 ≤ (univ.filter fun x => E x ≠ 0).card → 8 ≤ Fintype.card I →
      4 * Fintype.card I ≤ S.card + 8) := by
  classical
  let T := univ.filter fun x => E x ≠ 0
  let Z := univ.filter fun x => E x = 0
  let n := Fintype.card I
  have tn : T.card ≤ n := by simpa [n] using T.card_le_univ
  have zn : Z.card = n - T.card := by
    have v : Z.card + T.card = n := by
      simpa only [card_univ] using (card_filter_add_card_filter_not
        (s := (univ : Finset I)) (fun x => E x = 0))
    omega
  by_cases empty : T.card = 0
  · change (n-2)*T.card ≤ 2*S.card ∧ (2 ≤ T.card → 8 ≤ n → 4*n ≤ S.card+8)
    simp [empty]
  have bad : 0 < T.card := Nat.pos_of_ne_zero empty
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

  constructor
  · change (n-2)*T.card ≤ 2*S.card
    by_cases hn : 2 ≤ n
    · have split := Nat.sub_add_cancel (card_le_card ax)
      have whole := Nat.sub_add_cancel tn
      have shift := Nat.sub_add_cancel hn
      generalize (A x).card = q at goal split
      generalize T.card - q = r at goal split
      generalize n - T.card = d at goal whole
      generalize n - 2 = b at shift ⊢
      rw [← split] at whole goal ⊢
      rw [← whole] at goal shift
      nlinarith only [goal,congrArg (fun v : ℕ => v*(r+q)) shift,
        Nat.zero_le (d*(r+q)),show 2*r*q ≤ r*r+q*q by
          rcases le_total r q with e|e
          · obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le e
            rw [hu]; nlinarith
          · obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le e
            rw [hu]; nlinarith]
    · rw [Nat.sub_eq_zero_of_le (by omega : n ≤ 2),zero_mul]; exact Nat.zero_le _
  · intro ht hn
    exact arithmetic n T.card (A x).card S.card hn ht tn goal (card_le_card ax)

lemma single (two : (2:K) ≠ 0) (hn : 8 ≤ Fintype.card I)
    (E : I → K) (S : Finset (I × I)) (few : S.card + 8 < 4 * Fintype.card I)
    (cover : ∀ x y, x ≠ y → E x + E y ≠ 0 → (x,y) ∈ S) :
    (univ.filter fun x => E x ≠ 0).card ≤ 1 := by
  have bound := (density two E S cover).2
  by_contra! bad
  have := bound (by omega) hn
  omega

end PrimeRota.Sparse
