import Cubic
import Quadratic

/-! The nonsign alternative. A single pair of labels partitions the slots
into sign classes. A nontrivial partition forces many supported orders. -/
namespace PrimeRota.Two
open Finset Matrix Equiv ThreeMarks
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime]
local notation "D" => Option (ZMod p)
variable {K : Type*} [Field K] [CharP K p]
set_option maxHeartbeats 1000000

theorem crossed_scores (h : 2 < p) {a b : D} (ab : a ≠ b)
    {B Y : Matrix D D K} (nb : B.det ≠ 0) (by' : B * Y = 1) (flat : Flat B Y)
    (coef : (W a b a b b a : K) = -2 * (M a b a b : K))
    {x y j k : D} (ne1 : ratio B Y x y j k ≠ 1) (ne2 : ratio B Y x y j k ≠ -1) :
    4*(p-1) ≤ (univ.filter fun u : Perm D => placed (couple a b 1 B u) ≠ 0).card := by
  have xy : x ≠ y := by
    rintro rfl
    apply ne1
    rw [ratio,flat,flat,one_mul]
  let R := fun i t => ratio B Y x y i t = 1 ∨ ratio B Y x y i t = -1
  have id (i : D) : R i i := Or.inl (unit_ratio _ _ flat _ _ _)
  have inv (i t : D) : ratio B Y x y i t * ratio B Y x y t i = 1 := by
    rw [show ratio B Y x y t i = ratio B Y y x i t by unfold ratio; ring,
      ratio_mul B Y flat,ratio,flat,flat,one_mul]
  have swap (i t : D) (e : R i t) : ratio B Y x y i t = ratio B Y y x i t := by
    have hi := inv i t
    rw [show ratio B Y x y t i = ratio B Y y x i t by unfold ratio; ring] at hi
    rcases e with e|e <;> rw [e] at hi ⊢ <;> grind
  have rev (i t : D) (e : R i t) : R t i := by
    have hi := inv i t
    unfold R
    rcases e with e|e <;> rw [e] at hi <;> grind
  have trans (i t l : D) (u : R i t) (v : R t l) : R i l := by
    have rel : ratio B Y x y i t * ratio B Y x y t l = ratio B Y x y i l := by
      calc
        _ = (B x t * Y t x) * (B y t * Y t y) * ratio B Y x y i l := by unfold ratio; ring
        _ = _ := by rw [flat,flat,one_mul,one_mul]
    unfold R
    rcases u with u|u <;> rcases v with v|v <;> rw [u,v] at rel <;> grind
  let S := univ.filter fun u : Perm D => placed (couple a b 1 B u) ≠ 0
  let Wp := S.image fun u => (u.symm x,u.symm y)
  have hit (i t : D) (e : ¬ R i t) : (i,t) ∈ Wp := by
    have it : i ≠ t := by rintro rfl;exact e (id i)
    by_contra miss
    have z := blank_two (x := x) (y := y) ab it nb by' (fun r hr ex ey => miss
      (mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_univ _,hr⟩,
        Prod.ext (r.symm_apply_eq.mpr ex.symm) (r.symm_apply_eq.mpr ey.symm)⟩))
    have v := two_slots h ab it xy by'
    dsimp only at v
    rw [z,coef,flat,flat,flat,flat] at v
    have two := odd_ne K h
    have nonzero := mul_ne_zero (mul_ne_zero two two) (M_ne K h a b a b ab ab)
    apply e
    apply ratio_sign B Y flat
    apply mul_left_cancel₀ nonzero
    linear_combination v
  have sz : (univ : Finset D).card = p+1 := by simp [ZMod.card]
  have price : 4*(p-1) ≤ Wp.card := by
    by_cases step : ∃ i t, i ≠ t ∧ R i t
    · obtain ⟨i,t,it,rel⟩ := step
      let P := univ.filter fun v => R i v
      let Q := univ.filter fun v => ¬ R i v
      have size : P.card + Q.card = p+1 := by
        rw [← sz]
        exact card_filter_add_card_filter_not _
      have bigP : 2 ≤ P.card := by
        have sub : ({i,t} : Finset D) ⊆ P := by
          intro w hw
          simp only [mem_insert,mem_singleton] at hw
          rcases hw with rfl|rfl
          · exact mem_filter.mpr ⟨mem_univ _,id _⟩
          · exact mem_filter.mpr ⟨mem_univ _,rel⟩
        simpa [it] using card_le_card sub
      have diff : ¬ R j k := fun v => v.elim ne1 ne2
      have outside : Q.Nonempty := by
        by_cases e : R i j
        · exact ⟨k,mem_filter.mpr ⟨mem_univ _,fun u => diff (trans j i k (rev i j e) u)⟩⟩
        exact ⟨j,mem_filter.mpr ⟨mem_univ _,e⟩⟩
      have bigQ : 2 ≤ Q.card := by
        by_contra! small
        obtain ⟨z,hz⟩ := outside
        have nz := (mem_filter.mp hz).2
        have eq : ∑ v, (ratio B Y x y v i - ratio B Y y x v i) = 0 := by
          rw [sum_sub_distrib,ratio_zero B Y by' _ _ _ xy,ratio_zero B Y by' _ _ _ xy.symm,sub_self]
        rw [sum_eq_single z] at eq
        · have r := sub_eq_zero.mp eq
          have e : ratio B Y x y z i = ratio B Y x y i z := by
            rw [r];unfold ratio;ring
          apply nz
          have u := inv z i
          rw [e,← pow_two] at u
          exact sq_eq_one_iff.mp u
        · intro v _ vz
          have e : R i v := by
            by_contra bad
            exact vz (card_le_one.mp (show Q.card ≤ 1 by omega)
              v (mem_filter.mpr ⟨mem_univ _,bad⟩) z hz)
          exact sub_eq_zero.mpr (swap v i (rev i v e))
        · simp
      have apart {v w : D} (pv : v ∈ P) (qw : w ∈ Q) : ¬ R v w :=
        fun e => (mem_filter.mp qw).2 (trans i v w (mem_filter.mp pv).2 e)
      have sub : (P ×ˢ Q) ∪ (Q ×ˢ P) ⊆ Wp := by
        rintro ⟨v,w⟩ hv
        apply hit
        rcases mem_union.mp hv with e|e
        · exact apart (mem_product.mp e).1 (mem_product.mp e).2
        exact fun a => apart (mem_product.mp e).2 (mem_product.mp e).1 (rev _ _ a)
      have dis : Disjoint (P ×ˢ Q) (Q ×ˢ P) := by
        apply disjoint_left.mpr
        intro e he hu
        exact (mem_filter.mp (mem_product.mp hu).1).2 (mem_filter.mp (mem_product.mp he).1).2
      have le := card_le_card sub
      rw [card_union_of_disjoint dis,card_product,card_product] at le
      obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le bigP
      obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le bigQ
      rw [hr,hs] at size le
      nlinarith [Nat.sub_add_cancel (show 1 ≤ p by omega)]
    have sub : (univ : Finset D).offDiag ⊆ Wp := by
      rintro ⟨i,t⟩ e
      exact hit i t (fun r => step ⟨i,t,(mem_offDiag.mp e).2.2,r⟩)
    have le := card_le_card sub
    rw [offDiag_card,sz] at le
    nlinarith [Nat.sub_add_cancel (show 1 ≤ p by omega),Nat.sub_add_cancel
      (show p+1 ≤ (p+1)*(p+1) by nlinarith)]
  exact price.trans card_image_le

/-- All flat transitions, with no assumption on ratios or Latin-square counts. -/
theorem flat_four_scores (h : 7 ≤ p) {a b : D} (ab : a ≠ b)
    {B Y : Matrix D D K} (nb : B.det ≠ 0) (by' : B * Y = 1) (flat : Flat B Y) :
    4*(p-1) ≤ (univ.filter fun u : Perm D => placed (couple a b 1 B u) ≠ 0).card := by
  have odd : 2 < p := by omega
  by_cases coef : (W a b a b b a : K) = -2 * (M a b a b : K)
  · by_cases sign : ∀ u v r l, ratio B Y u v r l = 1 ∨ ratio B Y u v r l = -1
    · have c := cubic_scores (by omega) ab nb by' flat sign coef
      have p2 : 64 ≤ (p+1)^2 := Nat.pow_le_pow_left (show 8 ≤ p+1 by omega) 2
      have p3 : 64*(p+1) ≤ (p+1)^3 := by rw [pow_succ];exact Nat.mul_le_mul_right _ p2
      omega
    push Not at sign
    obtain ⟨x,y,j,k,n1,n2⟩ := sign
    exact crossed_scores odd ab nb by' flat coef n1 n2
  have bal (x : D) : B x a * Y a x + B x b * Y b x = 2 := by rw [flat,flat,one_add_one_eq_two]
  have c := balanced_pair_scores odd ab nb by' bal coef
  nlinarith [Nat.sub_add_cancel (show 1 ≤ p by omega)]

theorem flat_four_veto (h : 7 ≤ p) {a b : D} (ab : a ≠ b)
    (A B : Matrix D D K) (ha : A.det ≠ 0) (hb : B.det ≠ 0)
    (flat : Flat (B*A⁻¹) (B*A⁻¹)⁻¹)
    (ban : Finset (Perm D)) (small : ban.card < 4*(p-1)) :
    ∃ r : Perm D, r ∉ ban ∧ Wins (p-1) {a,b}
        (Function.update (Function.update (fun _ => 1) a A) b B)
        (Function.update (fun _ => 1) b r) := by
  have ne : (B * A⁻¹).det ≠ 0 := by
    rw [det_mul]
    refine mul_ne_zero hb (right_ne_zero_of_mul (a := A.det) ?_)
    rw [← det_mul,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha),det_one]
    exact one_ne_zero
  have inv := mul_nonsing_inv (B*A⁻¹) (isUnit_iff_ne_zero.mpr ne)
  exact veto_from_score_bound (by omega) ab A B ha ban
    (small.trans_le (flat_four_scores h ab ne inv flat))

end PrimeRota.Two
#print axioms PrimeRota.Two.crossed_scores
#print axioms PrimeRota.Two.flat_four_scores
#print axioms PrimeRota.Two.flat_four_veto
