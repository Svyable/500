import Split
import Quadratic

namespace PrimeRota.Two
open Finset Matrix Equiv ThreeMarks
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime]
local notation "D" => Option (ZMod p)
variable {K : Type*} [Field K] [CharP K p]
set_option maxHeartbeats 1000000

theorem corner_scores (h : 2 < p) {a b : D} (ab : a ≠ b)
    {B Y : Matrix D D K} (nb : B.det ≠ 0) (by' : B * Y = 1) (flat : Flat B Y)
    (coef : (W a b a b b a : K) = -2 * (M a b a b : K))
    {x y j k : D} (ne1 : ratio B Y x y j k ≠ 1) (ne2 : ratio B Y x y j k ≠ -1) :
    (p+1)^2 ≤ 4*(univ.filter fun u : Perm D => placed (couple a b 1 B u) ≠ 0).card := by
  let Good := fun x y i t : D => ratio B Y x y i t = 1 ∨ ratio B Y x y i t = -1
  have transSlots (x y : D) : ∀ i t l, Good x y i t → Good x y t l → Good x y i l := by
    intro i t l u v
    have rel : ratio B Y x y i t * ratio B Y x y t l = ratio B Y x y i l := by
      calc
        _ = (B x t * Y t x) * (B y t * Y t y) * ratio B Y x y i l := by unfold ratio; ring
        _ = _ := by rw [flat,flat,one_mul,one_mul]
    unfold Good at u v ⊢
    rcases u with u|u <;> rcases v with v|v <;> rw [u,v] at rel <;> grind
  have combine (u v z i t : D) (e : Good u z i t) (f : Good v z i t) : Good u v i t := by
    have eq := ratio_mul B Y flat u z v i t
    have inv : ratio B Y v z i t * ratio B Y z v i t = 1 := by
      rw [ratio_mul B Y flat,ratio,flat,flat,one_mul]
    unfold Good at e f ⊢
    rcases e with e|e <;> rcases f with f|f <;> rw [e] at eq <;> rw [f] at inv <;> grind
  let S := univ.filter fun u : Perm D => placed (couple a b 1 B u) ≠ 0
  let I := fun (u i : D) => S.image (fun r => (r i,r.symm u))
  have force (u i z l : D) (miss : (z,l) ∉ I u i) : Good u z i l := by
    by_cases uz : u = z
    · subst z; left; rw [ratio,flat,flat,one_mul]
    by_cases il : i = l
    · subst l; exact Or.inl (unit_ratio _ _ flat _ _ _)
    have zero := blank_two (x := u) (y := z) ab il.symm nb by' (fun r hr e f => miss
      (mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_univ _,hr⟩,Prod.ext f (r.symm_apply_eq.mpr e.symm)⟩))
    have v := two_slots h ab il.symm uz by'
    dsimp only at v
    rw [zero,coef,flat,flat,flat,flat] at v
    have two := odd_ne K h
    have nonzero := mul_ne_zero (mul_ne_zero two two) (M_ne K h a b a b ab ab)
    apply ratio_sign B Y flat
    apply mul_left_cancel₀ nonzero
    linear_combination -v
  have cover : (univ : Finset (D × D)) ⊆ I x j ∪ I y j ∪ (I x k ∪ I y k) := by
    rintro ⟨z,l⟩ _
    by_contra bad
    simp only [mem_union,not_or] at bad
    have f := combine x y z j l (force x j z l bad.1.1) (force y j z l bad.1.2)
    have g := combine y x z k l (force y k z l bad.2.2) (force x k z l bad.2.1)
    have g' : Good x y l k := by
      unfold Good at *
      rw [show ratio B Y x y l k = ratio B Y y x k l by unfold ratio; ring]
      exact g
    exact (transSlots x y j l k f g').elim ne1 ne2
  have pair (i : D) : (I x i ∪ I y i).card ≤ S.card + S.card :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  have bound := (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add (pair j) (pair k)))
  rw [card_univ,Fintype.card_prod,Fintype.card_option,ZMod.card] at bound
  change (p+1)^2 ≤ 4*S.card
  rw [pow_two]
  omega

theorem flat_square_scores (h : 7 ≤ p) {a b : D} (ab : a ≠ b)
    {B Y : Matrix D D K} (nb : B.det ≠ 0) (by' : B * Y = 1) (flat : Flat B Y) :
    (p+1)^2 ≤ 4*(univ.filter fun u : Perm D => placed (couple a b 1 B u) ≠ 0).card := by
  have odd : 2 < p := by omega
  by_cases coef : (W a b a b b a : K) = -2 * (M a b a b : K)
  · by_cases sign : ∀ u v r l, ratio B Y u v r l = 1 ∨ ratio B Y u v r l = -1
    · have c := cubic_scores (by omega) ab nb by' flat sign coef
      have c3 : (p+1)^2*4 ≤ (p+1)^3 := by
        rw [pow_succ]; exact Nat.mul_le_mul_left _ (by omega)
      omega
    push Not at sign
    obtain ⟨x,y,j,k,n1,n2⟩ := sign
    exact corner_scores odd ab nb by' flat coef n1 n2
  have bal (x : D) : B x a * Y a x + B x b * Y b x = 2 := by rw [flat,flat,one_add_one_eq_two]
  have c := balanced_pair_scores odd ab nb by' bal coef
  nlinarith

theorem flat_square_veto (h : 7 ≤ p) {a b : D} (ab : a ≠ b)
    (A B : Matrix D D K) (ha : A.det ≠ 0) (hb : B.det ≠ 0)
    (flat : Flat (B*A⁻¹) (B*A⁻¹)⁻¹)
    (ban : Finset (Perm D)) (small : 4*ban.card < (p+1)^2) :
    ∃ r : Perm D, r ∉ ban ∧ Wins (p-1) {a,b}
        (Function.update (Function.update (fun _ => 1) a A) b B)
        (Function.update (fun _ => 1) b r) := by
  have ne : (B * A⁻¹).det ≠ 0 := by
    rw [det_mul]
    refine mul_ne_zero hb (right_ne_zero_of_mul (a := A.det) ?_)
    rw [← det_mul,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha),det_one]
    exact one_ne_zero
  have inv := mul_nonsing_inv (B*A⁻¹) (isUnit_iff_ne_zero.mpr ne)
  apply veto_from_score_bound (by omega) ab A B ha ban
  have := flat_square_scores h ab ne inv flat
  omega

end PrimeRota.Two
#print axioms PrimeRota.Two.corner_scores
#print axioms PrimeRota.Two.flat_square_scores
#print axioms PrimeRota.Two.flat_square_veto
