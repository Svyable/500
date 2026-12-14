import Split

namespace PrimeRota.Two
open Finset Matrix Equiv ThreeMarks
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime]
local notation "D" => Option (ZMod p)
variable {K : Type*} [Field K] [CharP K p]
set_option maxHeartbeats 1000000

theorem rectangle_scores (h : 2 < p) {a b : D} (ab : a ≠ b)
    {B Y : Matrix D D K} (nb : B.det ≠ 0) (by' : B * Y = 1) (flat : Flat B Y)
    (coef : (W a b a b b a : K) = -2 * (M a b a b : K))
    {x y j k : D} (ne1 : ratio B Y x y j k ≠ 1) (ne2 : ratio B Y x y j k ≠ -1) :
    (p+1)^2 ≤ 4* (univ.filter fun u : Perm D => placed (couple a b 1 B u) ≠ 0).card := by

  let S := univ.filter fun u : Perm D => placed (couple a b 1 B u) ≠ 0
  let E := fun (i u : D) => S.image fun r => (r i,r.symm u)
  let R := fun u v i t => ratio B Y u v i t = 1 ∨ ratio B Y u v i t = -1
  have missing (i u z t : D) (miss : (z,t) ∉ E i u) : R z u i t := by
    by_cases it : i = t
    · subst t
      exact Or.inl (unit_ratio _ _ flat _ _ _)
    by_cases zu : z = u
    · subst u
      left
      rw [ratio,flat,flat,one_mul]
    have zero := blank_two (x := z) (y := u) ab it nb by' (fun r hr e f => miss
      (mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_univ _,hr⟩,
        Prod.ext e (r.symm_apply_eq.mpr f.symm)⟩))
    have v := two_slots h ab it zu by'
    dsimp only at v
    rw [zero,coef,flat,flat,flat,flat] at v
    have two := odd_ne K h
    have nonzero := mul_ne_zero (mul_ne_zero two two) (M_ne K h a b a b ab ab)
    apply ratio_sign B Y flat
    apply mul_left_cancel₀ nonzero
    linear_combination v
  have join (z i t : D) (l : R z x i t) (r : R z y i t) : R x y i t := by
    have rel := ratio_mul B Y flat z x y i t
    unfold R
    rcases l with l|l <;> rcases r with r|r <;> rw [l,r] at rel <;> grind
  have cover : (univ : Finset (D × D)) ⊆ (E j x ∪ E j y) ∪ (E k x ∪ E k y) := by
    rintro ⟨z,t⟩ _
    by_contra bad
    simp only [mem_union,not_or] at bad
    have l := join z j t (missing j x z t bad.1.1) (missing j y z t bad.1.2)
    have r := join z k t (missing k x z t bad.2.1) (missing k y z t bad.2.2)
    have rel : ratio B Y x y j k * ratio B Y x y k t = ratio B Y x y j t := by
      calc
        _ = (B x k * Y k x) * (B y k * Y k y) * ratio B Y x y j t := by unfold ratio; ring
        _ = _ := by rw [flat,flat,one_mul,one_mul]
    rcases l with l|l <;> rcases r with r|r <;> rw [l,r] at rel <;> grind
  have total := card_le_card cover
  rw [card_univ,Fintype.card_prod,show Fintype.card D = p+1 by simp [ZMod.card],← pow_two] at total
  have cost (i u : D) : (E i u).card ≤ S.card := card_image_le
  have pair (i : D) : (E i x ∪ E i y).card ≤ S.card + S.card :=
    (card_union_le _ _).trans (Nat.add_le_add (cost i x) (cost i y))
  have bound := total.trans ((card_union_le _ _).trans (Nat.add_le_add (pair j) (pair k)))
  change (p+1)^2 ≤ 4*S.card
  omega

/-- All flat transitions, with no assumption on ratios or Latin-square counts. -/
theorem flat_quadratic_scores (h : 5 ≤ p) {a b : D} (ab : a ≠ b)
    {B Y : Matrix D D K} (nb : B.det ≠ 0) (by' : B * Y = 1) (flat : Flat B Y) :
    (p+1)^2 ≤ 4* (univ.filter fun u : Perm D => placed (couple a b 1 B u) ≠ 0).card := by
  have odd : 2 < p := by omega
  by_cases coef : (W a b a b b a : K) = -2 * (M a b a b : K)
  · by_cases sign : ∀ u v r l, ratio B Y u v r l = 1 ∨ ratio B Y u v r l = -1
    · have c := cubic_scores (by omega) ab nb by' flat sign coef
      rw [pow_succ (p+1) 2] at c
      have big := Nat.mul_le_mul_left ((p+1)^2) (show 4 ≤ p+1 by omega)
      omega
    push Not at sign
    obtain ⟨x,y,j,k,n1,n2⟩ := sign
    exact rectangle_scores odd ab nb by' flat coef n1 n2
  have bal (x : D) : B x a * Y a x + B x b * Y b x = 2 := by rw [flat,flat,one_add_one_eq_two]
  have c := balanced_pair_scores odd ab nb by' bal coef
  nlinarith

theorem flat_quadratic_veto (h : 5 ≤ p) {a b : D} (ab : a ≠ b)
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
  exact veto_from_score_bound (by omega) ab A B ha ban
    (by have count := flat_quadratic_scores h ab ne inv flat; omega)

end PrimeRota.Two
#print axioms PrimeRota.Two.rectangle_scores
#print axioms PrimeRota.Two.flat_quadratic_scores
#print axioms PrimeRota.Two.flat_quadratic_veto
