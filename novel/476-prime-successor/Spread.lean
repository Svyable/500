import Quadratic

namespace PrimeRota.Two
open Finset Equiv Matrix ThreeMarks
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime]
local notation "D" => Option (ZMod p)
variable {K : Type*} [Field K] [CharP K p]
set_option maxHeartbeats 1500000

/-- A pair of columns differing in t diagonal projector entries gives
at least t(p-1)/8 choices, independently of the transposition count. -/
theorem spread_scores (h : 2 < p) {a b i j : D} (ab : a ≠ b) (ij : i ≠ j)
    {B Y : Matrix D D K} (nb : B.det ≠ 0) (by' : B * Y = 1) :
    (univ.filter fun x => B x i * Y i x ≠ B x j * Y j x).card * (p-1) ≤
      8 * (univ.filter fun r : Perm D => placed (couple a b 1 B r) ≠ 0).card := by
  let S := univ.filter fun r : Perm D => placed (couple a b 1 B r) ≠ 0
  let d := fun x u => B x u * Y u x
  let m := (M a b a b : K)
  let c := (W a b a b b a : K) - 2*m
  let E := fun u v x => c + 2*m*(d x u + d x v)
  let T := fun u v => univ.filter fun x => E u v x ≠ 0
  have sz : Fintype.card D = p+1 := by simp [ZMod.card]
  have bound (u v : D) (uv : u ≠ v) : (T u v).card * (p-1) ≤ 4*S.card := by
    let L := S.image fun r => (r u,r v)
    let R := S.image fun r => (r v,r u)
    have cost : (T u v).card * (Fintype.card D - 2) ≤ 2*(L ∪ R).card := by
      refine (Sparse.pair_cost (odd_ne K h) (E u v) (L ∪ R) ?_).1
      intro x y xy ex
      by_contra miss
      apply ex
      have z := empty_pair h ab uv xy by'
        (blank_two ab uv nb by' (fun r hr e f => miss
          (mem_union_left _ (mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_univ _,hr⟩,by simp [e,f]⟩))))
        (blank_two ab uv nb by' (fun r hr e f => miss
          (mem_union_right _ (mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_univ _,hr⟩,by simp [e,f]⟩))))
      unfold E c m d
      linear_combination 2*z
    rw [sz,show p+1-2=p-1 by omega] at cost
    have l : L.card ≤ S.card := card_image_le
    have r : R.card ≤ S.card := card_image_le
    have w := card_union_le L R
    omega
  obtain ⟨k,_,hk⟩ := exists_mem_notMem_of_card_lt_card
    (show ({i,j} : Finset D).card < (univ : Finset D).card by
      rw [card_univ,sz]; simp [ij]; omega)
  simp at hk
  have sub : (univ.filter fun x => d x i ≠ d x j) ⊆ T i k ∪ T j k := by
    intro x hx
    by_contra miss
    simp [T] at miss
    apply (mem_filter.mp hx).2
    refine add_right_cancel (show d x i + d x k = d x j + d x k from ?_)
    apply mul_left_cancel₀ (mul_ne_zero (odd_ne K h) (M_ne K h a b a b ab ab))
    have e : E i k x = E j k x := miss.1.trans miss.2.symm
    unfold E at e
    exact add_left_cancel e
  have le := Nat.mul_le_mul_right (p-1) ((card_le_card sub).trans (card_union_le _ _))
  rw [add_mul] at le
  have l := bound i k (Ne.symm hk.1)
  have r := bound j k (Ne.symm hk.2)
  change (univ.filter fun x => d x i ≠ d x j).card * (p-1) ≤ 8*S.card
  omega

/-- A common zero rectangle in the transition or its inverse. The choice
of which matrix vanishes can be made independently for each label. -/
theorem zero_block_scores (h : 2 < p) {a b i j : D} (ab : a ≠ b) (ij : i ≠ j)
    {B Y : Matrix D D K} (nb : B.det ≠ 0) (by' : B * Y = 1)
    (T : Finset D) (zero : ∀ x ∈ T, (B x i = 0 ∧ B x j = 0) ∨
      (Y i x = 0 ∧ Y j x = 0)) :
    min (p*((p+1)/2)) (T.card*T.card-T.card) ≤
      (univ.filter fun r : Perm D => placed (couple a b 1 B r) ≠ 0).card := by
  by_cases coef : (W a b a b b a : K) = 2 * (M a b a b : K)
  · exact (min_le_left _ _).trans (quadratic_scores h ab coef nb by')
  let S := univ.filter fun r : Perm D => placed (couple a b 1 B r) ≠ 0
  let L := S.image fun r => (r i,r j)
  have sub : T.offDiag ⊆ L := by
    rintro ⟨x,y⟩ he
    obtain ⟨hx,hy,xy⟩ := mem_offDiag.mp he
    by_contra miss
    have z := blank_two (x := x) (y := y) ab ij nb by' (fun r hr e f =>
      miss (mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_univ _,hr⟩,by simp [e,f]⟩))
    have v := two_slots h ab ij xy by'
    dsimp only at v
    rw [z] at v
    apply coef
    apply sub_eq_zero.mp
    rcases zero x hx with ⟨u,w⟩|⟨u,w⟩ <;> rcases zero y hy with ⟨e,f⟩|⟨e,f⟩ <;>
      simpa [g,wedge,proj,u,w,e,f] using v.symm
  have le := card_le_card sub
  rw [offDiag_card] at le
  exact (min_le_right _ _).trans (le.trans card_image_le)

theorem transition_veto (h : 2 < p) {a b i j : D} (ab : a ≠ b) (ij : i ≠ j)
    (A B : Matrix D D K) (ha : A.det ≠ 0) (hb : B.det ≠ 0)
    (ban : Finset (Perm D))
    (small : let C := B*A⁻¹
             let Y := C⁻¹
             8*ban.card < (univ.filter fun x => C x i * Y i x ≠ C x j * Y j x).card * (p-1) ∨
             ∃ T : Finset D, (∀ x ∈ T, (C x i = 0 ∧ C x j = 0) ∨
               (Y i x = 0 ∧ Y j x = 0)) ∧
               ban.card < min (p*((p+1)/2)) (T.card*T.card-T.card)) :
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
  dsimp only at small
  rcases small with spread | ⟨T,zero,lt⟩
  · have bound := spread_scores h ab ij ne inv
    omega
  exact lt.trans_le (zero_block_scores h ab ij ne inv T zero)

end PrimeRota.Two
#print axioms PrimeRota.Two.spread_scores
#print axioms PrimeRota.Two.zero_block_scores
#print axioms PrimeRota.Two.transition_veto
