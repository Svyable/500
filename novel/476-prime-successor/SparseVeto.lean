import Quadratic

namespace PrimeRota.Two
open Finset Equiv Matrix ThreeMarks
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime]
local notation "D" => Option (ZMod p)
variable {K : Type*} [Field K] [CharP K p]
set_option maxHeartbeats 4000000

theorem concentration_scores (h : 2 < p) {a b : D} (ab : a ≠ b)
    {B Y : Matrix D D K} (nb : B.det ≠ 0) (by' : B * Y = 1)
    (s : ℕ) (hs : s ≤ 2*(p/4))
    (spread : ∀ t : K, t ≠ 0 → ∃ x : D, s ≤ (univ.filter (fun i => B x i * Y i x ≠ t)).card) :
    s * (p/4) ≤ (univ.filter (fun r : Perm D => placed (couple a b 1 B r) ≠ 0)).card := by
  let S := univ.filter (fun r : Perm D => placed (couple a b 1 B r) ≠ 0)
  let q := p/4
  change s ≤ 2*q at hs
  change s*q ≤ S.card
  by_contra! few
  let c := (W a b a b b a : K) - 2 * (M a b a b : K)
  let m := 2 * (M a b a b : K)
  have mn : m + m ≠ 0 := by
    rw [← two_mul]
    exact mul_ne_zero (odd_ne K h) (mul_ne_zero (odd_ne K h) (M_ne K h a b a b ab ab))
  have cn : c ≠ 0 := by
    intro e
    have coef : (W a b a b b a : K) = 2 * (M a b a b : K) := sub_eq_zero.mp e
    exact few.not_ge ((Nat.mul_le_mul (show s ≤ p by unfold q at hs; omega)
      (show q ≤ (p+1)/2 by unfold q; omega)).trans (quadratic_scores h ab coef nb by'))
  obtain ⟨x,zeros⟩ := spread (-c / (m+m)) (div_ne_zero (neg_ne_zero.mpr cn) mn)
  let d := fun i => B x i * Y i x
  let C := fun i => S.filter (fun r => r.symm x = i)
  have sz : (univ : Finset D).card = p+1 := by simp [ZMod.card]
  have low (U : Finset D) (hu : s ≤ U.card) : ∃ i ∈ U, (C i).card < q := by
    by_contra! heavy
    have z := sum_le_sum (s := U) (f := fun _ => q) (g := fun i => (C i).card) heavy
    unfold C at z
    rw [sum_card_fiberwise_eq_card_filter] at z
    exact few.not_ge ((Nat.mul_le_mul_right q hu).trans (by
      simpa using z.trans (card_filter_le _ _)))
  have rigid (i j : D) (ij : i ≠ j) (hi : (C i).card < q) (hj : (C j).card < q) :
      (W a b a b b a : K) - 2 * (M a b a b : K) +
        2 * (M a b a b : K) * (d i + d j) = 0 := by
    let L := S.image (fun r => (r i,r j))
    let R := S.image (fun r => (r j,r i))
    let U := (C i).image (fun r => r j) ∪ (C j).image (fun r => r i)
    let T := univ.erase x \ U
    have u : U.card ≤ (C i).card + (C j).card :=
      (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
    have t : 2*q+2 ≤ T.card := by
      have z : (univ.erase x).card ≤ T.card + U.card := by
        apply le_trans _ (card_union_le T U)
        apply card_le_card
        intro y hy
        by_cases m : y ∈ U
        · exact mem_union_right _ m
        exact mem_union_left _ (mem_sdiff.mpr ⟨hy,m⟩)
      rw [card_erase_of_mem (mem_univ _),sz] at z
      unfold q at hi hj ⊢
      omega
    have big : (L ∪ R).card < T.offDiag.card := by
      have le : (L ∪ R).card ≤ S.card + S.card :=
        (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
      have w := few.trans_le (Nat.mul_le_mul_right q hs)
      have v := Nat.mul_le_mul t (show 2*q+1 ≤ T.card-1 by omega)
      rw [Nat.mul_sub, Nat.mul_one] at v
      rw [offDiag_card]
      have lt : S.card + S.card < (2*q+2)*(2*q+1) := by
        rw [show (2*q+2)*(2*q+1) = 2*q*q+2*q*q+6*q+2 by ring]
        omega
      exact lt_of_le_of_lt le (lt.trans_le v)
    have rel (y : D) (hy : y ∈ T) :
        (W a b a b b a : K) - 2 * (M a b a b : K) +
          (M a b a b : K) * (d i + d j + B y i * Y i y + B y j * Y j y) = 0 := by
      obtain ⟨ey,miss⟩ := mem_sdiff.mp hy
      apply empty_pair h ab ij (mem_erase.mp ey).1.symm by'
      · apply blank_two ab ij nb by'
        intro r hr e f
        exact miss (mem_union_left _ (mem_image.mpr ⟨r,mem_filter.mpr
          ⟨mem_filter.mpr ⟨mem_univ _,hr⟩,r.symm_apply_eq.mpr e.symm⟩,f⟩))
      · apply blank_two ab ij nb by'
        intro r hr e f
        exact miss (mem_union_right _ (mem_image.mpr ⟨r,mem_filter.mpr
          ⟨mem_filter.mpr ⟨mem_univ _,hr⟩,r.symm_apply_eq.mpr f.symm⟩,e⟩))
    obtain ⟨⟨y,z⟩,hyz,miss⟩ := exists_mem_notMem_of_card_lt_card big
    obtain ⟨hy,hz,yz⟩ := mem_offDiag.mp hyz
    have e := empty_pair h ab ij yz by'
      (blank_two ab ij nb by' (fun r hr f g => miss
        (mem_union_left _ (mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_univ _,hr⟩,by simp [f,g]⟩))))
      (blank_two ab ij nb by' (fun r hr f g => miss
        (mem_union_right _ (mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_univ _,hr⟩,by simp [f,g]⟩))))
    linear_combination rel y hy + rel z hz - e
  obtain ⟨i,zi,hi⟩ := low _ zeros
  have di : d i ≠ -c / (m+m) := (mem_filter.mp zi).2
  obtain ⟨j,hj',hj⟩ := low (univ.erase i) (by
    rw [card_erase_of_mem (mem_univ _),sz]; unfold q at hs; omega)
  have ji := (mem_erase.mp hj').1
  obtain ⟨k,hk',hk⟩ := low ((univ.erase i).erase j) (by
    rw [card_erase_of_mem hj',card_erase_of_mem (mem_univ _),sz]; unfold q at hs; omega)
  have kj := (mem_erase.mp hk').1
  have ki := (mem_erase.mp (mem_erase.mp hk').2).1
  apply di
  apply (eq_div_iff mn).mpr
  unfold c m
  linear_combination rigid j i ji hj hi + rigid k i ki hk hi - rigid k j kj hk hj

theorem concentration_veto (h : 2 < p) {a b : D} (ab : a ≠ b)
    (A B : Matrix D D K) (ha : A.det ≠ 0) (hb : B.det ≠ 0)
    (s : ℕ) (hs : s ≤ 2*(p/4))
    (spread : ∀ t : K, t ≠ 0 → ∃ x : D,
      s ≤ (univ.filter (fun i => (B*A⁻¹) x i * (B*A⁻¹)⁻¹ i x ≠ t)).card)
    (ban : Finset (Perm D)) (small : ban.card < s * (p/4)) :
    ∃ r : Perm D, r ∉ ban ∧ Wins (p-1) {a,b}
        (Function.update (Function.update (fun _ => 1) a A) b B)
        (Function.update (fun _ => 1) b r) := by
  have ne : (B * A⁻¹).det ≠ 0 := by
    rw [det_mul]
    refine mul_ne_zero hb (right_ne_zero_of_mul (a := A.det) ?_)
    rw [← det_mul,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha),det_one]
    exact one_ne_zero
  have inv := mul_nonsing_inv (B*A⁻¹) (isUnit_iff_ne_zero.mpr ne)
  have count := concentration_scores h ab ne inv s hs spread
  apply veto_from_score_bound (by omega) ab A B ha ban
  exact small.trans_le count

theorem sparse_veto (h : 2 < p) {a b : D} (ab : a ≠ b)
    (A B : Matrix D D K) (ha : A.det ≠ 0) (hb : B.det ≠ 0)
    (x : D) (s : ℕ) (hs : s ≤ 2*(p/4))
    (zeros : s ≤ (univ.filter (fun i => (B*A⁻¹) x i * (B*A⁻¹)⁻¹ i x = 0)).card)
    (ban : Finset (Perm D)) (small : ban.card < s * (p/4)) :
    ∃ r : Perm D, r ∉ ban ∧ Wins (p-1) {a,b}
        (Function.update (Function.update (fun _ => 1) a A) b B)
        (Function.update (fun _ => 1) b r) := by
  apply concentration_veto h ab A B ha hb s hs _ ban small
  intro t ht
  refine ⟨x,zeros.trans (card_le_card ?_)⟩
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,fun e => ht (e.symm.trans (mem_filter.mp hi).2)⟩

end PrimeRota.Two
#print axioms PrimeRota.Two.concentration_scores
#print axioms PrimeRota.Two.concentration_veto
#print axioms PrimeRota.Two.sparse_veto
