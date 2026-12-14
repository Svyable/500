import FlatParity

namespace PrimeRota.Two
open Finset Equiv Matrix ThreeMarks
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime]
local notation "D" => Option (ZMod p)
variable {K : Type*} [Field K] [CharP K p]
set_option maxHeartbeats 1200000

/-- Two different signs, viewed from any fixed slot, give a large fiber. -/
lemma signed_quarter (h : 2 < p) {B Y : Matrix D D K} (by' : B * Y = 1)
    (flat : Flat B Y)
    (sign : ∀ u v r l, ratio B Y u v r l = 1 ∨ ratio B Y u v r l = -1)
    {a b c : D} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (i : D)
    (x y : K) (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    p+1 ≤ 4*(univ.filter fun r => ratio B Y a b r i = x ∧ ratio B Y a c r i = y).card := by
  let f := fun r : D => ratio B Y a b r i
  let g := fun r : D => ratio B Y a c r i
  have hf : ∑ r, f r = 0 := ratio_zero B Y by' a b i ab
  have hg : ∑ r, g r = 0 := ratio_zero B Y by' a c i ac
  have e (r : D) : f r * g r = ratio B Y b c r i := by
    dsimp [f,g]
    rw [← reverse_ratio B Y flat sign a b r i,ratio_mul _ _ flat]
  have hfg : ∑ r, f r * g r = 0 := by
    simp only [e]
    exact ratio_zero B Y by' b c i bc
  let d := (univ.filter fun r => f r = x ∧ g r = y).card
  have he : ((4*d : ℕ) : K) = ((1 : ℕ) : K) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using
      sign_fiber_count h f g (fun r => sign a b r i) (fun r => sign a c r i) hf hg hfg x y hx hy
  have hm := (CharP.cast_eq_iff_mod_eq K p).mp he
  change p+1 ≤ 4*d
  rw [Nat.mod_eq_of_lt (show 1 < p by omega)] at hm
  by_contra! bad
  rcases (show 4*d < p ∨ 4*d = p by omega) with lt|eq
  · rw [Nat.mod_eq_of_lt lt] at hm
    omega
  rw [eq,Nat.mod_self] at hm
  omega

/-- These three ordered placements cannot all have zero support. -/
lemma triple_hit (h : 5 ≤ p) {a b : D} (ab : a ≠ b)
    {B Y : Matrix D D K} (nb : B.det ≠ 0) (by' : B * Y = 1) (flat : Flat B Y)
    (sign : ∀ u v r l, ratio B Y u v r l = 1 ∨ ratio B Y u v r l = -1)
    (coef : (W a b a b b a : K) = -2 * (M a b a b : K))
    {l m n i j k : D} (lm : l ≠ m) (ln : l ≠ n) (mn : m ≠ n)
    (q : ratio B Y l m j i = 1) (r : ratio B Y l n j i = -1)
    (s : ratio B Y l m k i = -1) (t : ratio B Y l n k i = 1) :
    ∃ u : Perm D, placed (couple a b 1 B u) ≠ 0 ∧
      ((u i = l ∧ u j = m ∧ u k = n) ∨ (u i = l ∧ u j = n ∧ u k = m) ∨
        (u i = m ∧ u j = n ∧ u k = l)) := by
  have odd : 2 < p := by omega
  have ne : (1:K) ≠ -1 := by have := odd_ne K odd; grind
  have ij : i ≠ j := fun e => ne ((unit_ratio _ _ flat l n i).symm.trans (by rwa [← e] at r))
  have ik : i ≠ k := fun e => ne ((unit_ratio _ _ flat l m i).symm.trans (by rwa [← e] at s))
  have jk : j ≠ k := fun e => ne (q.symm.trans (by rwa [← e] at s))
  obtain ⟨x,y,z,x0,y0,z0,xy,xz,yz⟩ := fresh3 h i j k ij ik jk
  by_contra miss
  have zero := three_absences h ab ij ik jk x0 y0 z0 xy xz yz B Y nb by' flat sign
    l m n lm ln mn (by rintro ⟨u,hu,e⟩; exact miss ⟨u,hu,.inl e⟩)
    (by rintro ⟨u,hu,e⟩; exact miss ⟨u,hu,.inr (.inl e)⟩)
    (by rintro ⟨u,hu,e⟩; exact miss ⟨u,hu,.inr (.inr e)⟩) q r s t
  have v := outside K odd a b i j k x ab ij ik.symm jk.symm x0.1 x0.2.1 x0.2.2
  rw [zero,uniform_W odd ab ij,uniform_M odd ab ij,coef] at v
  have two := odd_ne K odd
  apply mul_ne_zero (mul_ne_zero two two) (M_ne K odd a b a b ab ab)
  linear_combination v

/-- A single permutation can pay for at most one directed triple. -/
theorem cubic_scores (h : 5 ≤ p) {a b : D} (ab : a ≠ b)
    {B Y : Matrix D D K} (nb : B.det ≠ 0) (by' : B * Y = 1) (flat : Flat B Y)
    (sign : ∀ u v r l, ratio B Y u v r l = 1 ∨ ratio B Y u v r l = -1)
    (coef : (W a b a b b a : K) = -2 * (M a b a b : K)) :
    (p+1)^3 ≤ 16*(univ.filter fun u : Perm D => placed (couple a b 1 B u) ≠ 0).card := by
  let S := univ.filter fun u : Perm D => placed (couple a b 1 B u) ≠ 0
  let l := a
  let m := b
  have lm : l ≠ m := ab
  have sz : (univ : Finset D).card = p+1 := by simp [ZMod.card]
  obtain ⟨n,_,hn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({l,m} : Finset D).card < (univ : Finset D).card by rw [sz]; simp [lm]; omega)
  have ln : l ≠ n := fun e => hn (by simp [e])
  have mn : m ≠ n := fun e => hn (by simp [e])
  have odd : 2 < p := by omega
  have ne : (1:K) ≠ -1 := by have := odd_ne K odd; grind
  let J := fun i => univ.filter fun j => ratio B Y l m j i = 1 ∧ ratio B Y l n j i = -1
  let T := fun i => univ.filter fun k => ratio B Y l m k i = -1 ∧ ratio B Y l n k i = 1
  let U := univ.sigma fun i => (J i) ×ˢ (T i)
  let read := fun u : Perm D =>
    let x := u.symm l
    let y := u.symm m
    let z := u.symm n
    (if ratio B Y l m y x = 1 then ⟨x,y,z⟩ else
     if ratio B Y l m z x = 1 then ⟨x,z,y⟩ else ⟨y,z,x⟩ : Σ _ : D, D × D)
  have sub : U ⊆ S.image read := by
    rintro ⟨i,j,k⟩ hmem
    obtain ⟨hj,hk⟩ := mem_product.mp (mem_sigma.mp hmem).2
    obtain ⟨q,r⟩ := (mem_filter.mp hj).2
    obtain ⟨s,t⟩ := (mem_filter.mp hk).2
    obtain ⟨u,hu,e⟩ := triple_hit h ab nb by' flat sign coef lm ln mn q r s t
    refine mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩,?_⟩
    have rev : ratio B Y l m i k = -1 := by
      rw [← reverse_ratio B Y flat sign l m,← s]
      unfold ratio
      ring
    have other : ratio B Y l m j k = -1 := by
      have rel : ratio B Y l m j k * ratio B Y l m k i = ratio B Y l m j i := by
        calc
          _ = (B l k * Y k l) * (B m k * Y k m) * ratio B Y l m j i := by unfold ratio; ring
          _ = _ := by rw [flat,flat,one_mul,one_mul]
      rw [s,q,mul_neg_one] at rel
      linear_combination -rel
    rcases e with ⟨ei,ej,ek⟩|⟨ei,ej,ek⟩|⟨ei,ej,ek⟩ <;>
      simp [read,u.symm_apply_eq.mpr ei.symm,u.symm_apply_eq.mpr ej.symm,
        u.symm_apply_eq.mpr ek.symm,q,s,rev,other,ne.symm]
  have cost (i : D) : (p+1)*(p+1) ≤ 16*((J i) ×ˢ (T i)).card := by
    have left : p+1 ≤ 4*(J i).card := signed_quarter odd by' flat sign lm ln mn i 1 (-1)
      (.inl rfl) (.inr rfl)
    have right : p+1 ≤ 4*(T i).card := signed_quarter odd by' flat sign lm ln mn i (-1) 1
      (.inr rfl) (.inl rfl)
    rw [card_product]
    exact (Nat.mul_le_mul left right).trans (by apply le_of_eq; ring)
  have cnt : (p+1)^3 ≤ 16*U.card := by
    have c := sum_le_sum (s := univ) (fun i _ => cost i)
    rw [sum_const,sz,smul_eq_mul,← mul_sum] at c
    unfold U
    rw [card_sigma]
    convert c using 1
    ring
  exact cnt.trans (Nat.mul_le_mul_left _ ((card_le_card sub).trans card_image_le))

/-- In the complementary coefficient case, every ordered label pair is supported. -/
theorem ordered_scores (h : 2 < p) {a b : D} (ab : a ≠ b)
    {B Y : Matrix D D K} (nb : B.det ≠ 0) (by' : B * Y = 1) (flat : Flat B Y)
    (sign : ∀ u v r l, ratio B Y u v r l = 1 ∨ ratio B Y u v r l = -1)
    (coef : (W a b a b b a : K) ≠ -2 * (M a b a b : K)) :
    p*(p+1) ≤ (univ.filter fun u : Perm D => placed (couple a b 1 B u) ≠ 0).card := by
  let S := univ.filter fun u : Perm D => placed (couple a b 1 B u) ≠ 0
  have sub : (univ : Finset D).offDiag ⊆ S.image (fun u => (u a,u b)) := by
    rintro ⟨x,y⟩ hxy
    have xy : x ≠ y := (mem_offDiag.mp hxy).2.2
    by_contra miss
    have z := blank_two (x := x) (y := y) ab ab nb by' (fun u hu e f =>
      miss (mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩,by simp [e,f]⟩))
    have form (i j : D) : g B Y x y i j = 1 - ratio B Y x y i j := by
      calc
        _ = (B x i * Y i x)*(B y j * Y j y) - ratio B Y x y i j := by
          simp only [g,wedge,proj,of_apply,ratio]
          ring
        _ = _ := by rw [flat,flat,one_mul]
    have rev : ratio B Y x y b a = ratio B Y x y a b := by
      rw [← reverse_ratio B Y flat sign x y b a]
      unfold ratio
      ring
    have v := two_slots h ab ab xy by'
    dsimp only at v
    rw [z,flat,flat,flat,flat,form,form,rev] at v
    apply coef
    linear_combination -v
  have c := (card_le_card sub).trans card_image_le
  rw [offDiag_card,card_univ,show Fintype.card D = p+1 by simp [ZMod.card],
    show (p+1)*(p+1) = p*(p+1)+(p+1) by ring,Nat.add_sub_cancel] at c
  exact c

/-- No condition on the signed Latin-square counts is needed for this veto theorem. -/
theorem signed_flat_veto (h : 5 ≤ p) {a b : D} (ab : a ≠ b)
    (A B : Matrix D D K) (ha : A.det ≠ 0) (hb : B.det ≠ 0)
    (flat : Flat (B*A⁻¹) (B*A⁻¹)⁻¹)
    (sign : ∀ u v r l, ratio (B*A⁻¹) (B*A⁻¹)⁻¹ u v r l = 1 ∨
      ratio (B*A⁻¹) (B*A⁻¹)⁻¹ u v r l = -1)
    (ban : Finset (Perm D)) (small : ban.card < p*(p+1)) (cube : 16*ban.card < (p+1)^3) :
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
  by_cases coef : (W a b a b b a : K) = -2 * (M a b a b : K)
  · have c := cubic_scores h ab ne inv flat sign coef
    omega
  exact small.trans_le (ordered_scores (by omega) ab ne inv flat sign coef)

end PrimeRota.Two
#print axioms PrimeRota.Two.signed_quarter
#print axioms PrimeRota.Two.triple_hit
#print axioms PrimeRota.Two.cubic_scores
#print axioms PrimeRota.Two.ordered_scores
#print axioms PrimeRota.Two.signed_flat_veto
