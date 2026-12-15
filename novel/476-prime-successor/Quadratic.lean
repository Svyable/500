import FlatParity

namespace PrimeRota.Two
open Finset Equiv Matrix ThreeMarks
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime]
local notation "D" => Option (ZMod p)
variable {K : Type*} [Field K] [CharP K p]
set_option maxHeartbeats 1200000

theorem quadratic_scores (h : 2 < p) {a b : D} (ab : a ≠ b)
    (coef : (W a b a b b a : K) = 2 * (M a b a b : K))
    {B Y : Matrix D D K} (nb : B.det ≠ 0) (by' : B * Y = 1) :
    p * ((p+1)/2) ≤ (univ.filter (fun r : Perm D => placed (couple a b 1 B r) ≠ 0)).card := by
  let S := univ.filter (fun r : Perm D => placed (couple a b 1 B r) ≠ 0)
  let d := fun x i => B x i * Y i x
  let C := fun x i => S.filter (fun r => r.symm x = i)
  have sz : (univ : Finset D).card = p+1 := by simp [ZMod.card]
  have absent (x i j y : D) (ij : i ≠ j) (xy : x ≠ y)
      (miss : y ∉ (C x i).image (fun r => r j)) : d x j + d y i = 0 := by
    have z := blank_two (x := x) (y := y) ab ij nb by' (by
      intro r hr e f
      exact miss (mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hr⟩,
        r.symm_apply_eq.mpr e.symm⟩,f⟩))
    have t := two_slots h ab ij xy by'
    dsimp only at t
    rw [z,coef,sub_self] at t
    apply (mul_eq_zero.mp (show 2 * (M a b a b : K) * (d x j + d y i) = 0 by
      unfold d
      simpa only [zero_mul,mul_zero,sub_zero,zero_add,add_zero] using t.symm)).resolve_left
    exact mul_ne_zero (odd_ne K h) (M_ne K h a b a b ab ab)
  have total (x q : D) (large : ∀ i : D, i ≠ q → (p+1)/2 ≤ (C x i).card) :
      p * ((p+1)/2) ≤ S.card := by
    have e : (univ.erase q).card = p := by rw [card_erase_of_mem (mem_univ _),sz]; omega
    have z := sum_le_sum (s := univ.erase q) (f := fun _ => (p+1)/2)
      (g := fun i => (C x i).card) (fun i hi => large i (mem_erase.mp hi).1)
    unfold C at z
    rw [sum_card_fiberwise_eq_card_filter] at z
    simpa [e] using z.trans (card_filter_le _ _)
  by_cases diff : ∃ x j k, d x j ≠ d x k
  · obtain ⟨x,j,k,ne⟩ := diff
    have jk : j ≠ k := by intro eq; exact ne (by rw [eq])
    obtain ⟨l,_,hl⟩ := exists_mem_notMem_of_card_lt_card
      (show ({j,k} : Finset D).card < (univ : Finset D).card by rw [sz]; simp [jk]; omega)
    simp at hl
    have bound (i r s : D) (ir : i ≠ r) (is' : i ≠ s) (rs : d x r ≠ d x s) :
        (p+1)/2 ≤ (C x i).card := by
      let U := fun t : D => (C x i).image (fun v => v t)
      have sub : univ.erase x ⊆ U r ∪ U s := by
        intro y hy
        have xy := (mem_erase.mp hy).1.symm
        by_contra bad
        rw [mem_union,not_or] at bad
        exact rs (add_right_cancel ((absent x i r y ir xy bad.1).trans
          (absent x i s y is' xy bad.2).symm))
      have le := (card_le_card sub).trans (card_union_le _ _)
      rw [card_erase_of_mem (mem_univ _),sz] at le
      have u : (U r).card ≤ (C x i).card := card_image_le
      have v : (U s).card ≤ (C x i).card := card_image_le
      omega
    by_cases e : d x l = d x j
    · apply total x k
      intro i ik
      by_cases ij : i = j
      · subst i; exact bound j l k (Ne.symm hl.1) jk (by rwa [e])
      exact bound i j k ij ik ne
    apply total x j
    intro i ij
    by_cases ik : i = k
    · subst i; exact bound k l j (Ne.symm hl.2) jk.symm e
    exact bound i j k ij ik ne
  push Not at diff
  have flat (x i : D) : d x i = 1 := by
    have t : ∑ j, d x j = 1 := by
      unfold d
      rw [← Matrix.mul_apply,by',one_apply_eq]
    rw [sum_congr rfl (fun j _ => diff x j i),sum_const,sz,nsmul_eq_mul] at t
    simpa using t
  apply total a b
  intro i _
  obtain ⟨j,ji⟩ := exists_ne i
  have sub : univ.erase a ⊆ (C a i).image (fun r => r j) := by
    intro y hy
    by_contra miss
    have z := absent a i j y ji.symm (mem_erase.mp hy).1.symm miss
    rw [flat,flat,one_add_one_eq_two] at z
    exact odd_ne K h z
  have le := (card_le_card sub).trans card_image_le
  rw [card_erase_of_mem (mem_univ _),sz] at le
  omega

theorem quadratic_veto (h : 2 < p) {a b : D} (ab : a ≠ b)
    (A B : Matrix D D K) (ha : A.det ≠ 0) (hb : B.det ≠ 0)
    (coef : (W a b a b b a : K) = 2 * (M a b a b : K))
    (ban : Finset (Perm D)) (small : ban.card < p * ((p+1)/2)) :
    ∃ r : Perm D, r ∉ ban ∧ Wins (p-1) {a,b}
        (Function.update (Function.update (fun _ => 1) a A) b B)
        (Function.update (fun _ => 1) b r) := by
  have ne : (B * A⁻¹).det ≠ 0 := by
    rw [det_mul]
    refine mul_ne_zero hb (right_ne_zero_of_mul (a := A.det) ?_)
    rw [← det_mul,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha),det_one]
    exact one_ne_zero
  have inv := mul_nonsing_inv (B*A⁻¹) (isUnit_iff_ne_zero.mpr ne)
  have count := quadratic_scores h ab coef ne inv
  apply veto_from_score_bound (by omega) ab A B ha ban
  exact small.trans_le count

theorem four_veto (h : p = 3) {a b : D} (ab : a ≠ b)
    (A B : Matrix D D K) (ha : A.det ≠ 0) (hb : B.det ≠ 0)
    (ban : Finset (Perm D)) (small : ban.card ≤ 5) :
    ∃ r : Perm D, r ∉ ban ∧ Wins (p-1) {a,b}
        (Function.update (Function.update (fun _ => 1) a A) b B)
        (Function.update (fun _ => 1) b r) := by
  have odd : 2 < p := by omega
  have val : p * ((p+1)/2) = 6 := by rw [h]
  refine quadratic_veto odd ab A B ha hb ?_ ban (by rw [val]; omega)
  obtain ⟨f,fa,fb⟩ := Four.pick (by simp [ZMod.card,h]) a b ab
  have v := outside K odd (f 0) (f 1) (f 0) (f 1) (f 2) (f 3)
    (f.injective.ne (by decide)) (f.injective.ne (by decide))
    (f.injective.ne (by decide)) (f.injective.ne (by decide))
    (f.injective.ne (by decide)) (f.injective.ne (by decide)) (f.injective.ne (by decide))
  rw [Four.transport,fa,fb] at v
  have three : (3:K) = 0 := by simpa [h] using CharP.cast_eq_zero K p
  push_cast at v
  linear_combination 4 * three - v


/-- Only two balanced slots are needed for the unordered-pair bound. -/
theorem balanced_pair_scores (h : 2 < p) {a b : D} (ab : a ≠ b)
    {B Y : Matrix D D K} (nb : B.det ≠ 0) (by' : B * Y = 1)
    (balanced : ∀ x, B x a * Y a x + B x b * Y b x = 2)
    (ne : (W a b a b b a : K) ≠ -2 * (M a b a b : K)) :
    p*(p+1) ≤ 2*(univ.filter (fun r : Perm D => placed (couple a b 1 B r) ≠ 0)).card := by
  by_contra! few
  let w := fun r : Perm D => placed (couple a b 1 B r)
  let S := univ.filter fun r => w r ≠ 0
  let L := S.image (fun r => (r a,r b))
  let R := S.image (fun r => (r b,r a))
  have sz : Fintype.card D = p+1 := by simp [ZMod.card]
  have lc : L.card ≤ S.card := card_image_le
  have rc : R.card ≤ S.card := card_image_le
  have uc := card_union_le L R
  change 2*S.card < p*(p+1) at few
  have oc : ((univ : Finset D).offDiag).card = (p+1)*(p+1)-(p+1) := by
    rw [offDiag_card,card_univ,sz]
  have big : (L ∪ R).card < ((univ : Finset D).offDiag).card := by
    rw [oc]
    rw [show (p+1)*(p+1) = p*(p+1)+(p+1) by ring]
    omega
  obtain ⟨⟨x,y⟩,hxy,absent⟩ := exists_mem_notMem_of_card_lt_card big
  have xy : x ≠ y := (mem_offDiag.mp hxy).2.2
  have z := empty_pair h ab ab xy by'
    (blank_two ab ab nb by' (fun r hr e f => absent
      (mem_union_left _ (mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_univ _,hr⟩,by simp [e,f]⟩))))
    (blank_two ab ab nb by' (fun r hr e f => absent
      (mem_union_right _ (mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_univ _,hr⟩,by simp [e,f]⟩))))
  rw [balanced x,add_assoc (2:K),balanced y] at z
  apply ne
  linear_combination z

end PrimeRota.Two
#print axioms PrimeRota.Two.balanced_pair_scores
#print axioms PrimeRota.Two.quadratic_scores
#print axioms PrimeRota.Two.quadratic_veto
#print axioms PrimeRota.Two.four_veto
