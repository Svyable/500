import ManyVeto

/-! Flat transition matrices: a stronger support bound, with a second
improvement unless every cross ratio is a sign. The nonflat case keeps the
existing general bound. -/
namespace PrimeRota.Two
open Finset Matrix Equiv ThreeMarks
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] {K : Type*} [Field K]

lemma missing_one {J : Type} [Fintype J] [DecidableEq J] (f : J → I) (w : J → K)
    (sum : ∀ x, ∑ j with f j = x, w j = 0)
    (few : (univ.filter (fun j => w j ≠ 0)).card < 2 * Fintype.card I) :
    ∃ x, ∀ j, w j ≠ 0 → f j ≠ x := by
  let S := univ.filter fun j => w j ≠ 0
  let T := S.image f
  have double (x : I) (hx : x ∈ T) : 2 ≤ (S.filter fun j => f j = x).card := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    have n := (mem_filter.mp hj).2
    obtain ⟨b,hb,bj,bn⟩ := Cancellation.exists_second_in_slice w _ (sum (f j))
      (mem_filter.mpr ⟨mem_univ j,rfl⟩) n
    exact one_lt_card.mpr ⟨b,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,bn⟩,(mem_filter.mp hb).2⟩,
      j,mem_filter.mpr ⟨hj,rfl⟩,bj⟩
  have le : T.card * 2 ≤ S.card := by
    have h := sum_le_sum double
    rw [sum_card_fiberwise_eq_card_filter] at h
    simpa using h.trans (card_filter_le _ _)
  have large : 0 < (univ \ T).card := by
    rw [card_sdiff_of_subset (subset_univ T),card_univ]
    change S.card < _ at few
    omega
  obtain ⟨x,hx⟩ := card_pos.mp large
  have miss (t) (ht : t ∈ univ \ T) (j) (hj : w j ≠ 0) : f j ≠ t := by
    rintro rfl
    exact (mem_sdiff.mp ht).2 (mem_image_of_mem f (mem_filter.mpr ⟨mem_univ _,hj⟩))
  exact ⟨x,miss x hx⟩


lemma missing_two_inclusive {J : Type} [Fintype J] [DecidableEq J] (f : J → I) (w : J → K)
    (sum : ∀ x, ∑ j with f j = x, w j = 0)
    (few : (univ.filter (fun j => w j ≠ 0)).card + 4 ≤ 2 * Fintype.card I) :
    ∃ x y, x ≠ y ∧ (∀ j, w j ≠ 0 → f j ≠ x) ∧ (∀ j, w j ≠ 0 → f j ≠ y) := by
  let S := univ.filter fun j => w j ≠ 0
  let T := S.image f
  have double (x : I) (hx : x ∈ T) : 2 ≤ (S.filter fun j => f j = x).card := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    have n := (mem_filter.mp hj).2
    obtain ⟨b,hb,bj,bn⟩ := Cancellation.exists_second_in_slice w _ (sum (f j))
      (mem_filter.mpr ⟨mem_univ j,rfl⟩) n
    exact one_lt_card.mpr ⟨b,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,bn⟩,(mem_filter.mp hb).2⟩,
      j,mem_filter.mpr ⟨hj,rfl⟩,bj⟩
  have le : T.card * 2 ≤ S.card := by
    have h := sum_le_sum double
    rw [sum_card_fiberwise_eq_card_filter] at h
    simpa using h.trans (card_filter_le _ _)
  have large : 1 < (univ \ T).card := by
    rw [card_sdiff_of_subset (subset_univ T),card_univ]
    change S.card + 4 ≤ _ at few
    omega
  obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp large
  have miss (t) (ht : t ∈ univ \ T) (j) (hj : w j ≠ 0) : f j ≠ t := by
    rintro rfl
    exact (mem_sdiff.mp ht).2 (mem_image_of_mem f (mem_filter.mpr ⟨mem_univ _,hj⟩))
  exact ⟨x,y,xy,miss x hx,miss y hy⟩


variable {p : ℕ} [hp : Fact p.Prime]
local notation "D" => Option (ZMod p)
variable [CharP K p]

omit [CharP K p] in
lemma flat_slice (h : 2 < p) {a b : D} (ab : a ≠ b)
    {B Y : Matrix D D K} (by' : B * Y = 1) (flat : Flat B Y)
    (i x : D) : ∑ r : Perm D with r i = x, placed (couple a b 1 B r) = 0 := by
  obtain ⟨j,ji⟩ := exists_ne i
  rw [sum_marked ab B Y by' i j x, one_mark h _ _ _ _ ab ji.symm _ _ by',flat]
  simp

/-- Below twice the dimension, every label has a blank slot and some
unordered pair of distinct labels is absent at two prescribed slots. -/
theorem small_flat_support_rigidity (h : 5 ≤ p) {a b : D} (ab : a ≠ b)
    {B Y : Matrix D D K} (nb : B.det ≠ 0) (by' : B * Y = 1) (flat : Flat B Y)
    (few : (univ.filter (fun r : Perm D => placed (couple a b 1 B r) ≠ 0)).card < 2*(p+1)) :
    (W a b a b b a : K) = -2 * (M a b a b : K) ∧
      ∀ x y j k : D, ratio B Y x y j k = 1 ∨ ratio B Y x y j k = -1 := by
  let w := fun r : Perm D => placed (couple a b 1 B r)
  let S := univ.filter fun r => w r ≠ 0
  let L := S.image (fun r => (r a,r b))
  let R := S.image (fun r => (r b,r a))
  have sz : Fintype.card D = p+1 := by simp [ZMod.card]
  have lc : L.card ≤ S.card := card_image_le
  have rc : R.card ≤ S.card := card_image_le
  have uc := card_union_le L R
  change S.card < 2*(p+1) at few
  have oc : ((univ : Finset D).offDiag).card = (p+1)*(p+1)-(p+1) := by
    rw [offDiag_card,card_univ,sz]
  have big : (L ∪ R).card < ((univ : Finset D).offDiag).card := by
    rw [oc]
    have mul := Nat.mul_le_mul_left (p+1) (show 5 ≤ p+1 by omega)
    have eq : (p+1)*(p+1)-(p+1)+(p+1) = (p+1)*(p+1) := by
      apply Nat.sub_add_cancel
      nlinarith only [mul]
    omega
  obtain ⟨⟨x,y⟩,hxy,absent⟩ := exists_mem_notMem_of_card_lt_card big
  have xy : x ≠ y := (mem_offDiag.mp hxy).2.2
  have odd : 2 < p := by omega
  have z := empty_pair odd ab ab xy by'
    (blank_two ab ab nb by' (fun r hr e f => absent
      (mem_union_left _ (mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_univ _,hr⟩,by simp [e,f]⟩))))
    (blank_two ab ab nb by' (fun r hr e f => absent
      (mem_union_right _ (mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_univ _,hr⟩,by simp [e,f]⟩))))
  rw [flat,flat,flat,flat] at z
  have coef : (W a b a b b a : K) = -2 * (M a b a b : K) := by
    linear_combination z
  have lt : S.card < 2*Fintype.card D := by rwa [sz]
  have miss (x : D) : ∃ i, Blank a b B i x := by
    have inv (i : D) : ∑ r : Perm D with r.symm x = i, w r = 0 := by
      have eq (r : Perm D) : r.symm x = i ↔ r i = x := r.symm_apply_eq.trans eq_comm
      simp only [eq]
      exact flat_slice odd ab by' flat i x
    obtain ⟨i,f⟩ := missing_one (fun r : Perm D => r.symm x) w inv lt
    exact ⟨i,fun r hr e => f r hr (r.symm_apply_eq.mpr e.symm)⟩
  exact ⟨coef,sign_of_blank odd ab nb by' flat coef miss⟩

/-- If a flat transition has a cross ratio other than a sign, at least
twice the dimension many second placements have nonzero completion score. -/
theorem flat_nonsign_scores (h : 5 ≤ p) {a b : D} (ab : a ≠ b)
    {B Y : Matrix D D K} (nb : B.det ≠ 0) (by' : B * Y = 1) (flat : Flat B Y)
    (nonSign : ∃ x y j k : D, ratio B Y x y j k ≠ 1 ∧ ratio B Y x y j k ≠ -1) :
    2*(p+1) ≤ (univ.filter (fun r : Perm D => placed (couple a b 1 B r) ≠ 0)).card := by
  by_contra! few
  obtain ⟨x,y,j,k,h1,h2⟩ := nonSign
  exact ((small_flat_support_rigidity h ab nb by' flat few).2 x y j k).elim h1 h2

/-- Inclusive boundary: every flat transition in dimension p+1, p≥5,
has at least 2(p+1)−3 nonzero second-round scores. -/
theorem flat_many_scores (h : 5 ≤ p) {a b : D} (ab : a ≠ b)
    {B Y : Matrix D D K} (nb : B.det ≠ 0) (by' : B * Y = 1) (flat : Flat B Y) :
    2*(p+1) ≤ (univ.filter (fun r : Perm D => placed (couple a b 1 B r) ≠ 0)).card + 3 := by
  by_contra! few
  let w := fun r : Perm D => placed (couple a b 1 B r)
  let S := univ.filter fun r => w r ≠ 0
  change S.card + 3 < 2*(p+1) at few
  have odd : 2 < p := by omega
  have slice (i x : D) : ∑ r : Perm D with r i = x, w r = 0 :=
    flat_slice odd ab by' flat i x
  have lt : S.card + 4 ≤ 2*Fintype.card D := by simp [ZMod.card]; omega
  obtain ⟨coef,sign⟩ := small_flat_support_rigidity h ab nb by' flat (by
    change S.card < 2*(p+1)
    omega)
  let i := a
  obtain ⟨l,m,lm,hl,hm⟩ := missing_two_inclusive (fun r : Perm D => r i) w (slice i) lt
  have sz : (univ : Finset D).card = p+1 := by simp [ZMod.card]
  obtain ⟨n,_,hn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({l,m} : Finset D).card < (univ : Finset D).card by rw [sz]; simp [lm]; omega)
  have ln : l ≠ n := fun e => hn (by simp [e])
  have mn : m ≠ n := fun e => hn (by simp [e])
  have size : (Fintype.card D : K) = 1 := by simp [ZMod.card]
  have ne : (1:K) ≠ -1 := by have := odd_ne K odd; grind
  obtain ⟨j,q,r⟩ := occurs B Y flat sign by' size l m n i lm ln mn 1 (-1)
    (.inl rfl) (.inr rfl)
  obtain ⟨k,s,t⟩ := occurs B Y flat sign by' size l m n i lm ln mn (-1) 1
    (.inr rfl) (.inl rfl)
  have ij : i ≠ j := fun e => ne ((unit_ratio _ _ flat l n i).symm.trans (by rwa [← e] at r))
  have ik : i ≠ k := fun e => ne ((unit_ratio _ _ flat l m i).symm.trans (by rwa [← e] at s))
  have jk : j ≠ k := fun e => ne (q.symm.trans (by rwa [← e] at s))
  have five : 5 ≤ p := h
  obtain ⟨x,y,z,x0,y0,z0,xy,xz,yz⟩ := fresh3 five i j k ij ik jk
  have zero := two_blanks five ab ij ik jk x0 y0 z0 xy xz yz B Y nb by' flat sign
    l m n lm ln mn hl hm q r s t
  have v := outside K odd a b i j k x ab ij ik.symm jk.symm x0.1 x0.2.1 x0.2.2
  rw [zero,uniform_W odd ab ij,uniform_M odd ab ij,coef] at v
  have two := odd_ne K odd
  apply mul_ne_zero (mul_ne_zero two two) (M_ne K odd a b a b ab ab)
  linear_combination v


end PrimeRota.Two

#print axioms PrimeRota.Two.missing_one
#print axioms PrimeRota.Two.missing_two_inclusive
#print axioms PrimeRota.Two.flat_slice
#print axioms PrimeRota.Two.small_flat_support_rigidity
#print axioms PrimeRota.Two.flat_nonsign_scores
#print axioms PrimeRota.Two.flat_many_scores
