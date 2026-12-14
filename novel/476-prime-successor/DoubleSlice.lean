import FlatVeto

/-! Retain both marks in the actual signed sum. The sign-ratio regime,
rather than being an obstruction, forces a stronger cancellation law. -/
namespace PrimeRota.Two
open Finset Matrix Equiv ThreeMarks
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] {K : Type*} [Field K]

/-- Two-mark version of the certified one-mark sum identity. -/
lemma sum_marked_two {a b i j : I} (ab : a ≠ b) (ij : i ≠ j)
    (B Y : Matrix I I K) (by' : B * Y = 1) (x y : I) :
    (∑ r : Perm I with r i = x ∧ r j = y, placed (couple a b 1 B r)) =
      (∏ k, (if k = b then B else 1).det) *
        placed (grid a b i j (proj B Y x) (proj B Y y)) := by
  let U : I → Matrix I I K := fun k => if k = b then B else 1
  let G : Cells I K := fun k l => U k * grid a b i j (proj B Y x) (proj B Y y) k l
  change _ = (∏ k, (U k).det) * _
  rw [← transfer]
  change _ = placed G
  have lock_proj (z : I) : B * proj B Y z = lock B z := by
    ext u v
    have eq : (B * proj B Y z) u v = (B * Y) u z * B z v := by
      simp only [proj,Matrix.mul_apply,of_apply,sum_mul,mul_assoc]
    rw [eq,by']
    by_cases uz : u = z <;> simp [lock,Matrix.one_apply,uz]
  have e : G b i = lock B x := by
    simp [G,U,grid,ab.symm,lock_proj]
  have e' : G b j = lock B y := by
    simp [G,U,grid,ab.symm,ij.symm,lock_proj]
  have part (r : Perm I) (hr : r i = x ∧ r j = y) :
      couple a b 1 B r = freeze {b} G (reset {b} (fun _ => r)) := by
    funext k l
    by_cases ka : k = a
    · subst k; simp [couple,freeze,G,U,ab,grid]
    by_cases kb : k = b
    · subst k
      by_cases li : l = i
      · subst l
        ext u v
        by_cases ux : u = x <;> simp [freeze,couple,reset,e,ab.symm,lock,hr.1,ux]
      by_cases lj : l = j
      · subst l
        ext u v
        by_cases uy : u = y <;> simp [freeze,couple,reset,e',ab.symm,lock,hr.2,uy]
      simp [couple,freeze,reset,G,U,ab.symm,grid,li,lj]
    · simp [couple,freeze,G,U,ka,kb,grid]
  have restr (r : Perm I) (q : Board I) :
      reset ({b} : Finset I) (fun _ => r) = reset {b} q ↔ r = q b := by
    constructor
    · intro h
      simpa [reset] using congrFun h b
    · intro h
      funext k
      by_cases kb : k = b
      · subst k; simp [reset,h]
      · simp [reset,kb]
  simp only [placed]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  calc
    _ = ∑ r : Perm I with r i = x ∧ r j = y, sg K q *
        (if r = q b then ∏ l, (col G q l).det else 0) := by
      refine sum_congr rfl fun r hr => ?_
      rw [part r (mem_filter.mp hr).2,cols]
      simp only [restr]
    _ = _ := by
      rw [← mul_sum]
      by_cases hi : q b i = x
      · by_cases hj : q b j = y
        · simp [hi,hj]
        have z : (col G q j).det = 0 := by
          apply det_eq_zero_of_column_eq_zero b
          intro u
          simp [ThreeMarks.col,e',lock,hj]
        simp [prod_eq_zero (f := fun l => (col G q l).det) (mem_univ j) z]
      · have z : (col G q i).det = 0 := by
          apply det_eq_zero_of_column_eq_zero b
          intro u
          simp [ThreeMarks.col,e,lock,hi]
        simp [prod_eq_zero (f := fun l => (col G q l).det) (mem_univ i) z]

/-- Each occupied one-position fiber contains at least four supported
permutations when every first and second order slice cancels. -/
lemma four_in_fiber (w : Perm I → K)
    (single : ∀ i x, ∑ r : Perm I with r i = x, w r = 0)
    (double : ∀ i j x y, i ≠ j →
      ∑ r : Perm I with r i = x ∧ r j = y, w r = 0)
    (i x : I) (r : Perm I) (hr : r i = x) (wr : w r ≠ 0) :
    4 ≤ ((univ.filter fun s : Perm I => w s ≠ 0).filter fun s => s i = x).card := by
  obtain ⟨s,hs,sr,ws⟩ := Cancellation.exists_second_in_slice w _ (single i x)
    (mem_filter.mpr ⟨mem_univ r,hr⟩) wr
  have hsi := (mem_filter.mp hs).2
  have sep : ∃ j, s j ≠ r j := by
    by_contra! bad
    exact sr (Equiv.ext bad)
  obtain ⟨j,hj⟩ := sep
  have ij : i ≠ j := by
    intro e
    apply hj
    rw [← e,hsi,hr]
  obtain ⟨t,ht,tr,wt⟩ := Cancellation.exists_second_in_slice w _
    (double i j x (r j) ij) (mem_filter.mpr ⟨mem_univ r,hr,rfl⟩) wr
  obtain ⟨u,hu,us,wu⟩ := Cancellation.exists_second_in_slice w _
    (double i j x (s j) ij) (mem_filter.mpr ⟨mem_univ s,hsi,rfl⟩) ws
  have ht' := (mem_filter.mp ht).2
  have hu' := (mem_filter.mp hu).2
  have rs : r ≠ s := sr.symm
  have rt : r ≠ t := tr.symm
  have ru : r ≠ u := by
    intro e
    exact hj (hu'.2.symm.trans (congrArg (fun v : Perm I => v j) e).symm)
  have st : s ≠ t := by
    intro e
    exact hj ((congrArg (fun v : Perm I => v j) e).trans ht'.2)
  have su : s ≠ u := us.symm
  have tu : t ≠ u := by
    intro e
    apply hj
    calc
      s j = u j := hu'.2.symm
      _ = t j := (congrArg (fun v : Perm I => v j) e).symm
      _ = r j := ht'.2
  have incl : ({r,s,t,u} : Finset (Perm I)) ⊆
      (univ.filter fun v : Perm I => w v ≠ 0).filter fun v => v i = x := by
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with e|e|e|e <;> subst v <;> simp [wr,ws,wt,wu,hr,hsi,ht'.1,hu'.1]
  have count := card_le_card incl
  simpa [rs,rt,ru,st,su,tu] using count

/-- A quantitative strengthening of the missing-label lemma. -/
lemma missing_two_from_double (w : Perm I → K)
    (single : ∀ i x, ∑ r : Perm I with r i = x, w r = 0)
    (double : ∀ i j x y, i ≠ j →
      ∑ r : Perm I with r i = x ∧ r j = y, w r = 0)
    (few : (univ.filter fun r : Perm I => w r ≠ 0).card + 4 < 4 * Fintype.card I)
    (i : I) : ∃ x y, x ≠ y ∧
      (∀ r, w r ≠ 0 → r i ≠ x) ∧ (∀ r, w r ≠ 0 → r i ≠ y) := by
  let S := univ.filter fun r : Perm I => w r ≠ 0
  let T := S.image (fun r => r i)
  have four (x : I) (hx : x ∈ T) : 4 ≤ (S.filter fun r => r i = x).card := by
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
    exact four_in_fiber w single double i (r i) r rfl (mem_filter.mp hr).2
  have le : T.card * 4 ≤ S.card := by
    have h := sum_le_sum four
    rw [sum_card_fiberwise_eq_card_filter] at h
    simpa using h.trans (card_filter_le _ _)
  have large : 1 < (univ \ T).card := by
    rw [card_sdiff_of_subset (subset_univ T),card_univ]
    change S.card + 4 < _ at few
    omega
  obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp large
  have miss (z) (hz : z ∈ univ \ T) (r) (hr : w r ≠ 0) : r i ≠ z := by
    rintro rfl
    exact (mem_sdiff.mp hz).2 (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hr⟩))
  exact ⟨x,y,xy,miss x hx,miss y hy⟩

variable {p : ℕ} [hp : Fact p.Prime]
local notation "D" => Option (ZMod p)
variable [CharP K p]

omit hp [CharP K p] in
/-- Sign ratios force the second signed moment to be symmetric. -/
lemma sign_g_symm {B Y : Matrix D D K} (flat : Flat B Y)
    (sign : ∀ x y i j, ratio B Y x y i j = 1 ∨ ratio B Y x y i j = -1)
    (x y i j : D) : g B Y x y i j = g B Y x y j i := by
  have e (r t : D) : g B Y x y r t = 1 - ratio B Y x y r t := by
    simp only [g,wedge,proj,of_apply,ratio]
    rw [show Y r x * B x r = 1 by rw [mul_comm,flat],
      show Y t y * B y t = 1 by rw [mul_comm,flat]]
    ring
  rw [e,e,← reverse_ratio B Y flat sign x y i j]
  unfold ratio
  ring

/-- The exceptional sign regime with small-support coefficient cancels all
two-position slices, including the impossible repeated-label slice. -/
lemma flat_double_slice (h : 2 < p) {a b : D} (ab : a ≠ b)
    {B Y : Matrix D D K} (by' : B * Y = 1) (flat : Flat B Y)
    (coef : (W a b a b b a : K) = -2 * (M a b a b : K))
    (sign : ∀ x y i j, ratio B Y x y i j = 1 ∨ ratio B Y x y i j = -1)
    (i j x y : D) (ij : i ≠ j) :
    ∑ r : Perm D with r i = x ∧ r j = y, placed (couple a b 1 B r) = 0 := by
  by_cases xy : x = y
  · subst y
    apply sum_eq_zero
    intro r hr
    exact (ij (r.injective ((mem_filter.mp hr).2.1.trans (mem_filter.mp hr).2.2.symm))).elim
  rw [sum_marked_two ab ij B Y by' x y]
  have q := two_slots h ab ij xy by'
  dsimp only at q
  rw [coef,flat,flat,flat,flat,sign_g_symm flat sign x y i j] at q
  have z : placed (grid a b i j (proj B Y x) (proj B Y y)) = 0 := by
    apply (mul_eq_zero.mp (show (2:K) *
      placed (grid a b i j (proj B Y x) (proj B Y y)) = 0 by linear_combination q)).resolve_left (odd_ne K h)
  rw [z,mul_zero]

/-- No slot can omit two labels in the exceptional sign-ratio regime. -/
lemma sign_at_most_one_blank (h : 5 ≤ p) {a b : D} (ab : a ≠ b)
    {B Y : Matrix D D K} (nb : B.det ≠ 0) (by' : B * Y = 1) (flat : Flat B Y)
    (coef : (W a b a b b a : K) = -2 * (M a b a b : K))
    (sign : ∀ x y j k : D, ratio B Y x y j k = 1 ∨ ratio B Y x y j k = -1)
    (i l m : D) (lm : l ≠ m)
    (hl : Blank a b B i l) (hm : Blank a b B i m) : False := by
  have odd : 2 < p := by omega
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


/-- In the cancelling sign regime at least four times p second placements
survive. Every occupied fiber contains four scores, and at most one label
can be absent at any position. -/
theorem flat_sign_cancel_scores (h : 5 ≤ p) {a b : D} (ab : a ≠ b)
    {B Y : Matrix D D K} (nb : B.det ≠ 0) (by' : B * Y = 1) (flat : Flat B Y)
    (coef : (W a b a b b a : K) = -2 * (M a b a b : K))
    (sign : ∀ x y j k : D, ratio B Y x y j k = 1 ∨ ratio B Y x y j k = -1) :
    4*p ≤ (univ.filter (fun r : Perm D => placed (couple a b 1 B r) ≠ 0)).card := by
  by_contra! few
  have odd : 2 < p := by omega
  let w := fun r : Perm D => placed (couple a b 1 B r)
  have small : (univ.filter fun r : Perm D => w r ≠ 0).card + 4 < 4 * Fintype.card D := by
    simp only [w,Fintype.card_option,ZMod.card]
    omega
  obtain ⟨l,m,lm,hl,hm⟩ := missing_two_from_double w
    (flat_slice odd ab by' flat) (flat_double_slice odd ab by' flat coef sign) small a
  exact sign_at_most_one_blank h ab nb by' flat coef sign a l m lm hl hm

/-- A flat sign-ratio matrix with the other coefficient realizes every
ordered distinct pair in any two prescribed slots. -/
theorem flat_sign_pair_scores (h : 5 ≤ p) {a b : D} (ab : a ≠ b)
    {B Y : Matrix D D K} (nb : B.det ≠ 0) (by' : B * Y = 1) (flat : Flat B Y)
    (coef : (W a b a b b a : K) ≠ -2 * (M a b a b : K))
    (sign : ∀ x y j k : D, ratio B Y x y j k = 1 ∨ ratio B Y x y j k = -1) :
    (p+1)*p ≤ (univ.filter (fun r : Perm D => placed (couple a b 1 B r) ≠ 0)).card := by
  let S := univ.filter fun r : Perm D => placed (couple a b 1 B r) ≠ 0
  let T := S.image fun r => (r a,r b)
  have odd : 2 < p := by omega
  have sub : (univ : Finset D).offDiag ⊆ T := by
    rintro ⟨x,y⟩ hxy
    have xy : x ≠ y := (mem_offDiag.mp hxy).2.2
    by_contra absent
    have z : placed (grid a b a b (proj B Y x) (proj B Y y)) = 0 := by
      apply blank_two ab ab nb by'
      intro r hr e f
      apply absent
      exact mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_univ _,hr⟩,Prod.ext e f⟩
    have q := two_slots odd ab ab xy by'
    dsimp only at q
    rw [z,flat,flat,flat,flat,sign_g_symm flat sign x y a b] at q
    apply coef
    linear_combination -q
  have cs := (card_le_card sub).trans (show T.card ≤ S.card from card_image_le)
  have sz : Fintype.card D = p+1 := by simp [ZMod.card]
  rw [offDiag_card,card_univ,sz] at cs
  have eq : (p+1)*(p+1) = (p+1)*p+(p+1) := by ring
  rw [eq] at cs
  change (p+1)*p ≤ S.card
  omega

/-- Every flat sign-ratio transition has at least four times p supported
second moves, regardless of the two-slot coefficient. -/
theorem flat_sign_four_scores (h : 5 ≤ p) {a b : D} (ab : a ≠ b)
    {B Y : Matrix D D K} (nb : B.det ≠ 0) (by' : B * Y = 1) (flat : Flat B Y)
    (sign : ∀ x y j k : D, ratio B Y x y j k = 1 ∨ ratio B Y x y j k = -1) :
    4*p ≤ (univ.filter (fun r : Perm D => placed (couple a b 1 B r) ≠ 0)).card := by
  by_cases coef : (W a b a b b a : K) = -2 * (M a b a b : K)
  · exact flat_sign_cancel_scores h ab nb by' flat coef sign
  have q := flat_sign_pair_scores h ab nb by' flat coef sign
  exact (Nat.mul_le_mul_right p (show 4 ≤ p+1 by omega)).trans q

/-- Every flat transition has at least twice the dimension many supported
second placements, without any congruence restriction. -/
theorem flat_twice_scores (h : 5 ≤ p) {a b : D} (ab : a ≠ b)
    {B Y : Matrix D D K} (nb : B.det ≠ 0) (by' : B * Y = 1) (flat : Flat B Y) :
    2*(p+1) ≤ (univ.filter (fun r : Perm D => placed (couple a b 1 B r) ≠ 0)).card := by
  by_contra! few
  obtain ⟨_,sign⟩ := small_flat_support_rigidity h ab nb by' flat few
  have big := flat_sign_four_scores h ab nb by' flat sign
  omega

/-- Every flat transition over characteristic p≥5 tolerates 2p+1 vetoes. -/
theorem no_lookahead_flat_twice_vetoes (h : 5 ≤ p) {a b : D} (ab : a ≠ b)
    (A B : Matrix D D K) (ha : A.det ≠ 0) (hb : B.det ≠ 0)
    (flat : Flat (B*A⁻¹) (B*A⁻¹)⁻¹)
    (ban : Finset (Perm D)) (small : ban.card ≤ 2*p+1) :
    ∃ r : Perm D, r ∉ ban ∧ Wins (p-1) {a,b}
        (Function.update (Function.update (fun _ => 1) a A) b B)
        (Function.update (fun _ => 1) b r) := by
  have ne : (B * A⁻¹).det ≠ 0 := by
    rw [det_mul]
    refine mul_ne_zero hb (right_ne_zero_of_mul (a := A.det) ?_)
    rw [← det_mul,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha),det_one]
    exact one_ne_zero
  have inv := mul_nonsing_inv (B*A⁻¹) (isUnit_iff_ne_zero.mpr ne)
  have count := flat_twice_scores h ab ne inv flat
  obtain ⟨r,hr,avoid⟩ := exists_mem_notMem_of_card_lt_card
    (show ban.card < (univ.filter
      (fun r : Perm D => placed (couple a b 1 (B*A⁻¹) r) ≠ 0)).card by omega)
  have q := transport _ _ ab _ _ _ ha (mem_filter.mp hr).2
  refine ⟨r,avoid,play (p-1) ?_ ?_⟩
  · simp [ab,ZMod.card]
    omega
  · unfold ready
    convert q using 2
    funext i j
    by_cases ia : i = a
    · subst i; simp [couple,ab]
    by_cases ib : i = b
    · subst i; simp [couple,ab.symm]
    simp [couple,ia,ib]

end PrimeRota.Two

#print axioms PrimeRota.Two.sum_marked_two
#print axioms PrimeRota.Two.four_in_fiber
#print axioms PrimeRota.Two.missing_two_from_double
#print axioms PrimeRota.Two.sign_g_symm
#print axioms PrimeRota.Two.flat_double_slice
#print axioms PrimeRota.Two.sign_at_most_one_blank
#print axioms PrimeRota.Two.flat_twice_scores
#print axioms PrimeRota.Two.no_lookahead_flat_twice_vetoes
#print axioms PrimeRota.Two.flat_sign_cancel_scores
#print axioms PrimeRota.Two.flat_sign_pair_scores
#print axioms PrimeRota.Two.flat_sign_four_scores
