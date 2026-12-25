import Sharper

/-!
Exact antidiagonal-strip positive difference count and the sharper recurrence.
ProofCouncil arXiv:2607.09474v1 Lemma A.5 already gives the same upper count;
we prove equality by an explicit reverse reconstruction of every allowed
axis/interior point. The construction itself and suspension estimate are theirs.
-/
open Finset
namespace Erdos539Upper

def stripTri (W : ℕ) : Finset (ℕ × ℕ) :=
  ((range (W-1)).offDiag).filter (fun p => p.1 < p.2)

theorem mem_stripTri {W : ℕ} {p : ℕ × ℕ} :
    p ∈ stripTri W ↔ p.1 < p.2 ∧ p.2 < W-1 := by
  simp only [stripTri, mem_filter, mem_offDiag, mem_range]
  omega

theorem stripTri_double_card (W : ℕ) (hW : 2 ≤ W) :
    2 * (stripTri W).card = (W-1)*(W-2) := by
  let S := (range (W-1)).offDiag
  let T := S.filter (fun p => ¬ p.1 < p.2)
  have hswap : (stripTri W).card = T.card := by
    refine Finset.card_bij'
      (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · intro p hp
      rw [mem_stripTri] at hp
      simp only [T, S, mem_filter, mem_offDiag, mem_range, Prod.fst_swap, Prod.snd_swap]
      omega
    · intro p hp
      simp only [T, S, mem_filter, mem_offDiag, mem_range] at hp
      rw [mem_stripTri]
      simp only [Prod.fst_swap, Prod.snd_swap]
      omega
    · intro p hp
      cases p
      rfl
    · intro p hp
      cases p
      rfl
  have hsum := Finset.card_filter_add_card_filter_not (s := S) (fun p => p.1 < p.2)
  change (stripTri W).card + T.card = S.card at hsum
  have hc : S.card = (W-1)*(W-1)-(W-1) := by simp [S, Finset.offDiag_card]
  calc
    2*(stripTri W).card = S.card := by omega
    _ = (W-1)*(W-1)-(W-1) := hc
    _ = (W-1)*((W-1)-1) := by
      conv_rhs => rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    _ = (W-1)*(W-2) := by congr 1

private lemma strip_xaxis (W : ℕ) (hW : 2 ≤ W) (a : ℤ)
    (ha : 0 ≤ a) (haW : a ≤ (W:ℤ)^2) :
    pt2 a 0 ∈ posDiff (baseSet W) := by
  have hW' : (2:ℤ) ≤ W := by exact_mod_cast hW
  let x := pt2 a ((W:ℤ)^2-a)
  let y := pt2 0 ((W:ℤ)^2)
  have hx : x ∈ baseSet W := by
    rw [mem_baseSet]
    simp only [x, pt2_zero, pt2_one]
    exact ⟨ha,haW,by linarith,by linarith,by linarith,by linarith⟩
  have hy : y ∈ baseSet W := by
    rw [mem_baseSet]
    simp only [y, pt2_zero, pt2_one]
    exact ⟨by norm_num,sq_nonneg _,sq_nonneg _,le_refl _,by linarith,by linarith⟩
  rw [mem_posDiff]
  refine ⟨x,hx,y,hy,?_⟩
  funext i
  fin_cases i
  · change max (a-0) 0 = a
    simpa using max_eq_left ha
  · change max (((W:ℤ)^2-a)-(W:ℤ)^2) 0 = 0
    exact max_eq_right (by linarith)

private lemma strip_yaxis (W : ℕ) (hW : 2 ≤ W) (b : ℤ)
    (hb : 0 ≤ b) (hbW : b ≤ (W:ℤ)^2) :
    pt2 0 b ∈ posDiff (baseSet W) := by
  have hW' : (2:ℤ) ≤ W := by exact_mod_cast hW
  let x := pt2 ((W:ℤ)^2-b) b
  let y := pt2 ((W:ℤ)^2) 0
  have hx : x ∈ baseSet W := by
    rw [mem_baseSet]
    simp only [x, pt2_zero, pt2_one]
    exact ⟨by linarith,by linarith,hb,hbW,by linarith,by linarith⟩
  have hy : y ∈ baseSet W := by
    rw [mem_baseSet]
    simp only [y, pt2_zero, pt2_one]
    exact ⟨sq_nonneg _,le_refl _,by norm_num,sq_nonneg _,by linarith,by linarith⟩
  rw [mem_posDiff]
  refine ⟨x,hx,y,hy,?_⟩
  funext i
  fin_cases i
  · change max (((W:ℤ)^2-b)-(W:ℤ)^2) 0 = 0
    exact max_eq_right (by linarith)
  · change max (b-0) 0 = b
    simpa using max_eq_left hb

private lemma strip_corner (W : ℕ) (hW : 2 ≤ W) (a b : ℤ)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b ≤ (W:ℤ)-1) :
    pt2 a b ∈ posDiff (baseSet W) := by
  have hW' : (2:ℤ) ≤ W := by exact_mod_cast hW
  have hWsq : (W:ℤ)-1 ≤ (W:ℤ)^2 := by nlinarith [sq_nonneg ((W:ℤ)-1)]
  let x := pt2 (a+b) ((W:ℤ)^2)
  let y := pt2 b ((W:ℤ)^2-b)
  have hx : x ∈ baseSet W := by
    rw [mem_baseSet]
    simp only [x, pt2_zero, pt2_one]
    exact ⟨by linarith,by linarith,sq_nonneg _,le_refl _,by linarith,by linarith⟩
  have hy : y ∈ baseSet W := by
    rw [mem_baseSet]
    simp only [y, pt2_zero, pt2_one]
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩
  rw [mem_posDiff]
  refine ⟨x,hx,y,hy,?_⟩
  funext i
  fin_cases i
  · change max (a+b-b) 0 = a
    rw [add_sub_cancel_right]
    exact max_eq_left ha.le
  · change max ((W:ℤ)^2-((W:ℤ)^2-b)) 0 = b
    rw [show (W:ℤ)^2-((W:ℤ)^2-b)=b by ring]
    exact max_eq_left hb.le

/-- Exact doubled count, avoiding natural-number division:
two axes and the positive triangle of coordinate sum < W. -/
theorem base_pos_exact_double (W : ℕ) (hW : 2 ≤ W) :
    2 * (posDiff (baseSet W)).card =
      2*(2*W^2+1)+(W-1)*(W-2) := by
  let A₁ := (Finset.Icc 0 ((W : ℤ) ^ 2)).image (fun a => pt2 a 0)
  let A₂ := (Finset.Icc 1 ((W : ℤ) ^ 2)).image (fun b => pt2 0 b)
  let A₃ := (stripTri W).image (fun p => pt2 ((p.1:ℤ)+1) ((p.2:ℤ)-p.1))
  have hW' : (2:ℤ) ≤ W := by exact_mod_cast hW
  have hsub : posDiff (baseSet W) ⊆ A₁ ∪ A₂ ∪ A₃ := by
    intro u hu
    rw [mem_posDiff] at hu
    obtain ⟨x, hx, y, hy, rfl⟩ := hu
    rw [mem_baseSet] at hx hy
    obtain ⟨hx1, hx2, hx3, hx4, hx5, hx6⟩ := hx
    obtain ⟨hy1, hy2, hy3, hy4, hy5, hy6⟩ := hy
    set a := max (x 0 - y 0) 0 with ha
    set b := max (x 1 - y 1) 0 with hb
    have hpoint : (fun i => max (x i - y i) 0) = pt2 a b := eq_pt2 _
    rw [hpoint]
    by_cases hb0 : b = 0
    · apply Finset.mem_union_left
      apply Finset.mem_union_left
      rw [hb0]
      refine Finset.mem_image.mpr ⟨a, Finset.mem_Icc.mpr ⟨le_max_right _ _, ?_⟩, rfl⟩
      exact max_le (by linarith) (by positivity)
    · by_cases ha0 : a = 0
      · apply Finset.mem_union_left
        apply Finset.mem_union_right
        rw [ha0]
        have hbpos : 0 < b := lt_of_le_of_ne (le_max_right _ _) (Ne.symm hb0)
        refine Finset.mem_image.mpr ⟨b, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, rfl⟩
        exact max_le (by linarith) (by positivity)
      · apply Finset.mem_union_right
        have ha_pos : 0 < a := lt_of_le_of_ne (le_max_right _ _) (Ne.symm ha0)
        have hb_pos : 0 < b := lt_of_le_of_ne (le_max_right _ _) (Ne.symm hb0)
        have ha_eq : a = x 0 - y 0 := max_eq_left (by
          by_contra hcon
          have hle : x 0 - y 0 ≤ 0 := (lt_of_not_ge hcon).le
          rw [ha, max_eq_right hle] at ha_pos
          exact lt_irrefl 0 ha_pos)
        have hb_eq : b = x 1 - y 1 := max_eq_left (by
          by_contra hcon
          have hle : x 1 - y 1 ≤ 0 := (lt_of_not_ge hcon).le
          rw [hb, max_eq_right hle] at hb_pos
          exact lt_irrefl 0 hb_pos)
        have hsum : a + b ≤ (W : ℤ) - 1 := by rw [ha_eq, hb_eq]; linarith
        let j := (a-1).toNat
        let k := (a+b-1).toNat
        have hj : (j:ℤ)=a-1 := Int.toNat_of_nonneg (by omega)
        have hk : (k:ℤ)=a+b-1 := Int.toNat_of_nonneg (by omega)
        refine Finset.mem_image.mpr ⟨⟨j,k⟩, ?_, ?_⟩
        · rw [mem_stripTri]
          omega
        · change pt2 ((j:ℤ)+1) ((k:ℤ)-j) = pt2 a b
          rw [hj,hk]
          congr 1 <;> ring
  have hback : A₁ ∪ A₂ ∪ A₃ ⊆ posDiff (baseSet W) := by
    intro u hu
    rcases Finset.mem_union.mp hu with h | h
    · rcases Finset.mem_union.mp h with h | h
      · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
        obtain ⟨ha0,haW⟩ := Finset.mem_Icc.mp ha
        exact strip_xaxis W hW a ha0 haW
      · obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp h
        obtain ⟨hb1,hbW⟩ := Finset.mem_Icc.mp hb
        exact strip_yaxis W hW b (by omega) hbW
    · obtain ⟨⟨j,k⟩,hp,rfl⟩ := Finset.mem_image.mp h
      rw [mem_stripTri] at hp
      exact strip_corner W hW _ _ (by omega) (by omega) (by omega)
  have hd12 : Disjoint A₁ A₂ := by
    apply Finset.disjoint_left.mpr
    intro u h1 h2
    obtain ⟨a,ha,he1⟩ := Finset.mem_image.mp h1
    obtain ⟨b,hb,he2⟩ := Finset.mem_image.mp h2
    have hz := congrFun (he1.trans he2.symm) 1
    simp only [pt2_one] at hz
    have hb1 := (Finset.mem_Icc.mp hb).1
    omega
  have hd3 : Disjoint (A₁ ∪ A₂) A₃ := by
    apply Finset.disjoint_left.mpr
    intro u h12 h3
    obtain ⟨⟨j,k⟩,hp,he3⟩ := Finset.mem_image.mp h3
    rw [mem_stripTri] at hp
    rcases Finset.mem_union.mp h12 with h1 | h2
    · obtain ⟨a,ha,he1⟩ := Finset.mem_image.mp h1
      have hz := congrFun (he1.trans he3.symm) 1
      simp only [pt2_one] at hz
      omega
    · obtain ⟨b,hb,he2⟩ := Finset.mem_image.mp h2
      have hz := congrFun (he2.trans he3.symm) 0
      simp only [pt2_zero] at hz
      omega
  have hc1 : A₁.card = W^2+1 := by
    dsimp [A₁]
    rw [Finset.card_image_of_injective]
    · rw [Int.card_Icc]
      have h : ((W:ℤ)^2+1-0) = ((W^2+1:ℕ):ℤ) := by push_cast; ring
      rw [h, Int.toNat_natCast]
    · intro a b h
      simpa using congrFun h 0
  have hc2 : A₂.card = W^2 := by
    dsimp [A₂]
    rw [Finset.card_image_of_injective]
    · rw [Int.card_Icc]
      have h : ((W:ℤ)^2+1-1) = ((W^2:ℕ):ℤ) := by push_cast; ring
      rw [h, Int.toNat_natCast]
    · intro a b h
      simpa using congrFun h 1
  have hc3 : A₃.card = (stripTri W).card := by
    dsimp [A₃]
    rw [Finset.card_image_of_injective]
    intro p q h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [pt2_zero,pt2_one] at h0 h1
    apply Prod.ext <;> omega
  rw [Finset.Subset.antisymm hsub hback, Finset.card_union_of_disjoint hd3,
    Finset.card_union_of_disjoint hd12,hc1,hc2,hc3]
  have hc := stripTri_double_card W hW
  omega

lemma base_pos_five_halves (W : ℕ) (hW : 2 ≤ W) :
    ((posDiff (gadget 0 W)).card : ℝ) ≤ (5/2)*(W:ℝ)^2 := by
  rw [gadget_zero]
  have h := base_pos_exact_double W hW
  have hR := congrArg (fun x : ℕ => (x:ℝ)) h
  push_cast [Nat.cast_sub (by omega : 1 ≤ W), Nat.cast_sub hW] at hR
  have hW' : (2:ℝ) ≤ W := by exact_mod_cast hW
  have he : 2 * ((posDiff (baseSet W)).card : ℝ) =
      5 * (W:ℝ)^2 - 3 * W + 4 := hR.trans (by ring)
  have h3 : 5*(W:ℝ)^2-3*W+4 ≤ 5*(W:ℝ)^2 := by
    calc
      _ = 5*(W:ℝ)^2+(4-3*W) := by ring
      _ ≤ 5*(W:ℝ)^2+0 := add_le_add (le_refl _) (by linarith)
      _ = _ := add_zero _
  calc
    _ = (2*((posDiff (baseSet W)).card:ℝ))/2 :=
      (mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)).symm
    _ ≤ (5*(W:ℝ)^2)/2 := div_le_div_of_nonneg_right (he.trans_le h3) (by norm_num)
    _ = _ := by ring

theorem gadget_size99999 (s W : ℕ) (hW : 100000 ≤ W) :
    (99999 / 100000 : ℝ) ^ (2 ^ s) * (W : ℝ) ^ (4 * 2 ^ s - 1) ≤ (gadget s W).card := by
  have hW1 : 1 ≤ W := by omega
  induction s with
  | zero =>
      rw [gadget_zero]
      have hW' : (100000 : ℝ) ≤ W := by exact_mod_cast hW
      have h := baseSet_card_ge W hW1
      have hcast : (W : ℝ) * ((W : ℝ) ^ 2 + 1 - W) ≤ (baseSet W).card := by
        have hle : W ≤ W ^ 2 + 1 := by nlinarith [hW1]
        have := (Nat.cast_le (α := ℝ)).mpr h
        push_cast [Nat.cast_sub hle] at this
        convert this using 2
      norm_num
      refine le_trans ?_ hcast
      nlinarith [mul_nonneg (sq_nonneg (W : ℝ))
        (show (0 : ℝ) ≤ (W : ℝ) / 100000 - 1 by linarith)]
  | succ s ih =>
      set M := Classical.choose (exists_separation (gadget s W)) with hMdef
      set t := 2 ^ s with htdef
      have ht : 1 ≤ t := Nat.one_le_two_pow
      have hexp1 : 4 * 2 ^ (s + 1) - 1 = 1 + 2 * (4 * t - 1) := by
        rw [pow_succ]; omega
      have hpowW1 : (W : ℝ) ^ (4 * 2 ^ (s + 1) - 1) = W * ((W : ℝ) ^ (4 * t - 1)) ^ 2 := by
        rw [hexp1, pow_add, pow_mul]
        ring
      have hpow99999 : (99999 / 100000 : ℝ) ^ (2 ^ (s + 1)) = ((99999 / 100000) ^ t) ^ 2 := by
        rw [pow_succ, ← pow_mul]
      have hcard_nat : (gadget (s + 1) W).card =
          W * (gadget s W).card * (gadget s W).card := by
        rw [gadget_succ]
        exact suspSet_card W M _
      rw [hcard_nat]
      have hcard : ((W * (gadget s W).card * (gadget s W).card : ℕ) : ℝ) =
          W * ((gadget s W).card : ℝ) ^ 2 := by push_cast; ring
      rw [hcard, hpowW1, hpow99999]
      have hm' : (99999 / 100000 : ℝ) ^ t * (W : ℝ) ^ (4 * t - 1) ≤ (gadget s W).card := ih
      calc ((99999 / 100000) ^ t) ^ 2 * (W * ((W : ℝ) ^ (4 * t - 1)) ^ 2)
          = W * ((99999 / 100000 : ℝ) ^ t * (W : ℝ) ^ (4 * t - 1)) ^ 2 := by ring
        _ ≤ W * ((gadget s W).card : ℝ) ^ 2 := by gcongr



/-- A positive-coefficient update, with the ordinary coefficient retained
from the already-certified separate bound. -/
lemma gadget_pos_budget_step (s W : ℕ) (hW2 : 2 ≤ W) (C : ℝ) (hC : 0 ≤ C)
    (hprev : ((posDiff (gadget s W)).card : ℝ) ≤
      C * (W:ℝ)^(2*2^s)) :
    ((posDiff (gadget (s+1) W)).card : ℝ) ≤
      (C^2+(8:ℝ)^(2^s))*(W:ℝ)^(2*2^(s+1)) := by
  have hW1 : 1 ≤ W := by omega
  set M := Classical.choose (exists_separation (gadget s W)) with hMdef
  have hM := Classical.choose_spec (exists_separation (gadget s W))
  set t := 2 ^ s with htdef
  have ht : 1 ≤ t := Nat.one_le_two_pow
  have hW' : (1 : ℝ) ≤ W := by exact_mod_cast hW1
  have hnat : (posDiff (gadget (s + 1) W)).card ≤
      (posDiff (gadget s W)).card * (posDiff (gadget s W)).card +
        2 * (W - 1) * (diffSet (gadget s W)).card := by
    rw [gadget_succ]
    exact suspSet_posDiff_card_le hM
  have hcast : ((posDiff (gadget (s + 1) W)).card : ℝ) ≤
      ((posDiff (gadget s W)).card : ℝ) ^ 2 +
        2 * ((W : ℝ) - 1) * (diffSet (gadget s W)).card := by
    have := (Nat.cast_le (α := ℝ)).mpr hnat
    push_cast at this
    have hWsub : ((W - 1 : ℕ) : ℝ) = (W : ℝ) - 1 := by
      rw [Nat.cast_sub hW1]; simp
    rw [hWsub] at this
    convert this using 1; ring
  have hWpow2 : (W : ℝ) ^ (2 * 2 ^ (s + 1)) = ((W : ℝ) ^ (2 * t)) ^ 2 := by
    rw [pow_succ, show 2 * (2^s * 2) = (2 * t) * 2 by rw [htdef]; ring, pow_mul]
  have hr' : ((diffSet (gadget s W)).card : ℝ) ≤
      (1 / 2) * 8 ^ t * (W : ℝ) ^ (4 * t - 1) := (gadget_bounds_tight s W hW2).2.2
  have hWpow : (W : ℝ) ^ (4 * t - 1) * (W - 1) ≤ ((W : ℝ) ^ (2 * t)) ^ 2 := by
    have he : ((W : ℝ) ^ (2 * t)) ^ 2 = (W : ℝ) ^ (4 * t - 1) * W := by
      rw [← pow_mul, show 2 * t * 2 = (4 * t - 1) + 1 by omega, pow_succ]
    rw [he]
    have hnn : (0 : ℝ) ≤ (W : ℝ) ^ (4 * t - 1) := by positivity
    nlinarith [hnn, hW']
  have hcross : 2 * ((W : ℝ) - 1) * (diffSet (gadget s W)).card ≤
      (8 : ℝ)^t * ((W : ℝ)^(2*t))^2 := by
    calc
      _ ≤ 2 * ((W : ℝ) - 1) * ((1 / 2) * 8 ^ t * (W : ℝ) ^ (4 * t - 1)) :=
        mul_le_mul_of_nonneg_left hr' (by linarith)
      _ = (8 : ℝ)^t * ((W : ℝ)^(4*t-1) * (W-1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hWpow (by positivity)

  have hq' : ((posDiff (gadget s W)).card : ℝ) ≤ C*(W:ℝ)^(2*t) := hprev
  have hsq : ((posDiff (gadget s W)).card : ℝ)^2 ≤
      (C*(W:ℝ)^(2*t))^2 := sq_le_sq' (by
        have hnn : 0 ≤ C*(W:ℝ)^(2*t) := by positivity
        have hnn' : 0 ≤ ((posDiff (gadget s W)).card : ℝ) := by positivity
        linarith) hq'
  rw [hWpow2]
  calc
    _ ≤ ((posDiff (gadget s W)).card : ℝ)^2 +
        2*((W:ℝ)-1)*(diffSet (gadget s W)).card := hcast
    _ ≤ (C*(W:ℝ)^(2*t))^2+8^t*((W:ℝ)^(2*t))^2 := add_le_add hsq hcross
    _ = _ := by ring

noncomputable def posRec : ℕ → ℝ
  | 0 => 5/2
  | s+1 => (posRec s)^2 + 8^(2^s)

lemma posRec_nonneg (s : ℕ) : 0 ≤ posRec s := by
  cases s <;> simp [posRec] <;> positivity

lemma gadget_pos_rec (s W : ℕ) (hW : 2 ≤ W) :
    ((posDiff (gadget s W)).card : ℝ) ≤ (posRec s)*(W:ℝ)^(2*2^s) := by
  induction s with
  | zero =>
      simpa [posRec] using base_pos_five_halves W hW
  | succ s ih =>
      rw [posRec]
      exact gadget_pos_budget_step s W hW (posRec s) (posRec_nonneg s) ih

lemma tail_slack {t : ℕ} (ht : 16 ≤ t) :
    (8:ℝ)^t ≤ ((999/1000:ℝ)-(999/1000)^2)*(((163/40:ℝ)^t)^2) := by
  have hp : ((163/40:ℝ)^t)^2 = ((163/40:ℝ)^2)^t := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
  rw [hp, ← Nat.sub_add_cancel ht, pow_add, pow_add]
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8)
    (by norm_num : (8:ℝ) ≤ (163/40)^2) (t-16)
  have h16 : (8:ℝ)^16 ≤ ((999/1000:ℝ)-(999/1000)^2)*((163/40:ℝ)^2)^16 := by norm_num
  calc
    _ ≤ ((163/40:ℝ)^2)^(t-16) *
        (((999/1000:ℝ)-(999/1000)^2)*((163/40:ℝ)^2)^16) :=
      mul_le_mul h h16 (by positivity) (by positivity)
    _ = _ := by ring

lemma posRec_tail (s : ℕ) (hs : 4 ≤ s) :
    posRec s ≤ (999/1000)*(163/40:ℝ)^(2^s) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hs
  induction k with
  | zero =>
      norm_num [posRec]
  | succ k ih =>
      change posRec (4+k+1) ≤ (999/1000)*(163/40:ℝ)^(2^(4+k+1))
      rw [posRec]
      have he : (163/40:ℝ)^(2^(4+k+1)) = ((163/40:ℝ)^(2^(4+k)))^2 := by
        rw [pow_succ, pow_mul]
      rw [he]
      have ih' := ih (by omega : 4 ≤ 4+k)
      set t := 2^(4+k)
      have ht : 16 ≤ t := by
        change 16 ≤ 2^(4+k)
        rw [pow_add]
        have h : 1 ≤ 2^k := Nat.one_le_two_pow
        norm_num
        omega
      have hs' : 0 ≤ posRec (4+k) := posRec_nonneg _
      have hnn : (0:ℝ) ≤ (999/1000)*(163/40:ℝ)^t := by positivity
      have hsq := sq_le_sq' ((neg_nonpos.mpr hnn).trans hs') ih'
      have hslack := tail_slack ht
      nlinarith only [hsq,hslack]

theorem gadget_pos_163_40 (s W : ℕ) (hs : 4 ≤ s) (hW : 2 ≤ W) :
    ((posDiff (gadget s W)).card : ℝ) ≤
      (999/1000)*(163/40:ℝ)^(2^s)*(W:ℝ)^(2*2^s) :=
  (gadget_pos_rec s W hW).trans (mul_le_mul_of_nonneg_right (posRec_tail s hs) (by positivity))

theorem scalar_8895 {L t u : ℝ} (hu2 : u ^ 2 = L)
    (h1 : 593 / 250 * t ≤ u) (h2 : u < 593 / 125 * t) (ht : 1024 ≤ t) :
    4391 / 3125 * t + 2 * t * ((L + t / 50000) / (4 * t - 1))
      ≤ L / 2 + 1779 / 2000 * u := by
  have hden : (0 : ℝ) < 4 * t - 1 := by linarith
  have key : (4391 / 3125 * t - (L / 2 + 1779 / 2000 * u)) * (4 * t - 1)
      + 2 * t * (L + t / 50000) ≤ 0 := by
    nlinarith only [mul_nonneg (show (0 : ℝ) ≤ u - 593/250*t by linarith)
        (show (0 : ℝ) ≤ 593/125*t - u by linarith),
      mul_nonneg (show (0:ℝ) ≤ t-1024 by linarith) (show (0:ℝ) ≤ t by linarith),
      hu2, h2, ht]
  have heq : 4391 / 3125 * t + 2 * t * ((L + t / 50000) / (4 * t - 1)) - (L / 2 + 1779 / 2000 * u)
      = ((4391 / 3125 * t - (L / 2 + 1779 / 2000 * u)) * (4 * t - 1) + 2 * t * (L + t / 50000))
        / (4 * t - 1) := by
    have hdne : (4 * t - 1 : ℝ) ≠ 0 := ne_of_gt hden
    rw [eq_div_iff hdne, sub_mul, add_mul,
      mul_assoc (2 * t) ((L + t / 50000) / (4 * t - 1)) (4 * t - 1),
      div_mul_cancel₀ _ hdne]
    ring
  have hnonpos := div_nonpos_of_nonpos_of_nonneg key hden.le
  linarith [heq ▸ hnonpos]

theorem exp_add_one_le_exp_add_hundred_thousandth {x : ℝ} (hx : 20 ≤ x) :
    Real.exp x + 1 ≤ Real.exp (x + 1 / 100000) := by
  have h1 : (100000 : ℝ) ≤ Real.exp x := by
    have h2 : Real.exp 20 ≤ Real.exp x := Real.exp_le_exp.mpr hx
    have h3 : (1048576 : ℝ) ≤ Real.exp 20 := by
      have h4 : Real.exp 20 = (Real.exp 1) ^ 20 := by
        rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      rw [h4]
      calc (1048576 : ℝ) = 2 ^ 20 := by norm_num
        _ ≤ (Real.exp 1) ^ 20 :=
            pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le _
    linarith
  have h5 : (1 : ℝ) / 100000 + 1 ≤ Real.exp (1 / 100000) := Real.add_one_le_exp _
  rw [Real.exp_add]
  nlinarith [Real.exp_pos x, h1, h5,
    mul_nonneg (show (0:ℝ) ≤ Real.exp x - 100000 by linarith)
      (show (0:ℝ) ≤ Real.exp (1/100000)-1-1/100000 by linarith)]

lemma log_163_40_le : Real.log (163/40) ≤ 14051 / 10000 := by
  have h : Real.log (163/40) = 2 * Real.log 2 + Real.log (163/160) := by
    calc
      Real.log (163/40) = Real.log ((2:ℝ)^2*(163/160)) := by norm_num
      _ = Real.log ((2:ℝ)^2) + Real.log (163/160) :=
        Real.log_mul (by norm_num) (by norm_num)
      _ = _ := by rw [Real.log_pow]; norm_num
  have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 163/160)
  rw [h]
  linarith [Real.log_two_lt_d9]
theorem erdos539_sqrtlog_upper_1779_2000_eventually :
    ∃ N : ℕ, ∀ n ≥ N,
      (cofactorThreshold n : ℝ) ≤
        Real.sqrt n * Real.exp (1779 / 2000 * Real.sqrt (Real.log n)) := by
  refine ⟨⌈Real.exp 25000000⌉₊, fun n hn => ?_⟩
  set L := Real.log (n : ℝ) with hLdef
  have hnR : Real.exp 25000000 ≤ n := by
    calc Real.exp 25000000 ≤ (⌈Real.exp 25000000⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ n := by exact_mod_cast hn
  have hnRpos : (0 : ℝ) < n := lt_of_lt_of_le (Real.exp_pos 25000000) hnR
  have hL : 25000000 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le hnRpos]
    exact hnR
  set u := Real.sqrt L with hudef
  have hu2 : u ^ 2 = L := Real.sq_sqrt (by linarith)
  have hunn : (0 : ℝ) ≤ u := Real.sqrt_nonneg L
  have hu5000 : (5000 : ℝ) ≤ u := by
    by_contra hcon
    have hcon : u < 5000 := lt_of_not_ge hcon
    nlinarith [mul_pos (show (0 : ℝ) < 5000 - u by linarith)
      (show (0 : ℝ) < 5000 + u by linarith), hu2, hL]
  -- depth: `593t/250 ≤ u < 593t/125` for `t = 2 ^ s`
  obtain ⟨s, ht_le, ht_lt⟩ := exists_depth (show (1 : ℝ) ≤ L / (351649/62500) by linarith)
  have hsqrt9 : Real.sqrt (L / (351649/62500)) = u / (593/250) := by
    have h : L / (351649/62500) = (u / (593/250)) ^ 2 := by
      rw [div_pow, hu2]
      norm_num
    rw [h, Real.sqrt_sq (by positivity)]
  rw [hsqrt9] at ht_le ht_lt
  set t : ℕ := 2 ^ s with htdef
  have htcast : (t : ℝ) = (2 : ℝ) ^ s := by rw [htdef]; push_cast; ring
  have h3t : 593 / 250 * (t : ℝ) ≤ u := by rw [htcast]; linarith [ht_le]
  have hu6 : u < 593 / 125 * (t : ℝ) := by rw [htcast]; linarith [ht_lt]
  have htR : (1024 : ℝ) ≤ t := by linarith [hu5000, hu6]
  have ht1 : 1 ≤ t := by
    have h : (1 : ℝ) ≤ t := by linarith [htR]
    exact_mod_cast h
  have hden : (0 : ℝ) < 4 * t - 1 := by linarith
  -- exact scale
  set x : ℝ := (L + t / 50000) / (4 * t - 1) with hxdef
  have hx4 : 20 ≤ x := by
    rw [hxdef, le_div_iff₀ hden]
    have hLge : 351649 / 62500 * (t : ℝ) ^ 2 ≤ L := by
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ u - 593/250 * t by linarith)
        (show (0 : ℝ) ≤ u + 593/250 * t by linarith), hu2]
    nlinarith [hLge, htR]
  set W : ℕ := ⌈Real.exp x⌉₊ with hWdef
  have hexp_pos : (0 : ℝ) < Real.exp x := Real.exp_pos _
  have hWge : Real.exp x ≤ W := Nat.le_ceil _
  have hW100000 : 100000 ≤ W := by
    have hxexp : Real.exp 20 ≤ Real.exp x := Real.exp_le_exp.mpr hx4
    have heq : Real.exp 20 = (Real.exp 1)^20 := by
      rw [show (20:ℝ) = ((20:ℕ):ℝ)*1 by norm_num, Real.exp_nat_mul]
    have hpow : (2:ℝ)^20 ≤ (Real.exp 1)^20 :=
      pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le _
    have hR : (100000:ℝ) ≤ W := by rw [heq] at hxexp; norm_num at hpow; linarith
    exact_mod_cast hR
  have hWle : (W : ℝ) ≤ Real.exp (x + 1 / 100000) := by
    have h1 : (W : ℝ) ≤ Real.exp x + 1 :=
      (Nat.ceil_lt_add_one hexp_pos.le).le
    exact le_trans h1 (exp_add_one_le_exp_add_hundred_thousandth hx4)
  have hm := gadget_size99999 s W hW100000
  have hs4 : 4 ≤ s := by
    by_contra h
    have hs : s < 4 := by omega
    interval_cases s <;> norm_num [htdef] at htR
  have hq := gadget_pos_163_40 s W hs4 (by omega : 2 ≤ W)
  -- the gadget has at least `n` points
  have hm_ge : (n : ℝ) ≤ (gadget s W).card := by
    refine le_trans ?_ hm
    have hhalf : Real.exp (-(t : ℝ)/50000) ≤ (99999 / 100000 : ℝ) ^ (2 ^ s) := by
      rw [← htdef, show (-(t : ℝ)/50000) = t * (-(1/50000)) by ring, Real.exp_nat_mul]
      apply pow_le_pow_left₀ (Real.exp_nonneg _)
      rw [Real.exp_neg]
      have hbase : (100000 / 99999:ℝ) ≤ Real.exp (1/50000) := by
        linarith [Real.add_one_le_exp (1/50000 : ℝ)]
      have h := (inv_le_inv₀ (Real.exp_pos (1/50000)) (by norm_num : (0 : ℝ) < 100000/99999)).mpr hbase
      norm_num at h ⊢
      exact h
    have hWpow : Real.exp (L + t / 50000) ≤ (W : ℝ) ^ (4 * 2 ^ s - 1) := by
      have hcast41 : ((4 * t - 1 : ℕ) : ℝ) = 4 * t - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 4 * t)]
        push_cast
        ring
      have hexp_eq : ((4 * t - 1 : ℕ) : ℝ) * x = L + t / 50000 := by
        rw [hcast41, hxdef]
        exact mul_div_cancel₀ _ (ne_of_gt hden)
      rw [← hexp_eq, Real.exp_nat_mul, ← htdef]
      exact pow_le_pow_left₀ (Real.exp_nonneg _) hWge _
    calc (n : ℝ) = Real.exp (-(t : ℝ)/50000) * Real.exp (L + t / 50000) := by
          rw [← Real.exp_add, show -(t : ℝ)/50000 + (L + t / 50000) = L by ring,
            hLdef, Real.exp_log hnRpos]
      _ ≤ (99999 / 100000 : ℝ) ^ (2 ^ s) * (W : ℝ) ^ (4 * 2 ^ s - 1) :=
          mul_le_mul hhalf hWpow (Real.exp_nonneg _) (by positivity)
  -- the gadget has few positive differences
  have hq_le : ((posDiff (gadget s W)).card : ℝ) ≤
      Real.exp (L / 2 + 1779 / 2000 * u) := by
    refine le_trans hq ?_
    have h8 : (999 / 1000 : ℝ) * (163/40) ^ (2 ^ s) ≤ Real.exp (14051 / 10000 * t) := by
      have h8le : (163/40 : ℝ) ≤ Real.exp (14051 / 10000) := by
        have h := Real.exp_le_exp.mpr log_163_40_le
        rwa [Real.exp_log (by norm_num : (0 : ℝ) < 163/40)] at h
      have hpow : (163/40 : ℝ) ^ t ≤ Real.exp (14051 / 10000 * t) := by
        rw [show (14051 : ℝ) / 10000 * t = t * (14051 / 10000) by ring, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by norm_num) h8le _
      rw [← htdef]
      have hnn : (0 : ℝ) ≤ (163/40 : ℝ) ^ t := by positivity
      linarith [hpow, hnn]
    have hWpow : (W : ℝ) ^ (2 * 2 ^ s) ≤ Real.exp (2 * t * (x + 1 / 100000)) := by
      rw [show (2 : ℝ) * t * (x + 1 / 100000) =
          ((2 * t : ℕ) : ℝ) * (x + 1 / 100000) by push_cast; ring,
        Real.exp_nat_mul, ← htdef]
      exact pow_le_pow_left₀ (by positivity) hWle _
    calc (999 / 1000 : ℝ) * (163/40) ^ (2 ^ s) * (W : ℝ) ^ (2 * 2 ^ s)
        ≤ Real.exp (14051 / 10000 * t) * Real.exp (2 * t * (x + 1 / 100000)) :=
          mul_le_mul h8 hWpow (by positivity) (Real.exp_nonneg _)
      _ = Real.exp (4391 / 3125 * t + 2 * t * x) := by
          rw [← Real.exp_add]
          congr 1
          ring
      _ ≤ Real.exp (L / 2 + 1779 / 2000 * u) := by
          apply Real.exp_le_exp.mpr
          rw [hxdef]
          exact scalar_8895 hu2 h3t hu6 htR
  -- assemble
  obtain ⟨A, hAcard, hAcof, _hApos⟩ := exists_set_of_gadget (gadget s W)
  have hn_le_A : n ≤ A.card := by
    rw [hAcard]
    exact_mod_cast hm_ge
  obtain ⟨A', hA'sub, hA'card⟩ := Finset.exists_subset_card_eq hn_le_A
  have hnat : cofactorThreshold n ≤ (posDiff (gadget s W)).card :=
    (cofactorThreshold_le hA'card).trans
      ((Finset.card_le_card (cofactors_mono hA'sub)).trans hAcof)
  calc (cofactorThreshold n : ℝ) ≤ ((posDiff (gadget s W)).card : ℝ) := by
        exact_mod_cast hnat
    _ ≤ Real.exp (L / 2 + 1779 / 2000 * u) := hq_le
    _ = Real.sqrt n * Real.exp (1779 / 2000 * Real.sqrt (Real.log n)) := by
        rw [Real.exp_add, Real.exp_half, hLdef, Real.exp_log hnRpos, hudef]



#print axioms base_pos_exact_double
#print axioms gadget_pos_rec
#print axioms posRec_tail
#print axioms gadget_pos_163_40
#print axioms gadget_size99999
#print axioms scalar_8895
#print axioms erdos539_sqrtlog_upper_1779_2000_eventually
end Erdos539Upper
