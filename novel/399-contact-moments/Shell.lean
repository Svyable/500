module

public import Window

@[expose] public section

/-! Every code of large normalized size has an induced subcode of large
minimum weighted degree in the open 49 to 51 percent distance interval. -/
set_option autoImplicit false
namespace Contact399
open Finset
open scoped Classical
variable {n : ℕ} {C : Finset (W n)}

def agreements (x y : W n) := univ.filter fun i => x i = y i
noncomputable def edge (x y : W n) : ℚ :=
  if Middle n (agreements x y).card then (2:ℚ)^(agreements x y).card else 0

theorem edge_nonneg (x y : W n) : 0 ≤ edge x y := by
  unfold edge
  split
  · exact pow_nonneg (by norm_num) _
  · exact le_rfl

theorem edge_symm (x y : W n) : edge x y = edge y x := by
  have e : agreements x y = agreements y x := by ext; simp [agreements,eq_comm]
  rw [edge,e,edge]

@[simp] theorem edge_diag (x : W n) : edge x x = 0 := by
  have e : ¬ Middle n n := by unfold Middle; omega
  simp [edge,agreements,e]

noncomputable def mass (C : Finset (W n)) : ℚ := ∑ x ∈ C, ∑ y ∈ C, edge x y

theorem switch (C : Finset (W n)) (w : ℕ → ℚ) :
    (∑ I : Finset (Fin n), w I.card * (coll C I + C.card)) =
    ∑ x ∈ C, ∑ y ∈ C, ∑ I ∈ (agreements x y).powerset, w I.card := by
  have eq (I : Finset (Fin n)) : coll C I + C.card =
      ∑ x ∈ C, ∑ y ∈ C, if Agree I x y then (1:ℚ) else 0 := by
    have diag : (C.card : ℚ) = ∑ x ∈ C, ∑ y ∈ C, if x = y then (1:ℚ) else 0 := by
      simp
    rw [diag,coll,← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro y _
    by_cases e : x = y
    · subst y; simp [Agree]
    · simp [e]
  simp_rw [eq,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  have e : (univ.filter fun I => Agree I x y) = (agreements x y).powerset := by
    apply Finset.ext
    intro I
    rw [mem_filter]
    simp [Agree,agreements,subset_iff]
  rw [← e,sum_filter]
  apply sum_congr rfl
  intro I _
  split <;> simp

theorem total_pairs (h : Trifferent C) :
    (∑ x ∈ C, ∑ y ∈ C, (2:ℚ)^(agreements x y).card) ≤ 3 * C.card * 2^n := by
  have e := switch C (fun _ => 1)
  simp only [one_mul,sum_const,card_powerset,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,
    mul_one,sum_add_distrib,card_univ,Fintype.card_finset,Fintype.card_fin] at e
  have cap : ((holes C).card : ℚ) ≤ (3:ℚ)^n := by
    have h' : (holes C).card ≤ 3^n := by
      simpa only [W,Fintype.card_fun,Fintype.card_fin] using (holes C).card_le_univ
    exact_mod_cast h'
  linarith only [occupancy h,cap,e]

theorem localization (h : Trifferent C) :
    C.card * density C * (2:ℚ)^n ≤ mass C + 7 * rho^n * C.card * 2^n := by
  have low := mul_le_mul_of_nonneg_left (retained n) (sq_nonneg (C.card:ℚ))
  rw [mul_sum] at low
  have cross (I : Finset (Fin n)) (_ : I ∈ univ) :
      (C.card : ℚ)^2 * (window n I.card * (1/3:ℚ)^I.card) ≤
        window n I.card * (coll C I + C.card) := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (projection C I) (window_nonneg _ _)
  have main := low.trans (sum_le_sum cross)
  rw [switch] at main
  have high := sum_le_sum (s := C) (fun x _ => sum_le_sum (s := C)
    (fun y _ => window_sum (agreements x y)))
  simp only [sum_add_distrib,← mul_sum] at high
  change _ ≤ mass C + rho^n * (∑ x ∈ C, ∑ y ∈ C, (2:ℚ)^(agreements x y).card) at high
  have hr := pow_nonneg (by unfold rho; norm_num : 0 ≤ rho) n
  have b := mul_le_mul_of_nonneg_left (total_pairs h) hr
  have md : C.card * density C * (2:ℚ)^n = (C.card : ℚ)^2 * (4/3:ℚ)^n := by
    unfold density
    rw [mul_assoc,mul_assoc,← mul_pow,show (2/3:ℚ)*2=4/3 by norm_num]
    ring
  have cap := mul_le_mul_of_nonneg_left (density_bounds h).2
    (mul_nonneg (Nat.cast_nonneg (α := ℚ) C.card) (pow_nonneg (by norm_num : (0:ℚ) ≤ 2) n))
  have cap' : (C.card : ℚ)^2 * (4/3:ℚ)^n ≤ 2*C.card*2^n := by linarith only [md,cap]
  linarith only [md,main,high,b,mul_le_mul_of_nonneg_left cap' hr]

theorem mass_insert (B : Finset (W n)) (x : W n) (hx : x ∉ B) :
    mass (insert x B) = mass B + 2 * ∑ y ∈ B, edge x y := by
  unfold mass
  rw [sum_insert hx]
  simp only [sum_insert hx,edge_diag,sum_add_distrib]
  rw [sum_congr (s₁ := B) rfl (fun y _ => edge_symm y x)]
  ring

theorem peel (C : Finset (W n)) (t : ℚ) :
    ∃ B R : Finset (W n), B ⊆ C ∧ R ⊆ C ∧ C.card = B.card + R.card ∧
      (∀ x ∈ B, t ≤ ∑ y ∈ B, edge x y) ∧ mass R ≤ 2 * R.card * t := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    by_cases e : ∀ x ∈ C, t ≤ ∑ y ∈ C, edge x y
    · exact ⟨C,∅,Subset.rfl,empty_subset _,by simp,e,by simp [mass]⟩
    push Not at e
    obtain ⟨x,mx,lt⟩ := e
    obtain ⟨B,R,hb,hr,cnt,deg,bd⟩ := ih _ (erase_ssubset mx)
    have sub : R ⊆ C := hr.trans (erase_subset _ _)
    have xn : x ∉ R := fun m => notMem_erase x C (hr m)
    refine ⟨B,insert x R,hb.trans (erase_subset _ _),insert_subset mx sub,?_,deg,?_⟩
    · rw [card_insert_of_notMem xn]
      rw [card_erase_of_mem mx] at cnt
      have := card_pos.mpr ⟨x,mx⟩
      omega
    · have le : (∑ y ∈ R, edge x y) ≤ ∑ y ∈ C, edge x y :=
        sum_le_sum_of_subset_of_nonneg sub fun y _ _ => edge_nonneg x y
      rw [mass_insert _ _ xn,card_insert_of_notMem xn,Nat.cast_add,Nat.cast_one]
      linarith

/-- A local condition on a large induced subcode. For each word, the sum
of 2^(-distance) over its middle-distance neighbours is at least μ/8. -/
theorem middle_core (h : Trifferent C) (big : 28 * rho^n ≤ density C) :
    ∃ B ⊆ C, C.card ≤ 2*B.card ∧ Trifferent B ∧
      ∀ x ∈ B, density C * (2:ℚ)^n ≤ 8 * ∑ y ∈ B, edge x y := by
  obtain ⟨B,R,hb,hr,cnt,deg,bd⟩ := peel C (density C * 2^n / 8)
  have sub {D : Finset (W n)} (hd : D ⊆ C) : Trifferent D :=
    fun x hx y hy z hz => h x (hd hx) y (hd hy) z (hd hz)
  refine ⟨B,hb,?_,sub hb,fun x mx => by linarith only [deg x mx]⟩
  by_contra! small
  have size : (C.card : ℚ) < 2*R.card := by exact_mod_cast (show C.card < 2*R.card by omega)
  have gt : density C < 2 * density R := by
    unfold density
    linarith only [mul_lt_mul_of_pos_right size (pow_pos (by norm_num : (0:ℚ) < 2/3) n)]
  have rr : (0:ℚ) < R.card := by exact_mod_cast (show 0 < R.card by omega)
  have pos := mul_pos rr (pow_pos (by norm_num : (0:ℚ) < 2) n)
  have a := mul_lt_mul_of_pos_right gt pos
  have b := mul_le_mul_of_nonneg_right big pos.le
  linarith only [localization (sub hr),a,b,bd]

end Contact399
