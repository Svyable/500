module

public import Premium

@[expose] public section

/-! Maximize one finite objective in the chosen words and masks. Both
deletion tests and the test of restoring all omitted words hold at once. -/
set_option autoImplicit false
namespace Contact399
open Finset
open scoped Classical
variable {n : ℕ} {B C Q : Finset (W n)}

noncomputable def loadAt (B Q : Finset (W n)) : ℚ := ∑ x ∈ B, ∑ y ∈ B, gain Q x y

noncomputable def rent (C : Finset (W n)) : ℚ := eps n * (density C * 2^n / 50000)

noncomputable def payoff (C B Q : Finset (W n)) : ℚ :=
  loadAt B Q - B.card * rent C - Q.card * price n

def Optimal (C B Q : Finset (W n)) :=
  B ⊆ C ∧ ∀ D ⊆ C, ∀ V : Finset (W n), payoff C D V ≤ payoff C B Q

theorem maximize (C : Finset (W n)) : ∃ B Q, Optimal C B Q := by
  let L := C.powerset ×ˢ (univ : Finset (Finset (W n)))
  have e : L.Nonempty := ⟨(∅,∅),by simp [L]⟩
  obtain ⟨⟨B,Q⟩,m,h⟩ := exists_max_image L (fun t => payoff C t.1 t.2) e
  exact ⟨B,Q,mem_powerset.mp (mem_product.mp m).1,fun D d V =>
    h (D,V) (mem_product.mpr ⟨mem_powerset.mpr d,mem_univ _⟩)⟩

theorem Optimal.vertex (opt : Optimal C B Q) {x : W n} (mx : x ∈ B) :
    density C * (2:ℚ)^n ≤ 100000 * ∑ y ∈ B, if Live Q x y then edge x y else 0 := by
  have h := opt.2 (B.erase x) ((erase_subset x B).trans opt.1) Q
  have split_sum : loadAt B Q = loadAt (B.erase x) Q + 2 * ∑ y ∈ B, gain Q x y := by
    have aux (D : Finset (W n)) (hd : x ∉ D) : loadAt (insert x D) Q =
        loadAt D Q + 2 * ∑ y ∈ insert x D, gain Q x y := by
      unfold loadAt
      rw [sum_insert hd]
      simp only [sum_insert hd,gain_diag,sum_add_distrib]
      rw [sum_congr (s₁ := D) rfl (fun y _ => gain_symm Q y x)]
      ring
    simpa only [insert_erase mx] using aux (B.erase x) (notMem_erase x B)
  have card : (B.card:ℚ) = (B.erase x).card + (1:ℚ) := by
    exact_mod_cast (card_erase_add_one mx).symm
  have v : rent C ≤ 2 * ∑ y ∈ B, gain Q x y := by
    unfold payoff at h
    rw [split_sum,card] at h
    linarith only [h]
  have u : (∑ y ∈ B, gain Q x y) ≤ eps n * ∑ y ∈ B, if Live Q x y then edge x y else 0 := by
    rw [mul_sum]
    apply sum_le_sum
    intro y _
    split
    · exact gain_cap _ _ _
    next e =>
      rw [mul_zero]
      exact le_of_not_gt e
  apply (mul_le_mul_iff_right₀ (eps_pos n)).mp
  unfold rent at v
  linarith only [u,v]

theorem Optimal.mask (opt : Optimal C B Q) {q : W n} (mq : q ∈ Q) :
    price n ≤ ∑ x ∈ B, ∑ y ∈ B,
      if Live Q x y ∧ q ∈ partners x y then share x y else 0 := by
  have h := opt.2 B opt.1 (Q.erase q)
  have card : (Q.card:ℚ) = (Q.erase q).card + (1:ℚ) := by
    exact_mod_cast (card_erase_add_one mq).symm
  have e : price n ≤ loadAt B Q - loadAt B (Q.erase q) := by
    unfold payoff at h
    rw [card] at h
    linarith only [h]
  apply e.trans
  unfold loadAt
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro x _
  rw [← sum_sub_distrib]
  exact sum_le_sum fun y _ => gain_drop Q q x y

theorem restore (sub : B ⊆ C) (Q : Finset (W n)) :
    loadAt B Q + eps n * mass (C \ B) ≤ loadAt C univ := by
  rw [show loadAt C univ = eps n * mass C by simp [loadAt,gain_all,mass,mul_sum]]
  have le : loadAt B Q ≤ eps n * mass B := by
    simp only [loadAt,mass,mul_sum]
    exact sum_le_sum fun x _ => sum_le_sum fun y _ => gain_cap Q x y
  apply (add_le_add le le_rfl).trans
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (eps_pos n).le
  have bd (x : W n) (D : Finset (W n)) (d : D ⊆ C) :
      (∑ y ∈ D, edge x y) ≤ ∑ y ∈ C, edge x y :=
    sum_le_sum_of_subset_of_nonneg d fun _ _ _ => edge_nonneg _ _
  unfold mass
  rw [← sum_sdiff sub (f := fun x => ∑ y ∈ C, edge x y),add_comm]
  exact add_le_add (sum_le_sum fun x _ => bd x _ sdiff_subset)
    (sum_le_sum fun x _ => bd x _ sub)

theorem Optimal.loss (opt : Optimal C B Q) :
    mass (C \ B) ≤ (C \ B).card * (density C * (2:ℚ)^n / 50000) + 3^n * (rho^n)^2 := by
  have e := opt.2 C Subset.rfl univ
  have card : (C.card:ℚ) = ((C \ B).card:ℚ) + (B.card:ℚ) := by
    exact_mod_cast (card_sdiff_add_card_eq_card opt.1).symm
  have all : (univ : Finset (W n)).card = 3^n := by simp [W]
  unfold payoff at e
  rw [all,card,Nat.cast_pow,Nat.cast_ofNat] at e
  have pos := mul_nonneg (Nat.cast_nonneg (α := ℚ) Q.card)
    (mul_nonneg (eps_pos n).le (sq_nonneg (rho^n)))
  apply (mul_le_mul_iff_right₀ (eps_pos n)).mp
  unfold rent price at e
  linarith only [e,pos,restore opt.1 Q]

theorem Optimal.size (opt : Optimal C B Q) (h : Trifferent C)
    (big : 10000000*rho^n ≤ density C) :
    99997*C.card ≤ 100000*B.card := by
  let R := C \ B
  have sub : R ⊆ C := sdiff_subset
  have good : Trifferent R := fun x hx y hy z hz => h x (sub hx) y (sub hy) z (sub hz)
  by_contra! bad
  have small : 3*C.card < 100000*R.card := by
    have k : R.card + B.card = C.card := card_sdiff_add_card_eq_card opt.1
    omega
  have s : 3*density C < 100000*density R := by
    have t : 3*(C.card:ℚ) < 100000*(R.card:ℚ) := by exact_mod_cast small
    unfold density
    linarith only [mul_lt_mul_of_pos_right t (pow_pos (by norm_num : (0:ℚ) < 2/3) n)]
  have rn := rho_pos n
  have r : 100 * rho^n ≤ density R := by linarith only [s,big,rn]
  have eq : (3:ℚ)^n * density R = R.card * 2^n := by
    unfold density
    rw [mul_left_comm,← mul_pow,show (3:ℚ)*(2/3) = 2 by norm_num]
  have v := mul_le_mul_of_nonneg_left r (mul_nonneg (pow_nonneg (by norm_num : (0:ℚ) ≤ 3) n) rn.le)
  have p : 0 < (R.card:ℚ) * 2^n := by rw [← eq]; exact mul_pos (by exact pow_pos (by norm_num) _) (by linarith)
  have l : mass R ≤ R.card * (density C * (2:ℚ)^n / 50000) + 3^n * (rho^n)^2 := opt.loss
  linarith only [l,localization good,mul_lt_mul_of_pos_right s p,
    mul_le_mul_of_nonneg_right big p.le,v,congrArg (fun t => rho^n * t) eq,mul_pos rn p]

end Contact399
