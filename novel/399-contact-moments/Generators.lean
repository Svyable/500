module

public import Linear

@[expose] public section

/-! Two-sided counting of inadmissible generators. -/
set_option autoImplicit false
namespace Contact399.Linear
open Finset
open scoped Classical
variable {n k t : ℕ} {B : Finset (W n)}

def delta : ℚ := 89/100

theorem tilt_sum (a : W n) (u : ℚ) :
    (∑ v, u^zeros (a+v)) = (u+2)^n := by
  have e (c : Fin 3) : (∑ d : Fin 3, if c + d = 0 then u else 1) = u+2 := by
    have eq (d : Fin 3) : (c+d=0) ↔ d = -c :=
      (show ∀ c d : Fin 3, c+d=0 ↔ d = -c by decide) c d
    simp_rw [eq]
    rw [← add_sum_erase _ _ (mem_univ (-c)),ite_eq_left rfl]
    rw [sum_congr rfl (g := fun _ => (1:ℚ)) (fun d md => ite_eq_right (mem_erase.mp md).1)]
    norm_num [card_erase_of_mem]
  have p := Fintype.prod_sum (fun i (d : Fin 3) => if a i + d = 0 then u else (1:ℚ))
  simpa only [e,prod_const,card_univ,Fintype.card_fin,← prod_filter,zeros,agreements,
    Pi.add_apply,Pi.zero_apply] using p.symm

noncomputable def bad (a : W n) := univ.filter fun v => ¬Narrow n (zeros (a+v))

theorem bad_count (len : n = 300*k) (a : W n) :
    ((bad a).card:ℚ) ≤ 2 * delta^k * 3^n := by
  let l : ℚ := 94/100
  let r : ℚ := 106/100
  have lo : (l+2)^300 ≤ delta * 3^300 * l^96 := by unfold l delta; decide +kernel
  have hi : (r+2)^300 ≤ delta * 3^300 * r^104 := by unfold r delta; decide +kernel
  have general (u : ℚ) (j : ℕ) (up : 0 < u)
      (cert : (u+2)^300 ≤ delta * 3^300 * u^j) :
      (∑ v : W n, u^zeros (a+v) / u^(j*k)) ≤ delta^k * 3^n := by
    simp only [div_eq_mul_inv,← sum_mul]
    rw [← div_eq_mul_inv,tilt_sum,div_le_iff₀ (pow_pos up _),len,pow_mul,pow_mul,pow_mul,
      ← mul_pow,← mul_pow]
    exact pow_le_pow_left₀ (pow_nonneg (by linarith) _) cert _
  have point (v : W n) (_ : v ∈ (univ : Finset (W n))) :
      (if ¬Narrow n (zeros (a+v)) then (1:ℚ) else 0) ≤
      l^zeros (a+v) / l^(96*k) + r^zeros (a+v) / r^(104*k) := by
    have pl : 0 < l := by unfold l; norm_num
    have pr : 0 < r := by unfold r; norm_num
    have nn (u : ℚ) (p : 0 < u) (i j : ℕ) : 0 ≤ u^i / u^j :=
      div_nonneg (pow_pos p _).le (pow_pos p _).le
    split
    next fail =>
      unfold Narrow at fail
      by_cases z : zeros (a+v) ≤ 96*k
      · apply le_add_of_le_of_nonneg _ (nn _ pr _ _)
        rw [le_div_iff₀ (pow_pos pl _),one_mul]
        exact pow_le_pow_of_le_one pl.le (by unfold l; norm_num) z
      · apply le_add_of_nonneg_of_le (nn _ pl _ _) _
        rw [le_div_iff₀ (pow_pos pr _),one_mul]
        exact pow_le_pow_right₀ (by unfold r; norm_num) (by omega)
    · exact add_nonneg (nn _ pl _ _) (nn _ pr _ _)
  have p := sum_le_sum point
  rw [sum_boole,sum_add_distrib] at p
  unfold bad
  linarith only [p,general l 96 (by unfold l; norm_num) lo,
    general r 104 (by unfold r; norm_num) hi]

noncomputable def reject (B : Finset (W n)) := B.biUnion bad

theorem rejected (len : n = 300*k) (size : 324 * (B.card:ℚ) * delta^k ≤ 1) :
    162 * (reject B).card ≤ 3^n := by
  have p : ((reject B).card:ℚ) ≤ ∑ a ∈ B, ((bad a).card:ℚ) := by
    exact_mod_cast (card_biUnion_le (s := B) (t := bad))
  have h := p.trans (sum_le_sum fun a _ => bad_count len a)
  rw [sum_const,nsmul_eq_mul] at h
  exact_mod_cast (show 162 * ((reject B).card:ℚ) ≤ 3^n by
    linarith only [h,mul_le_mul_of_nonneg_right size (pow_nonneg (by norm_num : (0:ℚ) ≤ 3) n)])

theorem accepted {v : W n} (m : v ∉ reject B) (a : W n) (ma : a ∈ B) :
    Narrow n (zeros (a+v)) := by
  by_contra e
  exact m (mem_biUnion.mpr ⟨a,ma,mem_filter.mpr ⟨mem_univ _,e⟩⟩)

theorem outside (s : Space B) {v : W n} (m : v ∉ reject B) : v ∉ B := by
  intro mv
  have h := accepted m _ (s.neg mv)
  simp [zeros,agreements,Narrow] at h
  omega

theorem price (u : ℕ) (j : ℕ) (sz : (B.card:ℚ) ≤ (u:ℚ)^t)
    (test : (u:ℚ)*delta^j ≤ 1/2) (ht : 9 ≤ t) :
    324 * (B.card:ℚ) * delta^(j*t) ≤ 1 := by
  rw [mul_assoc,pow_mul]
  have e : (0:ℚ) ≤ delta := by unfold delta; norm_num
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right sz
    (pow_nonneg (pow_nonneg e j) t)) (by norm_num : (0:ℚ) ≤ 324)).trans
  rw [← mul_pow]
  have q := (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg e _)) test t).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) ht)
  linarith only [q]

theorem initial (ht : 9 ≤ t) (nlen : n = 6300*t) (i : ℕ) (hi : i ≤ t) :
    ∃ B : Finset (W n), Space B ∧ Band (Narrow n) B ∧ B.card = 3^i := by
  induction i with
  | zero =>
    exact ⟨{0},⟨by simp,by simp⟩,by simp [Band],by simp⟩
  | succ i ih =>
    obtain ⟨C,s,b,sz⟩ := ih (by omega)
    have sz' : (C.card:ℚ) ≤ ((3:ℕ) : ℚ)^t := by
      exact_mod_cast sz.le.trans (Nat.pow_le_pow_right (by decide : 0 < 3) (show i ≤ t by omega))
    have h := rejected (show n = 300*(21*t) by omega)
      (price 3 21 sz' (by unfold delta; decide +kernel) ht)
    have small : (reject C).card < (univ : Finset (W n)).card := by
      simp only [card_univ,W,Fintype.card_fun,Fintype.card_fin]
      have := Nat.pow_pos (by decide : 0 < 3) (n := n)
      omega
    obtain ⟨v,_,mv⟩ := exists_mem_notMem_of_card_lt_card small
    refine ⟨grow C v,space_grow s v,band_grow s b (accepted mv),?_⟩
    rw [card_grow s (outside s mv),sz,pow_succ]

end Contact399.Linear
