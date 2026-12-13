module

public import Isolate

@[expose] public section

/-! Weight a middle-distance pair evenly over its compatible masks.
Keep only the gain above the fraction 1 - eps of its full weight. -/
set_option autoImplicit false
namespace Contact399
open Finset
open scoped Classical
variable {n : ℕ} {x y q : W n} {Q : Finset (W n)}

def eps (n : ℕ) : ℚ := (9999/10000:ℚ)^n
def price (n : ℕ) : ℚ := eps n * (rho^n)^2

theorem eps_pos (n : ℕ) : 0 < eps n := pow_pos (by norm_num) _
theorem rho_pos (n : ℕ) : 0 < rho^n := pow_pos (by unfold rho; norm_num) _

noncomputable def share (x y : W n) : ℚ :=
  if Middle n (agreements x y).card then (2/3:ℚ)^(agreements x y).card else 0

theorem share_nonneg (x y : W n) : 0 ≤ share x y := by
  unfold share
  split
  · exact pow_nonneg (by norm_num) _
  · exact le_rfl

theorem share_total (x y : W n) : (partners x y).card * share x y = edge x y := by
  rw [partner_count,share,edge,Nat.cast_pow,Nat.cast_ofNat]
  split
  · rw [← mul_pow,show (3:ℚ) * (2/3) = 2 by norm_num]
  · simp

noncomputable def gain (Q : Finset (W n)) (x y : W n) : ℚ :=
  max 0 (((Q ∩ partners x y).card:ℚ) * share x y - (1-eps n) * edge x y)

def Live (Q : Finset (W n)) (x y : W n) := 0 < gain Q x y

theorem gain_symm (Q : Finset (W n)) (x y : W n) : gain Q x y = gain Q y x := by
  have e : agreements x y = agreements y x := by ext; simp [agreements,eq_comm]
  rw [gain,gain,partner_symm,edge_symm,share,share,e]

theorem gain_nonneg (Q : Finset (W n)) (x y : W n) : 0 ≤ gain Q x y := le_max_left _ _

theorem gain_all (x y : W n) : gain univ x y = eps n * edge x y := by
  rw [gain,univ_inter,share_total]
  have nn := mul_nonneg (eps_pos n).le (edge_nonneg x y)
  rw [max_eq_right (by linarith only [nn])]
  ring

theorem gain_cap (Q : Finset (W n)) (x y : W n) : gain Q x y ≤ eps n * edge x y := by
  rw [← gain_all,gain,gain,univ_inter]
  exact max_le_max le_rfl (sub_le_sub
    (mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card inter_subset_right)
      (share_nonneg x y)) le_rfl)

@[simp] theorem gain_diag (Q : Finset (W n)) (x : W n) : gain Q x x = 0 := by
  exact le_antisymm (by simpa using gain_cap Q x x) (gain_nonneg Q x x)

theorem Live.middle (h : Live Q x y) : Middle n (agreements x y).card := by
  by_contra e
  have le := gain_cap Q x y
  rw [edge,ite_eq_right e,mul_zero] at le
  exact h.not_ge le

theorem Live.distinct (h : Live Q x y) : x ≠ y := by
  rintro rfl
  exact h.ne (gain_diag _ _).symm

theorem Live.frequent (h : Live Q x y) :
    (1-eps n) * (3:ℚ)^(agreements x y).card < (Q ∩ partners x y).card := by
  have pos : 0 < share x y := by rw [share,ite_eq_left h.middle]; exact pow_pos (by norm_num) _
  apply (mul_lt_mul_iff_left₀ pos).mp
  have t : (3:ℚ)^(agreements x y).card * share x y = edge x y := by
    simpa only [partner_count,Nat.cast_pow,Nat.cast_ofNat] using share_total x y
  rw [mul_assoc,t]
  unfold Live gain at h
  exact sub_pos.mp ((lt_max_iff.mp h).resolve_left (lt_irrefl _))

theorem gain_drop (Q : Finset (W n)) (q x y : W n) :
    gain Q x y - gain (Q.erase q) x y ≤
      if Live Q x y ∧ q ∈ partners x y then share x y else 0 := by
  by_cases e : Live Q x y
  · by_cases m : q ∈ partners x y
    · rw [ite_eq_left ⟨e,m⟩]
      have sub : Q ∩ partners x y ⊆ insert q (Q.erase q ∩ partners x y) := by
        intro t mt
        obtain ⟨h₁,h₂⟩ := mem_inter.mp mt
        by_cases eq : t = q
        · exact mem_insert.mpr (.inl eq)
        · exact mem_insert.mpr (.inr (mem_inter.mpr ⟨mem_erase.mpr ⟨eq,h₁⟩,h₂⟩))
      have c : ((Q ∩ partners x y).card:ℚ) ≤ (Q.erase q ∩ partners x y).card + (1:ℚ) := by
        exact_mod_cast (card_le_card sub).trans (card_insert_le _ _)
      have b := mul_le_mul_of_nonneg_right c (share_nonneg x y)
      have u := gain_nonneg (Q.erase q) x y
      have v := share_nonneg x y
      rw [sub_le_iff_le_add,gain]
      apply max_le (add_nonneg v u)
      exact le_trans (by linarith only [b] :
        _ ≤ share x y + (((Q.erase q ∩ partners x y).card:ℚ) * share x y -
          (1-eps n) * edge x y)) (add_le_add le_rfl (le_max_right _ _))
    · have s : Q.erase q ∩ partners x y = Q ∩ partners x y := by
        ext z
        by_cases eq : z = q <;> simp [eq,m]
      simp [gain,s,m]
  · have t : gain Q x y ≤ 0 := le_of_not_gt e
    rw [ite_eq_right (fun a => e a.1)]
    exact sub_nonpos.mpr (t.trans (gain_nonneg _ _ _))

end Contact399
