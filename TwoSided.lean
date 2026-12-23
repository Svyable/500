module
public import Development

@[expose] public section
open Finset
namespace Piles

/-- A short-chain criterion using the squared deficits on both sides of a
putative chain of length k+1. The inequality is denominator-free. -/
theorem short_two_sided {k : ℕ} (hk : 2 ≤ k) {B A r : ℤ}
    (hb : 0 ≤ B) (ha : 0 ≤ A) (hr : 0 ≤ r) (hBA : A ≤ B)
    (budget : ((k : ℤ)*k-k-1)*(B-A)^2 + (k+1 : ℤ)*(B-A+r)^2 >
      (k+1 : ℤ)*((k : ℤ)*k-k-1)*(2*k*B*A+A^2-2*B*r))
    (x : Idx k → ℤ) (hx : ∀ i, 0 ≤ x i) (mass : ∑ i, x i = k*k*B+r)
    (cap : Cap x (k*B+A)) (s : Finset (Idx k))
    (hs : Chain (up x) s ∨ Chain (down x) s) : s.card ≤ k := by
  classical
  have harea : ∑ i, x i ^ 2 ≤ ((k:ℤ)*B+A)^2 := by
    have h := area (ups x) (downs x) (covers x) (fun i => (x i:ℝ)) ((k:ℝ)*B+A)
      (fun i => by exact_mod_cast hx i) (by positivity)
      (fun u hu => by exact_mod_cast cap u (.inl hu))
      (fun u hu => by exact_mod_cast cap u (.inr hu))
    exact_mod_cast h
  by_contra bad
  obtain ⟨u,hu,hn⟩ := exists_subset_card_eq (show k+1 ≤ s.card by omega)
  let v : Finset (Idx k) := uᶜ
  let f : Idx k → ℤ := fun i => B-x i
  let c : ℤ := (k:ℤ)*k-k-1
  have hc : 0 ≤ c := by
    have h := mul_nonneg (show (0:ℤ) ≤ k by omega) (show (0:ℤ) ≤ (k:ℤ)-2 by omega)
    dsimp [c]
    nlinarith
  have hcv : (v.card : ℤ) = c := by
    have hv : v.card + u.card = k*k := by
      rw [show v.card = k*k-u.card by simp [v, card_compl]]
      exact Nat.sub_add_cancel (by simpa using (card_le_univ u))
    rw [hn] at hv
    have hz : (v.card : ℤ) + ((k+1 : ℕ) : ℤ) = ((k*k : ℕ) : ℤ) := by exact_mod_cast hv
    push_cast at hz
    dsimp [c]
    omega
  have hsum := cap u (hs.imp (fun h => h.sub hu) (fun h => h.sub hu))
  have he : ∑ i, f i ^ 2 ≤ 2*k*B*A+A^2-2*B*r := by
    dsimp [f]
    simp_rw [show ∀ a : ℤ, (B-a)^2 = B^2 - 2*B*a+a^2 by intro a; ring,
      sum_add_distrib, sum_sub_distrib, ← mul_sum, mass]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    nlinarith
  have hmass : ∑ i, f i = -r := by
    simp only [f, sum_sub_distrib, mass, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul]
    ring
  have hy : B-A ≤ ∑ i ∈ u, f i := by
    simp only [f, sum_sub_distrib, sum_const, hn, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    linarith
  have hsplit (g : Idx k → ℤ) : (∑ i ∈ u, g i) + ∑ i ∈ v, g i = ∑ i, g i := by
    have e : Disjoint u v := disjoint_compl_right
    rw [← sum_union e, show u ∪ v = univ by simp [v]]
  have ht : B-A+r ≤ -(∑ i ∈ v, f i) := by
    have h := hsplit f
    rw [hmass] at h
    omega
  have h1 : (B-A)^2 ≤ (k+1 : ℤ)*∑ i ∈ u, f i ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := u) (f := f)
    rw [hn, Nat.cast_add, Nat.cast_one] at h
    exact (pow_le_pow_left₀ (sub_nonneg.mpr hBA) hy _).trans h
  have h2 : (B-A+r)^2 ≤ c*∑ i ∈ v, f i ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := v) (f := f)
    rw [hcv] at h
    exact (pow_le_pow_left₀ (by omega : 0 ≤ B-A+r) ht _).trans
      (by simpa only [neg_sq] using h)
  have h3 := add_le_add (mul_le_mul_of_nonneg_left h1 hc)
    (mul_le_mul_of_nonneg_left h2 (show (0:ℤ) ≤ k+1 by positivity))
  have h4 := mul_le_mul_of_nonneg_left he (show 0 ≤ (k+1 : ℤ)*c by positivity)
  have h5 : c*(B-A)^2+(k+1 : ℤ)*(B-A+r)^2 ≤
      (k+1 : ℤ)*c*(2*k*B*A+A^2-2*B*r) := by
    calc
      _ ≤ c*((k+1 : ℤ)*∑ i ∈ u, f i ^ 2)+(k+1 : ℤ)*(c*∑ i ∈ v, f i ^ 2) := h3
      _ = (k+1 : ℤ)*c*((∑ i ∈ u, f i ^ 2)+∑ i ∈ v, f i ^ 2) := by ring
      _ = (k+1 : ℤ)*c*(∑ i, f i ^ 2) := by rw [hsplit]
      _ ≤ _ := h4
  exact (not_le_of_gt budget) (by simpa only [c] using h5)

theorem game_two_sided (k r : ℕ) (B : ℤ) (hk : 0 < k) (hr : r < k*k)
    (hk₂ : 2 ≤ k) (hb : (k:ℤ) ≤ B)
    (hBA : (↑(k*(k-1)/2 : ℕ) + ↑(if r = 0 then 0 else Nat.sqrt (r-1)+1 : ℕ) - 1 : ℤ) ≤ B)
    (budget : let A : ℤ := ↑(k*(k-1)/2 : ℕ) + ↑(if r = 0 then 0 else Nat.sqrt (r-1)+1 : ℕ) - 1
      ((k : ℤ)*k-k-1)*(B-A)^2 + (k+1 : ℤ)*(B-A+r)^2 >
        (k+1 : ℤ)*((k : ℤ)*k-k-1)*(2*k*B*A+A^2-2*B*r)) :
    IsLeast {S : ℤ | ∃ x : Fin (k*k) → ℤ, (∀ i, 0 ≤ x i) ∧
      (∑ i, x i) = k*k*B+r ∧ ∀ u : Finset (Fin (k*k)),
        MonotoneOn x ↑u ∨ AntitoneOn x ↑u → ∑ i ∈ u, x i ≤ S}
      (k*B+↑(k*(k-1)/2 : ℕ)+↑(if r = 0 then 0 else Nat.sqrt (r-1)+1 : ℕ)) := by
  let s := if r = 0 then 0 else Nat.sqrt (r-1)+1
  have hs : s ≤ k := by
    unfold s; split
    · omega
    · exact Nat.sqrt_lt.mpr (by omega)
  have hsq : r ≤ s*s := by
    unfold s; split
    · omega
    · have := Nat.lt_succ_sqrt (r-1); simp only [Nat.succ_eq_add_one] at this; omega
  have least (t : ℕ) (h : t < s) : t*t < r := by
    by_contra! bad
    have hh := Nat.sqrt_lt.mpr (show r-1 < t*t by unfold s at h; split at h <;> omega)
    unfold s at h; split at h <;> omega
  have htri : (1:ℤ) ≤ tri k := by
    rw [tri_eq]
    have hm := Nat.mul_le_mul_left k (show 1 ≤ k-1 by omega)
    omega
  let A : ℤ := tri k + (s : ℤ) - 1
  have ha : 0 ≤ A := by dsimp [A]; omega
  rw [← tri_eq] at hBA budget ⊢
  change A ≤ B at hBA
  change ((k : ℤ)*k-k-1)*(B-A)^2 + (k+1 : ℤ)*(B-A+r)^2 >
    (k+1 : ℤ)*((k : ℤ)*k-k-1)*(2*k*B*A+A^2-2*B*r) at budget
  constructor
  · obtain ⟨x,hx,hm,hc⟩ := attain hb hs hsq
    refine ⟨x,hx,hm,fun u h => hc u ?_⟩
    exact h.imp (up_iff x u).mpr (down_iff x u).mpr
  · rintro S ⟨x,hx,hm,hc⟩
    have hcap : Cap x S := fun u h => hc u (h.imp (up_iff x u).mp (down_iff x u).mp)
    by_contra bad
    have hAS : S ≤ (k:ℤ)*B+A := by
      change ¬ (k:ℤ)*B+tri k+(s:ℤ) ≤ S at bad
      dsimp [A]; omega
    have c : Cap x ((k:ℤ)*B+A) := fun u hu => (hcap u hu).trans hAS
    exact bad (grid_bound hk hx hm hcap
      (short_two_sided hk₂ (by omega) ha (by positivity) hBA budget x hx hm c) hs least)

end Piles
#print axioms Piles.game_two_sided


#print axioms Piles.short_two_sided

