module

public import Solution
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Sqrt

@[expose] public section
namespace ScaledTilt

private theorem choose_cells {k q : ℕ} (hq : q ≤ k+1)
    (budget : q*q ≤ 2*k+1) :
    ∃ f : Grid k ↪ Grid (k+1), ∀ i, q ≤ (f i).1.val ∨ q ≤ (f i).2.val := by
  classical
  let cut : Grid q ↪ Grid (k+1) :=
    ⟨fun p => (p.1.castLE hq, p.2.castLE hq), by
      intro p p' e
      exact Prod.ext (Fin.ext (congrArg (fun x : Grid (k+1) => x.1.val) e))
        (Fin.ext (congrArg (fun x : Grid (k+1) => x.2.val) e))⟩
  let rem : Finset (Grid (k+1)) := Finset.univ \ Finset.univ.map cut
  have hcount : (Fintype.card (Grid k)) ≤ Fintype.card ↥rem := by
    rw [Fintype.card_coe, show rem = Finset.univ \ Finset.univ.map cut from rfl,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_map]
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega
  let f : Grid k ↪ ↥rem := Classical.choice (Function.Embedding.nonempty_of_card_le hcount)
  let g : Grid k ↪ Grid (k+1) :=
    ⟨fun i => (f i).val, fun _ _ h => f.injective (Subtype.ext h)⟩
  refine ⟨g, fun i => ?_⟩
  by_contra! h
  have hm : (f i).val ∈ rem := (f i).property
  have bad := (Finset.mem_sdiff.mp hm).2
  apply bad
  apply Finset.mem_map.mpr
  refine ⟨(⟨(g i).1.val, h.1⟩,⟨(g i).2.val, h.2⟩), Finset.mem_univ _, ?_⟩
  exact Prod.ext (Fin.ext rfl) (Fin.ext rfl)

/-- If the integer q-cell corner fits, an aligned extra square of side b ≤ q
fits in a square of side k+1 together with k² aligned unit squares. -/
theorem corner_attainment {k q : ℕ} {b : ℝ} (_hb : 0 < b) (hbq : b ≤ q)
    (hq : q ≤ k+1) (budget : q*q ≤ 2*k+1) :
    Nonempty (Packing k b 1 0 ((k : ℝ)+1)) := by
  obtain ⟨f,hf⟩ := choose_cells hq budget
  have hq' : (q : ℝ) ≤ (k : ℝ)+1 := by exact_mod_cast hq
  refine ⟨⟨fun i => (((f i).1.val : ℝ), ((f i).2.val : ℝ)),
    (b/2,b/2), ?_, ?_, ?_, ?_⟩⟩
  · intro i
    have x : ((f i).1.val : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast (f i).1.isLt
    have y : ((f i).2.val : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast (f i).2.isLt
    exact ⟨Nat.cast_nonneg _,x,Nat.cast_nonneg _,y⟩
  · intro i j ne p hi hj
    have unique (a z : ℕ) (x : ℝ) (h₁ : (a : ℝ) < x) (h₂ : x < (a : ℝ)+1)
        (h₃ : (z : ℝ) < x) (h₄ : x < (z : ℝ)+1) : a = z := by
      rcases lt_trichotomy a z with h|h|h
      · have cast : (a : ℝ)+1 ≤ (z : ℝ) := by exact_mod_cast h
        linarith
      · exact h
      · have cast : (z : ℝ)+1 ≤ (a : ℝ) := by exact_mod_cast h
        linarith
    exact ne (f.injective (Prod.ext (Fin.ext (unique _ _ _ hi.1 hi.2.1 hj.1 hj.2.1))
      (Fin.ext (unique _ _ _ hi.2.2.1 hi.2.2.2 hj.2.2.1 hj.2.2.2))))
  · intro p hp
    have hbox : |p.1-b/2| ≤ b/2 ∧ |p.2-b/2| ≤ b/2 := by
      simpa [tiltedClosed] using hp
    have hx := abs_le.mp hbox.1
    have hy := abs_le.mp hbox.2
    exact ⟨by linarith [hx.1],by linarith [hx.2],by linarith [hy.1],by linarith [hy.2]⟩
  · intro i p hi hp
    have hbox : |p.1-b/2| < b/2 ∧ |p.2-b/2| < b/2 := by
      simpa [tilted] using hp
    rcases hf i with hx|hy
    · have hxr : (q : ℝ) ≤ ((f i).1.val : ℝ) := by exact_mod_cast hx
      have hi' := hi.1
      change ((f i).1.val : ℝ) < p.1 at hi'
      linarith [(abs_lt.mp hbox.1).2]
    · have hyr : (q : ℝ) ≤ ((f i).2.val : ℝ) := by exact_mod_cast hy
      have hi' := hi.2.2.1
      change ((f i).2.val : ℝ) < p.2 at hi'
      linarith [(abs_lt.mp hbox.2).2]

/-- The exact free-angle optimum past the first kink stays k+1 for the
entire range allowed by the corner-cell budget. -/
theorem optimum_plateau {k q : ℕ} {b r : ℝ} (hk : 2 ≤ k) (hr : 0 < r)
    (hr₂ : 2*r^2=1) (hbr : r+r ≤ b) (hbq : b ≤ q) (hq : q ≤ k+1)
    (budget : q*q ≤ 2*k+1) :
    IsLeast {L : ℝ | ∃ c s : ℝ, 0 ≤ c ∧ 0 ≤ s ∧ c^2+s^2=1 ∧
      Nonempty (Packing k b c s L)} ((k : ℝ)+1) := by
  have hb : 0 < b := by linarith
  refine ⟨⟨1,0,by norm_num,by norm_num,by norm_num,
    corner_attainment hb hbq hq budget⟩,?_⟩
  rintro L ⟨c,s,hc,hs,hu,⟨P⟩⟩
  have hcs : 0 < c+s := by
    by_contra! h
    have h₁ : c = 0 := by linarith
    have h₂ : s = 0 := by linarith
    simp [h₁,h₂] at hu
  have hsq : (c+s)^2 ≤ 2 := by nlinarith [sq_nonneg (c-s)]
  have hangle : c+s ≤ r+r := by
    by_contra! h
    nlinarith [mul_pos (show 0 < c+s-(r+r) by linarith)
      (show 0 < c+s+(r+r) by linarith)]
  have hdiv : 1 ≤ b/(c+s) := (le_div_iff₀ hcs).2 (by linarith)
  simpa only [min_eq_left hdiv] using lower_truncated (by omega) hb hc hs hu P

/-- The exact formula below and across the plateau, with r=1/√2. -/
theorem optimum_kink {k q : ℕ} {b r : ℝ} (hk : 2 ≤ k) (hr : 0 < r)
    (hr₂ : 2*r^2=1) (hb : 0 < b) (hbq : b ≤ q) (hq : q ≤ k+1)
    (budget : q*q ≤ 2*k+1) :
    IsLeast {L : ℝ | ∃ c s : ℝ, 0 ≤ c ∧ 0 ≤ s ∧ c^2+s^2=1 ∧
      Nonempty (Packing k b c s L)} ((k : ℝ)+min 1 (b*r)) := by
  by_cases h : b ≤ r+r
  · have le : b*r ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right h hr.le]
    simpa only [min_eq_right le] using optimum_free hk hr hr₂ hb h
  · have h' : r+r ≤ b := by linarith
    have le : 1 ≤ b*r := by nlinarith [mul_le_mul_of_nonneg_right h' hr.le]
    simpa only [min_eq_left le] using optimum_plateau hk hr hr₂ h' hbq hq budget

/-- Direct form: the plateau construction works through floor √(2k+1). -/
theorem optimum_floor {k : ℕ} {b r : ℝ} (hk : 2 ≤ k) (hr : 0 < r)
    (hr₂ : 2*r^2=1) (hb : 0 < b) (hbq : b ≤ (Nat.sqrt (2*k+1) : ℝ)) :
    IsLeast {L : ℝ | ∃ c s : ℝ, 0 ≤ c ∧ 0 ≤ s ∧ c^2+s^2=1 ∧
      Nonempty (Packing k b c s L)} ((k : ℝ)+min 1 (b*r)) := by
  have hsq : 2*k+1 < (k+2)*(k+2) := by nlinarith [Nat.zero_le (k*k)]
  have h := Nat.sqrt_lt.mpr hsq
  exact optimum_kink hk hr hr₂ hb hbq (by omega) (Nat.sqrt_le _)

/-- Sixteen unit squares and one square of any side from √2 through 3
have exact free-angle container side 5. -/
theorem sixteen_plateau {b r : ℝ} (hr : 0 < r) (hr₂ : 2*r^2=1)
    (hbr : r+r ≤ b) (hb : b ≤ 3) :
    IsLeast {L : ℝ | ∃ c s : ℝ, 0 ≤ c ∧ 0 ≤ s ∧ c^2+s^2=1 ∧
      Nonempty (Packing 4 b c s L)} 5 := by
  have hfive : ((4 : ℕ) : ℝ) + 1 = 5 := by norm_num
  rw [← hfive]
  exact optimum_plateau (k:=4) (q:=3) (by decide) hr hr₂ hbr
    (by simpa using hb) (by decide) (by decide)

#print axioms ScaledTilt.corner_attainment
#print axioms ScaledTilt.optimum_plateau
#print axioms ScaledTilt.optimum_kink
#print axioms ScaledTilt.optimum_floor
#print axioms ScaledTilt.sixteen_plateau
end ScaledTilt
end

