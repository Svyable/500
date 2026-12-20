import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

namespace ThreeAffine930

def Hits (a b x : ℤ) : Prop := ∃ y : ℤ, a * y = b * x

theorem no_adjacent {a b x : ℤ} (hb : 0 < b) (hba : b < a) :
    Hits a b x → ¬ Hits a b (x + 1) := by
  rintro ⟨u, hu⟩ ⟨v, hv⟩
  have h : a * (v-u) = b := by linear_combination hv - hu
  have ha : 0 < a := by omega
  by_cases h' : 1 ≤ v-u
  · nlinarith [mul_nonneg ha.le (show 0 ≤ v-u-1 by omega)]
  · nlinarith [mul_nonneg ha.le (show 0 ≤ -(v-u) by omega)]

theorem no_odd_gap_two {a b x : ℤ} (hb : 0 < b) (hba : b < a) (hx : x % 2 = 1) :
    Hits a b x → ¬ Hits a b (x + 2) := by
  rintro ⟨u, hu⟩ ⟨v, hv⟩
  have h : a * (v-u) = 2*b := by linear_combination hv - hu
  have ha : 0 < a := by omega
  have h1 : 1 ≤ v-u := by
    by_contra hh
    nlinarith [mul_nonneg ha.le (show 0 ≤ -(v-u) by omega)]
  have h2 : v-u ≤ 1 := by
    by_contra hh
    nlinarith [mul_nonneg ha.le (show 0 ≤ v-u-2 by omega)]
  have he : v-u = 1 := by omega
  rw [he, mul_one] at h
  rw [h] at hu
  have hxe : x = 2*u := by
    have hzero : b * (x - 2*u) = 0 := by linear_combination -hu
    rcases mul_eq_zero.mp hzero with hzero | hzero
    · omega
    · omega
  omega

theorem odd_triplet_escape {a b c x : ℤ}
    (hb : 0 < b) (hba : b < a) (hc : 0 < c) (hca : c < a) (hx : x % 2 = 1) :
    ∃ t, x ≤ t ∧ t ≤ x + 2 ∧ ¬ Hits a b t ∧ ¬ Hits a c t := by
  by_cases hxb : Hits a b x
  · by_cases hxc : Hits a c (x+2)
    · refine ⟨x+1, by omega, by omega, no_adjacent hb hba hxb, ?_⟩
      intro he
      exact no_adjacent (x := x+1) hc hca he (by convert hxc using 1; omega)
    · exact ⟨x+2, by omega, by omega, no_odd_gap_two hb hba hx hxb, hxc⟩
  · by_cases hxc : Hits a c x
    · by_cases hx2b : Hits a b (x+2)
      · refine ⟨x+1, by omega, by omega, ?_, no_adjacent hc hca hxc⟩
        intro he
        exact no_adjacent (x := x+1) hb hba he (by convert hx2b using 1; omega)
      · exact ⟨x+2, by omega, by omega, hx2b, no_odd_gap_two hc hca hx hxc⟩
    · exact ⟨x, by omega, by omega, hxb, hxc⟩

theorem escape_four {a b c x : ℤ} (hb : 0 < b) (hba : b < a) (hc : 0 < c) (hca : c < a) :
    ∃ t, x ≤ t ∧ t ≤ x + 3 ∧ ¬ Hits a b t ∧ ¬ Hits a c t := by
  by_cases hx : x % 2 = 1
  · obtain ⟨t, ht, hu, htb, htc⟩ := odd_triplet_escape hb hba hc hca hx
    exact ⟨t, ht, by omega, htb, htc⟩
  · obtain ⟨t, ht, hu, htb, htc⟩ :=
      odd_triplet_escape (x := x+1) hb hba hc hca (by omega)
    exact ⟨t, by omega, by omega, htb, htc⟩

/-- On the maximal positive slope, one affine zero belongs to neither other block.
Equal-slope blocks are assumed disjoint as intervals of intercepts. -/
theorem maximal_block_has_private_root
    {a b c x X y Y z Z : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hba : b ≤ a) (hcb : c ≤ b) (hx : x + 3 ≤ X)
    (hab : b = a → ∀ t, x ≤ t → t ≤ X → ¬ (y ≤ t ∧ t ≤ Y))
    (hac : c = a → ∀ t, x ≤ t → t ≤ X → ¬ (z ≤ t ∧ t ≤ Z)) :
    ∃ t, x ≤ t ∧ t ≤ X ∧
      (∀ u, y ≤ u → u ≤ Y → a * u ≠ b * t) ∧
      (∀ u, z ≤ u → u ≤ Z → a * u ≠ c * t) := by
  have same {t u : ℤ} (h : a*u = a*t) : u = t := by
    have hh : a*(u-t)=0 := by linear_combination h
    rcases mul_eq_zero.mp hh with hh | hh <;> omega
  by_cases he : b = a
  · have notB (t : ℤ) (hl : x ≤ t) (hr : t ≤ X) :
        ∀ u, y ≤ u → u ≤ Y → a * u ≠ b * t := by
      intro u hlu hru hu
      rw [he] at hu
      have hut := same hu
      exact hab he t hl hr ⟨by simpa [hut] using hlu, by simpa [hut] using hru⟩
    by_cases hec : c = a
    · refine ⟨x, le_rfl, by omega, notB x le_rfl (by omega), ?_⟩
      intro u hlu hru hu
      rw [hec] at hu
      have hut := same hu
      exact hac hec x le_rfl (by omega) ⟨by simpa [hut] using hlu, by simpa [hut] using hru⟩
    · by_cases hh : Hits a c x
      · refine ⟨x+1, by omega, by omega, notB (x+1) (by omega) (by omega), ?_⟩
        intro u _ _ hu
        exact no_adjacent hc (by omega) hh ⟨u,hu⟩
      · exact ⟨x, le_rfl, by omega, notB x le_rfl (by omega), fun u _ _ hu => hh ⟨u,hu⟩⟩
  · obtain ⟨t, hl, hr, htB, htC⟩ := escape_four (a:=a) (b:=b) (c:=c) (x:=x) hb (by omega) hc (by omega)
    exact ⟨t,hl,by omega,fun u _ _ hu => htB ⟨u,hu⟩,fun u _ _ hu => htC ⟨u,hu⟩⟩

/-- Two consecutive intercepts already suffice against one other affine block. -/
theorem two_blocks_private_root
    {a b x X y Y : ℤ} (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a)
    (hx : x + 1 ≤ X)
    (hab : b = a → ∀ t, x ≤ t → t ≤ X → ¬ (y ≤ t ∧ t ≤ Y)) :
    ∃ t, x ≤ t ∧ t ≤ X ∧ (∀ u, y ≤ u → u ≤ Y → a * u ≠ b * t) := by
  by_cases he : b = a
  · refine ⟨x, le_rfl, by omega, ?_⟩
    intro u hlu hru hu
    rw [he] at hu
    have hh : a*(u-x)=0 := by linear_combination hu
    have hut : u = x := by rcases mul_eq_zero.mp hh with hh | hh <;> omega
    exact hab he x le_rfl (by omega) ⟨by simpa [hut] using hlu, by simpa [hut] using hru⟩
  · by_cases h : Hits a b x
    · exact ⟨x+1, by omega, hx, fun u _ _ hu => no_adjacent hb (by omega) h ⟨u,hu⟩⟩
    · exact ⟨x, le_rfl, by omega, fun u _ _ hu => h ⟨u,hu⟩⟩

/-- The unrestricted root-grid lemma cannot use only three consecutive intercepts. -/
theorem three_grid_sharp :
    ∀ t : ℤ, 2 ≤ t → t ≤ 4 → Hits 6 3 t ∨ Hits 6 2 t := by
  intro t hl hr
  have h : t = 2 ∨ t = 3 ∨ t = 4 := by omega
  rcases h with rfl | rfl | rfl
  · exact Or.inl ⟨1, by decide⟩
  · exact Or.inr ⟨1, by decide⟩
  · exact Or.inl ⟨2, by decide⟩

#print axioms escape_four
#print axioms maximal_block_has_private_root
#print axioms two_blocks_private_root
#print axioms three_grid_sharp
end ThreeAffine930
