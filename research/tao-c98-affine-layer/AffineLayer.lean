import Mathlib

namespace AffineLayer

abbrev Point := ℤ × ℤ

def area (p q r : Point) : ℤ :=
  (q.1 - p.1) * (r.2 - p.2) - (r.1 - p.1) * (q.2 - p.2)

def GeneralPosition (S : Finset Point) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → p ≠ r → q ≠ r → area p q r ≠ 0

theorem short_direction (n k a : ℕ) (hn : 0 < n) (hk : 0 < k)
    (hsize : n ≤ k * k) :
    ∃ u v : ℤ, u ≠ 0 ∧ |u| ≤ (k : ℤ) ∧ |v| ≤ (k : ℤ) ∧
      (n : ℤ) ∣ u * (a : ℤ) - v := by
  let residue (i : ℕ) := (a * i) % n
  let bucket (i : ℕ) := residue i / k
  have hmaps : Set.MapsTo bucket (↑(Finset.range (k+1)) : Set ℕ)
      (↑(Finset.range k) : Set ℕ) := by
    intro i _
    apply Finset.mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hk).2
    exact (Nat.mod_lt _ hn).trans_le hsize
  have hcards : (Finset.range k).card < (Finset.range (k+1)).card := by simp
  obtain ⟨i, hi, j, hj, hij, hb⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcards hmaps
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  change residue i / k = residue j / k at hb
  have h₁ := Nat.mod_add_div (residue i) k
  have h₂ := Nat.mod_add_div (residue j) k
  rw [hb] at h₁
  have hri := Nat.mod_lt (residue i) hk
  have hrj := Nat.mod_lt (residue j) hk
  refine ⟨(i : ℤ) - j, (residue i : ℤ) - residue j, by omega, ?_, ?_, ?_⟩
  · apply abs_le.mpr
    omega
  · apply abs_le.mpr
    omega
  · refine ⟨((a * i / n : ℕ) : ℤ) - ((a * j / n : ℕ) : ℤ), ?_⟩
    have ei := Nat.mod_add_div (a * i) n
    have ej := Nat.mod_add_div (a * j) n
    have ei' : (residue i : ℤ) + (n : ℤ) * ((a * i / n : ℕ) : ℤ) =
        (a : ℤ) * (i : ℤ) := by exact_mod_cast ei
    have ej' : (residue j : ℤ) + (n : ℤ) * ((a * j / n : ℕ) : ℤ) =
        (a : ℤ) * (j : ℤ) := by exact_mod_cast ej
    linear_combination ej' - ei'

theorem stripe_bound (S : Finset Point) (n u v r : ℤ) (hn : 0 < n) (hu : u ≠ 0)
    (hbox : ∀ p ∈ S, 0 ≤ p.1 ∧ p.1 < n ∧ 0 ≤ p.2 ∧ p.2 < n)
    (hg : GeneralPosition S)
    (hstripe : ∀ p ∈ S, ∃ z : ℤ, u * p.2 - v * p.1 = r + n * z) :
    S.card ≤ 2 * (|u| + |v|).toNat := by
  classical
  let f (p : Point) : ℤ := if h : p ∈ S then Classical.choose (hstripe p h) else 0
  have hf : ∀ p ∈ S, u * p.2 - v * p.1 = r + n * f p := by
    intro p hp
    simpa only [f, dif_pos hp] using Classical.choose_spec (hstripe p hp)
  by_cases hS : S.Nonempty
  · let I := S.image f
    have hI : I.Nonempty := hS.image f
    let m := I.min' hI
    have hm : m ∈ I := Finset.min'_mem I hI
    obtain ⟨s, hs, hfs⟩ := Finset.mem_image.mp (show m ∈ S.image f from hm)
    let d := |u| + |v|
    have hd : 0 < d := add_pos_of_pos_of_nonneg (abs_pos.mpr hu) (abs_nonneg _)
    have hmaps : ∀ p ∈ S, f p ∈ Finset.Ico m (m + d) := by
      intro p hp
      have hmin : m ≤ f p := Finset.min'_le I _ (Finset.mem_image_of_mem f hp)
      have hpbox := hbox p hp
      have hsbox := hbox s hs
      have hx : |p.1 - s.1| ≤ n - 1 := by apply abs_le.mpr <;> omega
      have hy : |p.2 - s.2| ≤ n - 1 := by apply abs_le.mpr <;> omega
      have ha : u * (p.2 - s.2) ≤ |u| * (n - 1) :=
        (le_abs_self _).trans (by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left hy (abs_nonneg _))
      have hb : v * (s.1 - p.1) ≤ |v| * (n - 1) :=
        (le_abs_self _).trans (by
          rw [abs_mul, abs_sub_comm s.1 p.1]
          exact mul_le_mul_of_nonneg_left hx (abs_nonneg _))
      have he : n * (f p - m) = u * (p.2 - s.2) + v * (s.1 - p.1) := by
        rw [← hfs]
        linear_combination (hf s hs) - (hf p hp)
      have hlt : f p - m < d := by
        apply lt_of_mul_lt_mul_left _ (le_of_lt hn)
        have hsum := add_le_add ha hb
        dsimp [d] at *
        nlinarith
      exact Finset.mem_Ico.mpr ⟨hmin, by linarith⟩
    have H : S.card ≤ 2 * (Finset.Ico m (m+d)).card := by
      apply Finset.card_le_mul_card_image_of_maps_to hmaps
      intro z _
      by_contra hz
      obtain ⟨p,q,s,hp,hq,hs,hpq,hps,hqs⟩ :=
        Finset.two_lt_card_iff.mp (by omega : 2 < (S.filter fun p => f p = z).card)
      obtain ⟨hp',hpz⟩ := Finset.mem_filter.mp hp
      obtain ⟨hq',hqz⟩ := Finset.mem_filter.mp hq
      obtain ⟨hs',hsz⟩ := Finset.mem_filter.mp hs
      have hA := hf p hp'
      have hB := hf q hq'
      have hC := hf s hs'
      rw [hpz] at hA
      rw [hqz] at hB
      rw [hsz] at hC
      have heq : u * area p q s = 0 := by
        unfold area
        linear_combination (q.1 - p.1) * hC - (q.1 - p.1) * hA -
          (s.1 - p.1) * hB + (s.1 - p.1) * hA
      exact hg p hp' q hq' s hs' hpq hps hqs ((mul_eq_zero.mp heq).resolve_left hu)
    simpa only [Int.card_Ico, add_sub_cancel_left] using H
  · simp [Finset.not_nonempty_iff_eq_empty.mp hS]

/-- Every single affine congruence layer contains at most 4k points in general
position in the n-square, whenever n ≤ k². No coprimality of the slope is needed. -/
theorem affine_layer_card (S : Finset Point) (n k a : ℕ) (b : ℤ)
    (hn : 0 < n) (hk : 0 < k) (hsize : n ≤ k*k)
    (hbox : ∀ p ∈ S, 0 ≤ p.1 ∧ p.1 < (n : ℤ) ∧ 0 ≤ p.2 ∧ p.2 < (n : ℤ))
    (hg : GeneralPosition S)
    (hgraph : ∀ p ∈ S, (n : ℤ) ∣ p.2 - (a : ℤ) * p.1 - b) :
    S.card ≤ 4*k := by
  obtain ⟨u,v,hu,hub,hvb,t,ht⟩ := short_direction n k a hn hk hsize
  have h := stripe_bound S (n : ℤ) u v (u*b) (by exact_mod_cast hn) hu hbox hg (by
    intro p hp
    obtain ⟨z,hz⟩ := hgraph p hp
    refine ⟨u*z+t*p.1, ?_⟩
    linear_combination u * hz + p.1 * ht)
  have hd : |u| + |v| ≤ ((2*k : ℕ) : ℤ) := by push_cast; linarith
  have hnat : (|u| + |v|).toNat ≤ 2*k := by omega
  omega

end AffineLayer

#print axioms AffineLayer.short_direction
#print axioms AffineLayer.stripe_bound
#print axioms AffineLayer.affine_layer_card
