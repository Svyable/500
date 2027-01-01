module

public import Mathlib

@[expose] public section

/-!
# Exact finite candidates for a fixed-shape truncated Lennard–Jones energy

The inverse sixth power of a common dilation is the coordinate `t`, and
`x i` is the positive inverse sixth power of an existing pair distance in
sigma units. The common cutoff corresponds to `c = (sigma / rc)^6`.
The formula is in units of 4 epsilon. It follows LeanLJ.Function.LJ's
inclusive hard cutoff, not a shifted-force or periodic-box deformation
model. On each active mask the energy is quadratic. At a newly activated
pair the contribution is nonpositive if `0 < c ≤ 1`.

Classical scale completion: Kat, *Quantitative stability of the 13-atom
Lennard–Jones icosahedron*, §1.1 (Hexagon 2701.00025v1).
Cutoff model reference: Ugwuanyi et al., arXiv:2505.09095v2, LeanLJ at
7ef4fe84a4f29a502663a55daa2358e893df83b3. No donor code copied.
This is a fixed-distance-shape optimization, not a global cluster theorem.
-/

noncomputable section
open scoped BigOperators

namespace LJCutoffScale

variable {ι : Type*}

/-- Inverse sixth power threshold for inclusion of a pair. -/
def threshold (x : ι → ℝ) (c : ℝ) (i : ι) : ℝ := c / x i

/-- Pair indices inside the inclusive cutoff. -/
def active (s : Finset ι) (x : ι → ℝ) (c t : ℝ) : Finset ι := by
  classical
  exact s.filter (fun i => threshold x c i ≤ t)

def repulsion (s : Finset ι) (x : ι → ℝ) : ℝ := ∑ i ∈ s, (x i) ^ 2

def attraction (s : Finset ι) (x : ι → ℝ) : ℝ := ∑ i ∈ s, x i

def vertex (s : Finset ι) (x : ι → ℝ) : ℝ :=
  attraction s x / (2 * repulsion s x)

def raw (s : Finset ι) (x : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ s, ((x i * t) ^ 2 - x i * t)

def energy (s : Finset ι) (x : ι → ℝ) (c t : ℝ) : ℝ :=
  raw (active s x c t) x t

theorem mem_active (s : Finset ι) (x : ι → ℝ) (c t : ℝ) (i : ι) :
    i ∈ active s x c t ↔ i ∈ s ∧ threshold x c i ≤ t := by
  classical
  simp [active]

theorem active_mono (s : Finset ι) (x : ι → ℝ) (c : ℝ) {u v : ℝ}
    (h : u ≤ v) : active s x c u ⊆ active s x c v := by
  intro i hi
  obtain ⟨his, hit⟩ := (mem_active s x c u i).1 hi
  exact (mem_active s x c v i).2 ⟨his, hit.trans h⟩

theorem raw_quadratic (s : Finset ι) (x : ι → ℝ) (t : ℝ) :
    raw s x t = repulsion s x * t ^ 2 - attraction s x * t := by
  unfold raw repulsion attraction
  simp only [mul_pow, Finset.sum_sub_distrib, Finset.sum_mul]

theorem raw_complete_square (s : Finset ι) (x : ι → ℝ) (t : ℝ)
    (ha : 0 < repulsion s x) :
    raw s x t = repulsion s x * (t - vertex s x) ^ 2 -
      (attraction s x) ^ 2 / (4 * repulsion s x) := by
  rw [raw_quadratic]
  unfold vertex
  field_simp [ne_of_gt ha]
  ring

theorem repulsion_pos (s : Finset ι) (x : ι → ℝ)
    (hs : s.Nonempty) (hx : ∀ i ∈ s, 0 < x i) : 0 < repulsion s x := by
  unfold repulsion
  exact Finset.sum_pos (fun i hi => sq_pos_of_pos (hx i hi)) hs

theorem attraction_pos (s : Finset ι) (x : ι → ℝ)
    (hs : s.Nonempty) (hx : ∀ i ∈ s, 0 < x i) : 0 < attraction s x := by
  unfold attraction
  exact Finset.sum_pos hx hs

theorem raw_left (s : Finset ι) (x : ι → ℝ) {u v : ℝ}
    (ha : 0 < repulsion s x) (huv : u ≤ v) (hv : v ≤ vertex s x) :
    raw s x v ≤ raw s x u := by
  have hp := mul_nonneg (sub_nonneg.mpr huv)
    (show 0 ≤ 2 * vertex s x - u - v by linarith)
  have hs : (v - vertex s x) ^ 2 ≤ (u - vertex s x) ^ 2 := by
    nlinarith only [hp]
  rw [raw_complete_square s x v ha, raw_complete_square s x u ha]
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left hs ha.le) _

theorem raw_right (s : Finset ι) (x : ι → ℝ) {u v : ℝ}
    (ha : 0 < repulsion s x) (huv : u ≤ v) (hu : vertex s x ≤ u) :
    raw s x u ≤ raw s x v := by
  have hp := mul_nonneg (sub_nonneg.mpr huv)
    (show 0 ≤ u + v - 2 * vertex s x by linarith)
  have hs : (u - vertex s x) ^ 2 ≤ (v - vertex s x) ^ 2 := by
    nlinarith only [hp]
  rw [raw_complete_square s x u ha, raw_complete_square s x v ha]
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left hs ha.le) _

/-- Adding only new boundary pairs cannot raise the energy when rc ≥ sigma. -/
theorem raw_boundary_le (S T : Finset ι) (x : ι → ℝ) (c u : ℝ)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hST : S ⊆ T)
    (hx : ∀ i ∈ T, 0 < x i)
    (hb : ∀ i ∈ T, i ∉ S → threshold x c i = u) :
    raw T x u ≤ raw S x u := by
  classical
  have hneg : ∀ i ∈ T \ S, (x i * u) ^ 2 - x i * u ≤ 0 := by
    intro i hi
    obtain ⟨hiT, hiS⟩ := Finset.mem_sdiff.mp hi
    have hiu := hb i hiT hiS
    have he : x i * u = c := by
      rw [← hiu]
      unfold threshold
      rw [mul_comm, div_mul_cancel₀ _ (ne_of_gt (hx i hiT))]
    rw [he]
    nlinarith only [mul_nonneg hc (sub_nonneg.mpr hc1)]
  have hsum : (∑ i ∈ T \ S, ((x i * u) ^ 2 - x i * u)) ≤ 0 :=
    Finset.sum_nonpos hneg
  have hsplit := Finset.sum_sdiff hST (f := fun i => ((x i * u) ^ 2 - x i * u))
  unfold raw
  linarith

/-- One threshold and one stationary candidate per pair, plus an empty mask. -/
def candidates (s : Finset ι) (x : ι → ℝ) (c : ℝ) : Finset ℝ := by
  classical
  exact insert 0 (s.image (threshold x c) ∪
    s.image (fun i => vertex (active s x c (threshold x c i)) x))

theorem threshold_candidate (s : Finset ι) (x : ι → ℝ) (c : ℝ)
    {i : ι} (hi : i ∈ s) : threshold x c i ∈ candidates s x c := by
  classical
  unfold candidates
  exact Finset.mem_insert_of_mem (Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨i, hi, rfl⟩))

theorem vertex_candidate (s : Finset ι) (x : ι → ℝ) (c : ℝ)
    {i : ι} (hi : i ∈ s) :
    vertex (active s x c (threshold x c i)) x ∈ candidates s x c := by
  classical
  unfold candidates
  exact Finset.mem_insert_of_mem (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨i, hi, rfl⟩))

theorem energy_zero (s : Finset ι) (x : ι → ℝ) (c : ℝ)
    (hc : 0 < c) (hx : ∀ i ∈ s, 0 < x i) : energy s x c 0 = 0 := by
  classical
  have he : active s x c 0 = ∅ := by
    ext i
    simp only [Finset.notMem_empty, iff_false]
    intro hi
    obtain ⟨his, hi0⟩ := (mem_active s x c 0 i).1 hi
    have hpos : 0 < threshold x c i := div_pos hc (hx i his)
    exact (not_lt_of_ge hi0) hpos
  simp [energy, he, raw]

/-- Every scale is dominated by a breakpoint or a stationary value on a mask. -/
theorem candidate_dominates (s : Finset ι) (x : ι → ℝ) (c t : ℝ)
    (hc : 0 < c) (hc1 : c ≤ 1) (hx : ∀ i ∈ s, 0 < x i) :
    ∃ u ∈ candidates s x c, energy s x c u ≤ energy s x c t := by
  classical
  let S := active s x c t
  by_cases hS : S.Nonempty
  · obtain ⟨i, hiS, hiMax⟩ := Finset.exists_max_image S (threshold x c) hS
    let L := threshold x c i
    have his : i ∈ s := ((mem_active s x c t i).1 hiS).1
    have hLt : L ≤ t := ((mem_active s x c t i).1 hiS).2
    have hLS : active s x c L = S := by
      apply Finset.Subset.antisymm
      · exact active_mono s x c hLt
      · intro j hj
        exact (mem_active s x c L j).2
          ⟨((mem_active s x c t j).1 hj).1, hiMax j hj⟩
    have hxa : ∀ j ∈ S, 0 < x j := fun j hj =>
      hx j ((mem_active s x c t j).1 hj).1
    have ha := repulsion_pos S x hS hxa
    let v := vertex S x
    have hvc : v ∈ candidates s x c := by
      have h := vertex_candidate s x c his
      change vertex (active s x c L) x ∈ candidates s x c at h
      rwa [hLS] at h
    by_cases hvt : v ≤ t
    · by_cases hLv : L ≤ v
      · have hvs : active s x c v = S := by
          apply Finset.Subset.antisymm
          · exact active_mono s x c hvt
          · rw [← hLS]
            exact active_mono s x c hLv
        refine ⟨v, hvc, ?_⟩
        change raw (active s x c v) x v ≤ raw S x t
        rw [hvs]
        exact raw_right S x ha hvt le_rfl
      · refine ⟨L, threshold_candidate s x c his, ?_⟩
        change raw (active s x c L) x L ≤ raw S x t
        rw [hLS]
        exact raw_right S x ha hLt (le_of_lt (lt_of_not_ge hLv))
    · have htv : t < v := lt_of_not_ge hvt
      let T := s.filter (fun j => t < threshold x c j ∧ threshold x c j ≤ v)
      by_cases hT : T.Nonempty
      · obtain ⟨j, hjT, hjMin⟩ := Finset.exists_min_image T (threshold x c) hT
        let u := threshold x c j
        have hjdata := Finset.mem_filter.mp hjT
        have htu : t < u := hjdata.2.1
        have huv : u ≤ v := hjdata.2.2
        have hsub : S ⊆ active s x c u := active_mono s x c htu.le
        have hbound : ∀ k ∈ active s x c u, k ∉ S → threshold x c k = u := by
          intro k hk hkS
          obtain ⟨hks, hku⟩ := (mem_active s x c u k).1 hk
          have htk : t < threshold x c k := by
            by_contra hn
            exact hkS ((mem_active s x c t k).2 ⟨hks, le_of_not_gt hn⟩)
          have hkT : k ∈ T := Finset.mem_filter.mpr ⟨hks, htk, hku.trans huv⟩
          exact le_antisymm hku (hjMin k hkT)
        have hdrop := raw_boundary_le S (active s x c u) x c u hc.le hc1 hsub
          (fun k hk => hx k ((mem_active s x c u k).1 hk).1) hbound
        exact ⟨u, threshold_candidate s x c hjdata.1,
          hdrop.trans (raw_left S x ha htu.le huv)⟩
      · have hvs : active s x c v = S := by
          apply Finset.Subset.antisymm
          · intro j hj
            obtain ⟨hjs, hjv⟩ := (mem_active s x c v j).1 hj
            by_contra hnot
            have htj : t < threshold x c j := by
              by_contra hn
              exact hnot ((mem_active s x c t j).2 ⟨hjs, le_of_not_gt hn⟩)
            exact hT ⟨j, Finset.mem_filter.mpr ⟨hjs, htj, hjv⟩⟩
          · exact active_mono s x c htv.le
        refine ⟨v, hvc, ?_⟩
        change raw (active s x c v) x v ≤ raw S x t
        rw [hvs]
        exact raw_left S x ha htv.le le_rfl
  · have hE : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    refine ⟨0, by simp [candidates], ?_⟩
    rw [energy_zero s x c hc hx]
    change 0 ≤ raw S x t
    simp [hE, raw]

/-- A finite candidate achieves the minimum over all real scale coordinates. -/
theorem finite_exact_minimum (s : Finset ι) (x : ι → ℝ) (c : ℝ)
    (hc : 0 < c) (hc1 : c ≤ 1) (hx : ∀ i ∈ s, 0 < x i) :
    ∃ u ∈ candidates s x c, ∀ t, energy s x c u ≤ energy s x c t := by
  classical
  have hne : (candidates s x c).Nonempty := ⟨0, by simp [candidates]⟩
  obtain ⟨u, hu, hmin⟩ := Finset.exists_min_image _ (energy s x c) hne
  refine ⟨u, hu, fun t => ?_⟩
  obtain ⟨v, hv, hle⟩ := candidate_dominates s x c t hc hc1 hx
  exact (hmin v hv).trans hle

theorem candidates_card (s : Finset ι) (x : ι → ℝ) (c : ℝ) :
    (candidates s x c).card ≤ 2 * s.card + 1 := by
  classical
  unfold candidates
  have h1 := Finset.card_insert_le 0
    (s.image (threshold x c) ∪ s.image (fun i => vertex (active s x c (threshold x c i)) x))
  have h2 := Finset.card_union_le (s.image (threshold x c))
    (s.image (fun i => vertex (active s x c (threshold x c i)) x))
  have h3 : (s.image (threshold x c)).card ≤ s.card := Finset.card_image_le
  have h4 : (s.image (fun i => vertex (active s x c (threshold x c i)) x)).card ≤ s.card :=
    Finset.card_image_le
  omega


theorem candidate_nonneg (s : Finset ι) (x : ι → ℝ) (c : ℝ)
    (hc : 0 < c) (hx : ∀ i ∈ s, 0 < x i)
    {u : ℝ} (hu : u ∈ candidates s x c) : 0 ≤ u := by
  classical
  unfold candidates at hu
  rcases Finset.mem_insert.mp hu with rfl | hu
  · exact le_rfl
  rcases Finset.mem_union.mp hu with hu | hu
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
    exact (div_pos hc (hx i hi)).le
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
    let S := active s x c (threshold x c i)
    have hiS : i ∈ S := (mem_active s x c _ i).2 ⟨hi, le_rfl⟩
    have hxS : ∀ j ∈ S, 0 < x j := fun j hj =>
      hx j ((mem_active s x c _ j).1 hj).1
    exact (div_pos (attraction_pos S x ⟨i, hiS⟩ hxS)
      (mul_pos (by norm_num) (repulsion_pos S x ⟨i, hiS⟩ hxS))).le

/-- For positive cutoff, even the empty-mask minimum has a physical t>0 witness. -/
theorem empty_mask_positive (s : Finset ι) (x : ι → ℝ) (c : ℝ)
    (hc : 0 < c) (hx : ∀ i ∈ s, 0 < x i) :
    ∃ t > 0, active s x c t = ∅ := by
  classical
  by_cases hs : s.Nonempty
  · obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image s (threshold x c) hs
    have hpos : 0 < threshold x c i := div_pos hc (hx i hi)
    refine ⟨threshold x c i / 2, by linarith, ?_⟩
    ext j
    simp only [Finset.notMem_empty, iff_false]
    intro hj
    obtain ⟨hjs, hjt⟩ := (mem_active s x c _ j).1 hj
    have hjmin := hmin j hjs
    linarith
  · have hse : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    exact ⟨1, by norm_num, by simp [hse, active]⟩

/-- The finite minimum yields an actual positive inverse-sixth scale. -/
theorem positive_exact_minimum (s : Finset ι) (x : ι → ℝ) (c : ℝ)
    (hc : 0 < c) (hc1 : c ≤ 1) (hx : ∀ i ∈ s, 0 < x i) :
    ∃ u > 0, ∀ t > 0, energy s x c u ≤ energy s x c t := by
  obtain ⟨u, hu, hmin⟩ := finite_exact_minimum s x c hc hc1 hx
  have hnn := candidate_nonneg s x c hc hx hu
  rcases eq_or_lt_of_le hnn with hzero | hpos
  · obtain ⟨v, hv, hmask⟩ := empty_mask_positive s x c hc hx
    refine ⟨v, hv, fun t _ => ?_⟩
    have h := hmin t
    rw [← hzero, energy_zero s x c hc hx] at h
    simpa [energy, hmask, raw] using h
  · exact ⟨u, hpos, fun t _ => hmin t⟩

/-- If the cutoff lies below sigma, every included pair is repulsive. -/
theorem short_cutoff_nonneg (s : Finset ι) (x : ι → ℝ) (c t : ℝ)
    (hc : 1 ≤ c) (hx : ∀ i ∈ s, 0 < x i) : 0 ≤ energy s x c t := by
  unfold energy raw
  apply Finset.sum_nonneg
  intro i hi
  obtain ⟨his, hit⟩ := (mem_active s x c t i).1 hi
  have hxt : c ≤ x i * t := by
    rw [threshold, div_le_iff₀ (hx i his)] at hit
    nlinarith
  have h1 : 1 ≤ x i * t := hc.trans hxt
  nlinarith only [mul_nonneg (show 0 ≤ x i * t by linarith) (sub_nonneg.mpr h1)]

/-- Two unequal inverse-distance weights give a different cutoff optimum. -/
theorem cutoff_changes_uncut_optimum :
    let x : ℕ → ℝ := fun i => if i = 0 then 1 else 1 / 64
    let s : Finset ℕ := {0, 1}
    energy s x (64 / 729) (1 / 2) <
      energy s x (64 / 729) (vertex s x) := by
  norm_num [energy, active, threshold, raw, vertex, attraction, repulsion,
    Finset.filter_insert, Finset.filter_singleton, Finset.sum_insert]

end LJCutoffScale

#print axioms LJCutoffScale.mem_active
#print axioms LJCutoffScale.active_mono
#print axioms LJCutoffScale.raw_quadratic
#print axioms LJCutoffScale.raw_complete_square
#print axioms LJCutoffScale.repulsion_pos
#print axioms LJCutoffScale.attraction_pos
#print axioms LJCutoffScale.raw_left
#print axioms LJCutoffScale.raw_right
#print axioms LJCutoffScale.raw_boundary_le
#print axioms LJCutoffScale.threshold_candidate
#print axioms LJCutoffScale.vertex_candidate
#print axioms LJCutoffScale.energy_zero
#print axioms LJCutoffScale.candidate_dominates
#print axioms LJCutoffScale.finite_exact_minimum
#print axioms LJCutoffScale.candidates_card
#print axioms LJCutoffScale.candidate_nonneg
#print axioms LJCutoffScale.empty_mask_positive
#print axioms LJCutoffScale.positive_exact_minimum
#print axioms LJCutoffScale.short_cutoff_nonneg
#print axioms LJCutoffScale.cutoff_changes_uncut_optimum
