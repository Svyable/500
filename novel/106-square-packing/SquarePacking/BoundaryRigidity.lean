/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquarePacking.RotationShadow

namespace Erdos106.Packing

open MeasureTheory Finset
variable {n : ℕ}

noncomputable def near (P : Packing n) (h δ : ℝ) : Finset (Fin n) :=
  univ.filter fun i => (P.sq i).bottom ≤ h ∧ (P.sq i).tilt ≤ δ

noncomputable def slice (P : Packing n) (h δ : ℝ) (i : Fin n) : Set ℝ :=
  if i ∈ P.near h δ then
    Set.Ioo ((P.sq i).o.1-(P.sq i).radius) ((P.sq i).o.1+(P.sq i).radius)
  else ∅

theorem slice_mem_inner (P : Packing n) {h δ dmin : ℝ}
    (hδ : 0 < δ) (hd : ∀ i, dmin ≤ (P.sq i).d)
    (hsmall : h+2*δ < dmin/2) (i : Fin n) (x : ℝ) (hx : x ∈ P.slice h δ i) :
    (x,h+2*δ) ∈ (P.sq i).inner := by
  by_cases hi : i ∈ P.near h δ
  · have hi' := hi
    simp only [near, mem_filter, mem_univ, true_and] at hi'
    simp only [slice, ite_eq_left hi, Set.mem_Ioo] at hx
    apply (P.sq i).inner_of_axisBox
    · exact abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · exact (P.sq i).near_axis_vertical (P.inside i) (hd i) hδ hi'.2 hi'.1 hsmall
  · simp [slice, hi] at hx

theorem near_length_le (P : Packing n) {h δ dmin : ℝ}
    (hδ : 0 < δ) (hd : ∀ i, dmin ≤ (P.sq i).d)
    (hsmall : h+2*δ < dmin/2) :
    ∑ i ∈ P.near h δ, (P.sq i).d / (P.sq i).span ≤ 1 := by
  have hs : ∀ i, MeasurableSet (P.slice h δ i) := by
    intro i; unfold slice; split_ifs
    · exact measurableSet_Ioo
    · exact MeasurableSet.empty
  have hdisj : Pairwise fun i j => Disjoint (P.slice h δ i) (P.slice h δ j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hx hy
    exact Set.disjoint_left.mp (P.disjoint hij)
      (P.slice_mem_inner hδ hd hsmall i x hx) (P.slice_mem_inner hδ hd hsmall j x hy)
  have hsub : (⋃ i, P.slice h δ i) ⊆ Set.Icc 0 1 := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    have hp := P.inside i ((P.sq i).inner_subset_closed (P.slice_mem_inner hδ hd hsmall i x hi))
    exact ⟨hp.1, hp.2.1⟩
  have hu : volume (⋃ i, P.slice h δ i) = ∑ i, volume (P.slice h δ i) := by
    rw [measure_iUnion hdisj hs, tsum_fintype]
  have hle := measure_mono (μ := (volume : Measure ℝ)) hsub
  rw [hu, Real.volume_Icc] at hle
  have hv : ∀ i, volume (P.slice h δ i) =
      if i ∈ P.near h δ then ENNReal.ofReal ((P.sq i).d/(P.sq i).span) else 0 := by
    intro i
    by_cases hi : i ∈ P.near h δ
    · rw [slice, ite_eq_left hi, ite_eq_left hi, Real.volume_Ioo]
      congr 1
      unfold Sq.radius
      have hspos : 0 < (P.sq i).span := lt_of_lt_of_le (by norm_num) (P.sq i).span_ge_one
      field_simp
      ring
    · simp [slice, hi]
  simp only [hv] at hle
  rw [← sum_filter] at hle
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => div_nonneg (P.sq i).nonneg (by
    linarith [(P.sq i).span_ge_one]))] at hle
  simpa using hle

theorem near_side_le (P : Packing n) {h δ γ dmin : ℝ}
    (hδ : 0 < δ) (hδγ : δ < γ) (hd : ∀ i, dmin ≤ (P.sq i).d)
    (hsmall : h+2*δ < dmin/2)
    (hgap : ∀ J : Finset (Fin n),
      (∑ i ∈ J, (P.sq i).d) ≤ 1-γ ∨ 1+γ ≤ ∑ i ∈ J, (P.sq i).d) :
    ∑ i ∈ P.near h δ, (P.sq i).d ≤ 1-γ := by
  have hl := P.near_length_le hδ hd hsmall
  have hg : ∑ i ∈ P.near h δ, (P.sq i).d ≤ 1+δ := by
    calc
      _ = ∑ i ∈ P.near h δ, (P.sq i).span*((P.sq i).d/(P.sq i).span) := by
        apply sum_congr rfl
        intro i _
        have hne : (P.sq i).span ≠ 0 := by linarith [(P.sq i).span_ge_one]
        field_simp
      _ ≤ ∑ i ∈ P.near h δ, (1+δ)*((P.sq i).d/(P.sq i).span) := by
        apply sum_le_sum
        intro i hi
        simp only [near, mem_filter, mem_univ, true_and] at hi
        exact mul_le_mul_of_nonneg_right
          (le_trans (P.sq i).span_le_one_add_tilt (by linarith [hi.2]))
          (div_nonneg (P.sq i).nonneg (by linarith [(P.sq i).span_ge_one]))
      _ = (1+δ)*(∑ i ∈ P.near h δ, (P.sq i).d/(P.sq i).span) := by rw [mul_sum]
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ 1+δ by linarith)]
  rcases hgap (P.near h δ) with h | h
  · exact h
  · linarith

noncomputable def shadow (P : Packing n) (h δ : ℝ) (i : Fin n) : Set ℝ :=
  let q := P.sq i
  if h < q.bottom then ∅
  else if i ∈ P.near h δ then Set.Icc (q.o.1-q.d*q.span/2) (q.o.1+q.d*q.span/2)
  else Set.Icc (q.bottomVertex.1-2*h/δ) (q.bottomVertex.1+2*h/δ)

theorem shadow_mem (P : Packing n) {h δ : ℝ} (hδ : 0 < δ) (i : Fin n)
    (p : ℝ × ℝ) (hp : p ∈ (P.sq i).closed) (hy : p.2 ≤ h) :
    p.1 ∈ P.shadow h δ i := by
  have hb := (P.sq i).bottom_le_closed p hp
  have hn : ¬h < (P.sq i).bottom := by linarith
  unfold shadow
  dsimp only
  rw [ite_eq_right hn]
  split_ifs with hi
  · obtain ⟨hl, hh⟩ := abs_le.mp ((P.sq i).abs_x_closed p hp)
    exact ⟨by linarith, by linarith⟩
  · have ht : δ < (P.sq i).tilt := by
      simp only [near, mem_filter, mem_univ, true_and] at hi
      push Not at hi
      exact hi (by linarith)
    obtain ⟨hl, hh⟩ := abs_le.mp ((P.sq i).tilted_shadow hδ ht p hp
      ((P.sq i).bottom_nonneg (P.inside i)) hy)
    exact ⟨by linarith, by linarith⟩

theorem shadow_measurable (P : Packing n) (h δ : ℝ) (i : Fin n) :
    MeasurableSet (P.shadow h δ i) := by
  unfold shadow; dsimp only; split_ifs
  · exact MeasurableSet.empty
  · exact measurableSet_Icc
  · exact measurableSet_Icc

theorem shadow_measure_bound (P : Packing n) {h δ : ℝ} (hh : 0 ≤ h) (hδ : 0 < δ) (i : Fin n) :
    volume (P.shadow h δ i) ≤
    ENNReal.ofReal ((if i ∈ P.near h δ then (P.sq i).d*(P.sq i).span else 0)+4*h/δ) := by
  have hpos : 0 ≤ (P.sq i).d*(P.sq i).span := mul_nonneg (P.sq i).nonneg (by linarith [(P.sq i).span_ge_one])
  have hcost : 0 ≤ 4*h/δ := by positivity
  unfold shadow; dsimp only
  split_ifs with hb hi
  all_goals try simp only [measure_empty, zero_le]
  · rw [Real.volume_Icc, ENNReal.ofReal_le_ofReal_iff (by positivity)]
    linarith
  · rw [Real.volume_Icc, zero_add, ENNReal.ofReal_le_ofReal_iff hcost]
    ring_nf
    exact le_rfl

/-- A boundary subset-sum gap forces a positive area deficit whenever the
two parameters make the displayed deficit positive. No angle discretization. -/
theorem boundary_deficit (P : Packing n) {h δ γ dmin : ℝ}
    (hh : 0 ≤ h) (hh1 : h ≤ 1) (hδ : 0 < δ) (hδγ : δ < γ)
    (hd : ∀ i, dmin ≤ (P.sq i).d) (hsmall : h+2*δ < dmin/2)
    (hgap : ∀ J : Finset (Fin n),
      (∑ i ∈ J, (P.sq i).d) ≤ 1-γ ∨ 1+γ ≤ ∑ i ∈ J, (P.sq i).d) :
    ∑ i, (P.sq i).d^2 ≤ 1-h*(1-(1+δ)*(1-γ)-4*n*h/δ) := by
  classical
  let U := ⋃ i, P.shadow h δ i
  let C := Set.Icc (0:ℝ) 1 \ U
  let R := C ×ˢ Set.Icc (0:ℝ) h
  let V := ⋃ i, (P.sq i).inner
  let B := (1+δ)*(1-γ)+4*n*h/δ
  have hn := P.near_side_le hδ hδγ hd hsmall hgap
  have hg1 : 0 ≤ 1-γ := by
    rcases hgap ∅ with h | h <;> simp at h <;> linarith
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  have hU_le : volume U ≤ ENNReal.ofReal B := by
    have hs : ∑ i ∈ P.near h δ, (P.sq i).d*(P.sq i).span ≤ (1+δ)*(1-γ) := by
      calc
        _ ≤ ∑ i ∈ P.near h δ, (P.sq i).d*(1+δ) := by
          apply sum_le_sum
          intro i hi
          simp only [near, mem_filter, mem_univ, true_and] at hi
          exact mul_le_mul_of_nonneg_left
            (le_trans (P.sq i).span_le_one_add_tilt (by linarith [hi.2])) (P.sq i).nonneg
        _ = (∑ i ∈ P.near h δ, (P.sq i).d)*(1+δ) := by rw [sum_mul]
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hn (show 0 ≤ 1+δ by linarith)]
    have hcost : ∀ i : Fin n, 0 ≤ (if i ∈ P.near h δ then (P.sq i).d*(P.sq i).span else 0)+4*h/δ := by
      intro i
      have hpos : 0 ≤ (P.sq i).d*(P.sq i).span :=
        mul_nonneg (P.sq i).nonneg (by linarith [(P.sq i).span_ge_one])
      split_ifs <;> positivity
    calc
      _ ≤ ∑ i, volume (P.shadow h δ i) := by
        dsimp [U]
        calc
          _ ≤ ∑' i : Fin n, volume (P.shadow h δ i) := measure_iUnion_le _
          _ = _ := tsum_fintype _
      _ ≤ ∑ i : Fin n, ENNReal.ofReal ((if i ∈ P.near h δ then (P.sq i).d*(P.sq i).span else 0)+4*h/δ) :=
        sum_le_sum fun i _ => P.shadow_measure_bound hh hδ i
      _ = ENNReal.ofReal (∑ i : Fin n, ((if i ∈ P.near h δ then (P.sq i).d*(P.sq i).span else 0)+4*h/δ)) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hcost i)]
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← sum_filter]
        have he : (univ : Finset (Fin n)).filter (fun x => x ∈ P.near h δ) = P.near h δ := by
          ext x; simp
        rw [he]
        dsimp [B]
        convert add_le_add_right hs ((n:ℝ)*(4*h/δ)) using 1 <;> ring
  have hUm : MeasurableSet U := MeasurableSet.iUnion (P.shadow_measurable h δ)
  have hCm : MeasurableSet C := measurableSet_Icc.diff hUm
  have hRm : MeasurableSet R := hCm.prod measurableSet_Icc
  have hVm : MeasurableSet V := MeasurableSet.iUnion fun i => (P.sq i).isOpen_inner.measurableSet
  have hCt : volume C ≠ ⊤ := ne_top_of_le_ne_top (by simp : volume (Set.Icc (0:ℝ) 1) ≠ ⊤)
    (measure_mono Set.sdiff_subset)
  have hUt : volume U ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hU_le
  have hcover : Set.Icc (0:ℝ) 1 ⊆ C ∪ U := by
    intro x hx
    by_cases hu : x ∈ U
    · exact Or.inr hu
    · exact Or.inl ⟨hx,hu⟩
  have hC : 1-B ≤ (volume C).toReal := by
    have hle := le_trans (measure_mono (μ := volume) hcover) (measure_union_le C U)
    have hle' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hCt,hUt⟩) hle
    rw [Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_add hCt hUt] at hle'
    have hU' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hU_le
    rw [ENNReal.toReal_ofReal hB] at hU'
    linarith
  have hVR : Disjoint V R := by
    rw [Set.disjoint_left]
    intro p hp hr
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
    have hr' : p.1 ∈ C ∧ p.2 ∈ Set.Icc (0:ℝ) h := hr
    exact hr'.1.2 (Set.mem_iUnion.mpr ⟨i, P.shadow_mem hδ i p ((P.sq i).inner_subset_closed hi) hr'.2.2⟩)
  have hsubset : V ∪ R ⊆ unitSquare := by
    rintro p (hp | hp)
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
      exact P.inside i ((P.sq i).inner_subset_closed hi)
    · have hp' : p.1 ∈ C ∧ p.2 ∈ Set.Icc (0:ℝ) h := hp
      exact ⟨hp'.1.1.1, hp'.1.1.2, hp'.2.1, hp'.2.2.trans hh1⟩
  have hV : volume V = ENNReal.ofReal (∑ i, (P.sq i).d^2) := by
    dsimp [V]
    rw [measure_iUnion P.disjoint (fun i => (P.sq i).isOpen_inner.measurableSet), tsum_fintype]
    simp only [Sq.volume_inner, ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)]
  have hR : volume R = volume C * ENNReal.ofReal h := by
    dsimp [R]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero]
  have hle := measure_mono (μ := volume) hsubset
  rw [measure_union hVR hRm, hV, hR, volume_unitSquare] at hle
  have hle' := ENNReal.toReal_mono (by simp : (1:ENNReal) ≠ ⊤) hle
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hCt ENNReal.ofReal_ne_top),
    ENNReal.toReal_ofReal (sum_nonneg fun i _ => sq_nonneg _),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hh, ENNReal.toReal_one] at hle'
  have hm := mul_le_mul_of_nonneg_right hC hh
  dsimp [B] at hm
  linarith

end Erdos106.Packing
