import TripleGeneral
import FixedDecision

namespace PrimePatterns.Triples
open Finset PrimePatterns.Selection

/-- When m = 3c - 1, one color of the last vertex can be spared.
The second vertex of any incident triple already carries that color. -/
theorem endpoint {a b p q c : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hc : a+b+a+1 = 3*c) {W : Finset ℕ} (hw : Costs (shape a b) W p q) :
    (a+b+a)*p*W.card+q < c*q*W.card := by
  let m := a+b+a
  have hm : 0 < m := by unfold m; omega
  have nz : W.Nonempty := by
    by_contra hn
    have he := not_nonempty_iff_eq_empty.mp hn
    have h := hw ∅ (empty_subset _) (by
      rintro ⟨z,hz⟩
      exact notMem_empty _ (hz 0 (by simp [shape])))
    simp [he] at h
  let R := W.max' nz
  let t := (R+a*(3*(c-1)))%m
  let F := deletions W a m c
  have ht : t ∈ range m := mem_range.mpr (Nat.mod_lt _ hm)
  have hR : R ∈ F t := mem_filter.mpr ⟨W.max'_mem nz,
    mem_image.mpr ⟨c-1,mem_range.mpr (by omega),rfl⟩⟩
  obtain ⟨none,cnt⟩ := color_family hab (show a+b+a ≤ 3*c by omega) W
  have sub (i) : F i ⊆ W := filter_subset _ _
  have save : ¬ Contains (W \ (F t).erase R) (shape a b) := by
    rintro ⟨z,hz⟩
    have endpt := mem_sdiff.mp (hz (a+b) (by simp [shape]))
    have high : z+(a+b) ≤ R := W.le_max' _ endpt.1
    by_cases he : z+(a+b) = R
    · obtain ⟨hw',hx⟩ := mem_sdiff.mp (hz a (by simp [shape]))
      apply hx
      refine mem_erase.mpr ⟨by omega,mem_filter.mpr ⟨hw',?_⟩⟩
      refine mem_image.mpr ⟨0,mem_range.mpr (by omega),?_⟩
      have ar : R+a*(3*(c-1)) = z+a + (a-1)*m := by
        have h1 : a*(3*(c-1))+a+a = a*m := by
          rw [← Nat.mul_succ,← Nat.mul_succ]
          congr 1
          unfold m
          omega
        have h2 : (a-1)*m+m = a*m := by
          rw [← Nat.succ_mul,Nat.sub_add_cancel ha]
        unfold m at h1 h2
        omega
      unfold t
      rw [ar,Nat.add_mul_mod_self_right]
      simp
    apply none t ht
    refine ⟨z,?_⟩
    intro u hu
    obtain ⟨huW,hout⟩ := mem_sdiff.mp (hz u hu)
    refine mem_sdiff.mpr ⟨huW,fun h => hout (mem_erase.mpr ⟨?_,h⟩)⟩
    simp only [shape,mem_insert,mem_singleton] at hu
    omega
  have extra : p*W.card+q < q*(F t).card := by
    have h := hw _ sdiff_subset save
    rw [Finset.sdiff_sdiff_eq_self ((erase_subset _ _).trans (sub t))] at h
    have he : q*((F t).erase R).card+q = q*(F t).card := by
      rw [← Nat.mul_succ,card_erase_add_one hR]
    rw [← he]
    omega
  have rest (i) (hi : i ∈ (range m).erase t) : p*W.card ≤ q*(F i).card := by
    have h := hw _ sdiff_subset (none i (mem_erase.mp hi).2)
    rw [Finset.sdiff_sdiff_eq_self (sub i)] at h
    exact h.le
  have sumcost : (∑ _i ∈ range m, p*W.card)+q < ∑ i ∈ range m, q*(F i).card := by
    rw [← sum_erase_add _ _ ht,← sum_erase_add _ (fun i => q*(F i).card) ht,Nat.add_assoc]
    exact Nat.add_lt_add_of_le_of_lt (sum_le_sum rest) extra
  rw [sum_const,Nat.nsmul_eq_mul,card_range,← Nat.mul_assoc,← Finset.mul_sum] at sumcost
  have h := lt_of_lt_of_le sumcost (Nat.mul_le_mul_left q cnt)
  rw [Nat.mul_left_comm q c,← Nat.mul_assoc c] at h
  exact h

end PrimePatterns.Triples
