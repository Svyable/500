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
          rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel ha]
        have me : m = a+b+a := rfl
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
      rw [← Nat.mul_succ,Nat.succ_eq_add_one,card_erase_add_one hR]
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

theorem endpoint_general {a b p q c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : modulus a b + 1 = 3*c) {W : Finset ℕ} (hw : Costs (shape a b) W p q) :
    modulus a b*p*W.card+q < c*q*W.card := by
  let g := a.gcd b
  let u := a/g
  let v := b/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hu : 0 < u := Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)) hg
  have hv : 0 < v := Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)) hg
  have cop : u.Coprime v := Nat.coprime_div_gcd_div_gcd hg
  have eu : g*u = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have ev : g*v = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have eq : shape a b = dilate g (shape u v) := by
    simp [shape,dilate,Nat.mul_add,eu,ev]
  rw [eq] at hw
  obtain ⟨A,hA,cost⟩ := remove_scale_size hg hw
  change period u v + 1 = 3*c at hc
  change period u v*p*W.card+q < c*q*W.card
  rw [← hA]
  by_cases hr : (u+v+u)%3 = 1
  · rw [period,ite_eq_left hr] at hc ⊢
    obtain ⟨B,hB,cb⟩ := reflect_size cost
    rw [← hB]
    exact endpoint hv hu cop.symm hc cb
  rw [period,ite_eq_right hr] at hc ⊢
  exact endpoint hu hv cop hc cost

theorem shape_steps (a b : ℕ) : Steps (shape a b) (max a b) := by
  rintro t ht ⟨x,hx,hxt⟩
  simp only [shape,mem_insert,mem_singleton] at hx
  by_cases h : t ≤ a
  · exact ⟨a,by simp [shape],h,by omega⟩
  exact ⟨a+b,by simp [shape],by omega,by omega⟩

/-- A quantitative gap below the unrestricted covering threshold for
every prescribed pair of gaps with non-integral m/3. -/
theorem fixed_gap {a b p q c M : ℕ} {e : ℕ → ℕ}
    (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (hc : modulus a b + 1 = 3*c)
    (wheel : Wheel (max a b) M) (h : Achievable (shape a b) p q e) :
    modulus a b*p*M + q < c*q*M := by
  have hz : 0 ∈ shape a b := by simp [shape]
  have hw := extract_witness hz (show a ∈ shape a b by simp [shape]) ha hp h
  obtain ⟨W,hW,_,cost⟩ := bound_witness hz (shape_steps a b) wheel (by omega) hw
  have size : W.card ≤ M := (card_le_card hW).trans (card_range M).le
  have h1 := endpoint_general ha hb hc cost
  have h2 : modulus a b*p < c*q := Nat.lt_of_mul_lt_mul_right
    (lt_of_le_of_lt (Nat.le_add_right _ _) h1)
  have h3 := Nat.mul_le_mul_right (M-W.card) h2.le
  have ar : M = W.card + (M-W.card) := (Nat.add_sub_of_le size).symm
  calc
    _ = modulus a b*p*(W.card+(M-W.card))+q := by rw [← ar]
    _ < c*q*(W.card+(M-W.card)) := by rw [Nat.mul_add,Nat.mul_add]; omega
    _ = _ := by rw [← ar]

/-- A single rational tolerance separates the fixed pattern from a
dilation of that very pattern, uniformly over exponent schedules. -/
theorem strict_separation {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hr : modulus a b % 3 = 2) :
    ∃ p q D : ℕ, 0 < p ∧ 0 < q ∧ 0 < D ∧
      (∀ e, ¬ Achievable (shape a b) p q e) ∧
      ∀ d : ℕ, 0 < d → D ∣ d → ∀ e : ℕ → ℕ, (∀ b, ∃ L, ∀ k ≥ L, b ≤ e k) →
        Achievable (dilate d (shape a b)) p q e := by
  obtain ⟨M,wh⟩ := wheel_exists (max a b)
  let m := modulus a b
  let c := (m+2)/3
  have hc : m+1 = 3*c := by unfold c m; omega
  have hm : 0 < m := by unfold m; omega
  have hm' := wh.1
  let p := c*(2*M)-1
  let q := m*(2*M)
  have h2 : 2 ≤ c*(2*M) := le_trans (show 2 ≤ 2*M by omega)
    (Nat.le_mul_of_pos_left _ (by omega : 0 < c))
  have hp : 0 < p := by unfold p; omega
  have hq : 0 < q := Nat.mul_pos hm (by omega)
  have eq : m*p+m = c*q := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,show p+1 = c*(2*M) by unfold p; omega]
    exact Nat.mul_left_comm _ _ _
  obtain ⟨D,hD,good⟩ := multiples ha hb hq (show m*p < c*q by omega)
  refine ⟨p,q,D,hp,hq,hD,?_,good⟩
  intro e he
  have bad : m*p*M + q < c*q*M := fixed_gap ha hb hp hc wh he
  rw [← eq,Nat.add_mul] at bad
  have le : m*M ≤ q := Nat.mul_le_mul_left m (by omega)
  omega

end PrimePatterns.Triples
