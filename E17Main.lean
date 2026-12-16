import E17Defs
import E17Valid0
import E17Valid1
import E17Valid2
import E17Valid3
import E17Coeff0
import E17Coeff1
import E17Coeff2
import E17Coeff3
import E17Count
import E17Rhs

set_option maxRecDepth 1000000

namespace E17

theorem shifted_bound (F : List Nat) (hnd : F.Nodup)
    (hlt : ∀ m ∈ F, m < 131072) (hshift : Shifted F) (hno4 : No4 F) :
    F.length ≤ 128888 := by
  have hvalid : ∀ r ∈ certRows, r.validB = true := by
    intro r hr
    have hr' : r ∈ (packedGroup0 ++ packedGroup1 ++ packedGroup2 ++ packedGroup3 ++ packedGroup4 ++ packedGroup5 ++ packedGroup6 ++ packedGroup7 ++ packedGroup8 ++ packedGroup9 ++ packedGroup10 ++ packedGroup11 ++ packedGroup12 ++ packedGroup13 ++ packedGroup14 ++ packedGroup15).flatMap decodeChunk := hr
    simp only [List.mem_flatMap] at hr'
    obtain ⟨p, hp, hrp⟩ := hr'
    have hmem : ∀ (g : List (Nat × Nat)),
        (g.flatMap decodeChunk).all Row.validB = true →
        p ∈ g → r ∈ decodeChunk p → r.validB = true := by
      intro g hg hpg hrp
      exact (List.all_eq_true).mp hg r
        (List.mem_flatMap.mpr ⟨p, hpg, hrp⟩)
    rcases List.mem_append.mp hp with hp | hp
    ·
      rcases List.mem_append.mp hp with hp | hp
      ·
        rcases List.mem_append.mp hp with hp | hp
        ·
          rcases List.mem_append.mp hp with hp | hp
          ·
            rcases List.mem_append.mp hp with hp | hp
            ·
              rcases List.mem_append.mp hp with hp | hp
              ·
                rcases List.mem_append.mp hp with hp | hp
                ·
                  rcases List.mem_append.mp hp with hp | hp
                  ·
                    rcases List.mem_append.mp hp with hp | hp
                    ·
                      rcases List.mem_append.mp hp with hp | hp
                      ·
                        rcases List.mem_append.mp hp with hp | hp
                        ·
                          rcases List.mem_append.mp hp with hp | hp
                          ·
                            rcases List.mem_append.mp hp with hp | hp
                            ·
                              rcases List.mem_append.mp hp with hp | hp
                              ·
                                rcases List.mem_append.mp hp with hp | hp
                                · exact hmem _ validCheck0_true hp hrp
                                · exact hmem _ validCheck1_true hp hrp
                              · exact hmem _ validCheck2_true hp hrp
                            · exact hmem _ validCheck3_true hp hrp
                          · exact hmem _ validCheck4_true hp hrp
                        · exact hmem _ validCheck5_true hp hrp
                      · exact hmem _ validCheck6_true hp hrp
                    · exact hmem _ validCheck7_true hp hrp
                  · exact hmem _ validCheck8_true hp hrp
                · exact hmem _ validCheck9_true hp hrp
              · exact hmem _ validCheck10_true hp hrp
            · exact hmem _ validCheck11_true hp hrp
          · exact hmem _ validCheck12_true hp hrp
        · exact hmem _ validCheck13_true hp hrp
      · exact hmem _ validCheck14_true hp hrp
    · exact hmem _ validCheck15_true hp hrp
  have hcoeff : ∀ m ∈ smallMasks, (1000 : Int) ≤ coeffOf m := by
    intro m hm
    have hm' := mem_smallMasks hm
    have hk : m / 8192 < 16 := by omega
    have hcases : m / 8192 = 0 ∨ m / 8192 = 1 ∨ m / 8192 = 2 ∨
        m / 8192 = 3 ∨ m / 8192 = 4 ∨ m / 8192 = 5 ∨ m / 8192 = 6 ∨
        m / 8192 = 7 ∨ m / 8192 = 8 ∨ m / 8192 = 9 ∨ m / 8192 = 10 ∨
        m / 8192 = 11 ∨ m / 8192 = 12 ∨ m / 8192 = 13 ∨
        m / 8192 = 14 ∨ m / 8192 = 15 := by omega
    rcases hcases with hk | hk | hk | hk | hk | hk | hk | hk |
      hk | hk | hk | hk | hk | hk | hk | hk
    · have h := checkChunkAux_spec 8192 coeffCheck0_true (m % 8192)
        (Nat.mod_lt _ (by decide)) (by
          have hm_eq : 0 * 8192 + m % 8192 = m := by
            have h1 := Nat.div_add_mod m 8192
            omega
          rw [hm_eq, pcFast_eq_pc hm'.1]
          exact hm'.2)
      unfold coeffOf
      rw [hk]
      exact h
    · have h := checkChunkAux_spec 8192 coeffCheck1_true (m % 8192)
        (Nat.mod_lt _ (by decide)) (by
          have hm_eq : 1 * 8192 + m % 8192 = m := by
            have h1 := Nat.div_add_mod m 8192
            omega
          rw [hm_eq, pcFast_eq_pc hm'.1]
          exact hm'.2)
      unfold coeffOf
      rw [hk]
      exact h
    · have h := checkChunkAux_spec 8192 coeffCheck2_true (m % 8192)
        (Nat.mod_lt _ (by decide)) (by
          have hm_eq : 2 * 8192 + m % 8192 = m := by
            have h1 := Nat.div_add_mod m 8192
            omega
          rw [hm_eq, pcFast_eq_pc hm'.1]
          exact hm'.2)
      unfold coeffOf
      rw [hk]
      exact h
    · have h := checkChunkAux_spec 8192 coeffCheck3_true (m % 8192)
        (Nat.mod_lt _ (by decide)) (by
          have hm_eq : 3 * 8192 + m % 8192 = m := by
            have h1 := Nat.div_add_mod m 8192
            omega
          rw [hm_eq, pcFast_eq_pc hm'.1]
          exact hm'.2)
      unfold coeffOf
      rw [hk]
      exact h
    · have h := checkChunkAux_spec 8192 coeffCheck4_true (m % 8192)
        (Nat.mod_lt _ (by decide)) (by
          have hm_eq : 4 * 8192 + m % 8192 = m := by
            have h1 := Nat.div_add_mod m 8192
            omega
          rw [hm_eq, pcFast_eq_pc hm'.1]
          exact hm'.2)
      unfold coeffOf
      rw [hk]
      exact h
    · have h := checkChunkAux_spec 8192 coeffCheck5_true (m % 8192)
        (Nat.mod_lt _ (by decide)) (by
          have hm_eq : 5 * 8192 + m % 8192 = m := by
            have h1 := Nat.div_add_mod m 8192
            omega
          rw [hm_eq, pcFast_eq_pc hm'.1]
          exact hm'.2)
      unfold coeffOf
      rw [hk]
      exact h
    · have h := checkChunkAux_spec 8192 coeffCheck6_true (m % 8192)
        (Nat.mod_lt _ (by decide)) (by
          have hm_eq : 6 * 8192 + m % 8192 = m := by
            have h1 := Nat.div_add_mod m 8192
            omega
          rw [hm_eq, pcFast_eq_pc hm'.1]
          exact hm'.2)
      unfold coeffOf
      rw [hk]
      exact h
    · have h := checkChunkAux_spec 8192 coeffCheck7_true (m % 8192)
        (Nat.mod_lt _ (by decide)) (by
          have hm_eq : 7 * 8192 + m % 8192 = m := by
            have h1 := Nat.div_add_mod m 8192
            omega
          rw [hm_eq, pcFast_eq_pc hm'.1]
          exact hm'.2)
      unfold coeffOf
      rw [hk]
      exact h
    · have h := checkChunkAux_spec 8192 coeffCheck8_true (m % 8192)
        (Nat.mod_lt _ (by decide)) (by
          have hm_eq : 8 * 8192 + m % 8192 = m := by
            have h1 := Nat.div_add_mod m 8192
            omega
          rw [hm_eq, pcFast_eq_pc hm'.1]
          exact hm'.2)
      unfold coeffOf
      rw [hk]
      exact h
    · have h := checkChunkAux_spec 8192 coeffCheck9_true (m % 8192)
        (Nat.mod_lt _ (by decide)) (by
          have hm_eq : 9 * 8192 + m % 8192 = m := by
            have h1 := Nat.div_add_mod m 8192
            omega
          rw [hm_eq, pcFast_eq_pc hm'.1]
          exact hm'.2)
      unfold coeffOf
      rw [hk]
      exact h
    · have h := checkChunkAux_spec 8192 coeffCheck10_true (m % 8192)
        (Nat.mod_lt _ (by decide)) (by
          have hm_eq : 10 * 8192 + m % 8192 = m := by
            have h1 := Nat.div_add_mod m 8192
            omega
          rw [hm_eq, pcFast_eq_pc hm'.1]
          exact hm'.2)
      unfold coeffOf
      rw [hk]
      exact h
    · have h := checkChunkAux_spec 8192 coeffCheck11_true (m % 8192)
        (Nat.mod_lt _ (by decide)) (by
          have hm_eq : 11 * 8192 + m % 8192 = m := by
            have h1 := Nat.div_add_mod m 8192
            omega
          rw [hm_eq, pcFast_eq_pc hm'.1]
          exact hm'.2)
      unfold coeffOf
      rw [hk]
      exact h
    · have h := checkChunkAux_spec 8192 coeffCheck12_true (m % 8192)
        (Nat.mod_lt _ (by decide)) (by
          have hm_eq : 12 * 8192 + m % 8192 = m := by
            have h1 := Nat.div_add_mod m 8192
            omega
          rw [hm_eq, pcFast_eq_pc hm'.1]
          exact hm'.2)
      unfold coeffOf
      rw [hk]
      exact h
    · have h := checkChunkAux_spec 8192 coeffCheck13_true (m % 8192)
        (Nat.mod_lt _ (by decide)) (by
          have hm_eq : 13 * 8192 + m % 8192 = m := by
            have h1 := Nat.div_add_mod m 8192
            omega
          rw [hm_eq, pcFast_eq_pc hm'.1]
          exact hm'.2)
      unfold coeffOf
      rw [hk]
      exact h
    · have h := checkChunkAux_spec 8192 coeffCheck14_true (m % 8192)
        (Nat.mod_lt _ (by decide)) (by
          have hm_eq : 14 * 8192 + m % 8192 = m := by
            have h1 := Nat.div_add_mod m 8192
            omega
          rw [hm_eq, pcFast_eq_pc hm'.1]
          exact hm'.2)
      unfold coeffOf
      rw [hk]
      exact h
    · have h := checkChunkAux_spec 8192 coeffCheck15_true (m % 8192)
        (Nat.mod_lt _ (by decide)) (by
          have hm_eq : 15 * 8192 + m % 8192 = m := by
            have h1 := Nat.div_add_mod m 8192
            omega
          rw [hm_eq, pcFast_eq_pc hm'.1]
          exact hm'.2)
      unfold coeffOf
      rw [hk]
      exact h
  have hrhs : rhsTotal = 7218676 := of_decide_eq_true rhsCheck_true
  -- Contributions land in smallMasks.
  have hcontrib_small : ∀ p ∈ contrib, p.1 ∈ smallMasks := by
    intro p hp
    simp only [contrib, contribOf, List.mem_flatMap, List.mem_map] at hp
    have ⟨r, hr, q, hq, hpq⟩ := hp
    have hqsmall := row_terms_small (hvalid r hr) q hq
    rw [← hpq]
    exact hqsmall
  have hcontrib_lt : ∀ p ∈ contrib, p.1 < 131072 :=
    fun p hp => (mem_smallMasks (hcontrib_small p hp)).1
  -- Weighted row inequalities.
  have hrowSum :
      (certRows.map (fun r => (r.weight : Int) * r.lhs F)).sum ≤ rhsTotal := by
    unfold rhsTotal
    apply sum_le_sum
    intro r hr
    have hle := row_ineq (hvalid r hr) hshift hno4
    have hw : (0 : Int) ≤ (r.weight : Int) := Int.natCast_nonneg _
    exact Int.mul_le_mul_of_nonneg_left hle hw
  -- Row sum = contribution sum.
  have hcontribEq :
      (certRows.map (fun r => (r.weight : Int) * r.lhs F)).sum =
        (contrib.map (fun p => p.2 * ind F p.1)).sum := by
    unfold contrib contribOf
    rw [sum_flatMap]
    apply sum_map_congr
    intro r _
    rw [List.map_map]
    have hcong : (r.terms.map
          ((fun p => p.2 * ind F p.1) ∘
            (fun q => (q.1, (r.weight : Int) * q.2)))).sum =
        (r.terms.map (fun q => (r.weight : Int) * (q.2 * ind F q.1))).sum := by
      apply sum_map_congr
      intro q _
      simp only [Function.comp_apply]
      rw [Int.mul_assoc]
    rw [hcong, sum_mul_left]
    rfl
  -- Coefficient sum = contribution sum.
  have hsmall_nodup : smallMasks.Nodup :=
    nodup_filter_of_nodup List.nodup_range
  have hcoeffEq :
      (smallMasks.map (fun m => coeffOf m * ind F m)).sum =
        (contrib.map (fun p => p.2 * ind F p.1)).sum := by
    rw [← interchange smallMasks hsmall_nodup contrib hcontrib_small (ind F)]
    apply sum_map_congr
    intro m hm
    rw [coeffOf_eq (mem_smallMasks hm).1 hcontrib_lt]
  -- Lower bound in terms of small members of F.
  have hlower := sum_lower smallMasks F coeffOf hcoeff
  have hsmallLenEq :
      (smallMasks.filter (fun m => decide (m ∈ F))).length =
        (F.filter (fun m => decide (pc m ≤ 5))).length := by
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset
        (nodup_filter_of_nodup hsmall_nodup)
      intro m hm
      simp only [List.mem_filter, decide_eq_true_eq] at hm ⊢
      exact ⟨hm.2, (mem_smallMasks hm.1).2⟩
    · apply List.Nodup.length_le_of_subset (nodup_filter_of_nodup hnd)
      intro m hm
      simp only [List.mem_filter, decide_eq_true_eq] at hm ⊢
      refine ⟨?_, hm.1⟩
      simp only [smallMasks, List.mem_filter, List.mem_range,
        decide_eq_true_eq]
      exact ⟨hlt m hm.1, hm.2⟩
  have hsmall7218 : (F.filter (fun m => decide (pc m ≤ 5))).length ≤ 7218 := by
    have hle : (1000 : Int) *
        ((F.filter (fun m => decide (pc m ≤ 5))).length : Int) ≤ 7218676 := by
      rw [← hsmallLenEq]
      calc (1000 : Int) *
              ((smallMasks.filter (fun m => decide (m ∈ F))).length : Int)
          ≤ (smallMasks.map (fun m => coeffOf m * ind F m)).sum := hlower
        _ = (contrib.map (fun p => p.2 * ind F p.1)).sum := hcoeffEq
        _ = (certRows.map (fun r => (r.weight : Int) * r.lhs F)).sum :=
            hcontribEq.symm
        _ ≤ rhsTotal := hrowSum
        _ = 7218676 := hrhs
    omega
  have hlarge : (F.filter (fun m => decide (6 ≤ pc m))).length ≤ 121670 := by
    have hle := List.Nodup.length_le_of_subset
      (l₁ := F.filter (fun m => decide (6 ≤ pc m))) (l₂ := largeMasks)
      (nodup_filter_of_nodup hnd) (by
        intro m hm
        simp only [List.mem_filter, decide_eq_true_eq] at hm
        simp only [largeMasks, List.mem_filter, List.mem_range,
          decide_eq_true_eq]
        exact ⟨hlt m hm.1, hm.2⟩)
    rw [largeMasks_length] at hle
    exact hle
  have hsplit := length_split F
  omega

theorem upper_of_compression (hcomp : CompressionHypothesis)
    (F : List Nat) (hnd : F.Nodup) (hlt : ∀ m ∈ F, m < 131072)
    (hno4 : No4 F) : F.length ≤ 128888 := by
  have ⟨G, hGnd, hGlt, hGno4, hGshift, hGlen⟩ := hcomp F hnd hlt hno4
  rw [← hGlen]
  exact shifted_bound G hGnd hGlt hGshift hGno4

/-- `e(17,4) = 128888`, conditional exactly on compression. -/
theorem e17_of_compression (hcomp : CompressionHypothesis) :
    (∀ F : List Nat, F.Nodup → (∀ m ∈ F, m < 131072) → No4 F →
      F.length ≤ 128888) ∧
    ∃ F : List Nat, F.Nodup ∧ (∀ m ∈ F, m < 131072) ∧ No4 F ∧
      F.length = 128888 := by
  refine ⟨fun F hnd hlt hno4 => upper_of_compression hcomp F hnd hlt hno4,
    P, P_nodup, fun m hm => (mem_P hm).1, P_no4, P_length⟩

theorem compression_hypothesis : CompressionHypothesis :=
  fun F hnd hlt hno4 => compression_exists F hnd hlt hno4

/-- `e(17,4) = 128888`, unconditional. -/
theorem e17 :
    (∀ F : List Nat, F.Nodup → (∀ m ∈ F, m < 131072) → No4 F →
      F.length ≤ 128888) ∧
    ∃ F : List Nat, F.Nodup ∧ (∀ m ∈ F, m < 131072) ∧ No4 F ∧
      F.length = 128888 :=
  e17_of_compression compression_hypothesis

end E17

#print axioms E17.shifted_bound
#print axioms E17.P_no4
#print axioms E17.compression_exists
#print axioms E17.e17
