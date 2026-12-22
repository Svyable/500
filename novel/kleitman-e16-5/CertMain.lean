import CertDefs

/-!
# e(16,5) certificate skeleton — bound composition

The bound is conditional exactly on the three certificate checks
from `CertDefs.lean`, taken as hypotheses (the packed data
`packedGroups` is still the empty placeholder):

* `validCheck = true` — every decoded row is valid;
* `coeffCheck D = true` — every small mask (popcount `≤ 5`)
  receives total coefficient `≥ D` from the weighted rows;
* `rhsCheck D = true` — the weighted RHS total is `< 6466 * D`.

Then a shifted, upset, no-5-matching family has at most 6465 small
masks, hence at most `6465 + 58651 = 65116` masks in total; by
`compression_exists` the same bound holds for every no-5-matching
family, and `P` attains it.  Once the parent fills `packedGroups`
and discharges the three checks by kernel `decide` (chunked via
`validCheck_of_groups` / `coeffCheckAux_append`), `e16_5_of_checks`
becomes the unconditional `e(16,5) = 65116`.
-/

set_option maxRecDepth 1000000

namespace KleitmanE165Cert

/-- **Shifted upset bound from the certificate checks.**  Weighted
row inequalities (`row_ineq`) sum to
`D * (#small masks in F) ≤ rhsTotal < 6466 * D`, so `F` contains at
most 6465 small masks; large masks number 58651 in total. -/
theorem shifted_upset_bound {D : Nat} (_hD : 0 < D)
    (hvalid : validCheck = true) (hcoeff : coeffCheck D = true)
    (hrhs : rhsCheck D = true)
    (F : List Nat) (hnd : F.Nodup) (hlt : ∀ m ∈ F, m < 65536)
    (hshift : Shifted F) (hupset : Upset F) (hno5 : No5 F) :
    F.length ≤ 65116 := by
  have hvalidRows : ∀ r ∈ certRows, r.validB = true := by
    intro r hr
    exact (List.all_eq_true).mp hvalid r hr
  have hcoeffMasks : ∀ m ∈ smallMasks, (D : Int) ≤ coeffOf m := by
    intro m hm
    have hm' := mem_smallMasks hm
    exact coeffCheck_spec hcoeff hm'.1 (by
      rw [pcFast_eq_pc hm'.1]; exact hm'.2)
  have hrhs' : rhsTotal < 6466 * (D : Int) := by
    have h := hrhs
    unfold rhsCheck at h
    exact of_decide_eq_true h
  -- Contributions land in smallMasks.
  have hcontrib_small : ∀ p ∈ contrib, p.1 ∈ smallMasks := by
    intro p hp
    simp only [contrib, contribOf, List.mem_flatMap, List.mem_map] at hp
    obtain ⟨r, hr, q, hq, hpq⟩ := hp
    have hqsmall := row_terms_small (hvalidRows r hr) q hq
    rw [← hpq]
    exact hqsmall
  have hcontrib_lt : ∀ p ∈ contrib, p.1 < 65536 :=
    fun p hp => (mem_smallMasks (hcontrib_small p hp)).1
  -- Weighted row inequalities.
  have hrowSum :
      (certRows.map (fun r => (r.weight : Int) * r.lhs F)).sum ≤
        rhsTotal := by
    unfold rhsTotal rhsOf
    apply sum_le_sum
    intro r hr
    have hle := row_ineq (hvalidRows r hr) hshift hupset hno5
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
    rw [← interchange smallMasks hsmall_nodup contrib hcontrib_small
      (ind F)]
    apply sum_map_congr
    intro m hm
    rw [coeffOf_eq (mem_smallMasks hm).1 hcontrib_lt]
  -- Lower bound in terms of small members of F.
  have hlower := sum_lower (D : Int) smallMasks F coeffOf hcoeffMasks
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
  have hsmall6465 :
      (F.filter (fun m => decide (pc m ≤ 5))).length ≤ 6465 := by
    have hle : (D : Int) *
        ((F.filter (fun m => decide (pc m ≤ 5))).length : Int) <
        6466 * (D : Int) := by
      rw [← hsmallLenEq]
      calc (D : Int) *
              ((smallMasks.filter (fun m => decide (m ∈ F))).length : Int)
          ≤ (smallMasks.map (fun m => coeffOf m * ind F m)).sum :=
            hlower
        _ = (contrib.map (fun p => p.2 * ind F p.1)).sum := hcoeffEq
        _ = (certRows.map (fun r => (r.weight : Int) * r.lhs F)).sum :=
            hcontribEq.symm
        _ ≤ rhsTotal := hrowSum
        _ < 6466 * (D : Int) := hrhs'
    by_cases hge : 6466 ≤
        (F.filter (fun m => decide (pc m ≤ 5))).length
    · exfalso
      have hmul : (D : Int) * 6466 ≤
          (D : Int) *
            ((F.filter (fun m => decide (pc m ≤ 5))).length : Int) :=
        Int.mul_le_mul_of_nonneg_left (by omega)
          (Int.natCast_nonneg D)
      have hcomm : (D : Int) * 6466 = 6466 * (D : Int) :=
        Int.mul_comm _ _
      omega
    · omega
  have hlarge :
      (F.filter (fun m => decide (6 ≤ pc m))).length ≤ 58651 := by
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

/-- Upper bound for arbitrary families, from the checks, via
compression to a shifted upset family at least as large. -/
theorem upper_bound_of_checks {D : Nat} (hD : 0 < D)
    (hvalid : validCheck = true) (hcoeff : coeffCheck D = true)
    (hrhs : rhsCheck D = true)
    (F : List Nat) (hnd : F.Nodup) (hlt : ∀ m ∈ F, m < 65536)
    (hno5 : No5 F) : F.length ≤ 65116 := by
  obtain ⟨G, hGnd, hGlt, hGno5, hGshift, hGupset, hGlen⟩ :=
    compression_exists F hnd hlt hno5
  have h := shifted_upset_bound hD hvalid hcoeff hrhs G hGnd hGlt
    hGshift hGupset hGno5
  omega

/-- `e(16,5) = 65116`, conditional exactly on the three certificate
checks (upper bound for all families + attaining construction `P`). -/
theorem e16_5_of_checks {D : Nat} (hD : 0 < D)
    (hvalid : validCheck = true) (hcoeff : coeffCheck D = true)
    (hrhs : rhsCheck D = true) :
    (∀ F : List Nat, F.Nodup → (∀ m ∈ F, m < 65536) → No5 F →
      F.length ≤ 65116) ∧
    ∃ F : List Nat, F.Nodup ∧ (∀ m ∈ F, m < 65536) ∧ No5 F ∧
      F.length = 65116 :=
  ⟨fun F hnd hlt hno5 =>
      upper_bound_of_checks hD hvalid hcoeff hrhs F hnd hlt hno5,
    P, P_nodup, fun _ hm => (mem_P hm).1, P_no5, P_length⟩

end KleitmanE165Cert

#print axioms KleitmanE165Cert.shifted_upset_bound
#print axioms KleitmanE165Cert.upper_bound_of_checks
#print axioms KleitmanE165Cert.e16_5_of_checks
