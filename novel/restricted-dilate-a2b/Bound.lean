import RestrictedDilate

namespace RestrictedDilate

/-- The bound is checked on the normalized set and transported back by invariance. -/
theorem normalize_rcard (A : List Int) : rcard (normalize A) = rcard A := by
  unfold normalize
  rw [normalizeFuel_rcard, translate0_rcard]

theorem normalize_length (A : List Int) : (normalize A).length = A.length := by
  unfold normalize
  rw [normalizeFuel_length, translate0_length]

theorem diameter_eq_zero_of_short {A : List Int} (hs : IsSet A)
    (hhead : ∀ hA : A ≠ [], A.head hA = 0) (hd : diameter A = 0) : A.length ≤ 1 := by
  cases A with
  | nil => simp
  | cons a as =>
    cases as with
    | nil => simp
    | cons b bs =>
      have ha : a = 0 := hhead (by simp)
      have hb : a < b := (List.pairwise_cons.mp hs).1 b (by simp)
      have hblast : b ≤ (a :: b :: bs).getLast (by simp) :=
        le_getLast_of_sorted hs (by simp) (by simp)
      have hdiam : diameter (a :: b :: bs) =
          (((a :: b :: bs).getLast (by simp)) - a).toNat := rfl
      have hpos : 0 < ((a :: b :: bs).getLast (by simp)) - a := by omega
      have : 0 < diameter (a :: b :: bs) := by
        rw [hdiam]
        omega
      omega

theorem normalizeFuel_stable (fuel : Nat) {A : List Int} (hs : IsSet A)
    (hhead : ∀ hA : A ≠ [], A.head hA = 0) (hfuel : diameter A ≤ fuel) :
    ¬ (allEven (normalizeFuel fuel A) = true ∧ 2 ≤ (normalizeFuel fuel A).length) := by
  induction fuel generalizing A with
  | zero =>
    intro hbad
    have hd : diameter A = 0 := by omega
    have hlen := diameter_eq_zero_of_short hs hhead hd
    have hbad' : allEven A = true ∧ 2 ≤ A.length := by
      simpa [normalizeFuel] using hbad
    omega
  | succ fuel ih =>
    unfold normalizeFuel
    split
    · rename_i hcond
      have hand := Bool.and_eq_true_iff.1 hcond
      have he : allEven A = true := hand.1
      have hlen : 2 ≤ A.length := of_decide_eq_true hand.2
      have hA : A ≠ [] := by
        intro hnil; subst hnil; simp at hlen
      have hlt : diameter (halfList A) < diameter A :=
        diameter_half_lt hs he hlen (hhead hA)
      have hfuel' : diameter (halfList A) ≤ fuel := by omega
      have hhalfHead : ∀ hB : halfList A ≠ [], (halfList A).head hB = 0 := by
        intro hB
        have := List.head_map (f := fun x : Int => x / 2) (l := A) hB
        simp [halfList, this, hhead hA]
      exact ih (half_sorted hs he) hhalfHead hfuel'
    · rename_i hcond
      intro hbad
      apply hcond
      have hbad' : allEven A = true ∧ 2 ≤ A.length := by
        simpa [normalizeFuel, hcond] using hbad
      have h1 : allEven A = true := hbad'.1
      have h2 : decide (2 ≤ A.length) = true := decide_eq_true hbad'.2
      simp [h1, h2]

theorem normalizeFuel_head (fuel : Nat) {A : List Int}
    (hhead : ∀ hA : A ≠ [], A.head hA = 0) :
    ∀ hB : normalizeFuel fuel A ≠ [], (normalizeFuel fuel A).head hB = 0 := by
  induction fuel generalizing A with
  | zero =>
    intro hB
    simpa [normalizeFuel] using hhead hB
  | succ fuel ih =>
    intro hB
    unfold normalizeFuel
    split
    · rename_i hcond
      have hand := Bool.and_eq_true_iff.1 hcond
      have hA : A ≠ [] := by
        have hlen : 2 ≤ A.length := of_decide_eq_true hand.2
        intro hnil
        subst hnil
        simp at hlen
      have hhalfHead : ∀ hC : halfList A ≠ [], (halfList A).head hC = 0 := by
        intro hC
        have h0 : A.head hA = 0 := hhead hA
        have := List.head_map (f := fun x : Int => x / 2) (l := A) hC
        simp [halfList, this, h0]
      have hrecNe : normalizeFuel fuel (halfList A) ≠ [] := by
        intro hnil
        have hlen := normalizeFuel_length fuel (halfList A)
        have hnilLen : (normalizeFuel fuel (halfList A)).length = 0 := by simp [hnil]
        have hhalfLen : (halfList A).length = 0 := by omega
        have hALen : A.length = 0 := by
          rw [← half_length]
          exact hhalfLen
        exact hA (List.eq_nil_of_length_eq_zero hALen)
      have hrec := ih hhalfHead hrecNe
      simpa [normalizeFuel, hcond] using hrec
    · rename_i hcond
      have hA : A ≠ [] := by
        intro hnil
        apply hB
        simp [normalizeFuel, hnil]
      simpa [normalizeFuel, hcond] using hhead hA

theorem normalize_reduced {A : List Int} (hs : IsSet A) (hA : A ≠ []) :
    let B := normalize A
    IsSet B ∧ B.length = A.length ∧ rcard B = rcard A ∧
      B.head (by
        intro hB
        have hBlen : B.length = 0 := by simp [hB]
        have hAlen : A.length = 0 := by
          have hnorm0 : (normalize A).length = 0 := by simpa [B] using hBlen
          rw [← normalize_length]
          exact hnorm0
        exact hA (List.eq_nil_of_length_eq_zero hAlen)) = 0 ∧
      ¬ (allEven B = true ∧ 2 ≤ B.length) := by
  let T := translate0 A
  have hTne : T ≠ [] := by
    intro hT
    have hTlen : T.length = 0 := by simp [hT]
    have hAlen : A.length = 0 := by
      have hT0 : (translate0 A).length = 0 := by simpa [T] using hTlen
      rw [← translate0_length]
      exact hT0
    exact hA (List.eq_nil_of_length_eq_zero hAlen)
  have hThead : ∀ h : T ≠ [], T.head h = 0 := by
    intro h
    simpa [T] using translate0_head hA
  have hB := normalizeFuel_stable (diameter T) (translate0_sorted hs) hThead (Nat.le_refl _)
  refine ⟨?_, normalize_length A, normalize_rcard A, ?_, ?_⟩
  · exact normalizeFuel_sorted (diameter T) (translate0_sorted hs) hThead
  · -- head of the normalized set is 0
    have hnorm : normalize A = normalizeFuel (diameter T) T := rfl
    -- length ≥ 1
    have hlenB : 1 ≤ (normalize A).length := by
      have := normalize_length A
      have hpos : A.length ≠ 0 := by
        intro hz
        exact hA (List.eq_nil_of_length_eq_zero hz)
      omega
    have hBne : normalize A ≠ [] := by
      intro hnil
      have : (normalize A).length = 0 := by simp [hnil]
      omega
    have hfuelHead := normalizeFuel_head (diameter T) hThead
    simpa [hnorm] using hfuelHead hBne
  · simpa [normalize] using hB

end RestrictedDilate
