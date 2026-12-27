import Closure

namespace RestrictedDilate

theorem odd_dvd_of_dvd_two_mul {s n : Int} (hsodd : s % 2 = 1) (hdvd : s ∣ 2 * n) :
    s ∣ n := by
  have hgcd : s.gcd 2 = 1 := by
    have h2 : (s.gcd 2 : Int) ∣ 2 := Int.gcd_dvd_right s 2
    have hsdiv : (s.gcd 2 : Int) ∣ s := Int.gcd_dvd_left s 2
    have hpos : 0 < s.gcd 2 := by
      have hne0 : s.gcd 2 ≠ 0 := by
        intro hz
        have : (0 : Int) ∣ 2 := by simp [hz] at h2
        omega
      omega
    have hle2 : s.gcd 2 ≤ 2 := by
      have hnat : s.gcd 2 ∣ 2 := by
        have hnatAbs : (s.gcd 2 : Int).natAbs ∣ (2 : Int).natAbs :=
          Int.natAbs_dvd_natAbs.mpr h2
        simpa using hnatAbs
      exact Nat.le_of_dvd (by decide) hnat
    have hne2 : s.gcd 2 ≠ 2 := by
      intro hgcd2
      have h2s : (2 : Int) ∣ s := by simpa [hgcd2] using hsdiv
      have : s % 2 = 0 := Int.emod_eq_zero_of_dvd h2s
      omega
    omega
  have hmulgcd : s ∣ (s.gcd 2 : Int) * n :=
    (Int.dvd_gcd_mul_iff_dvd_mul (k := s) (n := 2) (m := n)).2 hdvd
  simpa [hgcd] using hmulgcd

theorem even_mem_halves {A : List Int} {e : Int} (he : e ∈ A) (hpar : e % 2 = 0) :
    e / 2 ∈ halves A :=
  mem_halves.2 ⟨e, he, hpar, rfl⟩

theorem half_le_last {A : List Int} (hs : IsSet A) (hA : A ≠ [])
    (hnn : ∀ x ∈ A, 0 ≤ x) {x : Int} (hx : x ∈ halves A) :
    x ≤ A.getLast hA / 2 := by
  rcases mem_halves.1 hx with ⟨e, he, heven, rfl⟩
  have hle : e ≤ A.getLast hA := le_getLast_of_sorted hs hA he
  have he0 : 0 ≤ e := hnn e he
  have hlast0 : 0 ≤ A.getLast hA := hnn _ (List.getLast_mem hA)
  have he2 : e / 2 * 2 = e := Int.ediv_mul_cancel_of_emod_eq_zero heven
  omega

/-- Even-maximum closure: containment in the even chain forces a progression. -/
theorem progression_of_even_chain {A : List Int} (hs : IsSet A) (hA : A ≠ [])
    (hhead : A.head hA = 0) (hnn : ∀ x ∈ A, 0 ≤ x)
    (heven : A.getLast hA % 2 = 0) (hlong : 3 ≤ A.length)
    (hsub : ∀ z ∈ rawS0 A, z ∈ evenChain A hA) :
    ∃ s : Int, 0 < s ∧ A.getLast hA = s * ((A.length : Int) - 1) ∧
      ∀ x ∈ A, ∃ j : Nat, j < A.length ∧ x = s * (j : Int) := by
  let c := A.getLast hA
  let h := c / 2
  have hc2 : h * 2 = c := Int.ediv_mul_cancel_of_emod_eq_zero heven
  have hhA : h ∈ halves A := even_mem_halves (List.getLast_mem hA) heven
  have hhalfSelf := halves_subset_self hs hA hhead hnn hsub
  have hhmem : h ∈ A := hhalfSelf h hhA
  have hlong2 : 2 ≤ A.length := by omega
  rcases second_spec hs hlong2 with ⟨s, hsdef, hsmem, hsmin⟩
  have hheadlt : A.head hA < s := by
    have : A.head hA = 0 := hhead
    -- second element is strictly larger than the head
    cases A with
    | nil => cases hA rfl
    | cons a as =>
      cases as with
      | nil => simp at hlong
      | cons b bs =>
        have : a < b := (List.pairwise_cons.mp hs).1 b (by simp)
        have hb : s = b := by simpa using hsdef.symm
        simp [hb]
        omega
  have hspos : 0 < s := by
    have := hhead
    omega
  have hsmin' : ∀ x ∈ A, x ≠ 0 → s ≤ x := by
    intro x hx hx0
    have hxpos : 0 < x := by
      have := hnn x hx
      omega
    have : A.head hA < x := by
      have := hhead
      omega
    exact hsmin x hx this
  -- the step is odd
  have hsodd : s % 2 = 1 := by
    have hcases := Int.emod_two_eq s
    cases hcases with
    | inr h => exact h
    | inl hevenS =>
      have hhalf : s / 2 ∈ halves A := even_mem_halves hsmem hevenS
      have hmem : s / 2 ∈ A := hhalfSelf _ hhalf
      have hs2 : s / 2 * 2 = s := Int.ediv_mul_cancel_of_emod_eq_zero hevenS
      have hposhalf : 0 < s / 2 := by omega
      have hlt : s / 2 < s := by omega
      have := hsmin' (s / 2) hmem (by omega)
      omega
  -- the step does not exceed the largest half
  have hsleh : s ≤ h := by
    by_cases hle : s ≤ h
    · exact hle
    · have hgt : h < s := Int.not_le.1 hle
      have hslt : s < c := by
        -- a third element lies strictly between the second element and the last, or equals the last
        have hlastmem : c ∈ A := List.getLast_mem hA
        have hslec : s ≤ c := le_getLast_of_sorted hs hA hsmem
        have hsnec : s ≠ c := by
          intro heq
          -- length ≥ 3 forbids the second element from being the last
          cases A with
          | nil => cases hA rfl
          | cons a as =>
            cases as with
            | nil => simp at hlong
            | cons b bs =>
              cases bs with
              | nil => simp at hlong
              | cons d ds =>
                have hb : s = b := by simpa using hsdef.symm
                have hlast : c = (d :: ds).getLast (by simp) := by
                  simp [c, List.getLast]
                have hbd : b < d := (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1 d (by simp)
                have hdle : d ≤ c := by
                  have := le_getLast_of_sorted hs hA (by simp : d ∈ a :: b :: d :: ds)
                  simpa [c] using this
                omega
        omega
      have hne : s ≠ 2 * h := by omega
      have hgtc : c < h + s := by omega
      have hhalf' := upper_half_of_subset hs hA hsub hhA hsmem hne hgtc
      have hdiff : h + s - c = s - h := by omega
      have hmem : s - h ∈ A := hhalfSelf _ (by
        have : h + s - A.getLast hA = s - h := by omega
        simpa [this] using hhalf')
      have hpos : 0 < s - h := by omega
      have hlt : s - h < s := by omega
      have := hsmin' (s - h) hmem (by omega)
      omega
  -- `h + s` lands back in the set
  have hslt : s < c := by
    have := le_getLast_of_sorted hs hA hsmem
    have hsnec : s ≠ c := by
      intro heq
      cases A with
      | nil => cases hA rfl
      | cons a as =>
        cases as with
        | nil => simp at hlong
        | cons b bs =>
          cases bs with
          | nil => simp at hlong
          | cons d ds =>
            have hb : s = b := by simpa using hsdef.symm
            have hbd : b < d :=
              (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1 d (by simp)
            have hdle : d ≤ c := le_getLast_of_sorted hs hA (by simp)
            omega
    omega
  have hnehs : s ≠ 2 * h := by omega
  have hhsle : h + s ≤ c := by omega
  have hhs : h + s ∈ A :=
    local_mem_of_subset hs hA hnn hsub hhA hsmem hnehs hhsle
  -- twice the step belongs to the set
  have h2s : 2 * s ∈ A := by
    by_cases hsh : s = h
    · have hc : c ∈ A := List.getLast_mem hA
      have : 2 * s = c := by omega
      simpa [this] using hc
    · have hslt' : s < h := by omega
      have hne' : h + s ≠ 2 * h := by omega
      have hgt : c < h + (h + s) := by omega
      have hhalf' := upper_half_of_subset hs hA hsub hhA hhs hne' hgt
      have hdiff : h + (h + s) - c = s := by omega
      have hsHalf : s ∈ halves A := by
        have : h + (h + s) - A.getLast hA = s := by omega
        simpa [this] using hhalf'
      rcases mem_halves.1 hsHalf with ⟨e, he, hevenE, hdiv⟩
      have he2 : e / 2 * 2 = e := Int.ediv_mul_cancel_of_emod_eq_zero hevenE
      have : e = 2 * s := by omega
      simpa [this] using he
  have hsHalf : s ∈ halves A := by
    have hhalf := even_mem_halves h2s (by omega : (2 * s) % 2 = 0)
    have : 2 * s / 2 = s := by omega
    simpa [this] using hhalf
  have h2h : 2 * h = c := by omega
  -- `3 * s` belongs to the set whenever it does not exceed the maximum
  have h3s : 3 * s ≤ c → 3 * s ∈ A := by
    intro h3
    by_cases h4eq : c = 4 * s
    · -- then the largest half is `2 * s`, and `h + s = 3 * s`
      have hh2 : h = 2 * s := by omega
      have hne : s ≠ 2 * h := by omega
      have hle : h + s ≤ c := by
        have : h + s = 3 * s := by omega
        omega
      have hmem := local_mem_of_subset hs hA hnn hsub hhA hsmem hne hle
      have : h + s = 3 * s := by omega
      simpa [this] using hmem
    · by_cases h4 : 4 * s ≤ c
      · have hne2 : 2 * s ≠ 2 * h := by
          intro heq
          have : s = h := by omega
          have : c = 2 * s := by omega
          omega
        have hsumlt : h + 2 * s < c := by
          have hlt : 4 * s < c := by omega
          omega
        have hh2s : h + 2 * s ∈ A :=
          local_mem_of_subset hs hA hnn hsub hhA h2s hne2 (Int.le_of_lt hsumlt)
        have hne' : h + 2 * s ≠ 2 * h := by
          intro heq
          omega
        have hgt : c < h + (h + 2 * s) := by omega
        have hhalf' := upper_half_of_subset hs hA hsub hhA hh2s hne' hgt
        have h2sHalf : 2 * s ∈ halves A := by
          have : h + (h + 2 * s) - A.getLast hA = 2 * s := by omega
          simpa [this] using hhalf'
        have hne3 : s ≠ 2 * (2 * s) := by
          intro heq
          omega
        have h3le : 2 * s + s ≤ c := by omega
        have hmem := local_mem_of_subset hs hA hnn hsub h2sHalf hsmem hne3 h3le
        have : 2 * s + s = 3 * s := by omega
        simpa [this] using hmem
      · have hlt4 : c < 4 * s := Int.not_le.1 h4
        have hneh : s ≠ h := by
          intro hsh
          have : c = 2 * s := by omega
          omega
        have hne2s : 2 * s ≠ 2 * h := by
          intro heq
          have : s = h := by omega
          exact hneh this
        have hgt0 : c < h + 2 * s := by omega
        have hhalf0 := upper_half_of_subset hs hA hsub hhA h2s hne2s hgt0
        have hmem0 : 2 * s - h ∈ A := hhalfSelf _ (by
          have : h + 2 * s - A.getLast hA = 2 * s - h := by omega
          simpa [this] using hhalf0)
        have hsmall := hsmin' (2 * s - h) hmem0 (by omega)
        omega
  have hmul_succ (t : Nat) :
      s * (((t + 1 : Nat) : Int)) = s * (t : Int) + s := by
    have ht : (((t + 1 : Nat) : Int)) = (t : Int) + 1 := by omega
    rw [ht, Int.mul_add, Int.mul_one]
  -- every multiple of the step up to the maximum belongs to the set
  have hmul : ∀ t : Nat, s * (t : Int) ≤ c → s * (t : Int) ∈ A := by
    intro t
    induction t with
    | zero =>
      intro _
      simpa using zero_mem_of_head hA hhead
    | succ t ih =>
      intro hle
      cases t with
      | zero =>
        have : s * (((0 + 1 : Nat) : Int)) = s := by omega
        simpa [this] using hsmem
      | succ t =>
        cases t with
        | zero =>
          have h2s' : s * (((1 + 1 : Nat) : Int)) ∈ A := by
            have : s * (((1 + 1 : Nat) : Int)) = 2 * s := by omega
            have hcomm : 2 * s = s * (((1 + 1 : Nat) : Int)) := by omega
            simpa [hcomm] using h2s
          exact h2s'
        | succ t =>
          cases t with
          | zero =>
            have hle3 : 3 * s ≤ c := by
              have : s * (((2 + 1 : Nat) : Int)) = 3 * s := by omega
              omega
            have : s * (((2 + 1 : Nat) : Int)) = 3 * s := by omega
            have h3s' : s * (((2 + 1 : Nat) : Int)) ∈ A := by
              have : s * (((2 + 1 : Nat) : Int)) = 3 * s := by omega
              have hcomm : 3 * s = s * (((2 + 1 : Nat) : Int)) := by omega
              simpa [hcomm] using h3s hle3
            exact h3s'
          | succ u =>
            have hsucc3 := hmul_succ (u + 3)
            have hprevLe : s * (((u + 3 : Nat) : Int)) ≤ c := by
              have hs0 : 0 ≤ s := Int.le_of_lt hspos
              have hle4 : s * (((u + 4 : Nat) : Int)) ≤ c := by
                have hidx : u + 3 + 1 = u + 4 := rfl
                simpa [hidx] using hle
              have hlin : s * (((u + 3 : Nat) : Int)) + s ≤ c := by
                rw [← hsucc3]
                exact hle4
              omega
            have hmemPrev : s * (((u + 3 : Nat) : Int)) ∈ A := ih hprevLe
            have hne : s * (((u + 3 : Nat) : Int)) ≠ 2 * s := by
              intro heq
              have ht : ((u + 3 : Nat) : Int) = 2 := by
                apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hspos)
                calc
                  s * ((u + 3 : Nat) : Int) = 2 * s := heq
                  _ = s * 2 := by omega
              omega
            have hstepLe : s + s * (((u + 3 : Nat) : Int)) ≤ c := by
              have hle4 : s * (((u + 4 : Nat) : Int)) ≤ c := by
                have hidx : u + 3 + 1 = u + 4 := rfl
                simpa [hidx] using hle
              have hlin : s * (((u + 3 : Nat) : Int)) + s ≤ c := by
                rw [← hsucc3]
                exact hle4
              omega
            have hmem := local_mem_of_subset hs hA hnn hsub hsHalf hmemPrev hne hstepLe
            have hgoal : s * (((u + 4 : Nat) : Int)) ∈ A := by
              rw [hsucc3]
              simpa [Int.add_comm] using hmem
            have hidx : u + 3 + 1 = u + 4 := rfl
            simpa [hidx] using hgoal
  -- every element is divisible by the step
  have hdivAll : ∀ x ∈ A, x % s = 0 := by
    intro x hx
    let n := x.toNat
    have hx0 : 0 ≤ x := hnn x hx
    have hxn : (n : Int) = x := Int.toNat_of_nonneg hx0
    have hstrong : ∀ m : Nat, ∀ y ∈ A, y.toNat = m → y % s = 0 := by
      intro m
      refine Nat.strongRecOn m ?_
      intro m ih y hy hym
      have hy0 : 0 ≤ y := hnn y hy
      have hyeq : (y.toNat : Int) = y := Int.toNat_of_nonneg hy0
      by_cases hyz : y = 0
      · subst hyz
        simp
      · have hypos : 0 < y := by omega
        have hys : s ≤ y := hsmin' y hy hyz
        by_cases hyeven : y % 2 = 0
        · have hhalf : y / 2 ∈ A := hhalfSelf _ (even_mem_halves hy hyeven)
          have hhalf0 : 0 ≤ y / 2 := hnn _ hhalf
          have hlt : (y / 2).toNat < m := by
            have hy2 : y / 2 * 2 = y := Int.ediv_mul_cancel_of_emod_eq_zero hyeven
            have : y / 2 < y := by omega
            have hto : ((y / 2).toNat : Int) = y / 2 := Int.toNat_of_nonneg hhalf0
            omega
          have hdivHalf : (y / 2) % s = 0 := ih _ hlt (y / 2) hhalf rfl
          have hy2 : y / 2 * 2 = y := Int.ediv_mul_cancel_of_emod_eq_zero hyeven
          have : y = 2 * (y / 2) := by omega
          rw [this, Int.mul_emod, hdivHalf]
          simp
        · have hyodd : y % 2 = 1 := by
            have := Int.emod_two_eq y
            omega
          by_cases hsmall : y = s
          · subst hsmall
            simp
          · have hygt : s < y := by omega
            by_cases hsum : y + s ≤ c
            · have hne : y ≠ 2 * s := by omega
              have hmemSum : s + y ∈ A :=
                local_mem_of_subset hs hA hnn hsub hsHalf hy hne (by omega)
              have hevenSum : (s + y) % 2 = 0 := by omega
              have hhalf : (s + y) / 2 ∈ A :=
                hhalfSelf _ (even_mem_halves hmemSum hevenSum)
              have hhalf0 : 0 ≤ (s + y) / 2 := hnn _ hhalf
              have hlt : ((s + y) / 2).toNat < m := by
                have hdiv2 : (s + y) / 2 * 2 = s + y :=
                  Int.ediv_mul_cancel_of_emod_eq_zero hevenSum
                have : (s + y) / 2 < y := by omega
                have hto : (((s + y) / 2).toNat : Int) = (s + y) / 2 :=
                  Int.toNat_of_nonneg hhalf0
                omega
              have hdivHalf : ((s + y) / 2) % s = 0 :=
                ih _ hlt ((s + y) / 2) hhalf rfl
              have hdiv2 : (s + y) / 2 * 2 = s + y :=
                Int.ediv_mul_cancel_of_emod_eq_zero hevenSum
              have hsumDiv : (s + y) % s = 0 := by
                have : s + y = 2 * ((s + y) / 2) := by omega
                rw [this, Int.mul_emod, hdivHalf]
                simp
              have : y % s = 0 := by
                have hsum0 : (s + y) % s = 0 := hsumDiv
                rw [Int.add_emod] at hsum0
                simpa using hsum0
              exact this
            · -- `y` is larger than the largest half, so subtract that half
              have hygtc : c - s < y := by omega
              have hyh : h < y := by omega
              have hneLast : y ≠ 2 * h := by omega
              have hgt : c < h + y := by omega
              have hhalf' := upper_half_of_subset hs hA hsub hhA hy hneLast hgt
              have hdiff : h + y - c = y - h := by omega
              have hmemDiff : y - h ∈ A := hhalfSelf _ (by
                have : h + y - A.getLast hA = y - h := by omega
                simpa [this] using hhalf')
              have hdiff0 : 0 ≤ y - h := by omega
              have hlt : (y - h).toNat < m := by
                have : y - h < y := by omega
                have hto : ((y - h).toNat : Int) = y - h := Int.toNat_of_nonneg hdiff0
                omega
              have hdivDiff : (y - h) % s = 0 := ih _ hlt (y - h) hmemDiff rfl
              -- the largest half is itself divisible, by the same descent on a smaller value
              have hhlt : h.toNat < m := by
                have hh0 : 0 ≤ h := by omega
                have hto : (h.toNat : Int) = h := Int.toNat_of_nonneg hh0
                omega
              have hdivH : h % s = 0 := ih _ hhlt h hhmem rfl
              have : y = (y - h) + h := by omega
              rw [this, Int.add_emod, hdivDiff, hdivH]
              simp
    exact hstrong n x hx rfl
  -- the maximum is a multiple, and every smaller multiple occurs, so the set is a full progression
  have hcDiv : c % s = 0 := hdivAll c (List.getLast_mem hA)
  have hcEq : c = s * (c / s) := by
    have hcancel : c / s * s = c := Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero hcDiv)
    calc
      c = c / s * s := hcancel.symm
      _ = s * (c / s) := Int.mul_comm _ _
  have hs0 : 0 ≤ s := Int.le_of_lt hspos
  have hqNonneg : 0 ≤ c / s := Int.ediv_nonneg (by omega) hs0
  let q := (c / s).toNat
  have hq : (q : Int) = c / s := Int.toNat_of_nonneg hqNonneg
  have hmulAll : ∀ j : Nat, j ≤ q → s * (j : Int) ∈ A := by
    intro j hj
    have hjq : (j : Int) ≤ (q : Int) := by omega
    have hmulLe : s * (j : Int) ≤ s * (q : Int) :=
      Int.mul_le_mul_of_nonneg_left hjq hs0
    have hsq : s * (q : Int) = c := by
      rw [hq]
      exact hcEq.symm
    have : s * (j : Int) ≤ c := by
      rw [← hsq]
      exact hmulLe
    exact hmul j this
  have hquot : ∀ x ∈ A, ∃ j : Nat, j ≤ q ∧ x = s * (j : Int) := by
    intro x hx
    have hxdiv : x % s = 0 := hdivAll x hx
    have hcancel : x / s * s = x := Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero hxdiv)
    have hxeq : x = s * (x / s) := by
      rw [Int.mul_comm]
      exact hcancel.symm
    have hx0 : 0 ≤ x := hnn x hx
    have hdiv0 : 0 ≤ x / s := Int.ediv_nonneg hx0 hs0
    let j := (x / s).toNat
    have hj : (j : Int) = x / s := Int.toNat_of_nonneg hdiv0
    have hjq : j ≤ q := by
      have hxle : x ≤ c := le_getLast_of_sorted hs hA hx
      have : x / s ≤ c / s := Int.ediv_le_ediv hspos hxle
      omega
    refine ⟨j, hjq, ?_⟩
    rw [hj]
    exact hxeq
  let multiples : List Int := (List.range (q + 1)).map fun j => s * Int.ofNat j
  have hmultNodup : multiples.Nodup := by
    refine List.Pairwise.map (fun j : Nat => s * (j : Int)) ?_ List.nodup_range
    intro a b hne heq
    have : (a : Int) = (b : Int) := by
      exact Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hspos) heq
    exact hne (Int.ofNat_inj.1 this)
  have hmultLen : multiples.length = q + 1 := by simp [multiples]
  have hmultMem : ∀ z ∈ multiples, z ∈ A := by
    intro z hz
    simp [multiples] at hz
    rcases hz with ⟨j, hj, rfl⟩
    exact hmulAll j (Nat.le_of_lt_succ hj)
  have hAMem : ∀ z ∈ A, z ∈ multiples := by
    intro z hz
    rcases hquot z hz with ⟨j, hjq, rfl⟩
    simp [multiples]
    exact ⟨j, Nat.lt_succ_of_le hjq, rfl⟩
  have hlen : A.length = q + 1 := by
    have hle1 : A.length ≤ multiples.length :=
      length_le_of_nodup_subset (nodup_of_sorted hs) hAMem
    have hle2 : multiples.length ≤ A.length :=
      length_le_of_nodup_subset hmultNodup hmultMem
    omega
  refine ⟨s, hspos, ?_, ?_⟩
  · have hlen' : (A.length : Int) - 1 = (q : Int) := by omega
    have hcq : c = s * (q : Int) := by
      rw [hq]
      exact hcEq
    have : (q : Int) = (A.length : Int) - 1 := by omega
    simpa [c, this] using hcq
  · intro x hx
    rcases hquot x hx with ⟨j, hjq, hxj⟩
    refine ⟨j, ?_, hxj⟩
    omega

end RestrictedDilate
