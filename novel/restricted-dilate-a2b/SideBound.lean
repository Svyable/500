import Reflect

/-!
Side bounds for a reduced set: minimum `0`, both parities, length at least `4`.
-/

namespace RestrictedDilate

theorem not_allEven_of_reduced {A : List Int} (hred : ¬ (allEven A = true ∧ 2 ≤ A.length))
    (hlong : 2 ≤ A.length) : allEven A = false := by
  cases h : allEven A
  · rfl
  · exact (hred ⟨h, hlong⟩).elim

theorem exists_odd_of_not_allEven {A : List Int} (h : allEven A = false) :
    ∃ x ∈ A, x % 2 = 1 := by
  induction A with
  | nil => simp [allEven] at h
  | cons a as ih =>
    by_cases ha : a % 2 = 0
    · have htail : allEven as = false := by
        simpa [allEven, ha] using h
      rcases ih htail with ⟨x, hx, hxodd⟩
      exact ⟨x, by simp [hx], hxodd⟩
    · have hodd : a % 2 = 1 := by
        have := Int.emod_two_eq a
        omega
      exact ⟨a, by simp, hodd⟩

theorem odds_ne_nil_of_reduced {A : List Int}
    (hred : ¬ (allEven A = true ∧ 2 ≤ A.length)) (hlong : 2 ≤ A.length) :
    odds A ≠ [] := by
  have hfalse := not_allEven_of_reduced hred hlong
  rcases exists_odd_of_not_allEven hfalse with ⟨x, hx, hodd⟩
  intro hnil
  have : x ∈ odds A := mem_odds.2 ⟨hx, hodd⟩
  simp [hnil] at this

theorem oddIdx_ne_nil_of_reduced {A : List Int}
    (hred : ¬ (allEven A = true ∧ 2 ≤ A.length)) (hlong : 2 ≤ A.length) :
    oddIdx A ≠ [] := by
  have := odds_ne_nil_of_reduced hred hlong
  intro hnil
  have hlen : (oddIdx A).length = 0 := by simp [hnil]
  have hlenOdds : (odds A).length = 0 := by simpa [oddIdx_length] using hlen
  exact this (List.eq_nil_of_length_eq_zero hlenOdds)

/-- Smallest odd element of a nonempty odd part. -/
def minOdd (A : List Int) (h : odds A ≠ []) : Int := (odds A).head h

theorem minOdd_mem {A : List Int} (h : odds A ≠ []) : minOdd A h ∈ A := by
  have := head_mem h
  exact (mem_odds.1 this).1

theorem minOdd_odd {A : List Int} (h : odds A ≠ []) : minOdd A h % 2 = 1 :=
  (mem_odds.1 (head_mem h)).2

theorem minOdd_le {A : List Int} (hs : IsSet A) (h : odds A ≠ []) {x : Int}
    (hx : x ∈ odds A) : minOdd A h ≤ x := by
  have hsorted : IsSet (odds A) := hs.filter _
  exact head_le_of_sorted hsorted h hx

/-- Odd-side chain when the maximum is even. -/
def oddChain (A : List Int) (hA : A ≠ []) (hodds : odds A ≠ []) : List Int :=
  let ymin := (minOdd A hodds - 1) / 2
  ((A.filter fun b => b ≠ minOdd A hodds).map fun b => ymin + b) ++
    ((oddIdx A).filter fun y => y ≠ ymin).map fun y => y + A.getLast hA

theorem minOdd_index {A : List Int} (hodds : odds A ≠ []) :
    (minOdd A hodds - 1) / 2 ∈ oddIdx A := by
  refine mem_oddIdx.2 ⟨minOdd A hodds, minOdd_mem hodds, minOdd_odd hodds, rfl⟩

theorem oddChain_lower_mem {A : List Int} (hodds : odds A ≠ [])
    {b : Int} (hb : b ∈ A) (hne : b ≠ minOdd A hodds) :
    (minOdd A hodds - 1) / 2 + b ∈ rawS1 A := by
  refine mem_rawS1.2 ⟨_, minOdd_index hodds, b, hb, ?_, rfl⟩
  have hdiv : (minOdd A hodds - 1) / 2 * 2 = minOdd A hodds - 1 := by
    have : (minOdd A hodds - 1) % 2 = 0 := by
      have := minOdd_odd hodds
      omega
    exact Int.ediv_mul_cancel_of_emod_eq_zero this
  intro h
  exact hne (by omega)

theorem oddChain_upper_mem {A : List Int} (hA : A ≠ [])
    (heven : A.getLast hA % 2 = 0) {y : Int} (hy : y ∈ oddIdx A) :
    y + A.getLast hA ∈ rawS1 A := by
  have hlast : A.getLast hA ∈ A := List.getLast_mem hA
  refine mem_rawS1.2 ⟨y, hy, A.getLast hA, hlast, ?_, rfl⟩
  intro h
  have hyodd : (2 * y + 1) % 2 = 1 := by omega
  omega

theorem oddChain_subset {A : List Int} (hA : A ≠ []) (hodds : odds A ≠ [])
    (heven : A.getLast hA % 2 = 0) :
    ∀ z ∈ oddChain A hA hodds, z ∈ rawS1 A := by
  intro z hz
  have hz' :
      z ∈ (A.filter fun b => b ≠ minOdd A hodds).map
          (fun b => (minOdd A hodds - 1) / 2 + b) ∨
        z ∈ ((oddIdx A).filter fun y => y ≠ (minOdd A hodds - 1) / 2).map
          (fun y => y + A.getLast hA) := by
    simpa [oddChain] using hz
  cases hz' with
  | inl h =>
    rcases List.mem_map.1 h with ⟨b, hb, rfl⟩
    have hb' := List.mem_filter.1 hb
    have hne : b ≠ minOdd A hodds := by
      have : decide (b ≠ minOdd A hodds) = true := hb'.2
      simpa using this
    exact oddChain_lower_mem hodds hb'.1 hne
  | inr h =>
    rcases List.mem_map.1 h with ⟨y, hy, rfl⟩
    exact oddChain_upper_mem hA heven (List.mem_filter.1 hy).1

theorem oddChain_nodup {A : List Int} (hs : IsSet A) (hA : A ≠ [])
    (hodds : odds A ≠ []) (hnn : ∀ x ∈ A, 0 ≤ x)
    (heven : A.getLast hA % 2 = 0) :
    (oddChain A hA hodds).Nodup := by
  let ymin := (minOdd A hodds - 1) / 2
  have hlow : ((A.filter fun b => b ≠ minOdd A hodds).map fun b => ymin + b).Nodup := by
    have hnd : (A.filter fun b => b ≠ minOdd A hodds).Nodup :=
      (nodup_of_sorted hs).filter _
    exact List.Pairwise.map (fun b => ymin + b) (fun a b hne heq => hne (by omega)) hnd
  have hup : (((oddIdx A).filter fun y => y ≠ ymin).map fun y => y + A.getLast hA).Nodup := by
    have hnd : ((oddIdx A).filter fun y => y ≠ ymin).Nodup :=
      (oddIdx_nodup hs).filter _
    exact List.Pairwise.map (fun y => y + A.getLast hA)
      (fun a b hne heq => hne (by omega)) hnd
  refine List.nodup_append.2 ⟨hlow, hup, ?_⟩
  intro a ha b hb
  rcases List.mem_map.1 ha with ⟨x, hx, rfl⟩
  rcases List.mem_map.1 hb with ⟨y, hy, rfl⟩
  have hxA : x ∈ A := (List.mem_filter.1 hx).1
  have hy' := List.mem_filter.1 hy
  have hyne : y ≠ ymin := by
    have : decide (y ≠ ymin) = true := hy'.2
    simpa using this
  have hyle : ymin < y := by
    have hyodd := mem_oddIdx.1 hy'.1
    rcases hyodd with ⟨o, ho, hodd, hyeq⟩
    have hmin : minOdd A hodds ≤ o :=
      minOdd_le hs hodds (mem_odds.2 ⟨ho, hodd⟩)
    have hneO : o ≠ minOdd A hodds := by
      intro heq
      apply hyne
      have hdiv : (minOdd A hodds - 1) / 2 * 2 = minOdd A hodds - 1 := by
        have : (minOdd A hodds - 1) % 2 = 0 := by
          have := minOdd_odd hodds
          omega
        exact Int.ediv_mul_cancel_of_emod_eq_zero this
      have ho2 : (o - 1) / 2 * 2 = o - 1 := by
        have : (o - 1) % 2 = 0 := by omega
        exact Int.ediv_mul_cancel_of_emod_eq_zero this
      omega
    have hlt : minOdd A hodds < o := by omega
    have hdiv : (minOdd A hodds - 1) / 2 * 2 = minOdd A hodds - 1 := by
      have : (minOdd A hodds - 1) % 2 = 0 := by
        have := minOdd_odd hodds
        omega
      exact Int.ediv_mul_cancel_of_emod_eq_zero this
    have ho2 : (o - 1) / 2 * 2 = o - 1 := by
      have : (o - 1) % 2 = 0 := by omega
      exact Int.ediv_mul_cancel_of_emod_eq_zero this
    omega
  have hxle : x ≤ A.getLast hA := le_getLast_of_sorted hs hA hxA
  have _ := hnn
  have _ := heven
  omega

theorem oddChain_length {A : List Int} (hs : IsSet A) (hA : A ≠ [])
    (hodds : odds A ≠ []) (hhead : A.head hA = 0) :
    (oddChain A hA hodds).length + 2 = (oddIdx A).length + A.length := by
  let ymin := (minOdd A hodds - 1) / 2
  have hmin : minOdd A hodds ∈ A := minOdd_mem hodds
  have hlow := filter_ne_length_of_mem (nodup_of_sorted hs) hmin
  have hy : ymin ∈ oddIdx A := minOdd_index hodds
  have hup := filter_ne_length_of_mem (oddIdx_nodup hs) hy
  have hlen :
      (oddChain A hA hodds).length =
        (A.filter fun b => b ≠ minOdd A hodds).length +
          ((oddIdx A).filter fun y => y ≠ ymin).length := by
    simp [oddChain, ymin]
  have hA1 : 1 ≤ A.length := by
    cases A with
    | nil => cases hA rfl
    | cons a as => simp
  have hO1 : 1 ≤ (oddIdx A).length := by
    cases hlenO : (oddIdx A).length with
    | zero =>
      have : oddIdx A = [] := List.eq_nil_of_length_eq_zero hlenO
      simp [this] at hy
    | succ n => omega
  have _ := hhead
  rw [hlen, hlow, hup]
  omega

end RestrictedDilate
