import ClosureMain

/-!
Main bound, sharpness, and negative controls for restricted dilate sums.
-/

namespace RestrictedDilate

theorem evenChain_subset_of_odd {A : List Int} (hA : A ≠ [])
    (hhead : A.head hA = 0) (hodd : A.getLast hA % 2 = 1) :
    ∀ z ∈ evenChain A hA, z ∈ rawS0 A :=
  evenChain_subset_rawS0_of_odd hA hhead hodd

/-- When the maximum is even, the top chain value `3 * max / 2` is absent. -/
theorem top_missing_of_even {A : List Int} (hs : IsSet A) (hA : A ≠ [])
    (hnn : ∀ x ∈ A, 0 ≤ x) (heven : A.getLast hA % 2 = 0) :
    A.getLast hA / 2 + A.getLast hA ∉ rawS0 A := by
  intro hz
  rcases mem_rawS0.1 hz with ⟨x, hx, b, hb, hne, hsum⟩
  have hxle : x ≤ A.getLast hA / 2 := half_le_last hs hA hnn hx
  have hble : b ≤ A.getLast hA := le_getLast_of_sorted hs hA hb
  have hxeq : x = A.getLast hA / 2 := by omega
  have hbeq : b = A.getLast hA := by omega
  have h2 : A.getLast hA / 2 * 2 = A.getLast hA :=
    Int.ediv_mul_cancel_of_emod_eq_zero heven
  exact hne (by omega)

theorem posHalves_nodup {A : List Int} (hs : IsSet A) : (posHalves A).Nodup :=
  (halves_nodup hs).filter _

/-- Even chain with the absent top value removed. -/
def shortEvenChain (A : List Int) (hA : A ≠ []) : List Int :=
  nonzero A ++ ((posHalves A).filter fun x => x ≠ A.getLast hA / 2).map
    fun x => x + A.getLast hA

theorem shortEvenChain_nodup {A : List Int} (hs : IsSet A) (hA : A ≠ [])
    (hnn : ∀ x ∈ A, 0 ≤ x) : (shortEvenChain A hA).Nodup := by
  have hlow : (nonzero A).Nodup := (nodup_of_sorted hs).filter _
  have hpos : ((posHalves A).filter fun x => x ≠ A.getLast hA / 2).Nodup :=
    (posHalves_nodup hs).filter _
  have hup : (((posHalves A).filter fun x => x ≠ A.getLast hA / 2).map
      fun x => x + A.getLast hA).Nodup :=
    List.Pairwise.map (fun x => x + A.getLast hA)
      (fun a b hne heq => hne (by omega)) hpos
  refine List.nodup_append.2 ⟨hlow, hup, ?_⟩
  intro a ha b hb
  have ha' := mem_nonzero.1 ha
  rcases List.mem_map.1 hb with ⟨x, hx, rfl⟩
  have hxpos : 0 < x := posHalf_pos hnn (List.mem_filter.1 hx).1
  have hle : a ≤ A.getLast hA := le_getLast_of_sorted hs hA ha'.1
  omega

theorem shortEvenChain_length {A : List Int} (hs : IsSet A) (hA : A ≠ [])
    (hhead : A.head hA = 0) (heven : A.getLast hA % 2 = 0)
    (hlong : 2 ≤ A.length) :
    (shortEvenChain A hA).length + 3 = (halves A).length + A.length := by
  have hhalf : A.getLast hA / 2 ∈ posHalves A :=
    half_last_mem_pos hs hA hhead heven hlong
  have hdrop := filter_ne_length_of_mem (posHalves_nodup hs) hhalf
  have hpos := posHalves_length hs hA hhead
  have hlow := nonzero_length hs hA hhead
  have hhalfPos : 1 ≤ (halves A).length := by
    have hmem : (0 : Int) ∈ halves A := zero_mem_halves hA hhead
    cases hlen : (halves A).length with
    | zero =>
      have hempty : halves A = [] := List.eq_nil_of_length_eq_zero hlen
      simp [hempty] at hmem
    | succ n => omega
  have hlen :
      (shortEvenChain A hA).length =
        (nonzero A).length +
          ((posHalves A).filter fun x => x ≠ A.getLast hA / 2).length := by
    simp [shortEvenChain]
  have htwo : 2 ≤ (halves A).length := by
    have h0 : (0 : Int) ∈ halves A := zero_mem_halves hA hhead
    have hh : A.getLast hA / 2 ∈ halves A := (mem_posHalves.1 hhalf).1
    have hne : A.getLast hA / 2 ≠ 0 := (mem_posHalves.1 hhalf).2
    cases hlist : halves A with
    | nil => simp [hlist] at h0
    | cons x xs =>
      cases xs with
      | nil =>
        have h0' : (0 : Int) ∈ [x] := by simpa [hlist] using h0
        have hh' : A.getLast hA / 2 ∈ [x] := by simpa [hlist] using hh
        have hx0 : (0 : Int) = x := List.mem_singleton.mp h0'
        have hxh : A.getLast hA / 2 = x := List.mem_singleton.mp hh'
        exact (hne (hxh.trans hx0.symm)).elim
      | cons y ys => simp
  have hpos1 : 1 ≤ (posHalves A).length := by
    have hp : (posHalves A).length + 1 = (halves A).length := by
      have : (posHalves A).length = (halves A).length - 1 := hpos
      omega
    omega
  have hfilt :
      ((posHalves A).filter fun x => x ≠ A.getLast hA / 2).length + 1 =
        (posHalves A).length := by
    have : ((posHalves A).filter fun x => x ≠ A.getLast hA / 2).length =
        (posHalves A).length - 1 := hdrop
    omega
  have hlow' : (nonzero A).length + 1 = A.length := by
    have : (nonzero A).length = A.length - 1 := hlow
    omega
  rw [hlen]
  omega

theorem shortEvenChain_subset {A : List Int} (_hs : IsSet A) (hA : A ≠ [])
    (hhead : A.head hA = 0) (heven : A.getLast hA % 2 = 0) :
    ∀ z ∈ shortEvenChain A hA, z ∈ rawS0 A := by
  intro z hz
  have hz' : z ∈ nonzero A ∨
      z ∈ ((posHalves A).filter fun x => x ≠ A.getLast hA / 2).map
        (fun x => x + A.getLast hA) := by
    simpa [shortEvenChain] using hz
  cases hz' with
  | inl h => exact lower_mem_rawS0 hA hhead h
  | inr h =>
    rcases List.mem_map.1 h with ⟨x, hx, rfl⟩
    have hx' := List.mem_filter.1 hx
    have hne : A.getLast hA ≠ 2 * x := by
      intro heq
      have h2 : A.getLast hA / 2 * 2 = A.getLast hA :=
        Int.ediv_mul_cancel_of_emod_eq_zero heven
      have : x = A.getLast hA / 2 := by omega
      have hdec : decide (x ≠ A.getLast hA / 2) = true := hx'.2
      simp [this] at hdec
    exact upper_mem_rawS0_of_ne hA hx'.1 hne

end RestrictedDilate
