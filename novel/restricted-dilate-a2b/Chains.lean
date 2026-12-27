import Sides

/-!
Explicit chains inside the even and odd restricted sums.
-/

namespace RestrictedDilate

theorem length_evens_odds (A : List Int) :
    (evens A).length + (odds A).length = A.length := by
  induction A with
  | nil => simp [evens, odds]
  | cons a as ih =>
    by_cases h : a % 2 = 0
    · have hne : ¬ a % 2 = 1 := by omega
      have he : (evens (a :: as)).length = (evens as).length + 1 := by
        simp [evens, h]
      have ho : (odds (a :: as)).length = (odds as).length := by
        simp [odds, hne]
      have hlen : (a :: as).length = as.length + 1 := by simp
      omega
    · have hodd : a % 2 = 1 := by
        have := Int.emod_two_eq a
        omega
      have he : (evens (a :: as)).length = (evens as).length := by
        simp [evens, h]
      have ho : (odds (a :: as)).length = (odds as).length + 1 := by
        simp [odds, hodd]
      have hlen : (a :: as).length = as.length + 1 := by simp
      omega

theorem halves_length (A : List Int) : (halves A).length = (evens A).length := by
  simp [halves]

theorem oddIdx_length (A : List Int) : (oddIdx A).length = (odds A).length := by
  simp [oddIdx]

theorem zero_mem_of_head {A : List Int} (hA : A ≠ [])
    (hhead : A.head hA = 0) : (0 : Int) ∈ A := by
  have := head_mem hA
  simpa [hhead] using this

theorem zero_mem_halves {A : List Int} (hA : A ≠ [])
    (hhead : A.head hA = 0) : (0 : Int) ∈ halves A := by
  refine mem_halves.2 ⟨0, zero_mem_of_head hA hhead, by simp, by simp⟩

/-- Positive halves, the indices that generate the upper even chain. -/
def posHalves (A : List Int) : List Int := (halves A).filter fun x => x ≠ 0

theorem mem_posHalves {A : List Int} {x : Int} :
    x ∈ posHalves A ↔ x ∈ halves A ∧ x ≠ 0 := by
  simp [posHalves, List.mem_filter]

theorem filter_ne_length_of_mem {xs : List Int} {a : Int}
    (hn : xs.Nodup) (ha : a ∈ xs) :
    (xs.filter fun x => x ≠ a).length = xs.length - 1 := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    have hnd : xs.Nodup := (List.nodup_cons.mp hn).2
    have hxnot : x ∉ xs := (List.nodup_cons.mp hn).1
    by_cases hx : x = a
    · have hnot : a ∉ xs := by
        intro hmem
        exact hxnot (hx ▸ hmem)
      have hkeep : (xs.filter fun y => y ≠ a) = xs := by
        apply List.filter_eq_self.2
        intro y hy
        have : y ≠ a := by
          intro hya
          exact hnot (hya ▸ hy)
        simpa using this
      have hfx : (List.filter (fun y => y ≠ a) (x :: xs)).length =
          (List.filter (fun y => y ≠ a) xs).length := by
        simp [List.filter, hx]
      rw [hfx, hkeep]
      simp
    · have ha' : a ∈ xs := by
        have hmem : a = x ∨ a ∈ xs := by simpa using ha
        cases hmem with
        | inl h => exact (hx h.symm).elim
        | inr h => exact h
      have ih' := ih hnd ha'
      have hlen : (x :: xs).length = xs.length + 1 := by simp
      have hpos : 0 < xs.length := List.length_pos_of_mem ha'
      have hfx : (List.filter (fun y => y ≠ a) (x :: xs)).length =
          (List.filter (fun y => y ≠ a) xs).length + 1 := by
        simp [List.filter, hx]
      omega

theorem posHalves_length {A : List Int} (hs : IsSet A) (hA : A ≠ [])
    (hhead : A.head hA = 0) :
    (posHalves A).length = (halves A).length - 1 :=
  filter_ne_length_of_mem (halves_nodup hs) (zero_mem_halves hA hhead)

/-- Nonzero elements of `A`, the lower part of the even chain. -/
def nonzero (A : List Int) : List Int := A.filter fun x => x ≠ 0

theorem mem_nonzero {A : List Int} {x : Int} :
    x ∈ nonzero A ↔ x ∈ A ∧ x ≠ 0 := by
  simp [nonzero, List.mem_filter]

theorem nonzero_length {A : List Int} (hs : IsSet A) (hA : A ≠ [])
    (hhead : A.head hA = 0) :
    (nonzero A).length = A.length - 1 :=
  filter_ne_length_of_mem (nodup_of_sorted hs) (zero_mem_of_head hA hhead)

end RestrictedDilate
