import EvenChain

/-!
If the even restricted sums of an even-maximum normalized set stay inside the
even chain, the set is an arithmetic progression.
-/

namespace RestrictedDilate

theorem rawS0_pos {A : List Int} (hnn : ∀ x ∈ A, 0 ≤ x) {z : Int}
    (hz : z ∈ rawS0 A) : 0 < z := by
  rcases mem_rawS0.1 hz with ⟨x, hx, b, hb, hne, rfl⟩
  have hx0 : 0 ≤ x := halves_nonneg hnn hx
  have hb0 : 0 ≤ b := hnn b hb
  have : x + b ≠ 0 := by
    intro hzero
    have hx' : x = 0 := by omega
    have hb' : b = 0 := by omega
    exact hne (by omega)
  omega

theorem mem_evenChain_le_last {A : List Int} (hA : A ≠ [])
    (hnn : ∀ x ∈ A, 0 ≤ x) {z : Int}
    (hz : z ∈ evenChain A hA) (hle : z ≤ A.getLast hA) : z ∈ nonzero A := by
  have hz' : z ∈ nonzero A ∨ z ∈ upperEven A hA := by
    simpa [evenChain] using hz
  cases hz' with
  | inl h => exact h
  | inr h =>
    rcases mem_upperEven.1 h with ⟨x, hx, rfl⟩
    have hxpos : 0 < x := posHalf_pos hnn hx
    omega

theorem local_mem_of_subset {A : List Int} (_hs : IsSet A) (hA : A ≠ [])
    (hnn : ∀ x ∈ A, 0 ≤ x)
    (hsub : ∀ z ∈ rawS0 A, z ∈ evenChain A hA)
    {x b : Int} (hx : x ∈ halves A) (hb : b ∈ A) (hne : b ≠ 2 * x)
    (hle : x + b ≤ A.getLast hA) : x + b ∈ A := by
  have hz : x + b ∈ rawS0 A := mem_rawS0.2 ⟨x, hx, b, hb, hne, rfl⟩
  have hchain := hsub _ hz
  have hpos := rawS0_pos hnn hz
  have hnz := mem_evenChain_le_last hA hnn hchain hle
  exact (mem_nonzero.1 hnz).1

theorem upper_half_of_subset {A : List Int} (hs : IsSet A) (hA : A ≠ [])
    (hsub : ∀ z ∈ rawS0 A, z ∈ evenChain A hA)
    {x b : Int} (hx : x ∈ halves A) (hb : b ∈ A) (hne : b ≠ 2 * x)
    (hgt : A.getLast hA < x + b) :
    x + b - A.getLast hA ∈ halves A := by
  have hz : x + b ∈ rawS0 A := mem_rawS0.2 ⟨x, hx, b, hb, hne, rfl⟩
  have hchain := hsub _ hz
  have hz' : x + b ∈ nonzero A ∨ x + b ∈ upperEven A hA := by
    simpa [evenChain] using hchain
  cases hz' with
  | inl h =>
    have hmem := (mem_nonzero.1 h).1
    have hle := le_getLast_of_sorted hs hA hmem
    omega
  | inr h =>
    rcases mem_upperEven.1 h with ⟨x', hx', heq⟩
    have : x' = x + b - A.getLast hA := by omega
    have hxmem : x' ∈ halves A := (mem_posHalves.1 hx').1
    simpa [this] using hxmem

theorem halves_subset_self {A : List Int} (hs : IsSet A) (hA : A ≠ [])
    (hhead : A.head hA = 0) (hnn : ∀ x ∈ A, 0 ≤ x)
    (hsub : ∀ z ∈ rawS0 A, z ∈ evenChain A hA) :
    ∀ x ∈ halves A, x ∈ A := by
  intro x hx
  by_cases hx0 : x = 0
  · subst hx0
    exact zero_mem_of_head hA hhead
  · have h0 : (0 : Int) ∈ A := zero_mem_of_head hA hhead
    have hne : (0 : Int) ≠ 2 * x := by omega
    have hx0le : 0 ≤ x := halves_nonneg hnn hx
    have h2x : 2 * x ∈ A := by
      rcases mem_halves.1 hx with ⟨e, he, heven, hxeq⟩
      have : e / 2 * 2 = e := Int.ediv_mul_cancel_of_emod_eq_zero heven
      have : e = 2 * x := by omega
      simpa [this] using he
    have hle : x ≤ A.getLast hA := by
      have := le_getLast_of_sorted hs hA h2x
      omega
    have := local_mem_of_subset hs hA hnn hsub hx h0 hne (by omega)
    simpa using this

theorem second_spec {A : List Int} (hs : IsSet A) (hlong : 2 ≤ A.length) :
    ∃ s, A.tail.head (by
      cases A with
      | nil => simp at hlong
      | cons a as =>
        cases as with
        | nil => simp at hlong
        | cons b bs => simp) = s ∧
      s ∈ A ∧
      (∀ x ∈ A, A.head (by
        cases A with
        | nil => simp at hlong
        | cons a as => simp) < x → s ≤ x) := by
  cases A with
  | nil => simp at hlong
  | cons a as =>
    cases as with
    | nil => simp at hlong
    | cons b bs =>
      refine ⟨b, by simp, by simp, ?_⟩
      intro x hx hlt
      have hx' : x = a ∨ x ∈ b :: bs := by simpa using hx
      cases hx' with
      | inl heq =>
        simp [heq] at hlt
      | inr hmem =>
        have hp : (a :: b :: bs).Pairwise (· < ·) := hs
        have htail : (b :: bs).Pairwise (· < ·) := (List.pairwise_cons.mp hp).2
        have hxmem : x = b ∨ x ∈ bs := by simpa using hmem
        cases hxmem with
        | inl heq => simp [heq]
        | inr hbs =>
          have : b < x := (List.pairwise_cons.mp htail).1 x hbs
          omega

end RestrictedDilate
