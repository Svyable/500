import Chains

namespace RestrictedDilate

theorem halves_nonneg {A : List Int} (hnn : ∀ x ∈ A, 0 ≤ x) {x : Int}
    (hx : x ∈ halves A) : 0 ≤ x := by
  rcases mem_halves.1 hx with ⟨e, he, heven, rfl⟩
  have : 0 ≤ e := hnn e he
  have h2 : e / 2 * 2 = e := Int.ediv_mul_cancel_of_emod_eq_zero heven
  omega

theorem posHalf_pos {A : List Int} (hnn : ∀ x ∈ A, 0 ≤ x) {x : Int}
    (hx : x ∈ posHalves A) : 0 < x := by
  have hx' := mem_posHalves.1 hx
  have := halves_nonneg hnn hx'.1
  omega

theorem nonneg_of_head_zero {A : List Int} (hs : IsSet A)
    (hhead : ∀ hA : A ≠ [], A.head hA = 0) {x : Int} (hx : x ∈ A) : 0 ≤ x := by
  have hA : A ≠ [] := by
    intro hnil
    subst hnil
    cases hx
  have hle := head_le_of_sorted hs hA hx
  have h0 := hhead hA
  omega

theorem last_nonneg {A : List Int} (hs : IsSet A) (hA : A ≠ [])
    (hhead : A.head hA = 0) : 0 ≤ A.getLast hA :=
  nonneg_of_head_zero hs (fun _ => hhead) (List.getLast_mem hA)

/-- Upper even-chain values `x + max A` for positive halves `x`. -/
def upperEven (A : List Int) (hA : A ≠ []) : List Int :=
  (posHalves A).map fun x => x + A.getLast hA

theorem mem_upperEven {A : List Int} {hA : A ≠ []} {z : Int} :
    z ∈ upperEven A hA ↔ ∃ x ∈ posHalves A, x + A.getLast hA = z := by
  simp [upperEven]

def evenChain (A : List Int) (hA : A ≠ []) : List Int :=
  nonzero A ++ upperEven A hA

theorem upperEven_nodup {A : List Int} (hs : IsSet A) (hA : A ≠ []) :
    (upperEven A hA).Nodup := by
  have hnd : (posHalves A).Nodup := (halves_nodup hs).filter _
  refine List.Pairwise.map (fun x => x + A.getLast hA) ?_ hnd
  intro a b hne heq
  exact hne (by omega)

theorem evenChain_nodup {A : List Int} (hs : IsSet A) (hA : A ≠ [])
    (hnn : ∀ x ∈ A, 0 ≤ x) :
    (evenChain A hA).Nodup := by
  have hlow : (nonzero A).Nodup := (nodup_of_sorted hs).filter _
  have hup := upperEven_nodup hs hA
  refine List.nodup_append.2 ⟨hlow, hup, ?_⟩
  intro a ha b hb
  have ha' := mem_nonzero.1 ha
  have hb' := mem_upperEven.1 hb
  rcases hb' with ⟨x, hx, rfl⟩
  have hle : a ≤ A.getLast hA := le_getLast_of_sorted hs hA ha'.1
  have hxpos : 0 < x := posHalf_pos hnn hx
  omega

theorem evenChain_length {A : List Int} (hs : IsSet A) (hA : A ≠ [])
    (hhead : A.head hA = 0) :
    (evenChain A hA).length = (halves A).length + A.length - 2 := by
  have hlow := nonzero_length hs hA hhead
  have hpos := posHalves_length hs hA hhead
  have hup : (upperEven A hA).length = (posHalves A).length := by simp [upperEven]
  have hk : 1 ≤ A.length := by
    cases A with
    | nil => cases hA rfl
    | cons a as => simp
  have he : 1 ≤ (halves A).length := by
    have : (0 : Int) ∈ halves A := zero_mem_halves hA hhead
    exact Nat.succ_le_of_lt (List.length_pos_of_mem this)
  simp [evenChain, hup]
  omega

theorem lower_mem_rawS0 {A : List Int} (hA : A ≠ []) (hhead : A.head hA = 0)
    {b : Int} (hb : b ∈ nonzero A) : b ∈ rawS0 A := by
  have hb' := mem_nonzero.1 hb
  have h0 : (0 : Int) ∈ halves A := zero_mem_halves hA hhead
  refine mem_rawS0.2 ⟨0, h0, b, hb'.1, ?_, by omega⟩
  intro h
  exact hb'.2 (by omega)

theorem upper_mem_rawS0_of_ne {A : List Int} (hA : A ≠ [])
    {x : Int} (hx : x ∈ posHalves A)
    (hne : A.getLast hA ≠ 2 * x) :
    x + A.getLast hA ∈ rawS0 A := by
  have hx' := mem_posHalves.1 hx
  have hlast : A.getLast hA ∈ A := List.getLast_mem hA
  exact mem_rawS0.2 ⟨x, hx'.1, A.getLast hA, hlast, hne, rfl⟩

theorem last_ne_double_of_odd {A : List Int} (hA : A ≠ [])
    (hodd : A.getLast hA % 2 = 1) {x : Int} : A.getLast hA ≠ 2 * x := by
  intro h
  have : A.getLast hA % 2 = 0 := by omega
  omega

theorem evenChain_subset_rawS0_of_odd {A : List Int} (hA : A ≠ [])
    (hhead : A.head hA = 0) (hodd : A.getLast hA % 2 = 1) :
    ∀ z ∈ evenChain A hA, z ∈ rawS0 A := by
  intro z hz
  have hz' : z ∈ nonzero A ∨ z ∈ upperEven A hA := by
    simpa [evenChain] using hz
  cases hz' with
  | inl h => exact lower_mem_rawS0 hA hhead h
  | inr h =>
    rcases mem_upperEven.1 h with ⟨x, hx, rfl⟩
    exact upper_mem_rawS0_of_ne hA hx (last_ne_double_of_odd hA hodd)

theorem last_pos_of_long {A : List Int} (hs : IsSet A) (hA : A ≠ [])
    (hhead : A.head hA = 0) (hlong : 2 ≤ A.length) : 0 < A.getLast hA := by
  cases A with
  | nil => cases hA rfl
  | cons a as =>
    have ha : a = 0 := by simpa using hhead
    cases as with
    | nil => simp at hlong
    | cons b bs =>
      have hb : a < b := (List.pairwise_cons.mp hs).1 b (by simp)
      have hle : b ≤ (a :: b :: bs).getLast (by simp) :=
        le_getLast_of_sorted hs (by simp) (by simp)
      omega

theorem half_last_mem_pos {A : List Int} (hs : IsSet A) (hA : A ≠ [])
    (hhead : A.head hA = 0) (heven : A.getLast hA % 2 = 0)
    (hlong : 2 ≤ A.length) :
    A.getLast hA / 2 ∈ posHalves A := by
  have hlast : A.getLast hA ∈ A := List.getLast_mem hA
  have hhalf : A.getLast hA / 2 ∈ halves A :=
    mem_halves.2 ⟨A.getLast hA, hlast, heven, rfl⟩
  refine mem_posHalves.2 ⟨hhalf, ?_⟩
  intro hz
  have h2 : A.getLast hA / 2 * 2 = A.getLast hA :=
    Int.ediv_mul_cancel_of_emod_eq_zero heven
  have hpos := last_pos_of_long hs hA hhead hlong
  omega

end RestrictedDilate
