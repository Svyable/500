import Rectangle

namespace Atlas.Tri
open Rect

abbrev Table := Nat → Nat → Fin 3
def rainbow (a b c : Fin 3) : Prop := a ≠ b ∧ a ≠ c ∧ b ≠ c

/-- Row and column IDs are retained when taking submatrices. -/
structure Code (A : Table) (R I : IDs) : Prop where
  rows : R.Nodup
  cols : I.Nodup
  sep : ∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, x ≠ y → x ≠ z → y ≠ z →
    ∃ i ∈ I, rainbow (A x i) (A y i) (A z i)

def dropAt (A : Table) (R : IDs) (i : Nat) (a : Fin 3) :=
  R.filter fun r => A r i != a
def col (A : Table) (R : IDs) (i : Nat) (a : Fin 3) :=
  R.countP fun r => A r i == a

variable {A : Table} {R I : IDs} {i j : Nat}

theorem shorten (C : Code A R I) (a : Fin 3) :
    Code A (dropAt A R i a) (I.erase i) := by
  refine ⟨C.rows.sublist List.filter_sublist, C.cols.erase i, ?_⟩
  intro x hx y hy z hz xy xz yz
  simp only [dropAt, List.mem_filter, bne_iff_ne] at hx hy hz
  obtain ⟨k,hk,hw⟩ := C.sep x hx.1 y hy.1 z hz.1 xy xz yz
  refine ⟨k, C.cols.mem_erase_iff.mpr ⟨?_,hk⟩,hw⟩
  intro e
  subst k
  have all : ∀ a x y z : Fin 3, x ≠ a → y ≠ a → z ≠ a → rainbow x y z → False := by
    unfold rainbow
    intro a x y z; omega
  exact all a _ _ _ hx.2 hy.2 hz.2 hw

theorem size_drop (A : Table) (R : IDs) (i : Nat) (a : Fin 3) :
    (dropAt A R i a).length + col A R i a = R.length := by
  induction R with
  | nil => rfl
  | cons r l ih =>
    by_cases e : A r i = a <;> simp [dropAt, col, e] at ih ⊢ <;> omega

theorem col_sum (A : Table) (R : IDs) (i : Nat) :
    col A R i 0 + col A R i 1 + col A R i 2 = R.length := by
  induction R with
  | nil => rfl
  | cons r l ih =>
    have e : A r i = 0 ∨ A r i = 1 ∨ A r i = 2 := by omega
    rcases e with e|e|e <;> simp [col,e] at ih ⊢ <;> omega

theorem drop_sum (A : Table) (R : IDs) (i j : Nat) (b : Fin 3) :
    col A (dropAt A R i 0) j b + col A (dropAt A R i 1) j b +
    col A (dropAt A R i 2) j b = 2 * col A R j b := by
  induction R with
  | nil => rfl
  | cons r l ih =>
    have e : A r i = 0 ∨ A r i = 1 ∨ A r i = 2 := by omega
    rcases e with e|e|e <;> by_cases u : A r j = b <;> simp [col,dropAt,e,u] at ih ⊢ <;> omega

theorem commute (A : Table) (R : IDs) (i j : Nat) (a b : Fin 3) :
    dropAt A (dropAt A R i a) j b = dropAt A (dropAt A R j b) i a := by
  simp only [dropAt, List.filter_filter, Bool.and_comm]

def Upper (n m : Nat) := ∀ {A R I}, Code A R I → I.length = n → R.length ≤ m

theorem floor_col {n m : Nat} (U : Upper n m) (C : Code A R I)
    (len : I.length = n + 1) (hi : i ∈ I) (a : Fin 3) :
    R.length ≤ m + col A R i a := by
  have h := U (shorten (i := i) C a) (by rw [List.length_erase_of_mem hi,len]; omega)
  have := size_drop A R i a
  omega

theorem next {n m : Nat} (U : Upper n m) : Upper (n+1) (3*m/2) := by
  intro A R I C len
  obtain ⟨i,hi⟩ := List.exists_mem_of_length_pos (show 0 < I.length by omega)
  have f := floor_col U C len hi
  have := col_sum A R i
  have h0 := f 0
  have h1 := f 1
  have h2 := f 2
  omega

/-- The external computational input is stated only at length nine. -/
structure Nine : Prop where
  bound : Upper 9 27
  balanced : ∀ {A R I}, Code A R I → I.length = 9 → R.length = 27 →
    ∀ i ∈ I, ∀ a, col A R i a = 9

def pick (u : Fin 3 → Nat) : Fin 3 := if u 0 = 14 then 0 else if u 1 = 14 then 1 else 2
def heavy (A : Table) (R : IDs) (i : Nat) := pick (col A R i)
def marks (A : Table) (m : Nat → Fin 3) : Mask := fun r i => A r i == m i

/-- Data local to the one-step shortenings of a single table. -/
structure LocalNine (A : Table) (R I : IDs) : Prop where
  cap : ∀ i ∈ I, ∀ a, (dropAt A R i a).length ≤ 27
  flat : ∀ i ∈ I, ∀ a, (dropAt A R i a).length = 27 →
    ∀ j ∈ I.erase i, ∀ b, col A (dropAt A R i a) j b = 9

theorem Nine.localize (K : Nine) (C : Code A R I) (len : I.length = 10) :
    LocalNine A R I := by
  constructor
  · intro i hi a
    exact K.bound (shorten C a) (by rw [List.length_erase_of_mem hi,len])
  · intro i hi a sz
    exact K.balanced (shorten C a) (by rw [List.length_erase_of_mem hi,len]) sz

theorem LocalNine.profile (K : LocalNine A R I) (sz : R.length = 40)
    (hi : i ∈ I) (a : Fin 3) :
    col A R i a = if a = heavy A R i then 14 else 13 := by
  have f (a : Fin 3) : R.length ≤ 27 + col A R i a := by
    have := K.cap i hi a
    have := size_drop A R i a
    omega
  have s := col_sum A R i
  have h0 := f 0
  have h1 := f 1
  have h2 := f 2
  have e : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  unfold heavy pick
  rcases e with rfl|rfl|rfl <;> repeat' first | split | omega

theorem LocalNine.after_heavy (K : LocalNine A R I) (nd : I.Nodup) (sz : R.length = 40)
    (hi : i ∈ I) (hj : j ∈ I.erase i) (b : Fin 3) :
    col A (dropAt A R i (heavy A R i)) j b = if b = heavy A R j then 10 else 8 := by
  have lit (a : Fin 3) (ha : a ≠ heavy A R i) : col A (dropAt A R i a) j b = 9 := by
    apply K.flat i hi a _ j hj
    have t := K.profile sz hi a
    simp [ha] at t
    have := size_drop A R i a
    omega
  have s := drop_sum A R i j b
  rw [K.profile sz (nd.mem_erase_iff.mp hj).2 b] at s
  have e : heavy A R i = 0 ∨ heavy A R i = 1 ∨ heavy A R i = 2 := by omega
  rcases e with e|e|e
  · rw [e]; rw [lit 1 (by omega), lit 2 (by omega)] at s; split at s <;> split <;> omega
  · rw [e]; rw [lit 0 (by omega), lit 2 (by omega)] at s; split at s <;> split <;> omega
  · rw [e]; rw [lit 0 (by omega), lit 1 (by omega)] at s; split at s <;> split <;> omega

theorem profile (K : Nine) (C : Code A R I) (len : I.length = 10) (sz : R.length = 40)
    (hi : i ∈ I) (a : Fin 3) :
    col A R i a = if a = heavy A R i then 14 else 13 := by
  exact (K.localize C len).profile sz hi a

theorem after_heavy (K : Nine) (C : Code A R I) (len : I.length = 10) (sz : R.length = 40)
    (hi : i ∈ I) (hj : j ∈ I.erase i) (b : Fin 3) :
    col A (dropAt A R i (heavy A R i)) j b = if b = heavy A R j then 10 else 8 := by
  exact (K.localize C len).after_heavy C.cols sz hi hj b

end Atlas.Tri
