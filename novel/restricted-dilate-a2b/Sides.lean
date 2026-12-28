import Scale

/-!
Parity chains for a normalized set: minimum `0`, both parities present.
-/

namespace RestrictedDilate

def evens (A : List Int) : List Int := A.filter fun x => x % 2 == 0

def odds (A : List Int) : List Int := A.filter fun x => x % 2 == 1

def halves (A : List Int) : List Int := (evens A).map fun x => x / 2

def oddIdx (A : List Int) : List Int := (odds A).map fun x => (x - 1) / 2

theorem mem_evens {A : List Int} {x : Int} : x ∈ evens A ↔ x ∈ A ∧ x % 2 = 0 := by
  simp [evens, List.mem_filter]

theorem mem_odds {A : List Int} {x : Int} : x ∈ odds A ↔ x ∈ A ∧ x % 2 = 1 := by
  simp [odds, List.mem_filter]

theorem mem_halves {A : List Int} {x : Int} :
    x ∈ halves A ↔ ∃ e ∈ A, e % 2 = 0 ∧ e / 2 = x := by
  constructor
  · intro hx
    simp [halves] at hx
    rcases hx with ⟨e, he, rfl⟩
    exact ⟨e, (mem_evens.1 he).1, (mem_evens.1 he).2, rfl⟩
  · intro hx
    rcases hx with ⟨e, he, heven, rfl⟩
    simp [halves]
    exact ⟨e, mem_evens.2 ⟨he, heven⟩, rfl⟩

theorem mem_oddIdx {A : List Int} {y : Int} :
    y ∈ oddIdx A ↔ ∃ o ∈ A, o % 2 = 1 ∧ (o - 1) / 2 = y := by
  constructor
  · intro hy
    simp [oddIdx] at hy
    rcases hy with ⟨o, ho, rfl⟩
    exact ⟨o, (mem_odds.1 ho).1, (mem_odds.1 ho).2, rfl⟩
  · intro hy
    rcases hy with ⟨o, ho, hodd, rfl⟩
    simp [oddIdx]
    exact ⟨o, mem_odds.2 ⟨ho, hodd⟩, rfl⟩

/-- Even restricted sums, recorded after dividing by `2`. -/
def rawS0 (A : List Int) : List Int :=
  (halves A).flatMap fun x => (A.filter fun b => b ≠ 2 * x).map fun b => x + b

/-- Odd restricted sums, recorded after subtracting `1` and dividing by `2`. -/
def rawS1 (A : List Int) : List Int :=
  (oddIdx A).flatMap fun y => (A.filter fun b => b ≠ 2 * y + 1).map fun b => y + b

theorem mem_rawS0 {A : List Int} {z : Int} :
    z ∈ rawS0 A ↔ ∃ x ∈ halves A, ∃ b ∈ A, b ≠ 2 * x ∧ z = x + b := by
  constructor
  · intro hz
    simp [rawS0] at hz
    rcases hz with ⟨x, hx, b, hb, rfl⟩
    exact ⟨x, hx, b, hb.1, hb.2, rfl⟩
  · intro hz
    rcases hz with ⟨x, hx, b, hb, hne, rfl⟩
    simp [rawS0]
    exact ⟨x, hx, b, ⟨hb, hne⟩, rfl⟩

theorem mem_rawS1 {A : List Int} {z : Int} :
    z ∈ rawS1 A ↔ ∃ y ∈ oddIdx A, ∃ b ∈ A, b ≠ 2 * y + 1 ∧ z = y + b := by
  constructor
  · intro hz
    simp [rawS1] at hz
    rcases hz with ⟨y, hy, b, hb, rfl⟩
    exact ⟨y, hy, b, hb.1, hb.2, rfl⟩
  · intro hz
    rcases hz with ⟨y, hy, b, hb, hne, rfl⟩
    simp [rawS1]
    exact ⟨y, hy, b, ⟨hb, hne⟩, rfl⟩

theorem even_sum_of_S0 {A : List Int} {z : Int}
    (hz : z ∈ rawS0 A) : 2 * z ∈ rawSums A := by
  rcases mem_rawS0.1 hz with ⟨x, hx, b, hb, hne, rfl⟩
  rcases mem_halves.1 hx with ⟨e, he, heven, hxeq⟩
  have he2 : e / 2 * 2 = e := Int.ediv_mul_cancel_of_emod_eq_zero heven
  have hx' : 2 * x = e := by omega
  have hne' : e ≠ b := by
    intro h
    apply hne
    omega
  have hsum : e + 2 * b = 2 * (x + b) := by omega
  simpa [hsum] using raw_of_pair he hb hne'

theorem odd_sum_of_S1 {A : List Int} {z : Int}
    (hz : z ∈ rawS1 A) : 2 * z + 1 ∈ rawSums A := by
  rcases mem_rawS1.1 hz with ⟨y, hy, b, hb, hne, rfl⟩
  rcases mem_oddIdx.1 hy with ⟨o, ho, hodd, hyeq⟩
  have ho' : o % 2 = 1 := hodd
  have hdiv : (o - 1) / 2 * 2 = o - 1 := by
    have : (o - 1) % 2 = 0 := by omega
    exact Int.ediv_mul_cancel_of_emod_eq_zero this
  have hy' : 2 * y + 1 = o := by omega
  have hne' : o ≠ b := by
    intro h
    apply hne
    omega
  have hsum : o + 2 * b = 2 * (y + b) + 1 := by omega
  simpa [hsum] using raw_of_pair ho hb hne'

theorem nodup_filter {p : Int → Bool} {A : List Int} (hn : A.Nodup) :
    (A.filter p).Nodup :=
  hn.filter p

theorem halves_nodup {A : List Int} (hs : IsSet A) : (halves A).Nodup := by
  have he : (evens A).Nodup := nodup_filter (nodup_of_sorted hs)
  refine nodup_map_half he ?_
  intro x hx
  exact (mem_evens.1 hx).2

theorem nodup_map_oddHalf {xs : List Int} (hnd : xs.Nodup)
    (hodd : ∀ x ∈ xs, x % 2 = 1) :
    (xs.map fun x => (x - 1) / 2).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx : x % 2 = 1 := hodd x (by simp)
    have hxs : ∀ y ∈ xs, y % 2 = 1 := fun y hy => hodd y (by simp [hy])
    have hnd' : xs.Nodup := (List.nodup_cons.mp hnd).2
    have hxnot : x ∉ xs := (List.nodup_cons.mp hnd).1
    simp only [List.map_cons, List.nodup_cons]
    constructor
    · intro hmem
      rcases List.mem_map.1 hmem with ⟨y, hy, hyx⟩
      have hyodd : y % 2 = 1 := hxs y hy
      have hx2 : (x - 1) / 2 * 2 = x - 1 :=
        Int.ediv_mul_cancel_of_emod_eq_zero (by omega)
      have hy2 : (y - 1) / 2 * 2 = y - 1 :=
        Int.ediv_mul_cancel_of_emod_eq_zero (by omega)
      have : x = y := by omega
      exact hxnot (this ▸ hy)
    · exact ih hnd' hxs

theorem oddIdx_nodup {A : List Int} (hs : IsSet A) : (oddIdx A).Nodup := by
  have ho : (odds A).Nodup := nodup_filter (nodup_of_sorted hs)
  refine nodup_map_oddHalf ho ?_
  intro x hx
  exact (mem_odds.1 hx).2

end RestrictedDilate
