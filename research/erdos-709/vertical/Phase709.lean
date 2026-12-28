module
public import Hall709
@[expose] public section
namespace Erdos709.Phase
open Finset

/-- Relative positions, not absolute translates. -/
def row (d s L : ℕ) : Finset ℕ :=
  (Icc 1 L).filter fun x => d ∣ s + x

def Matches (A : Finset ℕ) (s L : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, Set.InjOn f (A : Set ℕ) ∧ ∀ d ∈ A, f d ∈ row d s L

theorem offset_iff (A : Finset ℕ) (s L : ℕ) :
    Matches A s L ↔ HasDistinctMultiples A s L := by
  constructor
  · rintro ⟨f, hi, hm⟩
    refine ⟨fun d => s + f d, ?_, ?_⟩
    · intro x hx y hy h
      change s + f x = s + f y at h
      exact hi hx hy (by omega)
    · intro d hd
      have hh := hm d hd
      simp only [row, mem_filter, mem_Icc] at hh
      simp only [window, mem_Icc]
      exact ⟨⟨by omega, by omega⟩, hh.2⟩
  · rintro ⟨f, hi, hm⟩
    refine ⟨fun d => f d - s, ?_, ?_⟩
    · intro x hx y hy h
      change f x - s = f y - s at h
      have h₁ := (hm x hx).1
      have h₂ := (hm y hy).1
      simp only [window, mem_Icc] at h₁ h₂
      exact hi hx hy (by omega)
    · intro d hd
      obtain ⟨hh, hv⟩ := hm d hd
      simp only [window, mem_Icc] at hh
      simp only [row, mem_filter, mem_Icc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have he : s + (f d - s) = f d := by omega
      rwa [he]

/-- A full labelwise residue register preserves the actual ordered rows. -/
theorem residue_row {d s t L : ℕ} (h : s % d = t % d) :
    row d s L = row d t L := by
  ext x
  simp only [row, mem_filter]
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero,
    Nat.add_mod s x d, Nat.add_mod t x d, h]

theorem phase_iff {A : Finset ℕ} {s t L : ℕ}
    (h : ∀ d ∈ A, s % d = t % d) :
    HasDistinctMultiples A s L ↔ HasDistinctMultiples A t L := by
  rw [← offset_iff, ← offset_iff]
  constructor <;> rintro ⟨f, hi, hf⟩ <;> refine ⟨f, hi, ?_⟩
  · intro d hd
    rw [← residue_row (h d hd)]
    exact hf d hd
  · intro d hd
    rw [residue_row (h d hd)]
    exact hf d hd

/-- Reflection reverses relative offsets if the total center is admissible
for every label. It need not preserve any row without that premise. -/
theorem reflected_match {A : Finset ℕ} {s t L : ℕ}
    (hc : ∀ d ∈ A, d ∣ s+t+L+1) (hm : Matches A s L) :
    Matches A t L := by
  obtain ⟨f, hi, hf⟩ := hm
  refine ⟨fun d => L+1-f d, ?_, ?_⟩
  · intro x hx y hy he
    change L+1-f x = L+1-f y at he
    have h₁ := (mem_filter.mp (hf x hx)).1
    have h₂ := (mem_filter.mp (hf y hy)).1
    simp only [mem_Icc] at h₁ h₂
    exact hi hx hy (by omega)
  · intro d hd
    have hh := hf d hd
    simp only [row, mem_filter, mem_Icc] at hh ⊢
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have hsub := Nat.dvd_sub (hc d hd) hh.2
    have he : s+t+L+1-(s+f d) = t+(L+1-f d) := by omega
    rwa [he] at hsub

theorem glide_iff {A : Finset ℕ} {s t L : ℕ}
    (hc : ∀ d ∈ A, d ∣ s+t+L+1) :
    HasDistinctMultiples A s L ↔ HasDistinctMultiples A t L := by
  rw [← offset_iff, ← offset_iff]
  constructor
  · exact reflected_match hc
  · apply reflected_match
    intro d hd
    simpa only [Nat.add_comm t s] using hc d hd

def labels : Finset ℕ := {3,4,5,7,8,9}

theorem pair_ledger :
    ∀ a ∈ labels, ∀ b ∈ labels,
    (row a 191 9 ∩ row b 191 9).card =
      (row a 471 9 ∩ row b 471 9).card := by decide

theorem bad_union :
    labels.biUnion (fun d => row d 191 9) = {1,4,5,7,9} := by decide

theorem bad : ¬ HasDistinctMultiples labels 191 9 := by
  rw [← offset_iff]
  rintro ⟨f, hi, hf⟩
  have hsub : labels.image f ⊆ labels.biUnion (fun d => row d 191 9) := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
    exact mem_biUnion.mpr ⟨d, hd, hf d hd⟩
  have hcard := card_le_card hsub
  rw [card_image_of_injOn hi, bad_union] at hcard
  have hfalse : ¬ labels.card ≤ ({1,4,5,7,9} : Finset ℕ).card := by decide
  exact hfalse hcard

def pick (d : ℕ) : ℕ :=
  if d = 3 then 3 else if d = 4 then 9 else if d = 5 then 4 else
  if d = 7 then 5 else if d = 8 then 1 else 6

theorem good : HasDistinctMultiples labels 471 9 := by
  rw [← offset_iff]
  refine ⟨pick, ?_, ?_⟩
  · have h : ∀ a ∈ labels, ∀ b ∈ labels, pick a = pick b → a=b := by decide
    exact fun _ ha _ hb hab => h _ ha _ hb hab
  · show ∀ d ∈ labels, pick d ∈ row d 471 9
    decide

theorem pair_ledger_not_complete :
    (∀ a ∈ labels, ∀ b ∈ labels,
      (row a 191 9 ∩ row b 191 9).card =
        (row a 471 9 ∩ row b 471 9).card) ∧
      ¬ HasDistinctMultiples labels 191 9 ∧ HasDistinctMultiples labels 471 9 :=
  ⟨pair_ledger, bad, good⟩

#print axioms offset_iff
#print axioms residue_row
#print axioms phase_iff
#print axioms reflected_match
#print axioms glide_iff
#print axioms pair_ledger
#print axioms pair_ledger_not_complete
end Erdos709.Phase
