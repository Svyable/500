import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! Exact reverse matching contract for nonempty finite generators of
possibly different sizes. The uniform prefixLoad criterion is classical;
see Claim 8 in The Erdős matching conjecture for large n,
arXiv:2612.23446 (which itself cites earlier work).
The tagged-slot Hall formulation does not require uniformity. -/

namespace ReverseShift
open Finset

variable {ι : Type*} [Fintype ι]

abbrev Slot (g : ι → Finset ℕ) := Σ i, ↥(g i)

def deadline {g : ι → Finset ℕ} (p : Slot g) : ℕ := p.2.val + 1

noncomputable def prefixLoad (g : ι → Finset ℕ) (t : ℕ) : ℕ := by
  classical
  exact (univ.filter (fun p : Slot g => deadline p ≤ t)).card

theorem prefix_iff_injection (g : ι → Finset ℕ) :
    (∀ t, prefixLoad g t ≤ t) ↔
      ∃ f : Slot g → ℕ, Function.Injective f ∧ ∀ p, f p < deadline p := by
  classical
  constructor
  · intro h
    have hall : ∀ s : Finset (Slot g),
        s.card ≤ (s.biUnion (fun p => range (deadline p))).card := by
      intro s
      by_cases hs : s.Nonempty
      · let im := s.image (fun p => deadline p)
        have hi : im.Nonempty := hs.image _
        let t := im.max' hi
        have ht : t ∈ im := im.max'_mem hi
        obtain ⟨p, hp, he⟩ := mem_image.mp ht
        have hsub : s ⊆ univ.filter (fun p : Slot g => deadline p ≤ t) := by
          intro q hq
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          exact le_max' im _ (mem_image.mpr ⟨q, hq, rfl⟩)
        calc
          s.card ≤ (univ.filter (fun p : Slot g => deadline p ≤ t)).card :=
            card_le_card hsub
          _ = prefixLoad g t := rfl
          _ ≤ t := h t
          _ = (range (deadline p)).card := by simp [he]
          _ ≤ (s.biUnion (fun p => range (deadline p))).card := by
            apply card_le_card
            intro y hy
            exact mem_biUnion.mpr ⟨p, hp, hy⟩
      · rw [not_nonempty_iff_eq_empty.mp hs]
        simp
    obtain ⟨f, hf, hmem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_existsInjective'
        (fun p : Slot g => range (deadline p))).mp hall
    exact ⟨f, hf, fun p => mem_range.mp (hmem p)⟩
  · rintro ⟨f, hf, hb⟩ t
    let s := univ.filter (fun p : Slot g => deadline p ≤ t)
    have hsub : s.image f ⊆ range t := by
      intro y hy
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
      have ht : deadline p ≤ t := (mem_filter.mp hp).2
      exact mem_range.mpr (lt_of_lt_of_le (hb p) ht)
    calc
      prefixLoad g t = s.card := rfl
      _ = (s.image f).card := (card_image_of_injective s hf).symm
      _ ≤ (range t).card := card_le_card hsub
      _ = t := card_range t

/-- A generator can be lowered by replacing every point with a distinct weakly
smaller point. This is the coordinatewise shift relation. -/
def Lowered (A B : Finset ℕ) : Prop :=
  ∃ f : ↥A → ℕ, Function.Injective f ∧
    (∀ x, f x ≤ x.val) ∧ B = univ.image f

theorem lowered_rows_iff (g : ι → Finset ℕ) :
    (∀ t, prefixLoad g t ≤ t) ↔
      ∃ B : ι → Finset ℕ,
        (∀ i, Lowered (g i) (B i)) ∧ Pairwise (fun i j => Disjoint (B i) (B j)) := by
  classical
  rw [prefix_iff_injection]
  constructor
  · rintro ⟨f, hf, hb⟩
    let B : ι → Finset ℕ := fun i => univ.image (fun x : ↥(g i) => f ⟨i, x⟩)
    refine ⟨B, ?_, ?_⟩
    · intro i
      refine ⟨fun x => f ⟨i, x⟩, ?_, ?_, rfl⟩
      · intro x y h
        have hxy : (⟨i, x⟩ : Slot g) = ⟨i, y⟩ := hf h
        exact Subtype.ext (congrArg (fun p : Slot g => p.2.val) hxy)
      · intro x
        exact Nat.le_of_lt_succ (hb ⟨i, x⟩)
    · intro i j hij
      apply disjoint_left.mpr
      intro x hi hj
      obtain ⟨u, _, hu⟩ := mem_image.mp hi
      obtain ⟨v, _, hv⟩ := mem_image.mp hj
      have h : (⟨i, u⟩ : Slot g) = ⟨j, v⟩ := hf (hu.trans hv.symm)
      exact hij (congrArg Sigma.fst h)
  · rintro ⟨B, hlow, hdisj⟩
    choose f hf hb hB using hlow
    refine ⟨fun p => f p.1 p.2, ?_, ?_⟩
    · rintro ⟨i, x⟩ ⟨j, y⟩ h
      change f i x = f j y at h
      by_cases hij : i = j
      · subst j
        have hxy : x = y := hf i h
        subst y
        rfl
      · exfalso
        have hix : f i x ∈ B i := by
          rw [hB i]
          exact mem_image.mpr ⟨x, mem_univ _, rfl⟩
        have hjx : f i x ∈ B j := by
          rw [hB j, h]
          exact mem_image.mpr ⟨y, mem_univ _, rfl⟩
        exact (disjoint_left.mp (hdisj hij)) hix hjx
    · intro p
      exact Nat.lt_succ_of_le (hb p.1 p.2)

/-- In a downward-closed family, a prefixLoad certificate reconstructs actual
pairwise disjoint nonempty members, not merely compressed layer counts. -/
theorem reconstruct (F : Finset (Finset ℕ)) (g : ι → Finset ℕ)
    (hg : ∀ i, g i ∈ F) (hne : ∀ i, (g i).Nonempty)
    (hshift : ∀ A ∈ F, ∀ B, Lowered A B → B ∈ F)
    (h : ∀ t, prefixLoad g t ≤ t) :
    ∃ B : ι → Finset ℕ, (∀ i, B i ∈ F ∧ (B i).Nonempty) ∧
      Pairwise (fun i j => Disjoint (B i) (B j)) := by
  obtain ⟨B, hlow, hd⟩ := (lowered_rows_iff g).mp h
  refine ⟨B, ?_, hd⟩
  intro i
  refine ⟨hshift (g i) (hg i) (B i) (hlow i), ?_⟩
  obtain ⟨f, _, _, hB⟩ := hlow i
  obtain ⟨x, hx⟩ := hne i
  rw [hB]
  exact ⟨f ⟨x, hx⟩, mem_image.mpr ⟨⟨x, hx⟩, mem_univ _, rfl⟩⟩

#print axioms prefix_iff_injection
#print axioms lowered_rows_iff
#print axioms reconstruct

end ReverseShift
