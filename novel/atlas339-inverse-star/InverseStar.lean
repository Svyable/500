import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
/-!
# Rigidity of inverse shifts in a saturated star (`k + 1` is the critical rank)

If the ground set has at least `4(k+1)+2` points, opposite, disjoint packets
force two more disjoint upper-layer sets and so a forbidden four-matching.
A third packet disjoint from any two compares their orientations.

The 13-point control satisfies all the inverse-shift membership equations
at critical rank 3 but is not a star. This proves that the 14-point capacity
requirement cannot be decreased at that rank. The single inverse-shift idea
for rank 3 is written in Svyable/500 PR #51; this file generalizes and checks
the structural step and its boundary control. It does not assume or prove
LP equality rigidity, the bitmask adapter, or the full compression chain.
-/

open Finset
namespace Atlas339

private theorem spare {V : Type*} [Fintype V] [DecidableEq V] (A : Finset V) (d : ℕ)
    (h : A.card + d ≤ Fintype.card V) :
    ∃ B : Finset V, B.card = d ∧ Disjoint A B := by
  have hsub : A ⊆ Finset.univ := Finset.subset_univ A
  obtain ⟨B, hB, hc⟩ := Finset.exists_subset_card_eq (s := Finset.univ \ A) (n := d) (by
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ]
    omega)
  refine ⟨B, hc, Finset.disjoint_left.mpr ?_⟩
  intro x hxA hxB
  exact (Finset.mem_sdiff.mp (hB hxB)).2 hxA

/-- Among families containing the entire upper tail, a two-center split cannot
   vary with the packet. Applies in particular to triples on 14 points. -/
theorem uniform_orientation {V : Type*} [Fintype V] [DecidableEq V]
    (F : Set (Finset V)) (i j : V) (hij : i ≠ j) (k : ℕ)
    (hN : 4*k + 6 ≤ Fintype.card V)
    (upper : ∀ A : Finset V, A.card = k+2 → A ∈ F)
    (noFour : ∀ A B C D : Finset V, A ∈ F → B ∈ F → C ∈ F → D ∈ F →
      Disjoint A B → Disjoint A C → Disjoint A D →
      Disjoint B C → Disjoint B D → Disjoint C D → False)
    (side : Finset V → Bool)
    (realizes : ∀ A : Finset V, A.card = k → i ∉ A → j ∉ A →
      insert (if side A then i else j) A ∈ F) :
    ∀ A B : Finset V, A.card = k → B.card = k →
      i ∉ A → j ∉ A → i ∉ B → j ∉ B → side A = side B := by
  have local_same : ∀ A B : Finset V, A.card = k → B.card = k →
      i ∉ A → j ∉ A → i ∉ B → j ∉ B → Disjoint A B → side A = side B := by
    intro A B hA hB hiA hjA hiB hjB hab
    by_contra hne
    let X := insert (if side A then i else j) A
    let Y := insert (if side B then i else j) B
    have hxy : Disjoint X Y := by
      cases hsa : side A <;> cases hsb : side B <;>
        simp_all [X, Y, Finset.disjoint_insert_left, Finset.disjoint_insert_right, Ne.symm hij]
    have hcX : X.card = k+1 := by
      rw [Finset.card_insert_of_notMem, hA]
      split <;> assumption
    have hcY : Y.card = k+1 := by
      rw [Finset.card_insert_of_notMem, hB]
      split <;> assumption
    have hcXY : (X ∪ Y).card = 2*(k+1) := by
      rw [Finset.card_union_of_disjoint hxy, hcX, hcY]
      omega
    obtain ⟨C, hcC, hC⟩ := spare (X ∪ Y) (k+2) (by omega)
    have hcXYC := Finset.card_union_le (X ∪ Y) C
    obtain ⟨D, hcD, hD⟩ := spare (X ∪ Y ∪ C) (k+2) (by omega)
    rw [Finset.disjoint_union_left] at hC
    rw [Finset.disjoint_union_left, Finset.disjoint_union_left] at hD
    exact noFour X Y C D (realizes A hA hiA hjA) (realizes B hB hiB hjB)
      (upper C hcC) (upper D hcD) hxy hC.1 hD.1.1 hC.2 hD.1.2 hD.2
  intro A B hA hB hiA hjA hiB hjB
  have hu := Finset.card_union_le A B
  have hu' := Finset.card_union_le ({i,j} : Finset V) (A ∪ B)
  have hijc : ({i,j} : Finset V).card = 2 := by simp [hij]
  obtain ⟨C, hcC, hC⟩ := spare ({i,j} ∪ (A ∪ B)) k (by omega)
  rw [Finset.disjoint_union_left, Finset.disjoint_union_left,
    Finset.disjoint_insert_left, Finset.disjoint_singleton_left] at hC
  exact (local_same A C hA hcC hiA hjA hC.1.1 hC.1.2 hC.2.1).trans
    (local_same B C hB hcC hiB hjB hC.1.1 hC.1.2 hC.2.2).symm
/-- A full upper tail together with the first layer through a fixed point. -/
def Star {V : Type*} (k : ℕ) (i : V) : Set (Finset V) :=
  {A | k+2 ≤ A.card ∨ A.card = k+1 ∧ i ∈ A}

/-- Exact inverse shift at a distinguished center. Side-free orbits are
unchanged; on a two-element orbit the lower membership is the union
of the two original bits and the upper membership is their intersection. -/
theorem inverse_center_shift {V : Type*} [Fintype V] [DecidableEq V]
    (F : Set (Finset V)) (i j : V) (hij : i ≠ j) (k : ℕ)
    (hN : 4*k + 6 ≤ Fintype.card V)
    (noFour : ∀ A B C D : Finset V, A ∈ F → B ∈ F → C ∈ F → D ∈ F →
      Disjoint A B → Disjoint A C → Disjoint A D →
      Disjoint B C → Disjoint B D → Disjoint C D → False)
    (fixed : ∀ A : Finset V, (i ∈ A ↔ j ∈ A) → (A ∈ F ↔ A ∈ Star k i))
    (lo : ∀ A : Finset V, i ∉ A → j ∉ A →
      (insert i A ∈ Star k i ↔ insert i A ∈ F ∨ insert j A ∈ F))
    (hi : ∀ A : Finset V, i ∉ A → j ∉ A →
      (insert j A ∈ Star k i ↔ insert i A ∈ F ∧ insert j A ∈ F)) :
    F = Star k i ∨ F = Star k j := by
  classical
  have pair : ∀ A : Finset V, i ∉ A → j ∉ A →
      ((k ≤ A.card) ↔ insert i A ∈ F ∨ insert j A ∈ F) ∧
      ((k+1 ≤ A.card) ↔ insert i A ∈ F ∧ insert j A ∈ F) := by
    intro A hiA hjA
    have hl := lo A hiA hjA
    have hh := hi A hiA hjA
    simp only [Star, Set.mem_ofPred_eq, Finset.card_insert_of_notMem hiA,
      Finset.card_insert_of_notMem hjA, Finset.mem_insert, and_true,
      hij, hiA, or_false, and_false] at hl hh
    exact ⟨(show k ≤ A.card ↔ k+2 ≤ A.card+1 ∨ A.card+1 = k+1 by omega).trans hl,
      (show k+1 ≤ A.card ↔ k+2 ≤ A.card+1 by omega).trans hh⟩
  have upper : ∀ A : Finset V, A.card = k+2 → A ∈ F := by
    intro A hc
    by_cases hia : i ∈ A <;> by_cases hja : j ∈ A
    · exact (fixed A (iff_of_true hia hja)).2 (Or.inl (by omega))
    · let B := A.erase i
      have hB : B.card + 1 = A.card := by
        rw [← Finset.card_insert_of_notMem (Finset.notMem_erase i A), Finset.insert_erase hia]
      have hp := (pair B (Finset.notMem_erase i A) (fun hm => hja (Finset.mem_of_mem_erase hm))).2
      have he := (hp.mp (by omega)).1
      rwa [show insert i B = A from Finset.insert_erase hia] at he
    · let B := A.erase j
      have hB : B.card + 1 = A.card := by
        rw [← Finset.card_insert_of_notMem (Finset.notMem_erase j A), Finset.insert_erase hja]
      have hp := (pair B (fun hm => hia (Finset.mem_of_mem_erase hm)) (Finset.notMem_erase j A)).2
      have he := (hp.mp (by omega)).2
      rwa [show insert j B = A from Finset.insert_erase hja] at he
    · exact (fixed A (iff_of_false hia hja)).2 (Or.inl (by omega))
  let side (A : Finset V) : Bool := decide (insert i A ∈ F)
  have selected : ∀ A : Finset V, A.card = k → i ∉ A → j ∉ A →
      insert (if side A then i else j) A ∈ F := by
    intro A hA hiA hjA
    by_cases h : insert i A ∈ F
    · simp [side, h]
    · have hyp := (pair A hiA hjA).1.mp (by omega)
      simpa [side, h] using hyp.resolve_left h
  have hct : ({i,j} : Finset V).card = 2 := by simp [hij]
  obtain ⟨U, hu, hU⟩ := spare ({i,j} : Finset V) k (by omega)
  rw [Finset.disjoint_insert_left, Finset.disjoint_singleton_left] at hU
  have eq_side := fun A hA hiA hjA =>
    uniform_orientation F i j hij k hN upper noFour side selected A U hA hu hiA hjA hU.1 hU.2
  let c := if side U then i else j
  have hmem : ∀ A : Finset V, i ∉ A → j ∉ A →
      (insert i A ∈ F ↔ insert i A ∈ Star k c) ∧
      (insert j A ∈ F ↔ insert j A ∈ Star k c) := by
    intro A hiA hjA
    obtain ⟨hl, hh⟩ := pair A hiA hjA
    by_cases hbig : k+1 ≤ A.card
    · obtain ⟨h1,h2⟩ := hh.mp hbig
      constructor
      · exact iff_of_true h1 (Or.inl (by rw [Finset.card_insert_of_notMem hiA]; omega))
      · exact iff_of_true h2 (Or.inl (by rw [Finset.card_insert_of_notMem hjA]; omega))
    by_cases hsmall : A.card < k
    · have hn : ¬ (insert i A ∈ F ∨ insert j A ∈ F) := fun h => by have := hl.mpr h; omega
      constructor
      · refine iff_of_false (fun h => hn (Or.inl h)) ?_
        simp only [Star, Set.mem_ofPred_eq, Finset.card_insert_of_notMem hiA]
        omega
      · refine iff_of_false (fun h => hn (Or.inr h)) ?_
        simp only [Star, Set.mem_ofPred_eq, Finset.card_insert_of_notMem hjA]
        omega
    have hk : A.card = k := by omega
    have hs := eq_side A hk hiA hjA
    have hn := mt hh.mpr hbig
    have hOne := hl.mp (by omega)
    have hc (e : V) (heA : e ∉ A) :
        insert e A ∈ Star k c ↔ c = e := by
      have hca : c ∉ A := by dsimp [c]; split <;> assumption
      simp [Star, Finset.card_insert_of_notMem heA, hk, hca, show ¬ k+2 ≤ k+1 by omega]
    rw [hc i hiA, hc j hjA]
    cases hU' : side U
    · have hx : ¬ insert i A ∈ F := by
        simpa [side] using hs.trans hU'
      exact ⟨iff_of_false hx (by simp [c, hU', Ne.symm hij]),
        iff_of_true (hOne.resolve_left hx) (by simp [c,hU'])⟩
    · have hx : insert i A ∈ F := by
        simpa [side] using hs.trans hU'
      exact ⟨iff_of_true hx (by simp [c,hU']),
        iff_of_false (fun h => hn ⟨hx,h⟩) (by simp [c,hU',hij])⟩
  have heq : F = Star k c := by
    ext A
    by_cases hiA : i ∈ A <;> by_cases hjA : j ∈ A
    · rw [fixed A (iff_of_true hiA hjA)]
      have hcA : c ∈ A := by dsimp [c]; split <;> assumption
      simp [Star, hiA, hcA]
    · have e := (hmem (A.erase i) (Finset.notMem_erase i A)
          (fun hm => hjA (Finset.mem_of_mem_erase hm))).1
      rwa [Finset.insert_erase hiA] at e
    · have e := (hmem (A.erase j) (fun hm => hiA (Finset.mem_of_mem_erase hm))
          (Finset.notMem_erase j A)).2
      rwa [Finset.insert_erase hjA] at e
    · rw [fixed A (iff_of_false hiA hjA)]
      have hcA : c ∉ A := by dsimp [c]; split <;> assumption
      simp [Star, hiA, hcA]
  cases hs : side U
  · exact Or.inr (by simpa [c, hs] using heq)
  · exact Or.inl (by simpa [c, hs] using heq)

/-- Sharpness mechanism: below the threshold, every family of upper-tail
sets and lower-layer sets meeting one of two centers is matching-free. -/
theorem below_threshold_noFour {V : Type*} [Fintype V] [DecidableEq V]
    (F : Set (Finset V)) (i j : V) (k : ℕ)
    (hN : Fintype.card V < 4*k+6)
    (shape : ∀ A : Finset V, A ∈ F → k+2 ≤ A.card ∨
      (A.card = k+1 ∧ (i ∈ A ∨ j ∈ A))) :
    ∀ A B C D : Finset V, A ∈ F → B ∈ F → C ∈ F → D ∈ F →
      Disjoint A B → Disjoint A C → Disjoint A D →
      Disjoint B C → Disjoint B D → Disjoint C D → False := by
  intro A B C D ha hb hc hd hab hac had hbc hbd hcd
  have hABC : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hac,hbc⟩
  have hABCD : Disjoint (A ∪ B ∪ C) D :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨had,hbd⟩,hcd⟩
  have hcnt := Finset.card_le_card (Finset.subset_univ (A ∪ B ∪ C ∪ D))
  rw [Finset.card_union_of_disjoint hABCD, Finset.card_union_of_disjoint hABC,
    Finset.card_union_of_disjoint hab, Finset.card_univ] at hcnt
  have noTriple : ∀ X Y Z : Finset V, Disjoint X Y → Disjoint X Z → Disjoint Y Z →
      (i ∈ X ∨ j ∈ X) → (i ∈ Y ∨ j ∈ Y) → (i ∈ Z ∨ j ∈ Z) → False := by
    intro X Y Z hxy hxz hyz hx hy hz
    have hxy' := Finset.disjoint_left.mp hxy
    have hxz' := Finset.disjoint_left.mp hxz
    have hyz' := Finset.disjoint_left.mp hyz
    rcases hx with hx|hx <;> rcases hy with hy|hy <;> rcases hz with hz|hz <;>
      first | exact hxy' hx hy | exact hxz' hx hz | exact hyz' hy hz
  rcases shape A ha with hA|⟨hA,qA⟩ <;>
    rcases shape B hb with hB|⟨hB,qB⟩ <;>
    rcases shape C hc with hC|⟨hC,qC⟩ <;>
    rcases shape D hd with hD|⟨hD,qD⟩ <;>
    first
    | omega
    | exact noTriple A B C hab hac hbc qA qB qC
    | exact noTriple A B D hab had hbd qA qB qD
    | exact noTriple A C D hac had hcd qA qC qD
    | exact noTriple B C D hbc hbd hcd qB qC qD

/-- An actual mixed inverse-shift example on 13 points: packets using point 2 orient toward 0; the others orient toward 1.
Here the low layer consists of triples (whose residual packets are pairs). -/
def mixed13 : Set (Finset (Fin 13)) :=
  {A | 4 ≤ A.card ∨ A.card = 3 ∧
    ((0 ∈ A ∧ (1 ∈ A ∨ 2 ∈ A)) ∨ (1 ∈ A ∧ 0 ∉ A ∧ 2 ∉ A))}

theorem mixed13_boundary :
    (∀ A B C D : Finset (Fin 13),
      A ∈ mixed13 → B ∈ mixed13 → C ∈ mixed13 → D ∈ mixed13 →
      Disjoint A B → Disjoint A C → Disjoint A D →
      Disjoint B C → Disjoint B D → Disjoint C D → False) ∧
    (∀ A : Finset (Fin 13), (0 ∈ A ↔ 1 ∈ A) → (A ∈ mixed13 ↔ A ∈ Star 2 0)) ∧
    (∀ A : Finset (Fin 13), 0 ∉ A → 1 ∉ A →
      (insert 0 A ∈ Star 2 0 ↔ insert 0 A ∈ mixed13 ∨ insert 1 A ∈ mixed13)) ∧
    (∀ A : Finset (Fin 13), 0 ∉ A → 1 ∉ A →
      (insert 1 A ∈ Star 2 0 ↔ insert 0 A ∈ mixed13 ∧ insert 1 A ∈ mixed13)) ∧
    mixed13 ≠ Star 2 0 ∧ mixed13 ≠ Star 2 1 := by
  refine ⟨below_threshold_noFour mixed13 0 1 2 (by decide) ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A h
    change 4 ≤ A.card ∨ A.card = 3 ∧ _ at h
    tauto
  · intro A h
    change (4 ≤ A.card ∨ A.card = 3 ∧ _) ↔ (4 ≤ A.card ∨ A.card = 3 ∧ 0 ∈ A)
    tauto
  · intro A h0 h1
    simp only [Star, mixed13, Set.mem_ofPred_eq, Finset.card_insert_of_notMem h0,
      Finset.card_insert_of_notMem h1]
    have h10 : (1 : Fin 13) ≠ 0 := by decide
    have h01 : (0 : Fin 13) ≠ 1 := by decide
    have h20 : (2 : Fin 13) ≠ 0 := by decide
    have h21 : (2 : Fin 13) ≠ 1 := by decide
    simp only [Finset.mem_insert, h10, h01, h20, h21, h0, h1, or_false, false_or,
      true_and, not_false_eq_true, false_and, true_or, and_true]
    tauto
  · intro A h0 h1
    simp only [Star, mixed13, Set.mem_ofPred_eq, Finset.card_insert_of_notMem h0,
      Finset.card_insert_of_notMem h1]
    have h10 : (1 : Fin 13) ≠ 0 := by decide
    have h01 : (0 : Fin 13) ≠ 1 := by decide
    have h20 : (2 : Fin 13) ≠ 0 := by decide
    have h21 : (2 : Fin 13) ≠ 1 := by decide
    simp only [Finset.mem_insert, h10, h01, h20, h21, h0, h1, or_false, false_or,
      true_and, not_false_eq_true, false_and, true_or, and_true]
    tauto
  · intro he
    have hm : ({1,4,5} : Finset (Fin 13)) ∈ mixed13 := by simp [mixed13]
    rw [he] at hm
    exact (by simp [Star] : ({1,4,5} : Finset (Fin 13)) ∉ Star 2 0) hm
  · intro he
    have hm : ({0,2,3} : Finset (Fin 13)) ∈ mixed13 := by simp [mixed13]
    rw [he] at hm
    exact (by simp [Star] : ({0,2,3} : Finset (Fin 13)) ∉ Star 2 1) hm

end Atlas339
#print axioms Atlas339.mixed13_boundary
#print axioms Atlas339.below_threshold_noFour
#print axioms Atlas339.inverse_center_shift
#print axioms Atlas339.uniform_orientation
