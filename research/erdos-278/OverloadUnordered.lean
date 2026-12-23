/-
Copyright 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import OverloadNaturalDensity

open scoped BigOperators Classical
open CongruenceCovering
namespace Erdos278.Overload

/-- Sort an indexed finite family of rational weights by an actual permutation. -/
theorem sort_weights {n : ℕ} (w : Fin n → ℚ) :
    ∃ e : Equiv.Perm (Fin n), Monotone (w ∘ e) := by
  classical
  let s : Finset (Fin n) := Finset.univ
  let cmp : Fin n → Fin n → Bool := fun i j => decide (w i ≤ w j)
  let xs := s.toList.mergeSort cmp
  have hp : xs.Perm s.toList := List.mergeSort_perm _ _
  have hlen : xs.length = n := by simpa [s] using hp.length_eq
  have hn : xs.Nodup := hp.nodup_iff.mpr s.nodup_toList
  have hsort : xs.Pairwise (fun i j => w i ≤ w j) := by
    simpa [xs,cmp] using List.pairwise_mergeSort (le := cmp)
      (fun i j k hij hjk => by simp [cmp] at hij hjk ⊢; exact hij.trans hjk)
      (fun i j => by simp [cmp]; exact le_total _ _) s.toList
  let g (i : Fin n) := xs[i.val]'(by omega)
  have hg : Function.Injective g := by
    intro i j h
    apply Fin.ext
    exact hn.getElem_inj_iff.mp h
  let e := Equiv.ofBijective g ⟨hg,Finite.injective_iff_surjective.mp hg⟩
  refine ⟨e,?_⟩
  intro i j hij
  change w (g i) ≤ w (g j)
  rcases eq_or_lt_of_le hij with h|h
  · rw [h]
  · exact hsort.rel_getElem_of_lt (by omega) (by omega) h

theorem reindex_natDensity_values {n : ℕ} (d : Fin n → ℕ) (e : Equiv.Perm (Fin n)) :
    {δ : ℝ | ∃ a : Fin n → ℤ, HasNatDensity {x : ℕ | Covered (d ∘ e) a x} δ} =
      {δ : ℝ | ∃ a : Fin n → ℤ, HasNatDensity {x : ℕ | Covered d a x} δ} := by
  classical
  ext δ
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨a ∘ e.symm,?_⟩
    have hset : {x : ℕ | Covered (d ∘ e) a x} = {x : ℕ | Covered d (a ∘ e.symm) x} := by
      ext x
      change (∃ i, _ ≡ _ [ZMOD ((d ∘ e) i : ℤ)]) ↔
        ∃ j, _ ≡ _ [ZMOD (d j : ℤ)]
      constructor
      · rintro ⟨i,hi⟩
        exact ⟨e i,by simpa [Function.comp_apply] using hi⟩
      · rintro ⟨j,hj⟩
        exact ⟨e.symm j,by simpa [Function.comp_apply] using hj⟩
    rwa [hset] at ha
  · rintro ⟨a,ha⟩
    refine ⟨a ∘ e,?_⟩
    have hset : {x : ℕ | Covered d a x} = {x : ℕ | Covered (d ∘ e) (a ∘ e) x} := by
      ext x
      change (∃ i, _ ≡ _ [ZMOD (d i : ℤ)]) ↔
        ∃ j, _ ≡ _ [ZMOD ((d ∘ e) j : ℤ)]
      constructor
      · rintro ⟨i,hi⟩
        exact ⟨e.symm i,by simpa [Function.comp_apply] using hi⟩
      · rintro ⟨j,hj⟩
        exact ⟨e j,by simpa [Function.comp_apply] using hj⟩
    rwa [hset] at ha

/-- The closed-form optimum for sorted weights in the two-excess regime. -/
def twoExcessFormula {p : ℕ} (hp : 2 ≤ p) (w : Labels p → ℚ) : ℚ :=
  ((∑ i, w i) -
       min (triple (low (by omega) w 0) (low (by omega) w 1) (low (by omega) w 2))
        (low (by omega) w 0 * low (by omega) w 3 +
         low (by omega) w 1 * low (by omega) w 2)) / p

/-- Exact natural-density maximum on the original unordered integer
moduli, with the sorting permutation constructed internally. -/
theorem exact_unordered_two_excess {p : ℕ} (hp : 2 ≤ p) (m : Labels p → ℕ)
    (hm : ∀ i, 0 < m i) (hroot : ∀ i, p.Coprime (m i))
    (hpair : ∀ i j, i ≠ j → (m i).Coprime (m j)) :
    ∃ e : Equiv.Perm (Labels p), Monotone (weights m ∘ e) ∧
      IsGreatest {δ : ℝ | ∃ a : Labels p → ℤ,
        HasNatDensity {x : ℕ | Covered (fun i => p*m i) a x} δ}
        (twoExcessFormula hp (weights m ∘ e) : ℝ) := by
  obtain ⟨e,he⟩ := sort_weights (weights m)
  refine ⟨e,he,?_⟩
  have h := exact_natural_two_excess hp (m ∘ e) (fun i => hm (e i))
    (fun i => hroot (e i)) (fun i j hij => hpair _ _ (e.injective.ne hij)) he
  rw [← reindex_natDensity_values (fun i => p*m i) e]
  exact h

/-- Two opposing finite controls: the optimal collision shape switches. -/
theorem triple_example :
    triple (1/11:ℚ) (1/7) (1/5) < (1/11:ℚ)*(1/3)+(1/7)*(1/5) := by
  norm_num [triple]

theorem pairs_example :
    (1/13:ℚ)*(1/5)+(1/11)*(1/7) < triple (1/13:ℚ) (1/11) (1/7) := by
  norm_num [triple]

#print axioms sort_weights
#print axioms exact_unordered_two_excess
#print axioms triple_example
#print axioms pairs_example
end Erdos278.Overload
