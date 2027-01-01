import ProbeThreshold

/-!
# The order of the savings from exact quadratic line reports

A fixed design can omit all dyadic positions on both axes. On a line
the difference at the least such position cannot be cancelled by any
of the larger positions in the first moment, by parity. Applied to a
square of side N with 2^k ≤ N < 2^(k+1), the construction saves
2kN − k² readings. Counting all report values bounds the saving of
even adaptive strategies by 12(k+1)N.
-/

namespace MomentTomography

open Finset

variable {n k m l : ℕ}

private theorem signed_binary (v : Fin k → ℤ) (ht : Ternary v)
    (hz : ∑ i, v i * (2 : ℤ)^i.val = 0) : v = 0 := by
  induction k with
  | zero => funext i; exact Fin.elim0 i
  | succ k ih =>
    rw [Fin.sum_univ_succ] at hz
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ,
      ← mul_assoc, ← sum_mul] at hz
    have bound := ht 0
    have first : v 0 = 0 := by omega
    have tail : (fun i : Fin k => v i.succ) = 0 :=
      ih _ (fun i => ht i.succ) (by omega)
    funext i
    cases i using Fin.cases with
    | zero => exact first
    | succ i => exact congrFun tail i

/-- The first k powers of two starting with 2⁰. -/
def dyadicPositions (h : 2^k ≤ n) : Fin k ↪ Fin n where
  toFun i := ⟨2^i.val, (Nat.pow_lt_pow_right (by decide : 1 < 2) i.isLt).trans_le h⟩
  inj' := by
    intro i j e
    exact Fin.ext (Nat.pow_right_injective (by decide : 2 ≤ 2) (congrArg Fin.val e))

private def keep (h : 2^k ≤ n) : Finset (Fin n) := (univ.map (dyadicPositions h))ᶜ

private theorem keep_card (h : 2^k ≤ n) : Fintype.card ↥(keep h) = n-k := by
  rw [Fintype.card_coe, keep, card_compl, card_map, card_univ, Fintype.card_fin,
    Fintype.card_fin]

/-- Reading the non-dyadic positions and knowing the first moment
determines a binary line. No moment of degree two is used here. -/
theorem dyadic_line (h : 2^k ≤ n) (v : Fin n → ℤ) (ht : Ternary v)
    (hz : moment v 1 = 0) (hout : ∀ i, i ∉ univ.map (dyadicPositions h) → v i = 0) :
    v = 0 := by
  have sum0 : ∑ i ∈ univ.map (dyadicPositions h), v i * (i.val : ℤ) ^ 1 = 0 := by
    rw [sum_subset (subset_univ _) (fun i _ e => by rw [hout i e, zero_mul])]
    exact hz
  rw [sum_map] at sum0
  have eq : (fun i => v (dyadicPositions h i)) = 0 := by
    apply signed_binary _ (fun i => ht _)
    change ∑ i : Fin k, v (dyadicPositions h i) * ((↑(2^i.val : ℕ) : ℤ)^1) = 0 at sum0
    simpa using sum0
  funext i
  by_cases mem : i ∈ univ.map (dyadicPositions h)
  · obtain ⟨j, _, rfl⟩ := mem_map.mp mem
    exact congrFun eq j
  exact hout i mem


/-- A single Cartesian product of positions works for every report. -/
theorem dyadic_rectangle (hm : 2^k ≤ m) (hn : 2^l ≤ n) :
    FixedBudget m n ((m-k)*(n-l)) := by
  let index : (↥(keep hm) × ↥(keep hn)) ≃ Fin ((m-k)*(n-l)) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, keep_card, keep_card])
  let q (a : Fin ((m-k)*(n-l))) := ((index.symm a).1.val, (index.symm a).2.val)
  refine fun _ => ⟨q, fun P Q hp hq eq => ?_⟩
  have h := common_reports hp hq
  have row (i : ↥(keep hm)) : diff P Q i.val = 0 := by
    apply dyadic_line hn _ (diff_ternary P Q _) (h.1 _).2.1
    intro j hj
    apply (diff_cell_zero _ _ _ _).2
    simpa [q] using eq (index (i, ⟨j, mem_compl.mpr hj⟩))
  apply (diff_zero_iff P Q).1
  funext i j
  exact congrFun (dyadic_line hm _ (fun a => diff_ternary P Q a j) (h.2 j).2.1
    (fun a ha => congrFun (row ⟨a, mem_compl.mpr ha⟩) j)) i

/-- Explicit two-sided bounds for the order of the saving, for every
dyadic scale. The lower bound on cost holds even for adaptive trees. -/
theorem square_probe_bounds (lo : 2^k ≤ n) (hi : n < 2^(k+1)) :
    FixedBudget n n ((n-k)*(n-k)) ∧
      ∀ d, AdaptiveBudget n n d → n*n ≤ 6*(k+1)*n + 6*(k+1)*n + d :=
  ⟨dyadic_rectangle lo lo, fun _ h => quadratic_probe_bits hi hi h⟩

#print axioms dyadic_line
#print axioms dyadic_rectangle
#print axioms square_probe_bounds

end MomentTomography
