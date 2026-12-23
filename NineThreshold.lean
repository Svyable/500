module
public import NineWitness
public import TwoSided
@[expose] public section
namespace NinePiles
open Finset

/-- Specialized two-sided deficit inequality, now uniform from B=52. -/
theorem budget52 (B : ℤ) (r : ℕ) (hb : 52 ≤ B) (hr : r < 9) :
    let A : ℤ := 2 + (if r = 0 then 0 else if r = 1 then 1 else if r ≤ 4 then 2 else 3 : ℕ)
    5*(B-A)^2 + 4*(B-A+r)^2 > 20*(6*B*A+A^2-2*B*r) := by
  have h : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num <;>
    nlinarith [sq_nonneg (B-52)]

theorem exact52 (B : ℤ) (r : ℕ) (hb : 52 ≤ B) (hr : r < 9) :
    IsLeast (payout (9*B+r)) (predicted (9*B+r)) := by
  refine ⟨attain_prediction B r (by omega) hr,?_⟩
  rintro S ⟨x,hx,hm,hcap⟩
  let s : ℕ := if r = 0 then 0 else if r = 1 then 1 else if r ≤ 4 then 2 else 3
  have hs : s ≤ 3 := by unfold s; split_ifs <;> omega
  have hleast (t : ℕ) (ht : t < s) : t*t < r := by
    have ht' : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases ht' with rfl|rfl|rfl <;> unfold s at ht <;> split_ifs at ht <;> omega
  have he : predicted (9*B+r) = (↑(3:ℕ):ℤ)*B+Piles.tri 3+s := by
    rw [Piles.tri_eq]
    unfold predicted s
    have hdiv : (9*B+(r:ℤ))/9 = B := by omega
    have hmod : (9*B+(r:ℤ))%9 = r := by omega
    rw [hdiv,hmod]
    split_ifs <;> omega
  rw [he]
  by_contra! bad
  let A : ℤ := 2 + s
  have hcap' : Piles.Cap (k := 3) x (3*B+A) := by
    intro u hu
    have h := hcap u hu
    have ht : Piles.tri 3 = 3 := by decide
    dsimp [A]; omega
  have hsmall : ∀ u, Piles.Chain (Piles.up (k := 3) x) u ∨ Piles.Chain (Piles.down (k := 3) x) u → u.card ≤ 3 := by
    have hbudget := budget52 B r hb hr
    intro u hu
    apply Piles.short_two_sided (k := 3) (B := B) (A := A) (r := (r:ℤ))
      (by decide) (by omega) (by dsimp [A]; omega) (by omega) (by dsimp [A]; omega) _ x hx (by simpa using hm) (by simpa using hcap') u hu
    dsimp [A, s] at *
    norm_num at *
    exact hbudget
  exact (not_le_of_gt bad) (Piles.grid_bound (k := 3) (by decide) hx (by simpa using hm) hcap hsmall hs hleast)

/-- A bound on every total, phrased without quotient/remainder parameters. -/
theorem exact_from468 (N : ℤ) (hn : 468 ≤ N) :
    IsLeast (payout N) (predicted N) := by
  let B := N / 9
  let r := (N % 9).toNat
  have hb : 52 ≤ B := by dsimp [B]; omega
  have hr : r < 9 := by dsimp [r]; omega
  have he : 9*B+(r:ℤ) = N := by dsimp [B,r]; omega
  simpa only [he] using exact52 B r hb hr

/-- Both sides of the currently kernel-certified threshold interval. -/
theorem uniform_bracket :
    (∀ B : ℤ, (∀ N : ℤ, 9*B ≤ N → IsLeast (payout N) (predicted N)) → 8 ≤ B) ∧
    (∀ N : ℤ, 9*52 ≤ N → IsLeast (payout N) (predicted N)) :=
  ⟨threshold_necessary, fun N h => exact_from468 N (by omega)⟩

#print axioms exact_from468
#print axioms uniform_bracket
#print axioms budget52
#print axioms exact52
end NinePiles
