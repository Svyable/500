import Mathlib.Data.Finset.Card
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Erdős 589 → 1024 lower-half adapter (conditional interface, ours)

Donor (external, not ours, not replayed here): Gonzalo Olivares
Velázquez / GurdjieffTrader, `lean-aportes` pin
`2da8a33b0fae7b4f896e24e275fbebf557ee4403`, Apache-2.0, Lean v4.36.0.
Their `linear_indep` (Duke–Lefmann–Rödl via Verstraete–Wilson,
classical) gives, for a linear triple system with degrees `≤ d`,
`d` large, an independent set of size `≥ c √(log d / d) · |verts|`.
That is the Füredi 1991 lower bound for Erdős 589; exact order of
589 remains open. We do not duplicate that formalization.

What is proved here (the adapter toward Erdős 1024's lower half,
`√(n log n) = O(α_min(n))`, Phelps–Rödl classical):
1. linearity alone forces `2 · deg(v) ≤ n - 1` (edges through `v`
   contribute pairwise-disjoint pairs), so `d = n/2` is admissible;
2. conditional on the donor theorem as an explicit hypothesis,
   every linear triple system on `Fin n` with `n/2` above the donor
   threshold has an independent set
   `|I| ≥ c √(log (n/2) / (n/2)) · n`.

Label: conditional-on-donor-interface, classical, no novelty ours.
Duplication note: plby/lean-proofs reportedly proves Phelps–Rödl
bounds via KMV Lemma 5 (unlicensed aux files); value here is the
licensed donor + explicit FC-shaped bridge, not priority. The
1024 upper half (Steiner construction) is untouched.
-/

open Finset

namespace Erdos589Adapter

/-- Linear triple system on `Fin n`: 3-uniform, pairwise
intersections of distinct edges have size at most 1. -/
def IsLinear {n : ℕ} (E : Finset (Finset (Fin n))) : Prop :=
  (∀ e ∈ E, e.card = 3) ∧
  ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ 1

/-- Degree of a vertex. -/
def degree {n : ℕ} (E : Finset (Finset (Fin n))) (v : Fin n) : ℕ :=
  (E.filter (fun e => v ∈ e)).card

/-- Independent set: contains no edge. -/
def IsIndep {n : ℕ} (E : Finset (Finset (Fin n))) (I : Finset (Fin n)) : Prop :=
  ∀ e ∈ E, ¬ e ⊆ I

/-- **Degree bound from linearity.** Edges through `v` contribute
pairwise-disjoint 2-element sets `e \ {v}` inside the `n - 1`
remaining vertices, so `2 * degree E v ≤ n - 1`. -/
theorem two_mul_degree_le {n : ℕ} {E : Finset (Finset (Fin n))}
    (hE : IsLinear E) (v : Fin n) :
    2 * degree E v ≤ n - 1 := by
  classical
  set S := E.filter (fun e => v ∈ e) with hS
  have hdisj : (S : Set (Finset (Fin n))).PairwiseDisjoint
      (fun e => e \ {v}) := by
    intro e he f hf hef
    simp only [hS, mem_coe, mem_filter] at he hf
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hxf
    simp only [mem_sdiff, mem_singleton] at hx hxf
    have hsub : ({v, x} : Finset (Fin n)) ⊆ e ∩ f := by
      intro y hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact mem_inter.mpr ⟨he.2, hf.2⟩
      · exact mem_inter.mpr ⟨hx.1, hxf.1⟩
    have hcard : ({v, x} : Finset (Fin n)).card = 2 :=
      card_pair (Ne.symm hx.2)
    have hle := hE.2 e he.1 f hf.1 hef
    have := card_le_card hsub
    omega
  have hcard : (S.biUnion (fun e => e \ {v})).card
      = ∑ e ∈ S, (e \ {v}).card := card_biUnion hdisj
  have hterm : ∀ e ∈ S, (e \ {v}).card = 2 := by
    intro e he
    simp only [hS, mem_filter] at he
    have h := card_sdiff_add_card (s := e) (t := {v})
    have hinter : (e ∩ {v}) = {v} := by
      rw [inter_comm]; exact inter_eq_left.mpr (singleton_subset_iff.mpr he.2)
    rw [hinter, hE.1 e he.1, card_singleton] at h
    omega
  rw [sum_congr rfl hterm, sum_const, smul_eq_mul] at hcard
  have hsub : S.biUnion (fun e => e \ {v}) ⊆ univ \ {v} := by
    intro x hx
    simp only [mem_biUnion, mem_sdiff, mem_singleton, mem_univ, true_and] at hx ⊢
    obtain ⟨e, -, hxe⟩ := hx
    exact hxe.2
  have hle := card_le_card hsub
  have huniv : (univ \ {v}).card = n - 1 := by
    have h := card_sdiff_add_card (s := (univ : Finset (Fin n))) (t := {v})
    have hinter : ((univ : Finset (Fin n)) ∩ {v}) = {v} := by
      rw [inter_comm]; exact inter_eq_left.mpr (singleton_subset_iff.mpr (mem_univ v))
    rw [hinter, card_univ, Fintype.card_fin, card_singleton] at h
    omega
  rw [huniv] at hle
  have hdeg : degree E v = S.card := rfl
  omega

/-- Donor interface (GurdjieffTrader `linear_indep`, classical
Duke–Lefmann–Rödl): stated as a hypothesis, NOT reproved here.
For degrees bounded by a large real `d`, some independent set has
size at least `c * √(log d / d) * n`. -/
def DonorIndep : Prop :=
  ∃ c D₀ : ℝ, 0 < c ∧ ∀ {n : ℕ} (E : Finset (Finset (Fin n))),
    IsLinear E → ∀ d : ℝ, D₀ ≤ d →
      (∀ v, (degree E v : ℝ) ≤ d) →
      ∃ I : Finset (Fin n), IsIndep E I ∧
        c * Real.sqrt (Real.log d / d) * n ≤ I.card

/-- **1024 lower-half adapter.** Conditional on donor interface:
`d = n/2` admissible by `two_mul_degree_le`; asymptotic
`log (n/2) ~ log n` + 1024 sup-unfolding remain, named not hidden. -/
theorem indep_lower (hD : DonorIndep) :
    ∃ c D₀ : ℝ, 0 < c ∧ ∀ {n : ℕ} (E : Finset (Finset (Fin n))),
      IsLinear E → D₀ ≤ (n : ℝ) / 2 →
      ∃ I : Finset (Fin n), IsIndep E I ∧
        c * Real.sqrt (Real.log ((n : ℝ) / 2) / ((n : ℝ) / 2)) * n ≤ I.card := by
  obtain ⟨c, D₀, hc, hdonor⟩ := hD
  refine ⟨c, D₀, hc, fun {n} E hE hn => ?_⟩
  apply hdonor E hE ((n : ℝ) / 2) hn
  intro v
  have h := two_mul_degree_le hE v
  have h' : (2 * degree E v : ℝ) ≤ n := by
    have : 2 * degree E v ≤ n := le_trans h (Nat.sub_le n 1)
    exact_mod_cast this
  linarith

/-- Falsifier: linearity is load-bearing. The nonlinear system
`{012, 013, 023}` on `Fin 4` has `degree 0 = 3`, violating
`2 * degree ≤ n - 1 = 3`. -/
example :
    ¬ IsLinear ({({0, 1, 2} : Finset (Fin 4)), {0, 1, 3}, {0, 2, 3}} :
      Finset (Finset (Fin 4))) := by
  intro h
  have hdeg := two_mul_degree_le h 0
  have hd : degree ({({0, 1, 2} : Finset (Fin 4)), {0, 1, 3}, {0, 2, 3}} :
      Finset (Finset (Fin 4))) 0 = 3 := by decide
  omega

/-- Boundary control: empty system is linear, degree 0. -/
example : IsLinear (∅ : Finset (Finset (Fin 5))) := by
  constructor <;> simp

example : degree (∅ : Finset (Finset (Fin 5))) 0 = 0 := by
  simp [degree]

#print axioms two_mul_degree_le
#print axioms indep_lower

end Erdos589Adapter
