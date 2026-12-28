module
public import GreedyBundleConservation

@[expose] public section

open scoped BigOperators
open Finset

namespace GreedyUnboundedOwner

/-- Dyadic prime shell. -/
def primeShell (b : ℕ) : Finset ℕ := (Ioc b (2*b)).filter Nat.Prime

/-- Divergence of the prime reciprocal series implies arbitrarily crowded
dyadic prime shells, arbitrarily far out. No prime number theorem needed. -/
theorem crowded_shell (B K : ℕ) : ∃ b ≥ B, K < (primeShell b).card := by
  classical
  by_contra! h
  let C := max K (2*B)
  have hcap (b : ℕ) : (primeShell b).card ≤ C := by
    by_cases hb : B≤b
    · exact (h b hb).trans (le_max_left _ _)
    · have hs : primeShell b ⊆ range (2*b+1) := by
        intro p hp
        have hh := (Finset.mem_Ioc.mp ((Finset.mem_filter.mp hp).1)).2
        exact Finset.mem_range.mpr (by omega)
      have hh := Finset.card_le_card hs
      rw [Finset.card_range] at hh
      exact hh.trans (by dsimp [C]; omega)
  let f : ℕ → ℝ := fun p => if p.Prime then (1:ℝ)/p else 0
  have hnonneg (p : ℕ) : 0≤f p := by dsimp [f]; split <;> positivity
  have hshell (b : ℕ) (hb : 0<b) :
      (∑ p ∈ Ioc b (2*b),f p) ≤ (C:ℝ)/b := by
    have hs : (∑ p ∈ Ioc b (2*b),f p) = ∑ p ∈ primeShell b,(1:ℝ)/p := by
      simp [primeShell,f,Finset.sum_filter]
    rw [hs]
    calc
      _ ≤ ∑ p ∈ primeShell b, (1:ℝ)/b := by
        apply Finset.sum_le_sum
        intro p hp
        have hp' := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
        exact one_div_le_one_div_of_le (by exact_mod_cast hb) (by exact_mod_cast hp'.le)
      _ = ((primeShell b).card:ℝ)/b := by simp [div_eq_mul_inv,mul_comm]
      _ ≤ (C:ℝ)/b := div_le_div_of_nonneg_right (by exact_mod_cast hcap b) (by positivity)
  have hsum (j : ℕ) :
      (∑ p ∈ range (2^j+1), f p) ≤ 2*(C:ℝ)*(1-(1/2:ℝ)^j) := by
    induction j with
    | zero => norm_num [f,Finset.sum_range_succ]
    | succ j ih =>
      have hsplit : (∑ p ∈ range (2^(j+1)+1),f p) =
          (∑ p ∈ range (2^j+1),f p) + ∑ p ∈ Ioc (2^j) (2*2^j),f p := by
        have hI : Ico (2^j+1) (2^(j+1)+1) = Ioc (2^j) (2*2^j) := by
          ext p
          simp only [Finset.mem_Ico,Finset.mem_Ioc,pow_succ]
          omega
        have hs' : (∑ p∈range (2^j+1), f p) + ∑ p∈Ico (2^j+1) (2^(j+1)+1), f p =
            ∑ p∈range (2^(j+1)+1), f p :=
          Finset.sum_range_add_sum_Ico f (by rw [pow_succ]; omega)
        rw [← hs',hI]
      rw [hsplit]
      have hh := hshell (2^j) (by positivity)
      have hpow : (C:ℝ)/((2^j:ℕ):ℝ) = (C:ℝ)*(1/2:ℝ)^j := by
        push_cast
        rw [div_pow,one_pow,div_eq_mul_inv,one_div]
      rw [hpow] at hh
      rw [pow_succ]
      linarith only [ih,hh]
  have hforall (n : ℕ) : (∑ p ∈ range n,f p) ≤ 2*(C:ℝ) := by
    have hle : range n ⊆ range (2^n+1) := Finset.range_mono (by have := n.lt_two_pow_self; omega)
    have hh := Finset.sum_le_sum_of_subset_of_nonneg hle (fun p _ _ => hnonneg p)
    have hpos : 0 ≤ (C:ℝ)*(1/2:ℝ)^n := by positivity
    linarith only [hh,hsum n,hpos]
  have hs := summable_of_sum_range_le hnonneg hforall
  apply not_summable_one_div_on_primes
  exact hs.congr (fun p => by by_cases hp : p.Prime <;> simp [f,hp])

/-- Arbitrarily many near primes in one residue class modulo a fixed W. -/
theorem prime_bunch (B k W : ℕ) (hW : 0<W) :
    ∃ b ≥ B, ∃ P : Finset ℕ, P.card=k ∧ P⊆primeShell b ∧
      ∀ p∈P, ∀ r∈P, p ≡ r [MOD W] := by
  obtain ⟨b,hb,hsize⟩ := crowded_shell B (W*k)
  obtain ⟨a,ha,hfiber⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := primeShell b) (t := range W) (f := fun p => p%W)
    (fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ hW)) (by simpa using hsize)
  obtain ⟨P,hP,hcard⟩ := Finset.exists_subset_card_eq hfiber.le
  refine ⟨b,hb,P,hcard,?_,?_⟩
  · exact hP.trans (Finset.filter_subset _ _)
  · intro p hp r hr
    exact ((Finset.mem_filter.mp (hP hp)).2).trans ((Finset.mem_filter.mp (hP hr)).2).symm

#print axioms crowded_shell
#print axioms prime_bunch
end GreedyUnboundedOwner
