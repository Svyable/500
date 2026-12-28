/-
Erdős Problem 241 — Green's upper bound (FC `erdos_241.variants.upper_bound`).

Solution for the Palomar package in this directory. The proof is
`Green241B3Interval.green_b3_counting_bound` from the parent project
`research/erdos241-counting-api` (Svyable/500, merged via PRs #387, #398,
#406, #413), a classical formalization of Green, *Acta Arith.* 100 (2001).

Statement match: this file restates the FC definition `Erdos241.f`
verbatim (same text as `Challenge.lean`, adapted from
`google-deepmind/formal-conjectures`, Apache-2.0) and discharges the FC
statement by the counting-api theorem. The bridge is definitional:
`Erdos241Counting.f` unfolds through `Erdos241Counting.IsBr` to exactly
the FC filter predicate, so the two extremal functions are definitionally
equal and `exact` closes the goal. No new mathematics is claimed; White's
improved constant is out of scope and remains open.

License: Apache-2.0 (see the package README).
-/

module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Linarith
public import GreenB3IntervalAssembly

@[expose] public section

open Filter Finset
open scoped Asymptotics Topology

namespace Erdos241

/-- FC-exact extremal function `f N r` (verbatim from Formal Conjectures,
`FormalConjectures/ErdosProblems/241.lean`). -/
noncomputable def f (N r : ℕ) : ℕ :=
  open scoped Classical in
  letI candidates := (Icc 1 N).powerset.filter (fun A ↦
    ∀ m₁ m₂ : Multiset ℕ,
      m₁.card = r → m₂.card = r →
      (∀ x ∈ m₁, x ∈ A) → (∀ x ∈ m₂, x ∈ A) →
      m₁.sum = m₂.sum → m₁ = m₂)
  candidates.sup card

/-- Green's upper bound `f(N) ≤ ((7/2)^{1/3} + o(1)) N^{1/3}`, i.e. FC
`erdos_241.variants.upper_bound`, proved by the §6 interval assembly
`Green241B3Interval.green_b3_counting_bound`. -/
theorem erdos_241.variants.upper_bound :
    ∃ ε : ℕ → ℝ, ε =o[atTop] (fun _ ↦ (1 : ℝ)) ∧
    ∀ᶠ N in atTop, (f N 3 : ℝ) ≤ ((7 / 2 : ℝ) ^ ((1 : ℝ) / 3) + ε N) * (N : ℝ) ^ ((1 : ℝ) / 3) :=
  Green241B3Interval.green_b3_counting_bound

theorem block_cubes {F : ℕ → ℕ}
    (green : ∃ e : ℕ → ℝ, e =o[atTop] (fun _ ↦ (1 : ℝ)) ∧
      ∀ᶠ n in atTop, (F n : ℝ) ≤ ((7 / 2 : ℝ) ^ ((1 : ℝ) / 3) + e n) * (n : ℝ) ^ ((1 : ℝ) / 3))
    {δ : ℝ} (hd : 0 < δ) :
    ∃ K : ℕ, ∀ {ι : Type} (s : Finset ι) (n m : ι → ℕ),
      (∀ i ∈ s, K ≤ n i) → (∀ i ∈ s, m i ≤ F (n i)) →
      ∑ i ∈ s, (m i : ℝ)^3 ≤ (7/2 + δ) * ∑ i ∈ s, (n i : ℝ) := by
  obtain ⟨e,he,hg⟩ := green
  have root (x : ℝ) (hx : 0 ≤ x) : (x ^ ((1:ℝ)/3))^3 = x := by
    simpa using Real.rpow_inv_natCast_pow hx (show (3:ℕ) ≠ 0 by decide)
  have he' := (Asymptotics.isLittleO_one_iff ℝ).mp he
  have hc : Tendsto (fun n => ((7/2:ℝ)^((1:ℝ)/3) + e n)^3) atTop (𝓝 (7/2)) := by
    simpa only [add_zero, root _ (by norm_num : (0:ℝ) ≤ 7/2)] using
      ((tendsto_const_nhds (x := (7/2:ℝ)^((1:ℝ)/3))).add he').pow 3
  obtain ⟨K,hK⟩ := eventually_atTop.mp
    (hg.and (hc.eventually_lt_const (show (7/2:ℝ) < 7/2+δ by linarith)))
  refine ⟨K,?_⟩
  intro ι s n m hn hm
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  obtain ⟨ha,hb⟩ := hK _ (hn i hi)
  have hu := (show (m i:ℝ) ≤ F (n i) by exact_mod_cast hm i hi).trans ha
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hu 3).trans ?_
  rw [mul_pow, root _ (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_right hb.le (Nat.cast_nonneg _)
#print axioms block_cubes
theorem green_blocks {δ : ℝ} (hd : 0 < δ) :
    ∃ K : ℕ, ∀ {ι : Type} (s : Finset ι) (n m : ι → ℕ),
      (∀ i ∈ s, K ≤ n i) → (∀ i ∈ s, m i ≤ f (n i) 3) →
      ∑ i ∈ s, (m i : ℝ)^3 ≤ (7/2 + δ) * ∑ i ∈ s, (n i : ℝ) :=
  block_cubes (F := fun n => f n 3) erdos_241.variants.upper_bound hd
#print axioms green_blocks

end Erdos241

#print axioms Erdos241.erdos_241.variants.upper_bound

open Finset Filter
open scoped Topology
noncomputable section
namespace AverageTransfers

/-- Absorb all finitely many small arguments in an additive constant. -/
lemma intercept {f g : ℕ → ℝ} (h : ∀ᶠ n in atTop, f n ≤ g n) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n, f n ≤ g n + D := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp h
  let D := ∑ i ∈ range K, |f i-g i|
  have hd : 0 ≤ D := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨D,hd,fun n => ?_⟩
  rcases le_or_gt K n with hl|hs
  · exact (hK n hl).trans (le_add_of_nonneg_right hd)
  have hu : |f n - g n| ≤ D :=
    single_le_sum (f := fun i => |f i-g i|) (fun _ _ => abs_nonneg _) (mem_range.mpr hs)
  linarith [le_abs_self (f n - g n)]

def mean (f : ℕ → ℝ) (n : ℕ) := (∑ i ∈ Icc 1 n, f i) / (n:ℝ)
def window (f : ℕ → ℝ) (m k : ℕ) := (∑ i ∈ Icc (m+1) (m+k), f i)/(k:ℝ)

lemma prefix_sum (f : ℕ → ℝ) (n : ℕ) : (∑ i ∈ Icc 1 n, f i) = n * mean f n := by
  cases n with
  | zero => simp
  | succ n => unfold mean; rw [mul_div_cancel₀ _ (by positivity : ((n+1:ℕ):ℝ) ≠ 0)]

lemma error_id (f : ℕ → ℝ) (μ : ℝ) (m k : ℕ) (hk : 0 < k) :
    window f m k - μ =
      (((m+k:ℕ):ℝ) * (mean f (m+k)-μ) - (m:ℝ)*(mean f m-μ)) / k := by
  have he : (∑ i ∈ Icc (m+1) (m+k),f i) =
      (∑ i ∈ Icc 1 (m+k),f i) - (∑ i ∈ Icc 1 m,f i) := by
    simp only [show ∀ a b : ℕ, Icc a b = Ico a (b+1) from
      fun a b => by ext; simp]
    rw [sum_Ico_eq_sub _ (by omega : m+1 ≤ m+k+1),sum_Ico_eq_sub _ (by omega : 1 ≤ m+k+1),
      sum_Ico_eq_sub _ (by omega : 1 ≤ m+1)]
    ring
  unfold window
  rw [he,prefix_sum,prefix_sum]
  field_simp
  push_cast
  ring

/-- Uniform Cesàro convergence over every window of width k whose starting
offset is at most Ck. Early offsets are included. -/
theorem uniform_windows {f : ℕ → ℝ} {μ : ℝ} (h : Tendsto (mean f) atTop (𝓝 μ))
    {C ε : ℝ} (hc : 0 ≤ C) (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ m : ℕ, (m:ℝ) ≤ C*k → |window f m k - μ| < ε := by
  let η := ε/(2*(2*C+1))
  have hp : 0 < η := by unfold η; positivity
  have heq : η*(2*C+1) = ε/2 := by unfold η; field_simp
  have hh : ∀ᶠ n : ℕ in atTop, |(n:ℝ)*(mean f n-μ)| ≤ n*η := by
    filter_upwards [(Metric.tendsto_nhds.mp h) η hp] with n hn
    rw [Real.dist_eq] at hn
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left hn.le (Nat.cast_nonneg _)
  obtain ⟨D,_,hD⟩ := intercept hh
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop (4*D/ε))]
    with k hk hK m hm
  have hkp : (0:ℝ) < k := by exact_mod_cast hk
  rw [error_id f μ m k hk,abs_div,abs_of_pos hkp,div_lt_iff₀ hkp]
  refine lt_of_le_of_lt (abs_sub _ _) ?_
  have hu := hD (m+k)
  push_cast at hu ⊢
  linarith only [hu,hD m,mul_le_mul_of_nonneg_right hm hp.le,
    (div_lt_iff₀ he).mp hK,congrArg (fun x : ℝ => x*k) heq]

theorem cap_windows {f : ℕ → ℝ} {L : ℝ}
    (h : ∃ μ, Tendsto (mean f) atTop (𝓝 μ) ∧ μ < L)
    {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ k : ℕ in atTop, ∀ m : ℕ, (m:ℝ) ≤ C*k → window f m k < L := by
  obtain ⟨μ,hm,hl⟩ := h
  filter_upwards [uniform_windows hm hc (sub_pos.mpr hl)] with k hk m hmk
  linarith [(abs_lt.mp (hk m hmk)).2]

/-- A large weighted mean block length suffices. There is no lower bound
on individual lengths and the weights need not be normalized. -/
theorem weighted_blocks {F : ℕ → ℕ}
    (h : ∀ {δ : ℝ}, 0 < δ → ∀ᶠ n : ℕ in atTop, (F n:ℝ)^3 ≤ (7/2+δ)*n)
    {ε : ℝ} (he : 0 < ε) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {ι : Type} (s : Finset ι) (n m : ι → ℕ) (w : ι → ℝ),
      (∀ i ∈ s, 0 ≤ w i) → (∀ i ∈ s, m i ≤ F (n i)) →
      L * ∑ i ∈ s, w i ≤ ∑ i ∈ s, w i*n i →
      ∑ i ∈ s, w i*(m i:ℝ)^3 ≤ (7/2+ε)*∑ i ∈ s, w i*n i := by
  obtain ⟨D,hd,hD⟩ := intercept (h (show 0 < ε/2 by linarith))
  refine ⟨D/(ε/2),by positivity,?_⟩
  intro ι s n m w hw hm hl
  rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith : 0 < ε/2)] at hl
  calc
    _ ≤ ∑ i ∈ s, ((7/2+ε/2)*(w i*n i) + D*w i) := by
      apply sum_le_sum
      intro i hi
      have hu := (pow_le_pow_left₀ (Nat.cast_nonneg _)
        (Nat.cast_le (α:=ℝ) |>.mpr (hm i hi)) 3).trans (hD (n i))
      exact (mul_le_mul_of_nonneg_left hu (hw i hi)).trans (le_of_eq (by ring))
    _ ≤ _ := by rw [sum_add_distrib,← mul_sum,← mul_sum]; linarith

#print axioms uniform_windows
#print axioms cap_windows
#print axioms weighted_blocks
end AverageTransfers

end
namespace AverageTransfers
def GreenInput (F : ℕ → ℕ) : Prop :=
  ∀ {δ : ℝ}, 0 < δ → ∃ K : ℕ, ∀ {ι : Type} (s : Finset ι) (n m : ι → ℕ),
      (∀ i ∈ s, K ≤ n i) → (∀ i ∈ s, m i ≤ F (n i)) →
      ∑ i ∈ s, (m i : ℝ)^3 ≤ (7/2 + δ) * ∑ i ∈ s, (n i : ℝ)
theorem green_singletons {F : ℕ → ℕ} (h : GreenInput F) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (F n:ℝ)^3 ≤ (7/2+δ)*n := by
  obtain ⟨K,hK⟩ := h hd
  filter_upwards [eventually_ge_atTop K] with n hn
  simpa using hK ({()} : Finset Unit) (fun _ => n) (fun _ => F n)
    (fun _ _ => hn) (fun _ _ => le_rfl)
theorem weighted_green {F : ℕ → ℕ}
    (h : GreenInput F)
    {ε : ℝ} (he : 0 < ε) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {ι : Type} (s : Finset ι) (n m : ι → ℕ) (w : ι → ℝ),
      (∀ i ∈ s, 0 ≤ w i) → (∀ i ∈ s, m i ≤ F (n i)) →
      L * ∑ i ∈ s, w i ≤ ∑ i ∈ s, w i*n i →
      ∑ i ∈ s, w i*(m i:ℝ)^3 ≤ (7/2+ε)*∑ i ∈ s, w i*n i := by
  exact weighted_blocks (fun {_} hd => green_singletons h hd) he
#print axioms weighted_green
end AverageTransfers

open AverageTransfers
namespace Erdos241
theorem weighted_green_blocks
    {ε : ℝ} (he : 0 < ε) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {ι : Type} (s : Finset ι) (n m : ι → ℕ) (w : ι → ℝ),
      (∀ i ∈ s, 0 ≤ w i) → (∀ i ∈ s, m i ≤ f (n i) 3) →
      L * ∑ i ∈ s, w i ≤ ∑ i ∈ s, w i*n i →
      ∑ i ∈ s, w i*(m i:ℝ)^3 ≤ (7/2+ε)*∑ i ∈ s, w i*n i := by
  exact weighted_green (F := fun n => f n 3) (fun {_} hd => green_blocks hd) he
#print axioms weighted_green_blocks
end Erdos241

