/- FC threshold definitions Apache-2.0 Formal Conjectures authors. -/
module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Prod
@[expose] public section
namespace Erdos539
noncomputable section
open Real
open scoped Finset
def IsCofactorLowerBound (n m : ℕ) : Prop := ∀ A : Finset ℕ, A.card = n →
  m ≤ ((A ×ˢ A).image fun (a,b) ↦ a / a.gcd b).card

noncomputable def cofactorThreshold (n : ℕ) : ℕ :=
  sSup {m | IsCofactorLowerBound n m}

def numerators (A:Finset ℕ) : Finset ℕ :=
  (A ×ˢ A).image fun p => p.1 / p.1.gcd p.2

def ratios (A:Finset ℕ) : Finset (ℕ × ℕ) :=
  ((A.erase 0) ×ˢ (A.erase 0)).image fun p =>
    (p.1 / p.1.gcd p.2, p.2 / p.2.gcd p.1)

def score (A:Finset ℕ) : ℝ :=
  (log (numerators A).card - log A.card/2) / √(log A.card)

def rich (a:ℝ) (A:Finset ℕ) : Prop :=
  2*a*(log (numerators A).card-log A.card/2) ≤
    log (ratios A).card - log A.card + 2*log 9

def residual (n:ℕ) := (log (cofactorThreshold n) - log n/2)/√(log n)

theorem unrestricted_descent (a:ℝ) (ha:0≤a) (hu:a<√2-1) :
    (∀ A:Finset ℕ, (12000000:ℝ)^8+1 ≤ log A.card →
      ∃ B:Finset ℕ, A.card ≤ B.card ∧ rich a B ∧ score B ≤ score A ∧
        (¬rich a A → A.card^2 ≤ B.card ∧ √2*score B ≤ (1+a)*score A)) ∧
    (∀ (N:ℕ) (c:ℝ), (12000000:ℝ)^8+1 ≤ log N →
      ((∀ n:ℕ, N≤n → c*√(log n) ≤ log (cofactorThreshold n)-log n/2) ↔
       (∀ A:Finset ℕ, N≤A.card → rich a A → c≤score A))) ∧
    (∀ A:Finset ℕ, (12000000:ℝ)^8+1 ≤ log A.card →
       (numerators A).card=cofactorThreshold A.card → ¬rich a A →
       ∃ m:ℕ, A.card^2≤m ∧ √2*(residual A.card-residual m) ≥ (√2-1-a)/9) := by
  sorry
end
end Erdos539
