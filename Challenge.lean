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

local instance (priority := 10000) thinEq (I:Type) : DecidableEq (I→ℤ) := Classical.decEq _
theorem thinning (d:ℕ) (A:Finset ℕ) (f:ℕ→Fin d→ℤ) (g:ℕ→Fin d→ℤ)
    (Z:Finset (Fin d→ℤ))
    (h:∀ x∈A, ∀ y∈A, f x-f y∈Z ∨ f x-f y=g (x/x.gcd y) ∨ f y-f x=g (y/y.gcd x)) :
    2^d*(A.image f).card ≤ 2*(numerators A).card+Z.card+
      2^d*(∑ i:Fin d, ((A.image f).image (fun v j => if j=i then 0 else v j)).card) ∧
    ∀ (a:ℝ) (P:ℕ), 0≤a → a<√2-1 → 0<P →
      (12000000:ℝ)^8+1≤log A.card →
      2*P+Z.card+2^d*(∑ i:Fin d, ((A.image f).image (fun v j => if j=i then 0 else v j)).card)
        ≤ 2^d*(A.image f).card →
      log (ratios A).card - log A.card + 2*log 9 < 2*a*(log P-log A.card/2) →
      ∃ m:ℕ, A.card^2≤m ∧
        (score A-residual A.card ≥ (√2-1-a)/36 ∨
         residual A.card-residual m ≥ (√2-1-a)/36) := by
  sorry
end
end Erdos539
