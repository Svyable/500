-- Reuses the corresponding rank-three proof from Svyable/500 at
-- 50ebfe0b45064999b2725734b0508a99a36ce55b (Apache-2.0).
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-! A separate rank-three argument over every field, including characteristic two. -/
@[expose] public section

namespace PrimeRota.Three
open Matrix Equiv Finset Module
local notation "J" => Fin 3
abbrev Mat (K : Type*) := Matrix J J K
variable {K : Type*} [Field K] (B C : Mat K)

def cross (i j k : J) : K :=
  B j (i+1) * C k (i+2) - B j (i+2) * C k (i+1)

def good : Prop := ∃ b c : Perm J, ∀ i, cross B C i (b i) (c i) ≠ 0

def normals (b : Perm J) : Mat K :=
  !![0, -B (b 0) 2, B (b 0) 1;
     B (b 1) 2, 0, -B (b 1) 0;
     -B (b 2) 1, B (b 2) 0, 0]

lemma dot (b : Perm J) (i k : J) :
    (C * (normals B b)ᵀ) k i = cross B C i (b i) k := by
  fin_cases i <;> simp [normals,Matrix.mul_apply,Fin.sum_univ_succ,cross] <;> ring


end PrimeRota.Three
