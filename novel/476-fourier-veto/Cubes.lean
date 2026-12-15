-- Reuses the corresponding rank-three proof from Svyable/500 at
-- 50ebfe0b45064999b2725734b0508a99a36ce55b (Apache-2.0).
module

public import Three

@[expose] public section

namespace PrimeRota.Three
open Matrix Equiv Finset
local notation "J" => Fin 3
variable {K : Type*} [Field K]

def Cubic (K : Type*) [Field K] := Function.Injective (fun x : K => x ^ 3)

lemma balanced (B : Mat K) (b : Perm J) (h : (normals B b).det = 0) :
    B (b 0) 1 * B (b 1) 2 * B (b 2) 0 = B (b 0) 2 * B (b 1) 0 * B (b 2) 1 := by
  simp [normals, Matrix.det_fin_three] at h
  grind

lemma safe (hc : Cubic K) (B : Mat K) (hb : B.det ≠ 0) :
    ∃ b : Perm J, (normals B b).det ≠ 0 := by
  by_contra! h
  have t (b) := balanced B b (h b)
  have a := t 1
  have b := t (Equiv.addRight (1:J))
  have c := t (swap (0:J) 1)
  have d := t (swap (1:J) 2)
  simp at a b c d
  rw [show swap (0:J) 1 2 = 2 by decide] at c
  rw [show swap (1:J) 2 0 = 0 by decide] at d
  have eq : B 0 0 * B 1 1 * B 2 2 = B 0 0 * B 1 2 * B 2 1 := by
    apply hc
    calc
      _ = (B 0 0 * B 1 1 * B 2 2) * (B 0 1 * B 1 2 * B 2 0) *
            (B 0 2 * B 1 0 * B 2 1) := by grind
      _ = (B 0 0 * B 1 2 * B 2 1) * (B 0 1 * B 1 0 * B 2 2) *
            (B 0 2 * B 1 1 * B 2 0) := by ring
      _ = _ := by grind
  apply hb
  rw [det_fin_three]
  grind

lemma finish_safe (B C : Mat K) (b : Perm J) (hn : (normals B b).det ≠ 0)
    (hC : C.det ≠ 0) : ∃ c : Perm J, ∀ i, cross B C i (b i) (c i) ≠ 0 := by
  by_contra h
  have z : (C * (normals B b)ᵀ).det = 0 := by
    rw [det_apply']
    refine sum_eq_zero fun c _ => ?_
    obtain ⟨i,q⟩ := not_forall.mp (fun g => h ⟨c,g⟩)
    apply mul_eq_zero_of_right
    exact prod_eq_zero (mem_univ i) ((dot B C b i (c i)).trans (not_not.mp q))
  rw [det_mul,det_transpose] at z
  exact mul_ne_zero hC hn z


end PrimeRota.Three
