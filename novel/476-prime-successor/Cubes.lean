import Three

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

lemma avoid (hc : Cubic K) (B : Mat K) (hb : B.det ≠ 0) (i k : J) :
    ∃ b : Perm J, b i ≠ k ∧ (normals B b).det ≠ 0 := by
  obtain ⟨b,h⟩ := safe hc B hb
  by_cases e : b i = k
  · subst k
    by_contra! bad
    have a := balanced B _ (bad ((Equiv.addRight (1:J)).trans b)
      (b.injective.ne (show i + 1 ≠ i by simp)))
    have d := balanced B _ (bad ((Equiv.addRight (2:J)).trans b)
      (b.injective.ne (show i + 2 ≠ i by simp)))
    simp at a d
    apply h
    simp [normals,det_fin_three]
    grind
  exact ⟨b,e,h⟩

def fourier (w : K) : Mat K := !![1,1,1; 1,w,w^2; 1,w^2,w]

lemma trap (hc : ¬ Cubic K) :
    ∃ B : Mat K, B.det ≠ 0 ∧ ∀ b : Perm J, ∃ C : Mat K, C.det ≠ 0 ∧
      ∀ c : Perm J, ¬ ∀ i, cross B C i (b i) (c i) ≠ 0 := by
  unfold Cubic Function.Injective at hc
  push Not at hc
  obtain ⟨u,v,e,ne⟩ := hc
  have nv : v ≠ 0 := by
    intro t
    subst v
    simp at e
    exact ne e
  let w := u/v
  have w3 : w^3 = 1 := by rw [show w = u/v from rfl, div_pow,e,div_self (pow_ne_zero _ nv)]
  have nw : w ≠ 1 := fun t => ne ((div_eq_one_iff_eq nv).mp t)
  have nz : w ≠ 0 := by intro t; simp [t] at w3
  let B := fourier w
  refine ⟨B,?_,?_⟩
  · have eq : B.det = -(w-1)^3 := by
      simp [B,fourier,det_fin_three]
      grind
    rw [eq]
    exact neg_ne_zero.mpr (pow_ne_zero _ (sub_ne_zero.mpr nw))
  intro b
  have all (i : J) : B i 2 ≠ 0 := by fin_cases i <;> simp [B,fourier,nz]
  have bal : B (b 0) 1 * B (b 1) 2 * B (b 2) 0 =
      B (b 0) 2 * B (b 1) 0 * B (b 2) 1 := by
    have r (x y z : J) (a : x ≠ y) (d : x ≠ z) (f : y ≠ z) :
        B x 1 * B y 2 * B z 0 = B x 2 * B y 0 * B z 1 := by
      fin_cases x <;> fin_cases y <;> fin_cases z <;>
        simp_all only [Fin.zero_eta,ne_eq,not_true_eq_false] <;>
        simp [B,fourier] <;> grind
    exact r _ _ _ (b.injective.ne (by decide)) (b.injective.ne (by decide))
      (b.injective.ne (by decide))
  let C : Mat K := !![1,0,0; 0,1,0;
    B (b 1) 0 * B (b 0) 2, B (b 0) 1 * B (b 1) 2, B (b 1) 2 * B (b 0) 2]
  refine ⟨C,by simpa [C,det_fin_three] using mul_ne_zero (all (b 1)) (all (b 0)),?_⟩
  intro c g
  apply g (c.symm 2)
  rw [c.apply_symm_apply]
  generalize c.symm 2 = i
  fin_cases i <;> simp [cross,C] <;> grind

end PrimeRota.Three
