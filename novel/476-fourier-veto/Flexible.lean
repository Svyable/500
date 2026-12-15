-- Reuses the corresponding rank-three proof from Svyable/500 at
-- 50ebfe0b45064999b2725734b0508a99a36ce55b (Apache-2.0).
module

public import Cubes

@[expose] public section

namespace PrimeRota.Three
open Matrix Equiv Finset
local notation "J" => Fin 3
variable {K : Type*} [Field K] (B C : Mat K)

def Works (b : Perm J) := ∃ c : Perm J, ∀ i, cross B C i (b i) (c i) ≠ 0

lemma all_singular (hc : C.det ≠ 0) (i k : J)
    (bad : ∀ b : Perm J, b i ≠ k → ¬Works B C b) (b : Perm J) :
    (normals B b).det = 0 := by
  have t (r : Perm J) (ne : r i ≠ k) : (normals B r).det = 0 :=
    not_not.mp fun n => bad r ne (finish_safe B C r n hc)
  by_cases e : b i = k
  · subst k
    have a := balanced B _ (t ((Equiv.addRight (1:J)).trans b)
      (b.injective.ne (show i + 1 ≠ i by simp)))
    have d := balanced B _ (t ((Equiv.addRight (2:J)).trans b)
      (b.injective.ne (show i + 2 ≠ i by simp)))
    simp at a d
    simp [normals,det_fin_three]
    grind
  exact t b e

lemma dense (hb : B.det ≠ 0) (h : ∀ b, (normals B b).det = 0) :
    (∀ i j, B j i ≠ 0) ∧ (∀ i j k, j ≠ k → cross B B i j k ≠ 0) := by
  have eq (i j : J) : B j i * cross B B i (j+1) (j+2) =
      B 0 0 * B 1 1 * B 2 2 - B 0 0 * B 1 2 * B 2 1 := by
    have t (b) := balanced B b (h b)
    have a := t 1
    have b := t (Equiv.addRight (1:J))
    have c := t (swap (0:J) 1)
    have d := t (swap (1:J) 2)
    simp at a b c d
    fin_cases i <;> fin_cases j <;> simp [cross] <;> grind
  have nz (i j : J) : B j i * cross B B i (j+1) (j+2) ≠ 0 := by
    intro z
    have q (v : J) := ((eq 0 v).trans (eq i j).symm).trans z
    apply hb
    have a := q 0
    have b := q 1
    have c := q 2
    simp [cross] at a b c
    rw [Matrix.det_fin_three]
    grind
  refine ⟨fun i j => left_ne_zero_of_mul (nz i j),?_⟩
  intro i j k ne
  have alt : ∀ a b : J, a ≠ b → ∃ u : J,
      (a = u+1 ∧ b = u+2) ∨ (a = u+2 ∧ b = u+1) := by decide
  obtain ⟨u,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := alt j k ne
  · exact right_ne_zero_of_mul (nz i u)
  · rw [show cross B B i (u+2) (u+1) = -cross B B i (u+1) (u+2) by unfold cross; ring]
    exact neg_ne_zero.mpr (right_ne_zero_of_mul (nz i u))

lemma blocked (hc : C.det ≠ 0) (d : ∀ i j, B j i ≠ 0)
    (b : Perm J) (bad : ¬Works B C b) : ∃ k, ∀ i, cross B C i (b i) k = 0 := by
  let M := C * (normals B b)ᵀ
  have diag (i : J) : normals B b i i = 0 := by fin_cases i <;> simp [normals]
  have off (i j : J) (ne : i ≠ j) : normals B b i j ≠ 0 := by
    fin_cases i <;> fin_cases j <;> simp_all [normals]
  have nz (i k : J) (p : ∀ l, l ≠ k → M l i = 0) (x : J) :
      normals B b i x = C⁻¹ x k * M k i := by
    have e : C⁻¹ * M = (normals B b)ᵀ := by
      rw [show M = _ from rfl,← Matrix.mul_assoc,nonsing_inv_mul C (isUnit_iff_ne_zero.mpr hc),one_mul]
    change (normals B b)ᵀ x i = _
    rw [← e, Matrix.mul_apply,sum_eq_single k]
    · exact fun l _ ne => by rw [p l ne,mul_zero]
    · simp
  have one (i : J) : ¬∀ k, M k i = 0 := by
    intro z
    exact off i (i+1) (by simp) (by rw [nz i 0 (fun l _ => z l),z,mul_zero])
  have pair (i j k : J) (ne : i ≠ j)
      (p : ∀ l, l ≠ k → M l i = 0) (q : ∀ l, l ≠ k → M l j = 0) : False := by
    have m := off i j ne
    rw [nz i k p] at m
    have z := diag i
    rw [nz i k p] at z
    have a := (mul_eq_zero.mp z).resolve_right (right_ne_zero_of_mul m)
    exact off j i ne.symm (by rw [nz j k q,a,zero_mul])
  have ban (c : Perm J) : M (c 0) 0 = 0 ∨ M (c 1) 1 = 0 ∨ M (c 2) 2 = 0 := by
    by_contra! e
    apply bad
    refine ⟨c,fun i => ?_⟩
    rw [← dot]
    fin_cases i
    · exact e.1
    · exact e.2.1
    · exact e.2.2
  have p := ban 1
  have q := ban (Equiv.addRight (1:J))
  have r := ban (Equiv.addRight (2:J))
  have x := ban (swap (0:J) 1)
  have y := ban (swap (0:J) 2)
  have z := ban (swap (1:J) 2)
  simp only [Perm.one_apply, coe_addRight, swap_apply_left,swap_apply_right] at p q r x y z
  suffices h : ∃ k, ∀ i, M k i = 0 by
    obtain ⟨k,t⟩ := h
    exact ⟨k,fun i => (dot B C b i k).symm.trans (t i)⟩
  have f (P : J → Prop) : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 := by
    refine ⟨fun t => ⟨t 0,t 1,t 2⟩,?_⟩
    rintro ⟨a,b',c⟩ i
    fin_cases i <;> assumption
  by_contra! no
  have no' (k : J) : ¬∀ i, M k i = 0 := not_forall.mpr (no k)
  simp only [f] at one pair no'
  grind

lemma distinct_blockers (hc : C.det ≠ 0) (d : ∀ i j, B j i ≠ 0)
    (m : ∀ i j k, j ≠ k → cross B B i j k ≠ 0)
    (b r : Perm J) (k : J) (u : ∀ i, cross B C i (b i) k = 0)
    (v : ∀ i, cross B C i (r i) k = 0) : b = r := by
  apply Equiv.ext; intro i
  by_contra ne
  have t := m i _ _ ne
  have z : C k (i+1) * cross B B i (b i) (r i) = 0 := by
    calc
      _ = B (r i) (i+1) * cross B C i (b i) k - B (b i) (i+1) * cross B C i (r i) k := by
        unfold cross
        ring
      _ = 0 := by rw [u,v]; ring
  have first := (mul_eq_zero.mp z).resolve_right t
  have step (j : J) (hj : C k (j+1) = 0) : C k (j+2) = 0 := by
    have e := u j
    rw [cross,hj,mul_zero,sub_zero] at e
    exact (mul_eq_zero.mp e).resolve_left (d _ _)
  have second := step i first
  have third := step (i+1) (by rw [add_assoc]; exact second)
  have zero (x : J) : C k x = 0 := by
    fin_cases i <;> fin_cases x <;> simp at first second third <;> assumption
  have inv := congrArg (fun A : Mat K => A k k) (mul_nonsing_inv C (isUnit_iff_ne_zero.mpr hc))
  simp [Matrix.mul_apply,zero] at inv

/-- In the exceptional case any four candidates suffice, even a prescribed four. -/
theorem four (hb : B.det ≠ 0) (hc : C.det ≠ 0)
    (h : ∀ b, (normals B b).det = 0) (P : Perm J → Prop) [DecidablePred P]
    (size : 3 < Fintype.card {b // P b}) : ∃ b, P b ∧ Works B C b := by
  by_contra! bad
  obtain ⟨d,m⟩ := dense B hb h
  choose k t using fun b : {b // P b} => blocked B C hc d b.val (bad _ b.property)
  obtain ⟨b,r,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt k (by simpa using size)
  apply ne
  apply Subtype.ext
  exact distinct_blockers B C hc d m _ _ _ (t b) (e.symm ▸ t r)

theorem flexible (hb : B.det ≠ 0) (hc : C.det ≠ 0) (i k : J) :
    ∃ b : Perm J, b i ≠ k ∧ Works B C b := by
  by_contra! bad
  have h := all_singular B C hc i k bad
  have size : 3 < Fintype.card {b : Perm J // b i ≠ k} := by
    fin_cases i <;> fin_cases k <;> decide
  obtain ⟨b,ne,w⟩ := four B C hb hc h (fun b => b i ≠ k) size
  exact bad b ne w

end PrimeRota.Three
#print axioms PrimeRota.Three.four
#print axioms PrimeRota.Three.flexible
