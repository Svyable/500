import Flexible

namespace PrimeRota.Three
open Matrix Equiv Finset
local notation "J" => Fin 3
local notation "L" => Fin 6
variable {K : Type*} [Field K]

def label (b : Perm J) : L :=
  ⟨2 * (b 0).val + if b 1 = b 0 + 1 then 0 else 1, by split <;> omega⟩

def point (w : K) : L → J → K :=
  ![![w,1,1], ![w^2,1,1], ![w^2,w^2,1], ![1,w^2,1], ![1,w,1], ![w,w,1]]

def triple (w : K) (i j k : L) : Mat K :=
  Matrix.of ![point w i, point w j, point w k]

set_option maxHeartbeats 1800000 in
lemma arc (w : K) (h : w^3 = 1) (n : w ≠ 1) (i j k : L) (a : i < j) (b : j < k) :
    (triple w i j k).det ≠ 0 := by
  have nz : w ≠ 0 := by intro t; simp [t] at h
  have m := sub_ne_zero.mpr n
  have rel : w^2 + w + 1 = 0 := by
    apply (mul_eq_zero.mp (show (w-1)*(w^2+w+1) = 0 by grind)).resolve_left m
  have t₁ : -(w-1)^2 ≠ 0 := by simp [m]
  have t₂ : w * (w-1)^2 ≠ 0 := by simp [nz,m]
  have t₃ : -w * (w-1)^3 ≠ 0 := by simp [nz,m]
  have t₄ : -w^2 * (w-1)^3 ≠ 0 := by simp [nz,m]
  fin_cases i <;> fin_cases j <;> simp at a
  all_goals fin_cases k <;> simp [triple,point,det_fin_three] at a b ⊢ <;> grind

lemma hit (w : K) (h : w^3 = 1) (b : Perm J) (i : J) :
    fourier w (b i) (i+1) * point w (label b) (i+2) =
    fourier w (b i) (i+2) * point w (label b) (i+1) := by
  have cases : ∀ r : Perm J,
      (r 0 = 0 ∧ r 1 = 1 ∧ r 2 = 2 ∧ label r = 0) ∨
      (r 0 = 0 ∧ r 1 = 2 ∧ r 2 = 1 ∧ label r = 1) ∨
      (r 0 = 1 ∧ r 1 = 2 ∧ r 2 = 0 ∧ label r = 2) ∨
      (r 0 = 1 ∧ r 1 = 0 ∧ r 2 = 2 ∧ label r = 3) ∨
      (r 0 = 2 ∧ r 1 = 0 ∧ r 2 = 1 ∧ label r = 4) ∨
      (r 0 = 2 ∧ r 1 = 1 ∧ r 2 = 0 ∧ label r = 5) := by decide
  rcases cases b with ⟨a,d,e,l⟩|⟨a,d,e,l⟩|⟨a,d,e,l⟩|⟨a,d,e,l⟩|⟨a,d,e,l⟩|⟨a,d,e,l⟩ <;>
    fin_cases i <;> simp [fourier,point,a,d,e,l] <;> grind

/-- A fixed second basis beats every menu of at most three placements.
The third basis may depend on the entire menu. -/
theorem three_fail (hc : ¬ Cubic K) :
    ∃ B : Mat K, B.det ≠ 0 ∧ ∀ S : Finset (Perm J), S.card ≤ 3 →
      ∃ C : Mat K, C.det ≠ 0 ∧ ∀ b ∈ S, ¬ Works B C b := by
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
  refine ⟨fourier w,?_,?_⟩
  · have eq : (fourier w).det = -(w-1)^3 := by
      simp [fourier,det_fin_three]
      grind
    rw [eq]
    exact neg_ne_zero.mpr (pow_ne_zero _ (sub_ne_zero.mpr nw))
  intro S size
  obtain ⟨T,sub,_,card⟩ := exists_subsuperset_card_eq (subset_univ (S.image label))
    (card_image_le.trans size) (by decide)
  let r := T.orderEmbOfFin card
  let C : Mat K := Matrix.of fun i => point w (r i)
  refine ⟨C,?_,?_⟩
  · have q : C = triple w (r 0) (r 1) (r 2) := by
      ext i j
      fin_cases i <;> rfl
    rw [q]
    exact arc w w3 nw _ _ _ (r.strictMono (by decide)) (r.strictMono (by decide))
  intro b hb good
  obtain ⟨c,t⟩ := good
  have mem : label b ∈ Set.range r := by
    rw [show Set.range r = (T : Set L) from range_orderEmbOfFin T card]
    exact sub (mem_image_of_mem label hb)
  obtain ⟨j,hj⟩ := mem
  apply t (c.symm j)
  rw [c.apply_symm_apply]
  simp only [cross,C,of_apply,hj,hit w w3,sub_self]

end PrimeRota.Three
#print axioms PrimeRota.Three.three_fail
