import Twist
import Intercalate

namespace PrimeRota.Two
open Latin Finset Equiv ThreeMarks Ward Matrix
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I]
set_option maxHeartbeats 1800000

lemma straight_mass (a b i j x y z : I) :
    test (straight a b i j x y z) = markedMass a b i j x y z := by
  let F := fun q : Board I × Board I =>
    if straight a b i j x y z (arr q.1) (arr q.2) then sg ℤ q.1 * sg ℤ q.2 else 0
  have val : test (straight a b i j x y z) = ∑ q, F q := by
    rw [Fintype.sum_prod_type]
    rfl
  rw [val]
  symm
  unfold markedMass mass
  refine Fintype.sum_of_injective (fun L : Latin I => (L.row,L.col)) ?_ _ _ ?_ ?_
  · intro L T eq
    apply Latin.byRow
    intro r c
    rw [show L.row = T.row from congrArg Prod.fst eq]
  · rintro ⟨R,C⟩ miss
    have bad : ¬ straight a b i j x y z (arr R) (arr C) := by
      intro h
      exact miss ⟨⟨R,C,h.1⟩,rfl⟩
    exact ite_eq_right bad
  · intro L
    simp only [F,straight,arr,corner,score,L.agree]
    split_ifs <;> grind

theorem intercalate_law {a b i j : I} (he : Even (Fintype.card I))
    (ab : a ≠ b) (ij : i ≠ j) : IntercalateLaw a b i j := by
  intro x y z xy xz yz
  have h := block_sum ab ij xy xz yz
  rw [Ward.mixed ab ij x y z,Ward.align a b i j x y x,Ward.align a b i j x y z,
    straight_mass a b i j x y x,straight_mass b a i j x y z,straight_mass a b i j x y z] at h
  have e : markedMass b a i j x y z = markedMass a b i j x y z := by
    apply mass_equiv he (swap a b) 1 1
    intro L
    simp [corner,move]
  rw [e,← two_mul] at h
  exact h

theorem integer_swap {a b i j : I} (he : Even (Fintype.card I))
    (ab : a ≠ b) (ij : i ≠ j) :
    (Fintype.card I : ℤ) * W a b i j j i = 2 * M a b i j :=
  swap_balance he ab ij (intercalate_law he ab ij)

variable {p : ℕ} [hp : Fact p.Prime]
local notation "D" => Option (ZMod p)
variable {K : Type*} [Field K] [CharP K p]

theorem all_quadratic_veto (h : 2 < p) {a b : D} (ab : a ≠ b)
    (A B : Matrix D D K) (ha : A.det ≠ 0) (hb : B.det ≠ 0)
    (ban : Finset (Perm D)) (small : ban.card < p*((p+1)/2)) :
    ∃ r : Perm D, r ∉ ban ∧ Wins (p-1) {a,b}
        (Function.update (Function.update (fun _ => 1) a A) b B)
        (Function.update (fun _ => 1) b r) :=
  veto_of_intercalate h ab (intercalate_law (even_size h) ab ab) A B ha hb ban small

end PrimeRota.Two
#print axioms PrimeRota.Two.intercalate_law
#print axioms PrimeRota.Two.integer_swap
#print axioms PrimeRota.Two.all_quadratic_veto
