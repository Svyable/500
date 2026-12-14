import Ward

namespace PrimeRota.Ward
open Latin Finset Equiv ThreeMarks
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I]
set_option maxHeartbeats 2500000

def block (a b i j y u v w t : I) (A B : Raw I) : Prop :=
  A a i = u ∧ A b j = v ∧ B i a = w ∧ B j b = t ∧
  A a j = y ∧ A b i = y ∧ B i b = y ∧ B j a = y ∧
  ∀ r c, ¬ ((r = a ∨ r = b) ∧ (c = i ∨ c = j)) → A r c = B c r

lemma outside {a b i j x y z r c : I} (xy : x ≠ y) (yz : y ≠ z)
    (h : ¬(r=a ∧ c=i)) (k : ¬(r=b ∧ c=j)) :
    left (block a b i j y x x x z) x z r c = right (block a b i j y x x x z) x z r c := by
  funext A B
  apply propext
  by_cases inside : (r=a ∨ r=b) ∧ (c=i ∨ c=j)
  · unfold left right block put
    grind
  constructor
  · rintro ⟨e,p⟩
    have m := p.2.2.2.2.2.2.2.2 r c inside
    have u : B c r = x := by simpa [put] using m.symm
    refine ⟨u,?_⟩
    unfold block at p ⊢; unfold put at p ⊢
    grind
  · rintro ⟨e,p⟩
    have m := p.2.2.2.2.2.2.2.2 r c inside
    have u : A r c = z := by simpa [put] using m
    refine ⟨u,?_⟩
    unfold block at p ⊢; unfold put at p ⊢
    grind

theorem block_sum {a b i j x y z : I} (ab : a ≠ b) (ij : i ≠ j)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    test (block a b i j y x x x x) =
      test (block a b i j y z x x z) + test (block a b i j y x z x z) := by
  let P := block a b i j y x x x z
  have eq := balance P xz
  let D := fun r c => test (left P x z r c) - test (right P x z r c)
  have zero : (∑ r, ∑ c, D r c) = 0 := by
    simp only [D,sum_sub_distrib,eq,sub_self]
  have off (r c : I) (h : ¬(r=a ∧ c=i)) (k : ¬(r=b ∧ c=j)) : D r c = 0 := by
    unfold D P
    rw [outside xy yz h k,sub_self]
  have split (r c : I) : D r c =
      (if r=a then if c=i then D a i else 0 else 0) +
      (if r=b then if c=j then D b j else 0 else 0) := by
    split_ifs <;> first | grind | exact off r c (by grind) (by grind)
  have total : D a i + D b j = 0 := by
    conv at zero => lhs; arg 2; ext r; arg 2; ext c; rw [split]
    simpa [sum_add_distrib] using zero
  have one : left P x z a i = block a b i j y z x x z := by
    funext A B
    apply propext
    unfold left P block put
    grind
  have two : left P x z b j = block a b i j y x z x z := by
    funext A B
    apply propext
    unfold left P block put
    grind
  have three : right P x z b j = block a b i j y x x x x := by
    funext A B
    apply propext
    unfold right P block put
    grind
  have four : test (right P x z a i) = 0 := by
    have bad (A B : Raw I) : ¬right P x z a i A B := by
      unfold right P block put
      grind
    simp [test,bad]
  unfold D at total
  rw [one,two,three,four] at total
  omega

end PrimeRota.Ward
