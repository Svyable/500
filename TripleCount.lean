module

public import TripleSlots
public import TwoCounts

@[expose] public section

namespace PrimeRota.Two
open Finset Matrix Equiv ThreeMarks
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {K : Type*} [Field K]

open Latin

noncomputable def mass3 (a b i j k r s t : I) : ℤ :=
  mass (fun L : Latin I =>
    ((L.row a = 1 ∧ L.row b i = r) ∧ L.row b j = s) ∧ L.row b k = t)

lemma split3 (a b i j k : I) (ab : a ≠ b) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (U V Z : Matrix I I K) :
    placed (net a b i j k U V Z) =
    ∑ r, ∑ s, ∑ t, (mass3 a b i j k r s t : K) * volume U V Z r s t := by
  rw [expand3 _ _ _ _ _ ab ij ik jk]
  simp only [mass3,mass,Int.cast_sum,sum_mul]
  conv_rhs => arg 2; ext r; arg 2; ext s; rw [sum_comm]
  conv_rhs => arg 2; ext r; rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun L _ => ?_
  by_cases h : L.row a = 1 <;> simp [h,ite_and,ite_mul]

lemma move3 (he : Even (Fintype.card I)) (a b i j k r s t : I) (u : Perm I) :
    mass3 a b i j k r s t = mass3 a b (u i) (u j) (u k) (u r) (u s) (u t) := by
  apply mass_equiv he 1 u⁻¹ u
  intro L
  have f : u * L.row a * u⁻¹ = 1 ↔ L.row a = 1 := by
    rw [mul_inv_eq_one,mul_eq_left]
  simp only [move,Perm.one_apply,f,Perm.mul_apply,show ∀ k, (u⁻¹ : Perm I) (u k) = k
    from fun k => u.symm_apply_apply k,u.injective.eq_iff]

lemma spin (he : Even (Fintype.card I)) (a b i j k r s t : I)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    mass3 a b i j k r s t =
    mass3 a b i j k (swap i j s) (swap i j r) (swap i j t) := by
  have _ := ij
  rw [move3 he _ _ _ _ _ _ _ _ (swap i j),swap_apply_left,swap_apply_right,
    swap_apply_of_ne_of_ne ik.symm jk.symm]
  unfold mass3
  congr 1
  funext L
  simp only [and_comm,and_left_comm,and_assoc]

lemma turn3 (he : Even (Fintype.card I)) (a b i j k r s t : I)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    mass3 a b i j k r s t =
    mass3 a b i j k (swap j k (swap i j s)) (swap j k (swap i j t)) (swap j k (swap i j r)) := by
  rw [move3 he _ _ _ _ _ _ _ _ (swap j k * swap i j)]
  simp only [Perm.mul_apply,swap_apply_left,swap_apply_right,
    swap_apply_of_ne_of_ne ik.symm jk.symm,swap_apply_of_ne_of_ne ij ik]
  unfold mass3
  congr 1
  funext L
  simp only [and_comm,and_left_comm,and_assoc]

lemma zero3 (a b i j k r s t : I) (ab : a ≠ b) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (bad : r=i ∨ s=j ∨ t=k ∨ r=s ∨ r=t ∨ s=t) :
    mass3 a b i j k r s t = 0 := by
  apply impossible
  rintro L ⟨⟨⟨e,u⟩,v⟩,w⟩
  have ne (x : I) : L.row b x ≠ x := by
    intro h
    exact ab ((L.col x).injective (by rw [← L.agree,← L.agree,h,e];rfl))
  have xy := (L.row b).injective.ne ij
  have xz := (L.row b).injective.ne ik
  have yz := (L.row b).injective.ne jk
  have := ne i
  have := ne j
  have := ne k
  grind

def out (i j k t : I) := t ≠ i ∧ t ≠ j ∧ t ≠ k

omit [Fintype I] in
lemma ext_swap {i j k x y : I} (u : out i j k x) (v : out i j k y) :
    swap x y i = i ∧ swap x y j = j ∧ swap x y k = k :=
  ⟨swap_apply_of_ne_of_ne u.1.symm v.1.symm,swap_apply_of_ne_of_ne u.2.1.symm v.2.1.symm,
    swap_apply_of_ne_of_ne u.2.2.symm v.2.2.symm⟩

lemma align (he : Even (Fintype.card I)) {a b i j k r s t x y z : I}
    (r0 : out i j k r) (s0 : out i j k s) (t0 : out i j k t)
    (rs : r ≠ s) (rt : r ≠ t) (st : s ≠ t)
    (x0 : out i j k x) (y0 : out i j k y) (z0 : out i j k z)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    mass3 a b i j k r s t = mass3 a b i j k x y z := by
  have ax := ext_swap r0 x0
  let S := swap r x s
  let T := swap r x t
  have so : out i j k S := by simp [out,S,swap_apply_eq_iff,ax.1,ax.2.1,ax.2.2,s0.1,s0.2.1,s0.2.2]
  have to' : out i j k T := by simp [out,T,swap_apply_eq_iff,ax.1,ax.2.1,ax.2.2,t0.1,t0.2.1,t0.2.2]
  have xs : x ≠ S := by simpa [S] using (swap r x).injective.ne rs
  have xt : x ≠ T := by simpa [T] using (swap r x).injective.ne rt
  have nt : S ≠ T := (swap r x).injective.ne st
  have ay := ext_swap so y0
  let U := swap S y T
  have uo : out i j k U := by simp [out,U,swap_apply_eq_iff,ay.1,ay.2.1,ay.2.2,to'.1,to'.2.1,to'.2.2]
  have xu : x ≠ U := by simpa only [U,swap_apply_of_ne_of_ne xs xy] using (swap S y).injective.ne xt
  have yu : y ≠ U := by simpa [U] using (swap S y).injective.ne nt
  have az := ext_swap uo z0
  rw [move3 he _ _ _ _ _ _ _ _ (swap r x),ax.1,ax.2.1,ax.2.2,swap_apply_left]
  change mass3 a b i j k x S T = _
  rw [move3 he _ _ _ _ _ _ _ _ (swap S y),ay.1,ay.2.1,ay.2.2,
      swap_apply_of_ne_of_ne xs xy,swap_apply_left]
  change mass3 a b i j k x y U = _
  rw [move3 he _ _ _ _ _ _ _ _ (swap U z),az.1,az.2.1,az.2.2,swap_apply_of_ne_of_ne xu xz,
    swap_apply_of_ne_of_ne yu yz,swap_apply_left]


lemma align1 (he : Even (Fintype.card I)) {a b i j k r x : I}
    (r0 : out i j k r) (x0 : out i j k x) :
    mass3 a b i j k k r i = mass3 a b i j k k x i ∧
    mass3 a b i j k k r j = mass3 a b i j k k x j := by
  have ax := ext_swap r0 x0
  constructor <;> rw [move3 he _ _ _ _ _ _ _ _ (swap r x),ax.1,ax.2.1,ax.2.2,swap_apply_left]

lemma align2 (he : Even (Fintype.card I)) {a b i j k r s x y : I}
    (r0 : out i j k r) (s0 : out i j k s) (rs : r ≠ s)
    (x0 : out i j k x) (y0 : out i j k y) (xy : x ≠ y) :
    mass3 a b i j k k r s = mass3 a b i j k k x y := by
  have ax := ext_swap r0 x0
  let S := swap r x s
  have so : out i j k S := by simp [out,S,swap_apply_eq_iff,ax.1,ax.2.1,ax.2.2,s0.1,s0.2.1,s0.2.2]
  have xs : x ≠ S := by simpa [S] using (swap r x).injective.ne rs
  have ay := ext_swap so y0
  rw [move3 he _ _ _ _ _ _ _ _ (swap r x),ax.1,ax.2.1,ax.2.2,swap_apply_left]
  change mass3 a b i j k k x S = _
  rw [move3 he _ _ _ _ _ _ _ _ (swap S y),ay.1,ay.2.1,ay.2.2,
      swap_apply_of_ne_of_ne xs xy,swap_apply_left]

end PrimeRota.Two
