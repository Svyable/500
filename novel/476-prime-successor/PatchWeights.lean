import Patch

namespace PrimeRota.Two
open Finset Matrix Equiv ThreeMarks
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime]
local notation "D" => Option (ZMod p)
variable {K : Type*} [Field K] [CharP K p]
set_option maxHeartbeats 4000000

/-- Sum the last output, removing both occupied letters even when internal. -/
lemma tag_marginal {i j k r s : D} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (rs : r ≠ s) (f : F → K) (g : D → K) (gr : g r = 0) (gs : g s = 0)
    (same : ∀ t, r ≠ t → s ≠ t → g t = f (tag i j k t)) :
    ∑ t, g t = f 0 + f 1 + f 2 - 2*f 3 - f (tag i j k r) - f (tag i j k s) := by
  have base (t : D) : f (tag i j k t) = f 3 +
      (if t=i then f 0 - f 3 else 0) + (if t=j then f 1 - f 3 else 0) +
      (if t=k then f 2 - f 3 else 0) := by
    by_cases a : t = i
    · subst t; simp only [tag,ite_true,ite_eq_right ij,ite_eq_right ik]; ring
    by_cases b : t = j
    · subst t; simp only [tag,ite_true,ite_eq_right ij.symm,ite_eq_right jk]; ring
    by_cases c : t = k
    · subst t; simp only [tag,ite_true,ite_eq_right ik.symm,ite_eq_right jk.symm]; ring
    simp [tag,a,b,c]
  have e (t : D) : g t = f (tag i j k t) -
      (if t=r then f (tag i j k r) else 0) - (if t=s then f (tag i j k s) else 0) := by
    by_cases a : t = r
    · subst t; simp [gr,rs]
    by_cases b : t = s
    · subst t; simp [gs,rs.symm]
    rw [ite_eq_right a,ite_eq_right b,sub_zero,sub_zero]
    exact same t (Ne.symm a) (Ne.symm b)
  rw [sum_congr rfl (fun t _ => e t),sum_sub_distrib,sum_sub_distrib,
    sum_congr rfl (fun t _ => base t)]
  have size : (Fintype.card D : K) = 1 := by simp [ZMod.card]
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,size,
    sum_ite_eq',mem_univ,ite_true]
  ring

theorem patch_weights (h : 2 < p) {a b i j k x y z : D}
    (ab : a ≠ b) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (x0 : out i j k x) (y0 : out i j k y) (z0 : out i j k z)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (d o : K)
    (hd : (W a b a b b a : K) - 2*(M a b a b : K) + 4*(M a b a b : K)*d = 0)
    (ho : (mass3 a b i j k x y z : K) = (M a b a b : K)*o) :
    let H := mass3 a b i j k
    let m := (M a b a b : K)
    (H k x y : K) = m*(2*o-d) ∧ (H k x i : K) = m*(2*d-1) ∧
    (H k x j : K) = m*(6*o-7*d+1) ∧ (H j k i : K) = m*(12*o-18*d+3) := by
  intro H m
  let A := table (H x y z) (H k x y) (H k x i) (H k x j) (H j k i)
  have marginal (r s : D) (rs : r ≠ s) :
      let f := fun t => (A (tag i j k r) (tag i j k s) t : K)
      (W a b i j r s : K) = f 0 + f 1 + f 2 - 2*f 3 -
        f (tag i j k r) - f (tag i j k s) := by
    intro f
    have w : W a b i j r s = ∑ t, H r s t :=
      Latin.marginal (fun L : Latin D => (L.row a = 1 ∧ L.row b i = r) ∧ L.row b j = s)
        (fun L => L.row b k)
    rw [w,Int.cast_sum]
    refine tag_marginal ij ik jk rs f (fun t => (H r s t : K)) ?_ ?_ ?_
    · unfold H
      rw [zero3 _ _ _ _ _ _ _ _ ab ij ik jk (by simp),Int.cast_zero]
    · unfold H
      rw [zero3 _ _ _ _ _ _ _ _ ab ij ik jk (by simp),Int.cast_zero]
    intro t rt st
    exact congrArg (fun u : ℤ => (u : K))
      (classify (even_size h) ab ij ik jk x0 y0 z0 xy xz yz r s t rs rt st)
  have u := marginal x y xy
  have v := marginal j i ij.symm
  have w := marginal k x x0.2.2.symm
  have e := marginal j k jk
  simp [A,table,tag,x0.1,x0.2.1,x0.2.2,y0.1,y0.2.1,y0.2.2,
    ij.symm,ik.symm,jk.symm] at u v w e
  have r := outside K h a b i j x y ab ij x0.1 x0.2.1 y0.1 y0.2.1 xy.symm
  have s := outside K h a b i j k x ab ij ik.symm jk.symm x0.1 x0.2.1 x0.2.2
  have t := edge K h a b i j k ab ij ik.symm jk.symm
  rw [u,uniform_W h ab ij,uniform_M h ab ij] at r
  rw [w,uniform_W h ab ij,uniform_M h ab ij] at s
  rw [e,uniform_W h ab ij,uniform_M h ab ij] at t
  rw [uniform_W h ab ij] at v
  change (H x y z : K) = m*o at ho
  have two := odd_ne K h
  have hu : (H k x y : K) = m*(2*o-d) := by
    apply mul_left_cancel₀ (mul_ne_zero two two)
    linear_combination r + hd + 8*ho
  have hv : (H k x i : K) = m*(2*d-1) := by
    apply mul_left_cancel₀ two
    linear_combination v - hd
  have hw : (H k x j : K) = m*(6*o-7*d+1) := by
    apply mul_left_cancel₀ two
    linear_combination s + hd - 2*hv + 6*hu
  refine ⟨hu,hv,hw,?_⟩
  linear_combination t + hd + 2*hw

end PrimeRota.Two
#print axioms PrimeRota.Two.patch_weights
