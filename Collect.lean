module

public import Mathlib.Tactic.FinCases
public import Colors
public import Classes

@[expose] public section

namespace PrimeRota.Two
open Finset Matrix Equiv ThreeMarks
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {K : Type*} [Field K]


def lump (T : I → F) (v : I → Color K) (a : F) : Color K :=
  ⟨∑ r with T r = a, (v r).o,∑ r with T r = a, (v r).u,
   ∑ r with T r = a, (v r).v,∑ r with T r = a, (v r).w⟩

omit [DecidableEq I] in
lemma group (T : I → F) (g : F → I → K) :
    ∑ r, g (T r) r = ∑ a, ∑ r with T r = a, g a r := by
  simp only [sum_filter]
  conv_rhs => rw [sum_comm]
  simp

def packet (w : F → F → F → ℤ) (v : F → Color K) :=
  ∑ a, ∑ b, ∑ c, (w a b c : K) * phi (v a) (v b) (v c)

omit [DecidableEq I] in
lemma collect (T : I → F) (v : I → Color K) (w : F → F → F → ℤ) :
    (∑ r, ∑ s, ∑ t, (w (T r) (T s) (T t) : K) * phi (v r) (v s) (v t)) =
    packet w (lump T v) := by
  have last (r s : I) :
      (∑ t, (w (T r) (T s) (T t) : K) * phi (v r) (v s) (v t)) =
      ∑ c, (w (T r) (T s) c : K) * phi (v r) (v s) (lump T v c) := by
    rw [group T (fun c t => (w (T r) (T s) c : K) * phi (v r) (v s) (v t))]
    refine sum_congr rfl fun c _ => ?_
    simp only [← mul_sum,phi,sum_add_distrib,sum_sub_distrib,lump]
  have mid (r : I) (c : F) :
      (∑ s, (w (T r) (T s) c : K) * phi (v r) (v s) (lump T v c)) =
      ∑ b, (w (T r) b c : K) * phi (v r) (lump T v b) (lump T v c) := by
    rw [group T (fun b s => (w (T r) b c : K) * phi (v r) (v s) (lump T v c))]
    refine sum_congr rfl fun b _ => ?_
    simp only [← mul_sum,← sum_mul,phi,sum_add_distrib,sum_sub_distrib,lump]
  have first (b c : F) :
      (∑ r, (w (T r) b c : K) * phi (v r) (lump T v b) (lump T v c)) =
      ∑ a, (w a b c : K) * phi (lump T v a) (lump T v b) (lump T v c) := by
    rw [group T (fun a r => (w a b c : K) * phi (v r) (lump T v b) (lump T v c))]
    refine sum_congr rfl fun a _ => ?_
    simp only [← mul_sum,← sum_mul,phi,sum_add_distrib,sum_sub_distrib,lump]
  simp only [last,packet]
  conv_lhs => arg 2; ext r; rw [sum_comm]; simp only [mid]; rw [sum_comm]
  rw [sum_comm,sum_comm (f := fun a b => ∑ c, (w a b c : K) *
    phi (lump T v a) (lump T v b) (lump T v c))]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm,sum_comm (f := fun a c => (w a b c : K) *
    phi (lump T v a) (lump T v b) (lump T v c))]
  exact sum_congr rfl fun c _ => first b c

lemma totals (i j k : I) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (f : I → K) :
    (fun a => ∑ r with tag i j k r = a, f r) =
    ![f i, f j, f k, (∑ r, f r) - f i - f j - f k] := by
  let h (a : F) := ∑ r with tag i j k r = a, f r
  have p (r : I) : tag i j k r = 0 ↔ r = i := by unfold tag; split_ifs <;> simp_all
  have q (r : I) : tag i j k r = 1 ↔ r = j := by unfold tag; split_ifs <;> simp_all
  have u (r : I) : tag i j k r = 2 ↔ r = k := by unfold tag; split_ifs <;> simp_all
  have a : h 0 = f i := by simp [h,sum_filter,p]
  have b : h 1 = f j := by simp [h,sum_filter,q]
  have c : h 2 = f k := by simp [h,sum_filter,u]
  have z : ∑ r, f r = ∑ e, h e := group _ (fun _ r => f r)
  have d : h 3 = (∑ r, f r) - f i - f j - f k := by
    rw [z]
    simp [F,Fin.sum_univ_succ,a,b,c]
  change h = _
  funext l
  fin_cases l
  · exact a
  · exact b
  · exact c
  · exact d


def code (u v w U V W : K) : F → Color K :=
  ![⟨1,1,1,1⟩,⟨1,u,v,w⟩,⟨1,U,V,W⟩,⟨-2,-1-u-U,-1-v-V,-1-w-W⟩]

lemma compress (B Y : Matrix I I K) (flat : Flat B Y) (by' : B * Y = 1)
    (size : (Fintype.card I : K) = 1)
    (a b c i j k : I) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    lump (tag i j k) (color B Y a b c i) =
    code (ratio B Y a b j i) (ratio B Y a c j i) (ratio B Y b c j i)
         (ratio B Y a b k i) (ratio B Y a c k i) (ratio B Y b c k i) := by
  have f (x y : I) (ne : x ≠ y) (l : F) :
      (∑ r with tag i j k r = l, ratio B Y x y r i) =
        ![1,ratio B Y x y j i,ratio B Y x y k i,-1-ratio B Y x y j i-ratio B Y x y k i] l := by
    simpa only [unit_ratio _ _ flat,ratio_zero _ _ by' x y i ne,zero_sub]
      using congrFun (totals i j k ij ik jk (fun r => ratio B Y x y r i)) l
  have o (l : F) : (∑ _r : I with tag i j k _r = l, (1:K)) = ![1,1,1,-2] l := by
    have q := congrFun (totals i j k ij ik jk (fun _ => (1:K))) l
    simpa only [sum_const,card_univ,nsmul_eq_mul,mul_one,size,
      show (1:K)-1-1-1 = -2 by ring] using q
  funext l
  simp only [lump,color,o,f a b ab,f a c ac,f b c bc]
  fin_cases l <;> rfl

end PrimeRota.Two
