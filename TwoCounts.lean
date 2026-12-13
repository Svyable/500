module

public import TwoSlots
public import Diagonal
public import Values

@[expose] public section

namespace PrimeRota.Two
open Finset Matrix Equiv ThreeMarks
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {K : Type*} [Field K]

open Latin

noncomputable def M (a b i r : I) : ℤ :=
  mass (fun L : Latin I => L.row a = 1 ∧ L.row b i = r)

noncomputable def W (a b i j r t : I) : ℤ :=
  mass (fun L : Latin I => (L.row a = 1 ∧ L.row b i = r) ∧ L.row b j = t)

lemma split_W (a b i j : I) (ab : a ≠ b) (ij : i ≠ j) (U V : Matrix I I K) :
    placed (grid a b i j U V) =
    ∑ r, ∑ t, (W a b i j r t : K) * wedge U V r t := by
  rw [expand _ _ _ _ ab ij]
  simp only [W,mass,Int.cast_sum,sum_mul]
  conv_rhs => arg 2; ext r; rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun L _ => ?_
  by_cases h : L.row a = 1 <;> simp [h,ite_and,ite_mul]

lemma relabel (he : Even (Fintype.card I)) (a b i j r t : I) (u : Perm I) :
    W a b i j r t = W a b (u i) (u j) (u r) (u t) := by
  apply mass_equiv he 1 u⁻¹ u
  intro L
  have f : u * L.row a * u⁻¹ = 1 ↔ L.row a = 1 := by
    rw [mul_inv_eq_one,mul_eq_left]
  simp only [move,Perm.one_apply,f,Perm.mul_apply,show ∀ k, (u⁻¹ : Perm I) (u k) = k from fun k => u.symm_apply_apply k,u.injective.eq_iff]

lemma swap_W (a b i j r t : I) : W a b i j r t = W a b j i t r := by
  unfold W
  congr 1
  funext L
  simp only [and_comm,and_left_comm,and_assoc]

lemma W_zero (a b i j r t : I) (ab : a ≠ b) (ij : i ≠ j)
    (h : r = i ∨ t = j ∨ r = t) : W a b i j r t = 0 := by
  apply impossible
  rintro L ⟨⟨f,g⟩,e⟩
  rcases h with rfl|rfl|rfl
  · apply ab
    apply (L.col r).injective
    rw [← L.agree,← L.agree,g,f]; rfl
  · apply ab
    apply (L.col t).injective
    rw [← L.agree,← L.agree,e,f]; rfl
  · exact ij ((L.row b).injective (g.trans e.symm))

lemma M_eq (he : Even (Fintype.card I)) (a b i j r : I) (ij : i ≠ j) (ir : i ≠ r) :
    M a b i r = M a b i j := by
  apply mass_equiv he 1 (swap r j) (swap r j)
  intro L
  have f : swap r j * L.row a * swap r j = 1 ↔ L.row a = 1 := by
    rw [mul_eq_one_iff_eq_inv,swap_inv,mul_eq_left]
  simp only [move,Perm.one_apply,f,Perm.mul_apply,swap_apply_of_ne_of_ne ir ij,
    swap_apply_eq_iff,swap_apply_right]

variable {p : ℕ} [hp : Fact p.Prime]
local notation "D" => Option (ZMod p)

theorem M_value (h : 2 < p) (a b i j : D) (ab : a ≠ b) (ij : i ≠ j) :
    (Nat.factorial (p-1) : ℤ) * M a b i j = d p := by
  let P := fun L : Latin D => L.row a = 1
  let Q := fun L : Latin D => L.row a a = a
  have q : mass Q = (Nat.factorial p : ℤ) * mass P := by
    have e (s : Perm (ZMod p)) :
        mass (fun L => Q L ∧ removeNone (L.row a * swap none a) = s) = mass P := by
      let u : Perm D := swap none a * (s.optionCongr * swap none a)
      apply mass_equiv (even_size h) 1 u⁻¹ 1
      intro L
      simp only [move,Perm.one_apply,one_mul,P,mul_inv_eq_one]
      unfold Q
      constructor
      · rintro ⟨g,f⟩
        have z := congrArg optionCongr f
        rw [map_equiv_removeNone] at z
        simp [g] at z
        unfold u
        rw [← z,← mul_assoc,← mul_assoc,swap_mul_self,one_mul,mul_assoc,swap_mul_self,mul_one]
      · intro g
        rw [g]
        constructor
        · simp [u]
        · rw [← Equiv.optionCongr_injective.eq_iff,map_equiv_removeNone]
          simp [u,mul_assoc]
    rw [marginal Q (fun L => removeNone (L.row a * swap none a))]
    simp only [e,sum_const,card_univ,Fintype.card_perm,ZMod.card,nsmul_eq_mul]
  have m : mass P = (p:ℤ) * M a b i j := by
    have z : M a b i i = 0 := by
      apply impossible
      rintro L ⟨f,g⟩
      exact ab ((L.col i).injective (by rw [← L.agree,← L.agree,g,f]; rfl))
    rw [marginal P (fun L => L.row b i)]
    change ∑ r, M a b i r = _
    rw [total1 i j ij _ (fun k e => M_eq (even_size h) a b i j k ij (Ne.symm e)),z]
    simp [ZMod.card]
  have fac : Nat.factorial p = p * Nat.factorial (p-1) := by
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ p)] using Nat.factorial_succ (p-1)
  rw [m,fac,Nat.cast_mul] at q
  unfold Q at q
  rw [single_count h] at q
  apply mul_left_cancel₀ (show (p:ℤ)^2 ≠ 0 from pow_ne_zero _ (by omega))
  rw [q]
  ring


lemma row_sum (a b i j r : I) : ∑ t, W a b i j r t = M a b i r :=
  (marginal (fun L : Latin I => L.row a = 1 ∧ L.row b i = r) (fun L => L.row b j)).symm

variable (K : Type*) [Field K] [CharP K p]

theorem M_ne (h : 2 < p) (a b i j : D) (ab : a ≠ b) (ij : i ≠ j) :
    (M a b i j : K) ≠ 0 := by
  have e : (d p : K) ≠ 0 := scalar_ne K h
  rw [← M_value h a b i j ab ij,Int.cast_mul] at e
  exact right_ne_zero_of_mul e

lemma edge (h : 2 < p) (a b i j r : D) (ab : a ≠ b) (ij : i ≠ j) (ri : r ≠ i) (rj : r ≠ j) :
    (W a b i j j r : K) = W a b i j j i - (M a b i j : K) := by
  have e (k : D) (ki : k ≠ i) (kj : k ≠ j) : W a b i j j k = W a b i j j r := by
    simpa only [swap_apply_of_ne_of_ne ki.symm ri.symm,swap_apply_of_ne_of_ne kj.symm rj.symm,
      swap_apply_left] using relabel (even_size h) a b i j j k (swap k r)
  have f := total2 i j r ij (W a b i j j) e
  rw [row_sum,W_zero a b i j j j ab ij (by simp),Fintype.card_option,ZMod.card] at f
  have q := congrArg (fun z : ℤ => (z:K)) f
  simp at q
  grind

lemma edge' (h : 2 < p) (a b i j r : D) (ab : a ≠ b) (ij : i ≠ j) (ri : r ≠ i) (rj : r ≠ j) :
    (W a b i j r i : K) = W a b i j j i - (M a b i j : K) := by
  rw [swap_W,relabel (even_size h) a b j i i r (swap i j), swap_apply_right,
    swap_apply_left,swap_apply_of_ne_of_ne ri rj]
  exact edge K h a b i j r ab ij ri rj

lemma outside (h : 2 < p) (a b i j r t : D) (ab : a ≠ b) (ij : i ≠ j)
    (ri : r ≠ i) (rj : r ≠ j) (ti : t ≠ i) (tj : t ≠ j) (tr : t ≠ r) :
    2 * (W a b i j r t : K) = W a b i j j i - 2 * (M a b i j : K) := by
  have e (k : D) (ki : k ≠ i) (kj : k ≠ j) (kr : k ≠ r) :
      W a b i j r k = W a b i j r t := by
    simpa only [swap_apply_of_ne_of_ne ki.symm ti.symm,swap_apply_of_ne_of_ne kj.symm tj.symm,
      swap_apply_of_ne_of_ne kr.symm tr.symm,swap_apply_left] using
      relabel (even_size h) a b i j r k (swap k t)
  let f := W a b i j r
  have eq (k : D) : f k = f t + (if k = i then f i - f t else 0) -
      (if k = j then f t else 0) - (if k = r then f t else 0) := by
    have z : f j = 0 := W_zero _ _ _ _ _ _ ab ij (by simp)
    have w : f r = 0 := W_zero _ _ _ _ _ _ ab ij (by simp)
    by_cases u : k = i
    · subst k; simp [ij,ri.symm]
    by_cases v : k = j
    · subst k; simp [z,ij.symm,rj.symm]
    by_cases y : k = r
    · subst k; simp [w,ri,rj]
    simp [u,v,y]
    exact e k u v y
  have q : ∑ k, f k = M a b i j := (row_sum a b i j r).trans
    (M_eq (even_size h) a b i j r ij ri.symm)
  conv_lhs at q => arg 2; ext k; rw [eq]
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    sum_ite_eq',mem_univ,ite_true,Fintype.card_option,ZMod.card] at q
  unfold f at q
  have z := congrArg (fun x : ℤ => (x:K)) q
  simp [edge' K h a b i j r ab ij ri rj] at z
  grind

end PrimeRota.Two
