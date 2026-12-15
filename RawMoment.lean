module

public import Marked
public import Mathlib.Tactic.LinearCombination

@[expose] public section
/-! Two marked positions with arbitrary, possibly non-flat, transition matrix. -/
namespace PrimeRota.Two
open Finset Matrix Equiv ThreeMarks
open scoped Classical

variable {p : ℕ} [hp : Fact p.Prime]
local notation "D" => Option (ZMod p)
variable {K : Type*} [Field K] [CharP K p]

lemma raw_moment (h : 2 < p) (a b i j : D) (ab : a ≠ b) (ij : i ≠ j)
    (G : D → D → K) (z : ∀ r, G r r = 0)
    (R T : D → K) (row : ∀ r, ∑ t, G r t = R r) (col : ∀ t, ∑ r, G r t = T t)
    (total : ∑ r, R r = 1) :
    let A := (W a b i j j i : K)
    let c := A - 2 * (M a b i j : K)
    2 * (∑ r, ∑ t, (W a b i j r t : K) * G r t) =
      c - c * (R i + T j) + A * (R j + T i) + c * (G i j - G j i) := by
  intro A c
  have e (r t : D) :
      2 * ((W a b i j r t : K) * G r t) =
      c * G r t - (if r = i then c * G r t else 0) -
        (if t = j then c * G r t else 0) +
        (if r = j then A * G r t else 0) + (if t = i then A * G r t else 0) +
        (if r = i then if t = j then c * G r t else 0 else 0) -
        (if r = j then if t = i then c * G r t else 0 else 0) := by
    by_cases rt : r = t
    · subst r; simp [z]
    by_cases ri : r = i
    · subst r
      rw [W_zero _ _ _ _ _ _ ab ij (.inl rfl)]
      simp [ij,Ne.symm rt]
    by_cases tj : t = j
    · subst t
      rw [W_zero _ _ _ _ _ _ ab ij (.inr (.inl rfl))]
      simp [ri,rt,ij.symm]
    by_cases rj : r = j
    · subst r
      by_cases ti : t = i
      · subst t
        simp [ij,ij.symm,A]
        ring
      rw [edge K h _ _ _ _ _ ab ij ti tj]
      simp [ij.symm,tj,ti,A,c]
      ring
    by_cases ti : t = i
    · subst t
      rw [edge' K h _ _ _ _ _ ab ij ri rj]
      simp [ij,ri,rj,A,c]
      ring
    rw [← mul_assoc,outside K h _ _ _ _ _ _ ab ij ri rj ti tj (Ne.symm rt)]
    simp [ri,rj,ti,tj,c,A]
  have hit (l r : D) (v : K) : (∑ t, if r = l then v * G r t else 0) =
      if r = l then v * R r else 0 := by
    by_cases k : r = l <;> simp [k,← mul_sum,row]
  have two (l k r : D) : (∑ t, if r = l then if t = k then c * G r t else 0 else 0) =
      if r = l then c * G r k else 0 := by
    by_cases u : r = l <;> simp [u]
  rw [mul_sum]
  conv_lhs => arg 2; ext r; rw [mul_sum]; arg 2; ext t; rw [e]
  simp only [sum_add_distrib,sum_sub_distrib,hit,two,← mul_sum,row,col,sum_ite_eq',
    mem_univ,ite_true,total]
  ring

omit [CharP K p] in
lemma uniform_W (h : 2 < p) {a b i j : D} (ab : a ≠ b) (ij : i ≠ j) :
    W a b i j j i = W a b a b b a := by
  let f : Perm D := swap i a
  have e : f i = a := swap_apply_left _ _
  have v : a ≠ f j := by rw [← e]; exact f.injective.ne ij
  let u := f.trans (swap (f j) b)
  have u1 : u i = a := by simp [u,e,swap_apply_of_ne_of_ne v ab]
  have u2 : u j = b := by simp [u]
  simpa only [u1,u2] using relabel (even_size h) a b i j j i u

omit [CharP K p] in
lemma uniform_M (h : 2 < p) {a b i j : D} (ab : a ≠ b) (ij : i ≠ j) :
    M a b i j = M a b a b := by
  apply mul_left_cancel₀ (show (Nat.factorial (p-1) : ℤ) ≠ 0 by
    exact_mod_cast Nat.factorial_ne_zero (p-1))
  rw [M_value h a b i j ab ij,M_value h a b a b ab ab]

lemma two_slots (h : 2 < p) {a b i j x y : D} (ab : a ≠ b) (ij : i ≠ j) (xy : x ≠ y)
    {B Y : Matrix D D K} (by' : B * Y = 1) :
    let A := (W a b a b b a : K)
    let c := A - 2 * (M a b a b : K)
    2 * placed (grid a b i j (proj B Y x) (proj B Y y)) =
      c - c * (B x i * Y i x + B y j * Y j y) +
      A * (B x j * Y j x + B y i * Y i y) +
      c * (g B Y x y i j - g B Y x y j i) := by
  have q := raw_moment h a b i j ab ij (g B Y x y) (diag _ _ _ _)
    (fun r => B x r * Y r x) (fun t => B y t * Y t y)
    (rows _ _ by' x y xy)
    (fun t => by
      simp only [fun r => sym B Y y x t r]
      rw [rows B Y by' y x xy.symm])
    (by rw [← Matrix.mul_apply,by',one_apply_eq])
  dsimp only at q ⊢
  rw [uniform_W h ab ij,uniform_M h ab ij] at q
  rw [split_W a b i j ab ij]
  exact q

lemma empty_pair (h : 2 < p) {a b i j x y : D} (ab : a ≠ b) (ij : i ≠ j) (xy : x ≠ y)
    {B Y : Matrix D D K} (by' : B * Y = 1)
    (f : placed (grid a b i j (proj B Y x) (proj B Y y)) = 0)
    (g' : placed (grid a b i j (proj B Y y) (proj B Y x)) = 0) :
    (W a b a b b a : K) - 2 * (M a b a b : K) +
    (M a b a b : K) * (B x i * Y i x + B x j * Y j x + B y i * Y i y + B y j * Y j y) = 0 := by
  have u := two_slots h ab ij xy by'
  have v := two_slots h ab ij xy.symm by'
  dsimp only at u v
  rw [f,mul_zero] at u
  rw [g',mul_zero,sym B Y x y,sym B Y x y] at v
  apply mul_left_cancel₀ (odd_ne K h)
  linear_combination -u - v

end PrimeRota.Two
