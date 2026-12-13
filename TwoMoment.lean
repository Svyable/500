module

public import TwoCounts

@[expose] public section

namespace PrimeRota.Two
open Finset Matrix Equiv ThreeMarks
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {K : Type*} [Field K]

def proj (B Y : Matrix I I K) (x : I) : Matrix I I K :=
  of fun r t => Y r x * B x t

def g (B Y : Matrix I I K) (x y : I) := wedge (proj B Y x) (proj B Y y)

variable (B Y : Matrix I I K)

lemma rows (by' : B * Y = 1) (x y : I) (xy : x ≠ y) (r : I) :
    ∑ t, g B Y x y r t = B x r * Y r x := by
  have aux (t : I) : g B Y x y r t =
      B x r * Y r x * (B y t * Y t y) - B x r * Y r y * (B y t * Y t x) := by
    simp only [g,wedge,proj,of_apply]
    ring
  simp only [aux,sum_sub_distrib,← mul_sum,← Matrix.mul_apply,by',one_apply_eq,
    one_apply_ne xy.symm,mul_one,mul_zero,sub_zero]

omit [Fintype I] [DecidableEq I] in
lemma sym (x y r t : I) : g B Y y x t r = g B Y x y r t := by
  unfold g wedge
  ring

omit [Fintype I] [DecidableEq I] in
lemma diag (x y r : I) : g B Y x y r r = 0 := by simp [g,wedge]

def Flat (B Y : Matrix I I K) : Prop := ∀ x i, B x i * Y i x = 1

variable {p : ℕ} [hp : Fact p.Prime]
local notation "D" => Option (ZMod p)

variable [CharP K p]

omit [CharP K p] in
lemma one_mark (h : 2 < p) (a b i j : D) (ab : a ≠ b) (ij : i ≠ j)
    (B Y : Matrix D D K) (by' : B * Y = 1) (x : D) :
    placed (grid a b i j (proj B Y x) 1) =
      (M a b i j : K) * (1 - B x i * Y i x) := by
  rw [split_W a b i j ab ij]
  have E (r t : D) :
      (W a b i j r t : K) * wedge (proj B Y x) 1 r t =
      (W a b i j r t : K) * (B x r * Y r x) := by
    by_cases rt : r = t
    · rw [W_zero _ _ _ _ _ _ ab ij (.inr (.inr rt)),Int.cast_zero,zero_mul,zero_mul]
    simp [wedge,proj,one_apply_ne rt,mul_comm]
  simp only [E,← sum_mul,← Int.cast_sum,row_sum]
  have F (r : D) : (M a b i r : K) * (B x r * Y r x) =
      (M a b i j : K) * (B x r * Y r x) -
      (if r = i then (M a b i j : K) * (B x i * Y i x) else 0) := by
    by_cases ri : r = i
    · subst r
      have z := row_sum a b i j i
      simp only [fun t => W_zero a b i j i t ab ij (.inl rfl),sum_const_zero] at z
      simp [← z]
    rw [M_eq (even_size h) _ _ _ _ _ ij (Ne.symm ri),ite_eq_right ri,sub_zero]
  simp only [F,sum_sub_distrib,← mul_sum,sum_ite_eq',mem_univ,ite_true,← Matrix.mul_apply,
    by',one_apply_eq,mul_sub,mul_one]

lemma moment (h : 2 < p) (a b i j : D) (ab : a ≠ b) (ij : i ≠ j)
    (G : D → D → K) (z : ∀ r, G r r = 0)
    (row : ∀ r, ∑ t, G r t = 1) (col : ∀ t, ∑ r, G r t = 1) :
    let A := (W a b i j j i : K)
    let c := A - 2 * (M a b i j : K)
    2 * (∑ r, ∑ t, (W a b i j r t : K) * G r t) =
      2 * A - c + c * (G i j - G j i) := by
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
      if r = l then v else 0 := by
    by_cases k : r = l <;> simp [k,← mul_sum,row]
  have two (l k r : D) : (∑ t, if r = l then if t = k then c * G r t else 0 else 0) =
      if r = l then c * G r k else 0 := by
    by_cases u : r = l <;> simp [u]
  rw [mul_sum]
  conv_lhs => arg 2; ext r; rw [mul_sum]; arg 2; ext t; rw [e]
  have sz : (Fintype.card D : K) = 1 := by simp [ZMod.card]
  simp only [sum_add_distrib,sum_sub_distrib,hit,two,← mul_sum,row,col,sum_ite_eq',
    mem_univ,ite_true,sum_const,card_univ,nsmul_eq_mul,sz]
  ring


/-- For flat transition matrices the two masks in opposite orders
eliminate the unknown intercalate count. -/
theorem symmetric (h : 2 < p) (a b i j : D) (ab : a ≠ b) (ij : i ≠ j)
    (B Y : Matrix D D K) (by' : B * Y = 1) (flat : Flat B Y)
    (bad : ∀ x y, placed (grid a b i j (proj B Y x) (proj B Y y)) = 0)
    (x y : D) (xy : x ≠ y) :
    g B Y x y i j = g B Y x y j i := by
  let A := (W a b i j j i : K)
  let c := A - 2 * (M a b i j : K)
  have f (r t : D) (ne : r ≠ t) :
      2 * A - c + c * (g B Y r t i j - g B Y r t j i) = 0 := by
    have q := moment h a b i j ab ij (g B Y r t) (diag _ _ _ _)
      (fun l => (rows B Y by' r t ne l).trans (flat r l))
      (fun l => by
        simp only [fun m => sym B Y t r l m]
        rw [rows B Y by' t r ne.symm,flat])
    rw [← q]
    unfold g
    rw [← split_W a b i j ab ij,bad,mul_zero]
  have u := f x y xy
  have v := f y x xy.symm
  rw [sym B Y x y,sym B Y x y] at v
  have two := odd_ne K h
  have nc : c ≠ 0 := by
    intro z
    rw [z,zero_mul,sub_zero,add_zero] at u
    have na := (mul_eq_zero.mp u).resolve_left two
    unfold c at z
    rw [na,zero_sub,neg_eq_zero] at z
    exact M_ne K h a b i j ab ij ((mul_eq_zero.mp z).resolve_left two)
  apply mul_left_cancel₀ (mul_ne_zero two nc)
  grind

end PrimeRota.Two
