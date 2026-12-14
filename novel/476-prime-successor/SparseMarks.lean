import LocalMarks

namespace PrimeRota.Two
open Finset Matrix Equiv ThreeMarks
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime]
local notation "D" => Option (ZMod p)
variable {K : Type*} [Field K] [CharP K p]
variable {a b : D} {B Y : Matrix D D K}

omit [CharP K p] in
lemma miss_grid (ab : a ≠ b) (nb : B.det ≠ 0) (inv : B * Y = 1)
    {x i : D} (e : Absent a b B x i) (j : D) (V : Matrix D D K) (v : FilterRow B V) :
    placed (grid a b i j (proj B Y x) V) = 0 := by
  by_contra nz
  obtain ⟨r,er,ne⟩ := keepFirst a b i j ab B _ V nb (filter_proj _ _ inv x) v nz
  exact ne (e r (selected_row _ _ inv nb _ _ er))

omit [CharP K p] in
lemma miss_one (h : 2 < p) (ab : a ≠ b) (nb : B.det ≠ 0) (inv : B * Y = 1)
    {x i j : D} (ij : i ≠ j) (e : Absent a b B x i) :
    (M a b i j : K) * (1 - B x i * Y i x) = 0 := by
  rw [← one_mark h a b i j ab ij B Y inv x]
  exact miss_grid ab nb inv e j 1 (fun r => .inl (by rw [mul_one]))

lemma first_eq (h : 2 < p) (ab : a ≠ b) (nb : B.det ≠ 0) (inv : B * Y = 1)
    {x i j : D} (ij : i ≠ j) (e : Absent a b B x i) : B x i * Y i x = 1 := by
  have t := (mul_eq_zero.mp (miss_one h ab nb inv ij e)).resolve_left (M_ne K h a b i j ab ij)
  exact (sub_eq_zero.mp (by simpa [mul_sub] using t : 1 - B x i * Y i x = 0)).symm

lemma miss_order (h : 2 < p) (ab : a ≠ b) (nb : B.det ≠ 0) (inv : B * Y = 1)
    {x y i j : D} (xy : x ≠ y) (ij : i ≠ j) (e : Absent a b B x i) :
    let A := (W a b i j j i : K)
    let c := A - 2 * (M a b i j : K)
    c - c * (B x i * Y i x + B y j * Y j y) +
      A * (B x j * Y j x + B y i * Y i y) +
      c * (g B Y x y i j - g B Y x y j i) = 0 := by
  have t := generalMoment h a b i j ab ij (g B Y x y) (diag _ _ _ _)
    (fun r => B x r * Y r x) (fun r => B y r * Y r y) (rows _ _ inv x y xy)
    (fun l => by simp only [fun r => sym B Y y x l r]; exact rows _ _ inv y x xy.symm l)
    (by rw [← Matrix.mul_apply,inv,one_apply_eq])
  dsimp only at t ⊢
  rw [← t]
  unfold g
  rw [← split_W a b i j ab ij,miss_grid ab nb inv e j _ (filter_proj _ _ inv y),mul_zero]

lemma miss_pair (h : 2 < p) (ab : a ≠ b) (nb : B.det ≠ 0) (inv : B * Y = 1)
    {x y i j : D} (xy : x ≠ y) (ij : i ≠ j)
    (e : Absent a b B x i) (f : Absent a b B x j) :
    (W a b i j j i : K) + (M a b i j : K) * (B y i * Y i y + B y j * Y j y) = 0 := by
  have u := miss_order h ab nb inv xy ij e
  have v := miss_order h ab nb inv xy ij.symm f
  have w : W a b j i i j = W a b i j j i := by
    simpa using relabel (even_size h) a b j i i j (swap i j)
  have m : M a b j i = M a b i j := by
    rw [← row_sum a b j i i,← row_sum a b i j j]
    exact Fintype.sum_equiv (swap i j) _ _ (fun t => by
      simpa using relabel (even_size h) a b j i i t (swap i j))
  dsimp only at u v
  rw [w,m] at v
  rw [first_eq h ab nb inv ij e,first_eq h ab nb inv ij.symm f] at u v
  apply mul_left_cancel₀ (odd_ne K h)
  rw [mul_zero]
  grind


lemma equal_missing (h : 2 < p) (ab : a ≠ b) (nb : B.det ≠ 0) (inv : B * Y = 1)
    {x y i j k : D} (xy : x ≠ y) (ij : i ≠ j) (ik : i ≠ k)
    (e : Absent a b B x i) (f : Absent a b B x j) (u : Absent a b B x k) :
    B y j * Y j y = B y k * Y k y := by
  have v := miss_pair h ab nb inv xy ij e f
  have w := miss_pair h ab nb inv xy ik e u
  have t : W a b i j j i = W a b i k k i := by
    simpa [swap_apply_of_ne_of_ne ij ik] using relabel (even_size h) a b i j j i (swap j k)
  rw [← t,M_eq (even_size h) a b i j k ij ik] at w
  have r := add_left_cancel (v.trans w.symm)
  exact add_left_cancel (mul_left_cancel₀ (M_ne K h a b i j ab ij) r)

lemma sparse_flat (h : 2 < p) (ab : a ≠ b) (nb : B.det ≠ 0) (inv : B * Y = 1)
    (two : ∀ i, ∃ x z, x ≠ z ∧ Absent a b B x i ∧ Absent a b B z i)
    (three : ∀ x i, ∃ j k, j ≠ i ∧ k ≠ i ∧ k ≠ j ∧ Absent a b B x j ∧ Absent a b B x k) :
    Flat B Y := by
  intro y i
  obtain ⟨x,z,xz,e,d⟩ := two i
  obtain ⟨j,k,ji,ki,kj,f,u⟩ := three x i
  by_cases xy : x = y
  · subst y; exact first_eq h ab nb inv ji.symm e
  have v := miss_pair h ab nb inv xy ji.symm e f
  have w := miss_pair h ab nb inv xz ji.symm e f
  have r := mul_left_cancel₀ (M_ne K h a b i j ab ji.symm) (add_left_cancel (v.trans w.symm))
  rw [← equal_missing h ab nb inv xy ki kj u e f,
    ← equal_missing h ab nb inv xz ki kj u e f,first_eq h ab nb inv ji.symm d,
    ← two_mul,← two_mul] at r
  exact mul_left_cancel₀ (odd_ne K h) r

lemma count_swap (h : 2 < p) (ab : a ≠ b) (nb : B.det ≠ 0) (inv : B * Y = 1)
    (flat : Flat B Y) {x y i j k : D} (xy : x ≠ y) (ij : i ≠ j) (ik : i ≠ k)
    (e : Absent a b B x i) (u : Absent a b B x k) :
    (W a b i j j i : K) = -2 * (M a b i j : K) := by
  have w := miss_pair h ab nb inv xy ik e u
  have t : W a b i k k i = W a b i j j i := by
    simpa [swap_apply_of_ne_of_ne ik ij] using relabel (even_size h) a b i k k i (swap k j)
  rw [t,M_eq (even_size h) a b i j k ij ik,flat,flat] at w
  grind

lemma sparse_sign (h : 2 < p) (ab : a ≠ b) (nb : B.det ≠ 0) (inv : B * Y = 1)
    (flat : Flat B Y) (abs : ∀ x, ∃ i k, i ≠ k ∧ Absent a b B x i ∧ Absent a b B x k)
    (x y r t : D) : ratio B Y x y r t = 1 ∨ ratio B Y x y r t = -1 := by
  by_cases xy : x = y
  · subst y; left; rw [ratio,flat,flat,one_mul]
  obtain ⟨i,k,ik,e,u⟩ := abs x
  have atI (j : D) : ratio B Y x y i j = 1 ∨ ratio B Y x y i j = -1 := by
    by_cases ij : i = j
    · subst j; left; exact unit_ratio _ _ flat x y i
    have v := miss_order h ab nb inv xy ij e
    dsimp only at v
    rw [count_swap h ab nb inv flat xy ij ik e u,flat,flat,flat,flat] at v
    apply ratio_sign _ _ flat
    have nz := mul_ne_zero (odd_ne K h) (mul_ne_zero (odd_ne K h) (M_ne K h a b i j ab ij))
    apply mul_left_cancel₀ nz
    grind
  have rev : ratio B Y x y r i = 1 ∨ ratio B Y x y r i = -1 := by
    have w := atI r
    have eq : ratio B Y x y r i * ratio B Y x y i r = 1 := by
      unfold ratio
      calc
        _ = (B x i * Y i x)*(B y i * Y i y)*(B x r * Y r x)*(B y r * Y r y) := by ring
        _ = _ := by rw [flat,flat,flat,flat]; simp
    rcases w with w|w <;> rw [w] at eq <;> grind
  have mul : ratio B Y x y r t = ratio B Y x y r i * ratio B Y x y i t := by
    unfold ratio
    calc
      _ = (B x i * Y i x)*(B y i * Y i y)*((B x r * Y r y)*(B y t * Y t x)) := by
        rw [flat,flat,one_mul,one_mul]
      _ = _ := by ring
  rw [mul]
  rcases rev with w|w <;> rcases atI t with v|v <;> simp [w,v]

end PrimeRota.Two
