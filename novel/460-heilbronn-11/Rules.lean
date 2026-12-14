import Rigidity

/-!
Seven narrow vertical strips. Heights are in units of 1/10000 of the
6 by 9 rectangle. A signed determinant test becomes a lower bound on a
positive linear combination of heights or their reflections.
-/
namespace ProofAtlas500.Heilbronn.Seven

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

structure Grid (x : Fin 11 → ℕ) (y : Fin 11 → ℝ) : Prop where
  box : ∀ i, 0 ≤ y i ∧ y i ≤ 90000
  order : ∀ i j, i < j → x i = x j → y i ≤ y j
  det : ∀ i j k, i < j → j < k →
    39975 ≤ |D (x i) (y i) (x j) (y j) (x k) (y k)|

noncomputable def side (s : Bool) (u : ℝ) : ℝ := if s then 90000 - u else u

theorem opp (s : Bool) (u : ℝ) : side (!s) u = 90000 - side s u := by
  cases s <;> simp [side]

def Cap (s : Bool) (u : ℝ) (n : ℕ) : Prop := side s u ≤ n

def Row (a b c t : ℕ) (r s q : Bool) (u v w : ℝ) : Prop :=
  (t : ℝ) ≤ a * side r u + b * side s v + c * side q w

variable {a b c t p m n : ℕ} {r s q : Bool} {u v w : ℝ}

theorem rotate (h : Row a b c t r s q u v w) : Row b c a t s q r v w u := by
  unfold Row at *
  linarith only [h]

theorem cap (l : ℕ) (h : Row a b c t r s q u v w)
    (hv : Cap s v m) (hw : Cap q w n)
    (ha : decide (0 < a) = true)
    (hl : decide (a*90000 + b*m + c*n ≤ t + a*l) = true) :
    Cap (!r) u l := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast of_decide_eq_true ha
  have ht : (a : ℝ)*90000 + b*m + c*n ≤ t + a*(l : ℝ) := by
    exact_mod_cast of_decide_eq_true hl
  unfold Row at h
  unfold Cap at *
  rw [opp]
  apply le_of_mul_le_mul_left _ ha'
  linarith only [h, ht, mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg b),
    mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg c)]

theorem stop (h : Row a b c t r s q u v w)
    (hu : Cap r u p) (hv : Cap s v m) (hw : Cap q w n)
    (hl : decide (a*p + b*m + c*n < t) = true) : False := by
  have ht : (a : ℝ)*p + b*m + c*n < t := by exact_mod_cast of_decide_eq_true hl
  unfold Row at h
  unfold Cap at *
  linarith only [h, ht, mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg a),
    mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg b),
    mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg c)]

variable {x : Fin 11 → ℕ} {y : Fin 11 → ℝ}

theorem Grid.skip (g : Grid x y) (hx : Monotone x)
    (i j k : Fin 11) (h : i < j) (l : j < k) : x i < x k := by
  have u := hx h.le
  have v := hx l.le
  by_contra hn
  have e : x j = x i := by omega
  have f : x k = x i := by omega
  have z := g.det i j k h l
  norm_num [D, e, f] at z

theorem Grid.start (g : Grid x y) (i : Fin 11) (s : Bool) : Cap s (y i) 90000 := by
  obtain ⟨h₁,h₂⟩ := g.box i
  cases s <;> norm_num [Cap, side] <;> linarith

theorem Grid.test (g : Grid x y) (i j k : Fin 11) (a b c t : ℕ)
    (hij : i < j) (hjk : j < k)
    (h₁ : x k = x j + a) (h₂ : x k = x i + b)
    (h₃ : x j = x i + c) (h₄ : t = 39975 + b * 90000) :
    Row a b c t false true false (y i) (y j) (y k) ∨
    Row a b c t true false true (y i) (y j) (y k) := by
  have h := g.det i j k hij hjk
  have e : (x k : ℝ) = (x j : ℝ) + a := by exact_mod_cast h₁
  have f : (x k : ℝ) = (x i : ℝ) + b := by exact_mod_cast h₂
  have d : (x j : ℝ) = (x i : ℝ) + c := by exact_mod_cast h₃
  have l : (b : ℝ) = a + (c : ℝ) := by linarith only [e,f,d]
  subst t
  unfold D at h
  rw [f, d, l] at h
  simp only [Row, side, Bool.false_eq_true, ↓reduceIte]
  push_cast
  rw [l]
  rcases le_abs.mp h with h | h
  · left
    linarith only [h]
  · right
    linarith only [h]

theorem Grid.gap (g : Grid x y) (i j k : Fin 11) (d t : ℕ)
    (hij : i < j) (he : x i = x j)
    (hk : (j < k ∧ x k = x i + d) ∨ (k < i ∧ x i = x k + d))
    (ht : t = 39975 + d * 90000) :
    Row d d 0 t true false false (y i) (y j) (y i) := by
  have ho := g.order i j hij he
  have e : (x i : ℝ) = x j := by exact_mod_cast he
  have h : 39975 ≤ |(d : ℝ)*(y j-y i)| := by
    rcases hk with ⟨hjk, hd⟩ | ⟨hki, hd⟩
    · have h := g.det i j k hij hjk
      have f : (x k : ℝ) = (x i : ℝ) + d := by exact_mod_cast hd
      rw [show D (x i) (y i) (x j) (y j) (x k) (y k) = -((d : ℝ)*(y j-y i)) by
        unfold D; rw [f, e]; ring, abs_neg] at h
      exact h
    · have h := g.det k i j hki hij
      have f : (x i : ℝ) = (x k : ℝ) + d := by exact_mod_cast hd
      rw [show D (x k) (y k) (x i) (y i) (x j) (y j) = (d : ℝ)*(y j-y i) by
        unfold D; rw [← e, f]; ring] at h
      exact h
  rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg d) (sub_nonneg.mpr ho))] at h
  subst t
  norm_num [Row, side]
  linarith only [h]

theorem closeHeight (z : ℕ) (h : Cap false u p) (k : Cap true u m)
    (hp : decide (p ≤ z+1000) = true) (hm : decide (m+z ≤ 91000) = true) :
    |u - (z : ℝ)| ≤ 1000 := by
  have e : (p : ℝ) ≤ (z : ℝ)+1000 := by exact_mod_cast of_decide_eq_true hp
  have f : (m : ℝ)+(z : ℝ) ≤ 91000 := by exact_mod_cast of_decide_eq_true hm
  simp [Cap, side] at h k
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end ProofAtlas500.Heilbronn.Seven
