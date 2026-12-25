import Mathlib

open scoped BigOperators

namespace TylerReflection

noncomputable section

variable {ι : Type*} [Fintype ι]

abbrev Pair (ι : Type*) := ι × ι
abbrev Quad (ι : Type*) := Pair ι × Pair ι

def tensor (a b : ι → ℝ) : Pair ι → ℝ := fun p => a p.1 * b p.2

def term (x : ι → ℝ) (W : ℝ → ℝ) (P Q : Pair ι → ℝ) (q : Quad ι) : ℝ :=
  W (x q.1.1 + x q.1.2 - (x q.2.1 + x q.2.2)) * P q.1 * Q q.2

noncomputable def pairing (x : ι → ℝ) (W : ℝ → ℝ) (P Q : Pair ι → ℝ) : ℝ :=
  ∑ q : Quad ι, term x W P Q q

def reflectPair (r : ι → ι) (p : Pair ι) : Pair ι := (r p.1, r p.2)

def reflectQuad (r : ι → ι) (hr : Function.Involutive r) : Quad ι ≃ Quad ι where
  toFun q := (reflectPair r q.1, reflectPair r q.2)
  invFun q := (reflectPair r q.1, reflectPair r q.2)
  left_inv q := by rcases q with ⟨⟨a,b⟩,⟨c,d⟩⟩; simp [reflectPair, hr]
  right_inv q := by rcases q with ⟨⟨a,b⟩,⟨c,d⟩⟩; simp [reflectPair, hr]

def swapMid (r : ι → ι) (hr : Function.Involutive r) : Quad ι ≃ Quad ι where
  toFun q := ((q.1.1, r q.2.1), (r q.1.2, q.2.2))
  invFun q := ((q.1.1, r q.2.1), (r q.1.2, q.2.2))
  left_inv q := by rcases q with ⟨⟨a,b⟩,⟨c,d⟩⟩; simp [hr]
  right_inv q := by rcases q with ⟨⟨a,b⟩,⟨c,d⟩⟩; simp [hr]

def transposeLeft : Quad ι ≃ Quad ι where
  toFun q := ((q.1.2, q.1.1), q.2)
  invFun q := ((q.1.2, q.1.1), q.2)
  left_inv q := by rcases q with ⟨⟨a,b⟩,⟨c,d⟩⟩; rfl
  right_inv q := by rcases q with ⟨⟨a,b⟩,⟨c,d⟩⟩; rfl

def transposeRight : Quad ι ≃ Quad ι where
  toFun q := (q.1, (q.2.2, q.2.1))
  invFun q := (q.1, (q.2.2, q.2.1))
  left_inv q := by rcases q with ⟨⟨a,b⟩,⟨c,d⟩⟩; rfl
  right_inv q := by rcases q with ⟨⟨a,b⟩,⟨c,d⟩⟩; rfl

theorem pairing_add_left (x : ι → ℝ) (W : ℝ → ℝ) (P P' Q : Pair ι → ℝ) :
    pairing x W (P + P') Q = pairing x W P Q + pairing x W P' Q := by
  simp [pairing, term, add_mul, mul_add, Finset.sum_add_distrib]

theorem pairing_add_right (x : ι → ℝ) (W : ℝ → ℝ) (P Q Q' : Pair ι → ℝ) :
    pairing x W P (Q + Q') = pairing x W P Q + pairing x W P Q' := by
  simp [pairing, term, mul_add, Finset.sum_add_distrib]

theorem pairing_comm (x : ι → ℝ) (W : ℝ → ℝ) (hW : ∀ t, W (-t) = W t)
    (P Q : Pair ι → ℝ) : pairing x W P Q = pairing x W Q P := by
  calc
    pairing x W P Q = ∑ q : Quad ι, term x W P Q ((Equiv.prodComm _ _) q) :=
      (Equiv.sum_comp (Equiv.prodComm _ _) (term x W P Q)).symm
    _ = _ := by
      unfold pairing
      apply Finset.sum_congr rfl
      intro q _
      change W (x q.2.1 + x q.2.2 - (x q.1.1 + x q.1.2)) * P q.2 * Q q.1 =
        W (x q.1.1 + x q.1.2 - (x q.2.1 + x q.2.2)) * Q q.1 * P q.2
      rw [show x q.2.1 + x q.2.2 - (x q.1.1 + x q.1.2) =
        -(x q.1.1 + x q.1.2 - (x q.2.1 + x q.2.2)) by ring, hW]
      ring

theorem pairing_transpose_left (x : ι → ℝ) (W : ℝ → ℝ) (a b : ι → ℝ)
    (Q : Pair ι → ℝ) : pairing x W (tensor a b) Q = pairing x W (tensor b a) Q := by
  calc
    pairing x W (tensor a b) Q = ∑ q : Quad ι, term x W (tensor a b) Q (transposeLeft q) :=
      (Equiv.sum_comp transposeLeft (term x W (tensor a b) Q)).symm
    _ = _ := by
      unfold pairing
      apply Finset.sum_congr rfl
      intro q _
      change W (x q.1.2 + x q.1.1 - (x q.2.1 + x q.2.2)) * (a q.1.2 * b q.1.1) * Q q.2 =
        W (x q.1.1 + x q.1.2 - (x q.2.1 + x q.2.2)) * (b q.1.1 * a q.1.2) * Q q.2
      rw [add_comm (x q.1.2) (x q.1.1)]
      ring

theorem pairing_transpose_right (x : ι → ℝ) (W : ℝ → ℝ) (hW : ∀ t, W (-t) = W t)
    (P : Pair ι → ℝ) (a b : ι → ℝ) :
    pairing x W P (tensor a b) = pairing x W P (tensor b a) := by
  calc
    pairing x W P (tensor a b) = pairing x W (tensor a b) P := pairing_comm x W hW _ _
    _ = pairing x W (tensor b a) P := pairing_transpose_left x W a b P
    _ = pairing x W P (tensor b a) := pairing_comm x W hW _ _

/-- Parity cancels a weighted pairing, for every even weight. -/
theorem parity_zero (x : ι → ℝ) (W : ℝ → ℝ) (r : ι → ι)
    (hr : Function.Involutive r) (hx : ∀ i, x (r i) = -x i)
    (hW : ∀ t, W (-t) = W t) (P Q : Pair ι → ℝ)
    (hP : ∀ p, P (reflectPair r p) = P p)
    (hQ : ∀ p, Q (reflectPair r p) = -Q p) : pairing x W P Q = 0 := by
  have h : pairing x W P Q = -pairing x W P Q := calc
    pairing x W P Q = ∑ q : Quad ι, term x W P Q (reflectQuad r hr q) :=
      (Equiv.sum_comp (reflectQuad r hr) (term x W P Q)).symm
    _ = _ := by
      unfold pairing
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro q _
      change W (x (r q.1.1) + x (r q.1.2) - (x (r q.2.1) + x (r q.2.2))) *
        P (reflectPair r q.1) * Q (reflectPair r q.2) = -term x W P Q q
      rw [hx, hx, hx, hx, hP, hQ]
      rw [show -x q.1.1 + -x q.1.2 - (-x q.2.1 + -x q.2.2) =
        -(x q.1.1 + x q.1.2 - (x q.2.1 + x q.2.2)) by ring, hW]
      unfold term
      ring
  linarith

/-- The four-index involution. No evenness or positivity of W is required. -/
theorem cross_negative (x : ι → ℝ) (W : ℝ → ℝ) (r : ι → ι)
    (hr : Function.Involutive r) (hx : ∀ i, x (r i) = -x i)
    (e o : ι → ℝ) (he : ∀ i, e (r i) = e i) (ho : ∀ i, o (r i) = -o i) :
    pairing x W (tensor e e) (tensor o o) =
      -pairing x W (tensor e o) (tensor e o) := by
  calc
    pairing x W (tensor e e) (tensor o o) =
        ∑ q : Quad ι, term x W (tensor e e) (tensor o o) (swapMid r hr q) :=
      (Equiv.sum_comp (swapMid r hr) (term x W (tensor e e) (tensor o o))).symm
    _ = _ := by
      unfold pairing
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro q _
      change W (x q.1.1 + x (r q.2.1) - (x (r q.1.2) + x q.2.2)) *
        (e q.1.1 * e (r q.2.1)) * (o (r q.1.2) * o q.2.2) =
          -term x W (tensor e o) (tensor e o) q
      rw [hx, hx, he, ho]
      rw [show x q.1.1 + -x q.2.1 - (-x q.1.2 + x q.2.2) =
        x q.1.1 + x q.1.2 - (x q.2.1 + x q.2.2) by ring]
      unfold term tensor
      ring

noncomputable def energy (x : ι → ℝ) (W : ℝ → ℝ) (f : ι → ℝ) : ℝ :=
  pairing x W (tensor f f) (tensor f f)

/-- Exact split: the symmetric profile, mixed charge, and antisymmetric profile. -/
theorem energy_split (x : ι → ℝ) (W : ℝ → ℝ) (r : ι → ι)
    (hr : Function.Involutive r) (hx : ∀ i, x (r i) = -x i)
    (hW : ∀ t, W (-t) = W t)
    (e o : ι → ℝ) (he : ∀ i, e (r i) = e i) (ho : ∀ i, o (r i) = -o i) :
    energy x W (e + o) = energy x W e +
      2 * pairing x W (tensor e o) (tensor e o) + energy x W o := by
  have hEE : ∀ p, tensor e e (reflectPair r p) = tensor e e p := by
    intro p; simp [tensor, reflectPair, he]
  have hOO : ∀ p, tensor o o (reflectPair r p) = tensor o o p := by
    intro p; simp [tensor, reflectPair, ho]
  have hEO : ∀ p, tensor e o (reflectPair r p) = -tensor e o p := by
    intro p; simp [tensor, reflectPair, he, ho]
  have hEO₁ := parity_zero x W r hr hx hW (tensor e e) (tensor e o) hEE hEO
  have hEO₂ := parity_zero x W r hr hx hW (tensor o o) (tensor e o) hOO hEO
  have hcross := cross_negative x W r hr hx e o he ho
  have hexpand : tensor (e + o) (e + o) =
      tensor e e + tensor e o + tensor o e + tensor o o := by
    ext p; simp [tensor]; ring
  unfold energy
  rw [hexpand]
  simp only [pairing_add_left, pairing_add_right]
  simp only [pairing_transpose_left x W o e, pairing_transpose_right x W hW _ o e]
  rw [pairing_comm x W hW (tensor e o) (tensor e e),
      pairing_comm x W hW (tensor e o) (tensor o o),
      pairing_comm x W hW (tensor o o) (tensor e e)]
  simp only [hEO₁, hEO₂, hcross]
  ring

/-- Finite quadratic cell form, six times the local hat bilinear pairing. -/
def hatCell (a b : ℝ) : ℝ := (a^2 + a*b + b^2)/3
theorem hatCell_nonneg (a b : ℝ) : 0 ≤ hatCell a b := by
  unfold hatCell
  nlinarith [sq_nonneg (a+b), sq_nonneg a, sq_nonneg b]

/-- Finite weighted Cauchy: a nonnegative quadratic with a test vector
    yields the exact moment tariff. This statement is independent of hats. -/
theorem moment_tariff (A B C : ℝ) (hC : 0 < C)
    (h : ∀ t : ℝ, 0 ≤ A - 2*t*B + t^2*C) : B^2 / C ≤ A := by
  have h' := h (B/C)
  have hne : C ≠ 0 := ne_of_gt hC
  have hcalc : A - 2*(B/C)*B + (B/C)^2*C = A - B^2/C := by
    field_simp <;> ring
  rw [hcalc] at h'
  linarith


end
end TylerReflection

#print axioms TylerReflection.cross_negative
#print axioms TylerReflection.parity_zero
#print axioms TylerReflection.energy_split
#print axioms TylerReflection.hatCell_nonneg
#print axioms TylerReflection.moment_tariff
