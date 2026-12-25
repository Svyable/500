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
  left_inv q := by rcases q with ⟨⟨a,b⟩,⟨c,d⟩⟩; simp [reflectPair, hr a, hr b, hr c, hr d]
  right_inv q := by rcases q with ⟨⟨a,b⟩,⟨c,d⟩⟩; simp [reflectPair, hr a, hr b, hr c, hr d]

def swapMid (r : ι → ι) (hr : Function.Involutive r) : Quad ι ≃ Quad ι where
  toFun q := ((q.1.1, r q.2.1), (r q.1.2, q.2.2))
  invFun q := ((q.1.1, r q.2.1), (r q.1.2, q.2.2))
  left_inv q := by rcases q with ⟨⟨a,b⟩,⟨c,d⟩⟩; simp [hr b, hr c]
  right_inv q := by rcases q with ⟨⟨a,b⟩,⟨c,d⟩⟩; simp [hr b, hr c]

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
    ext p; simp [tensor] <;> ring
  unfold energy
  rw [hexpand]
  simp only [pairing_add_left, pairing_add_right]
  simp only [pairing_transpose_left x W o e, pairing_transpose_right x W hW _ o e]
  rw [pairing_comm x W hW (tensor e o) (tensor e e),
      pairing_comm x W hW (tensor e o) (tensor o o),
      pairing_comm x W hW (tensor o o) (tensor e e)]
  simp only [hEO₁, hEO₂, hcross]
  ring

/-- Intrinsic reflection decomposition removes the symmetry hypotheses
    from the energy split. -/
def evenProfile (r : ι → ι) (f : ι → ℝ) : ι → ℝ := fun i => (f i + f (r i))/2
def oddProfile (r : ι → ι) (f : ι → ℝ) : ι → ℝ := fun i => (f i - f (r i))/2

theorem profile_split (x : ι → ℝ) (W : ℝ → ℝ) (r : ι → ι)
    (hr : Function.Involutive r) (hx : ∀ i, x (r i) = -x i)
    (hW : ∀ t, W (-t) = W t) (f : ι → ℝ) :
    energy x W f = energy x W (evenProfile r f) +
      2 * pairing x W (tensor (evenProfile r f) (oddProfile r f))
        (tensor (evenProfile r f) (oddProfile r f)) + energy x W (oddProfile r f) := by
  have he : ∀ i, evenProfile r f (r i) = evenProfile r f i := by
    intro i; simp [evenProfile, hr i]
    ring
  have ho : ∀ i, oddProfile r f (r i) = -oddProfile r f i := by
    intro i; simp [oddProfile, hr i]
    ring
  have hsum : evenProfile r f + oddProfile r f = f := by
    ext i; simp [evenProfile, oddProfile] <;> ring
  have h := energy_split x W r hr hx hW (evenProfile r f) (oddProfile r f) he ho
  rw [hsum] at h
  exact h

/-- Centered coordinate on Fin L; differences are ordinary integer-grid
    differences. Expressing the center by the reflected coordinate
    makes its exact parity definitionally transparent. -/
def latticeCenter {L : ℕ} (i : Fin L) : ℝ := ((i.val : ℝ) - (i.rev.val : ℝ))/2

theorem latticeCenter_rev {L : ℕ} (i : Fin L) : latticeCenter i.rev = -latticeCenter i := by
  simp [latticeCenter] <;> ring

def pointWeight (t : ℝ) : ℝ := if t=0 then 1 else 0
def hatWeight (t : ℝ) : ℝ := if t=0 then 2/3 else if |t|=1 then 1/6 else 0

theorem pointWeight_even (t : ℝ) : pointWeight (-t) = pointWeight t := by simp [pointWeight]
theorem hatWeight_even (t : ℝ) : hatWeight (-t) = hatWeight t := by simp [hatWeight]

theorem lattice_hat_split (L : ℕ) (f : Fin L → ℝ) :
    energy latticeCenter hatWeight f = energy latticeCenter hatWeight (evenProfile Fin.rev f) +
      2 * pairing latticeCenter hatWeight (tensor (evenProfile Fin.rev f) (oddProfile Fin.rev f))
        (tensor (evenProfile Fin.rev f) (oddProfile Fin.rev f)) +
      energy latticeCenter hatWeight (oddProfile Fin.rev f) :=
  profile_split latticeCenter hatWeight Fin.rev (fun i => Fin.rev_rev i)
    latticeCenter_rev hatWeight_even f

theorem lattice_point_split (L : ℕ) (f : Fin L → ℝ) :
    energy latticeCenter pointWeight f = energy latticeCenter pointWeight (evenProfile Fin.rev f) +
      2 * pairing latticeCenter pointWeight (tensor (evenProfile Fin.rev f) (oddProfile Fin.rev f))
        (tensor (evenProfile Fin.rev f) (oddProfile Fin.rev f)) +
      energy latticeCenter pointWeight (oddProfile Fin.rev f) :=
  profile_split latticeCenter pointWeight Fin.rev (fun i => Fin.rev_rev i)
    latticeCenter_rev pointWeight_even f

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
    field_simp
    ring
  rw [hcalc] at h'
  linarith

/-- Bilinear local hat pairing, the polarization of the positive cell form. -/
def hatCellPair (a b c d : ℝ) : ℝ := (2*a*c + a*d + b*c + 2*b*d)/6

theorem hatCell_sub (a b c d t : ℝ) :
    hatCell (a-t*c) (b-t*d) =
      hatCell a b - 2*t*hatCellPair a b c d + t^2*hatCell c d := by
  unfold hatCell hatCellPair
  ring

noncomputable def hatNorm {κ : Type*} [Fintype κ] (g : κ → ℝ × ℝ) : ℝ :=
  ∑ i, hatCell (g i).1 (g i).2

noncomputable def hatPair {κ : Type*} [Fintype κ] (g q : κ → ℝ × ℝ) : ℝ :=
  ∑ i, hatCellPair (g i).1 (g i).2 (q i).1 (q i).2

/-- Exact finite weighted Cauchy for any list of cells (even unconnected cells). -/
theorem hat_moment_tariff {κ : Type*} [Fintype κ] (g q : κ → ℝ × ℝ)
    (hq : 0 < hatNorm q) : (hatPair g q)^2 / hatNorm q ≤ hatNorm g := by
  apply moment_tariff _ _ _ hq
  intro t
  have h : 0 ≤ ∑ i : κ, hatCell ((g i).1-t*(q i).1) ((g i).2-t*(q i).2) :=
    Finset.sum_nonneg fun i _ => hatCell_nonneg _ _
  simp only [hatCell_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  exact h

/-- Scale-free consequence for a grid of length L; the two test-vector
    evaluations are explicit finite adapter obligations. -/
theorem normalized_centroid_tariff {κ : Type*} [Fintype κ] (g q : κ → ℝ × ℝ)
    (L μ : ℝ) (hL : 0 < L) (hB : hatPair g q = μ)
    (hC : hatNorm q = 2*L^3/3) : 3*(μ/L)^2 ≤ 2*L*hatNorm g := by
  have hq : 0 < hatNorm q := by rw [hC]; positivity
  have h := hat_moment_tariff g q hq
  rw [hB, hC] at h
  have hc : 0 < 2*L^3/3 := by positivity
  -- Rearrange the same positive scale without discarding terms.
  have hmul : μ^2 ≤ hatNorm g * (2*L^3/3) := (div_le_iff₀ hc).mp h
  have hscale : 3*μ^2 ≤ 2*L*hatNorm g * L^2 := by nlinarith [hmul]
  have hsq : (μ/L)^2 = μ^2/L^2 := by ring
  rw [hsq, ← mul_div_assoc]
  exact (div_le_iff₀ (show 0 < L^2 by positivity)).mpr hscale

end
end TylerReflection

#print axioms TylerReflection.cross_negative
#print axioms TylerReflection.parity_zero
#print axioms TylerReflection.energy_split
#print axioms TylerReflection.hatCell_nonneg
#print axioms TylerReflection.moment_tariff
#print axioms TylerReflection.hat_moment_tariff
#print axioms TylerReflection.normalized_centroid_tariff
#print axioms TylerReflection.lattice_hat_split
#print axioms TylerReflection.lattice_point_split
