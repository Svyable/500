module

public import Score
public import Contraction
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

namespace PrimeRota
open Finset Matrix ThreeMarks Site
variable {p : ℕ} [hp : Fact p.Prime]
local notation "D" => Option (ZMod p)
variable {K : Type*} [Field K] (B W : (Option (ZMod p)) → Sq (Option (ZMod p)) K) (s : Site (Option (ZMod p)))

def proj (a : D → D) (i : D) : Sq D K :=
  of fun x y => W i x (a i) * B i (a i) y

def masked (a : D → D) : Cells D K :=
  s.mark (proj B W a s.a) (proj B W a s.b) (proj B W a s.c)

lemma mask (bw : ∀ i, B i * W i = 1) (a : D → D) (i j r : D) :
    (B i * masked B W s a i j) r = B i r ∨
    (B i * masked B W s a i j) r = 0 := by
  have disj : masked B W s a i j = proj B W a i ∨ masked B W s a i j = 1 := by
    simp only [masked,mark]
    split_ifs <;> subst_vars <;> simp
  rcases disj with h | h <;> rw [h]
  · have e (y : D) : (B i * proj B W a i) r y =
        (B i * W i) r (a i) * B i (a i) y := by
      simp only [proj, Matrix.mul_apply, of_apply, sum_mul, mul_assoc]
    by_cases he : r = a i
    · left
      ext y
      rw [e, bw, he, one_apply_eq, one_mul]
    · right
      ext y
      rw [e, bw, one_apply_ne he, zero_mul]
      rfl
  · simp

def triangle (bw : ∀ i, B i * W i = 1) (wb : ∀ i, W i * B i = 1) : Triangle D K where
  X := B s.a * W s.b
  Y := B s.b * W s.c
  Z := B s.c * W s.a
  A := B s.b * W s.a
  B := B s.c * W s.b
  C := B s.a * W s.c
  xa := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc (W _), wb, one_mul, bw]
  yb := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc (W _), wb, one_mul, bw]
  zc := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc (W _), wb, one_mul, bw]
  ax := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc (W _), wb, one_mul, bw]
  by' := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc (W _), wb, one_mul, bw]
  cz := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc (W _), wb, one_mul, bw]
  yz := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc (W _), wb, one_mul]
  cb := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc (W _), wb, one_mul]
  zx := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc (W _), wb, one_mul]
  ac := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc (W _), wb, one_mul]
  xy := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc (W _), wb, one_mul]
  ba := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc (W _), wb, one_mul]

private lemma pairings (a : D → D) (i j k : D) :
    (B i * W s.a) (a i) (a s.a) * (B j * W s.b) (a j) (a s.b) * (B k * W s.c) (a k) (a s.c)
      = ∑ u : Trip D,
        (B i (a i) u.1 * W s.a u.1 (a s.a)) * (B j (a j) u.2.1 * W s.b u.2.1 (a s.b)) *
        (B k (a k) u.2.2 * W s.c u.2.2 (a s.c)) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, ← mul_sum, ← sum_mul]

variable [CharP K p]

theorem link (h : 2 < p) (bw : ∀ i, B i * W i = 1) (wb : ∀ i, W i * B i = 1)
    (a : D → D) :
    placed (masked B W s a) =
      (d p : K) * (triangle B W s bw wb).score (a s.a) (a s.b) (a s.c) := by
  let F := value (proj B W a s.a) (proj B W a s.b) (proj B W a s.c)
  have e012 : (∑ u : Trip D, F u (u.1,u.2.1,u.2.2)) =
      (B s.a * W s.a) (a s.a) (a s.a) * (B s.b * W s.b) (a s.b) (a s.b) * (B s.c * W s.c) (a s.c) (a s.c) := by
    rw [pairings]
    refine sum_congr rfl fun u _ => ?_
    simp only [F, value, proj, of_apply]
    ring
  have e021 : (∑ u : Trip D, F u (u.1,u.2.2,u.2.1)) =
      (B s.a * W s.a) (a s.a) (a s.a) * (B s.c * W s.b) (a s.c) (a s.b) * (B s.b * W s.c) (a s.b) (a s.c) := by
    rw [pairings]
    refine sum_congr rfl fun u _ => ?_
    simp only [F, value, proj, of_apply]
    ring
  have e102 : (∑ u : Trip D, F u (u.2.1,u.1,u.2.2)) =
      (B s.b * W s.a) (a s.b) (a s.a) * (B s.a * W s.b) (a s.a) (a s.b) * (B s.c * W s.c) (a s.c) (a s.c) := by
    rw [pairings]
    refine sum_congr rfl fun u _ => ?_
    simp only [F, value, proj, of_apply]
    ring
  have e201 : (∑ u : Trip D, F u (u.2.1,u.2.2,u.1)) =
      (B s.c * W s.a) (a s.c) (a s.a) * (B s.a * W s.b) (a s.a) (a s.b) * (B s.b * W s.c) (a s.b) (a s.c) := by
    rw [pairings]
    refine sum_congr rfl fun u _ => ?_
    simp only [F, value, proj, of_apply]
    ring
  have e120 : (∑ u : Trip D, F u (u.2.2,u.1,u.2.1)) =
      (B s.b * W s.a) (a s.b) (a s.a) * (B s.c * W s.b) (a s.c) (a s.b) * (B s.a * W s.c) (a s.a) (a s.c) := by
    rw [pairings]
    refine sum_congr rfl fun u _ => ?_
    simp only [F, value, proj, of_apply]
    ring
  have e210 : (∑ u : Trip D, F u (u.2.2,u.2.1,u.1)) =
      (B s.c * W s.a) (a s.c) (a s.a) * (B s.b * W s.b) (a s.b) (a s.b) * (B s.a * W s.c) (a s.a) (a s.c) := by
    rw [pairings]
    refine sum_congr rfl fun u _ => ?_
    simp only [F, value, proj, of_apply]
    ring
  change s.form (proj B W a s.a) (proj B W a s.b) (proj B W a s.c) = _
  rw [s.contract K h]
  congr 1
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  change (5 : K) * (∑ u : Trip D, F u (u.1,u.2.1,u.2.2)) - _ + _ = _
  rw [e012, e102, e021, e210, e201, e120]
  simp only [Triangle.score, triangle, bw, one_apply_eq]
  ring

theorem nonzero (h : 2 < p) (hB : ∀ i, (B i).det ≠ 0) :
    ∃ a : D → D, placed (masked B (fun i => (B i)⁻¹) s a) ≠ 0 := by
  let W := fun i => (B i)⁻¹
  have bw (i : D) : B i * W i = 1 := mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hB i))
  have wb (i : D) : W i * B i = 1 := nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hB i))
  have size : (Fintype.card D : K) = 1 := by simp [ZMod.card]
  obtain ⟨i,j,k,hn⟩ := (triangle B W s bw wb).score_ne (odd_ne K h) size
  let a : D → D := fun r => if r = s.a then i else if r = s.b then j else k
  refine ⟨a, ?_⟩
  change placed (masked B W s a) ≠ 0
  rw [link B W s h bw wb a]
  exact mul_ne_zero (scalar_ne K h) (by simpa [a,s.ab.symm,s.ac.symm,s.bc.symm] using hn)

def firstThree (p : ℕ) [Fact p.Prime] : Site (Option (ZMod p)) :=
  ⟨none,some 0,some 1,by simp,by simp,by simp⟩

theorem matrix_rota (h : 2 < p) (hB : ∀ i, (B i).det ≠ 0) :
    ∃ σ : Board D, ∀ j, (Matrix.of fun x i => B i (σ i j) x).det ≠ 0 := by
  obtain ⟨a,ha⟩ := nonzero B (firstThree p) h hB
  have bw (i : D) : B i * (B i)⁻¹ = 1 := mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hB i))
  exact extract B _ (mask B _ (firstThree p) bw a) (mul_ne_zero (prod_ne_zero_iff.mpr fun i _ => hB i) ha)

end PrimeRota
