import Parity

namespace LastPair
open Matrix Equiv Finset
variable {I : Type} [Fintype I] [DecidableEq I]
variable {R S : Type*} [CommRing R] [CommRing S]

/-- C j stores the already fixed vectors in the output column j.
The two vacant positions a and b can contain arbitrary placeholders. -/
def forms (C : I → Mat I R) (a b : I) : I → Mat I R :=
  fun j => of fun r t =>
    (((C j).updateCol a ((1 : Mat I R) r)).updateCol b ((1 : Mat I R) t)).det

lemma expandCol (A : Mat I R) (l : I) (x : I → R) :
    (A.updateCol l x).det =
      ∑ t, x t * (A.updateCol l ((1 : Mat I R) t)).det := by
  have e : x = ∑ t, x t • (1 : Mat I R) t := by
    ext i
    simp [Finset.sum_apply, Pi.smul_apply, Matrix.one_apply]
  have g (s : Finset I) : (A.updateCol l (∑ t ∈ s, x t • (1 : Mat I R) t)).det =
      ∑ t ∈ s, x t * (A.updateCol l ((1 : Mat I R) t)).det := by
    induction s using Finset.induction_on with
    | empty =>
      rw [sum_empty, sum_empty]
      exact det_eq_zero_of_column_eq_zero l (fun i => by simp)
    | @insert i s hi ih =>
      rw [sum_insert hi, sum_insert hi, det_updateCol_add, det_updateCol_smul, ih]
  exact (congrArg (fun y => (A.updateCol l y).det) e).trans (g univ)

lemma bilinear (C : I → Mat I R) (a b : I) (ne : a ≠ b) (j : I) (x y : I → R) :
    ∑ t, diag (forms C a b) x t j * y t =
      (((C j).updateCol a x).updateCol b y).det := by
  rw [expandCol _ b]
  refine sum_congr rfl fun t _ => ?_
  rw [mul_comm, updateCol_comm _ ne, expandCol _ a]
  simp only [diag, of_apply, forms, updateCol_comm _ ne]

lemma alt_forms (C : I → Mat I R) (a b : I) (ne : a ≠ b) : Alt (forms C a b) := by
  intro j x
  rw [bilinear _ _ _ ne]
  exact det_zero_of_column_eq ne fun i => by simp [ne]

lemma map_forms (f : R →+* S) (C : I → Mat I R) (a b j : I) :
    f.mapMatrix (forms C a b j) = forms (fun j => f.mapMatrix (C j)) a b j := by
  ext r t
  simp only [forms, RingHom.mapMatrix_apply, map_apply, of_apply, RingHom.map_det]
  congr 1
  ext i l
  simp [updateCol_apply, Matrix.one_apply, apply_ite f]

lemma map_half (f : R →+* S) (W : I → Mat I R) (X : Mat I R) :
    f (half W X) = half (fun j => f.mapMatrix (W j)) (f.mapMatrix X) := by
  simp only [half, map_sum, apply_ite f, map_zero, RingHom.map_det]
  refine sum_congr rfl fun p _ => ?_
  have e : f.mapMatrix (normals W X p) =
      normals (fun j => f.mapMatrix (W j)) (f.mapMatrix X) p := by
    ext i j
    simp only [normals, RingHom.mapMatrix_apply, Matrix.map_apply, of_apply,
      Matrix.mul_apply, map_sum, map_mul]
  rw [e]

/-- Cancel the two over a torsion-free polynomial ring, before specialization. -/
theorem half_change (C : I → Mat I R) (a b : I) (ne : a ≠ b) (X : Mat I R) :
    half (forms C a b) X = X.det * half (forms C a b) 1 := by
  let : Nonempty I := ⟨a⟩
  let T := MvPolynomial (Option I × I × I) ℤ
  let U : Option I → Mat I T := fun j => Matrix.of fun i l => MvPolynomial.X (j,i,l)
  let P := fun j => U (some j)
  let Y := U none
  have e : half (forms P a b) Y = Y.det * half (forms P a b) 1 := by
    have nt : (2:T) ≠ 0 := by
      have z := (MvPolynomial.C_injective (σ := Option I × I × I) (R := ℤ)).ne (by decide : (2:ℤ) ≠ 0)
      simpa using z
    apply mul_left_cancel₀ nt
    rw [twice _ (alt_forms _ _ _ ne), full_change, mul_left_comm (2:T),
        twice _ (alt_forms _ _ _ ne)]
  let f : T →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) fun
    | (none,i,l) => X i l
    | (some j,i,l) => C j i l
  have fx : f.mapMatrix Y = X := by
    ext i l
    exact MvPolynomial.eval₂Hom_X' _ _ (none,i,l)
  have fp : (fun j => f.mapMatrix (P j)) = C := by
    funext j
    ext i l
    exact MvPolynomial.eval₂Hom_X' _ _ (some j,i,l)
  simpa only [map_half, map_mul, RingHom.map_det, map_forms, map_one, fx, fp] using congrArg f e

variable {K : Type*} [Field K]

/-- A nonzero half sum lets the penultimate basis be placed irrevocably,
before the last basis is disclosed. -/
theorem complete (C : I → Mat I K) (a b : I) (ne : a ≠ b)
    (good : half (forms C a b) 1 ≠ 0) (X : Mat I K) (hx : X.det ≠ 0) :
    ∃ p : Perm I, Perm.sign p = 1 ∧ ∀ Y : Mat I K, Y.det ≠ 0 → ∃ q : Perm I,
      ∀ j, (((C j).updateCol a (X (p j))).updateCol b (Y (q j))).det ≠ 0 := by
  have h : half (forms C a b) X ≠ 0 := by rw [half_change C a b ne]; exact mul_ne_zero hx good
  obtain ⟨p,_,hp⟩ := exists_ne_zero_of_sum_ne_zero h
  split at hp
  · next ep =>
    refine ⟨p, ep, fun Y hy => ?_⟩
    have nz : (Y * normals (forms C a b) X p).det ≠ 0 := by
      rw [det_mul]
      exact mul_ne_zero hy hp
    rw [det_apply'] at nz
    obtain ⟨q,_,hq⟩ := exists_ne_zero_of_sum_ne_zero nz
    refine ⟨q,fun j => ?_⟩
    have hj := prod_ne_zero_iff.mp (right_ne_zero_of_mul hq) j (mem_univ j)
    rw [← bilinear C a b ne]
    rw [Matrix.mul_apply] at hj
    simp only [normals, of_apply, Matrix.mul_apply, mul_comm (Y _ _)] at hj
    exact hj
  · exact (hp rfl).elim

end LastPair
#print axioms LastPair.half_change
#print axioms LastPair.complete
