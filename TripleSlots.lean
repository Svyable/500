module

public import TwoSlots

@[expose] public section

namespace PrimeRota.Two
open Finset Matrix Equiv ThreeMarks
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {K : Type*} [Field K]

/- Column expansion as in 476-three-marks/Pair.lean. -/
lemma expandCol (A : Matrix I I K) (l : I) (x : I → K) :
    (A.updateCol l x).det =
      ∑ t, x t * (A.updateCol l ((1 : Matrix I I K) t)).det := by
  have e : x = ∑ t, x t • (1 : Matrix I I K) t := by
    ext i
    simp [Finset.sum_apply, Pi.smul_apply, Matrix.one_apply]
  have g (s : Finset I) : (A.updateCol l (∑ t ∈ s, x t • (1 : Matrix I I K) t)).det =
      ∑ t ∈ s, x t * (A.updateCol l ((1 : Matrix I I K) t)).det := by
    induction s using Finset.induction_on with
    | empty =>
      rw [sum_empty, sum_empty]
      exact det_eq_zero_of_column_eq_zero l (fun i => by simp)
    | @insert i s hi ih =>
      rw [sum_insert hi, sum_insert hi, det_updateCol_add, det_updateCol_smul, ih]
  exact (congrArg (fun y => (A.updateCol l y).det) e).trans (g univ)

lemma laplace (A : Matrix I I K) (i j l : I) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (fix : ∀ k, k ≠ i → k ≠ j → k ≠ l → ∀ t, A t k = (1 : Matrix I I K) t k) :
    A.det = A i i * (A j j * A l l - A l j * A j l) -
      A j i * (A i j * A l l - A l j * A i l) -
      A l i * (A j j * A i l - A i j * A j l) := by
  let D (x : I) := A.updateCol i ((1 : Matrix I I K) x)
  have val (x : I) (r : Perm I) (e : r i = x)
      (f : ∀ k, k ≠ i → k ≠ j → k ≠ l → r k = k) :
      ((Perm.sign r : ℤ) : K) * (D x).det =
        A (r j) j * A (r l) l - A (r l) j * A (r j) l := by
    rw [← det_permute]
    have g (k : I) (kj : k ≠ j) (kl : k ≠ l) (t : I) :
        (D x).submatrix r id t k = (1 : Matrix I I K) t k := by
      change D x (r t) k = _
      by_cases ki : k = i
      · subst k; simp [D,Matrix.one_apply,← e,eq_comm]
      rw [show D x (r t) k = A (r t) k from updateCol_ne ki,fix _ ki kj kl]
      have e' : r t = k ↔ t = k := by simpa only [f k ki kj kl] using (show r t = r k ↔ t = k from r.injective.eq_iff)
      simp [Matrix.one_apply,e']
    rw [det_two _ _ _ jl g]
    simp [D,updateCol_ne,ij.symm,il.symm]
  have a := val i 1 rfl (by intros; rfl)
  have b := val j (swap i j) (swap_apply_left _ _) (fun _ u v _ => swap_apply_of_ne_of_ne u v)
  have c := val l (swap i l) (swap_apply_left _ _) (fun _ u _ v => swap_apply_of_ne_of_ne u v)
  simp [Perm.sign_swap ij,Perm.sign_swap il,swap_apply_of_ne_of_ne il.symm jl.symm,
    swap_apply_of_ne_of_ne ij.symm jl] at a b c
  have z : A.det = ∑ t ∈ ({i,j,l} : Finset I), A t i * (D t).det := by
    have q := expandCol A i (fun t => A t i)
    rw [updateCol_eq_self] at q
    rw [q]
    symm
    apply sum_subset (subset_univ _)
    intro x _ hx
    simp at hx
    have zero : (D x).det = 0 := by
      apply det_zero_of_column_eq hx.1
      intro t
      simp [D,updateCol_ne,hx.1,fix x hx.1 hx.2.1 hx.2.2,Matrix.one_apply,eq_comm]
    rw [zero,mul_zero]
  rw [z,sum_insert (by simp [ij,il]),sum_insert (by simp [jl]),sum_singleton,a,
    neg_eq_iff_eq_neg.mp b,neg_eq_iff_eq_neg.mp c]
  ring

def net (a b i j l : I) (U V Z : Matrix I I K) : Cells I K := fun r k =>
  if r = a then lock 1 k else if r = b then
    if k = i then U else if k = j then V else if k = l then Z else 1
  else 1

def volume (U V Z : Matrix I I K) (x y z : I) : K :=
  U x x * (V y y * Z z z - V z y * Z y z) -
  U y x * (V x y * Z z z - V z y * Z x z) -
  U z x * (V y y * Z x z - V x y * Z y z)

lemma wrong3 (a b i j l : I) (U V Z : Matrix I I K) (q : Board I)
    (x : I) (e : q x a ≠ x) : (dualCol (net a b i j l U V Z) q a).det = 0 := by
  apply det_eq_zero_of_column_eq_zero x
  intro y
  by_cases t : y = x
  · subst y; simp [dualCol,net,lock,Ne.symm e]
  · simp [dualCol,net,lock,t]

omit [Fintype I] in
lemma plain3 (a b i j l : I) (U V Z : Matrix I I K) (q : Board I) (r : I)
    (ha : ∀ x, q x a = x) (rb : r ≠ b) :
    dualCol (net a b i j l U V Z) q r =
    (1 : Matrix I I K).submatrix id (fun k => q k r) := by
  ext t k
  change net a b i j l U V Z r k t (q k r) = (1 : Matrix I I K) t (q k r)
  by_cases ra : r = a
  · subst r
    by_cases u : t = k
    · subst t; rw [ha k]; simp [net,lock]
    · simp [net,lock,ha,u]
  · simp [net,ra,rb]

lemma triple_det (a b i j l : I) (ab : a ≠ b) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (U V Z : Matrix I I K) (L : Latin I) :
    (dualCol (net a b i j l U V Z) L.col b).det =
      ((Perm.sign (L.row b) : ℤ) : K) * volume U V Z (L.row b i) (L.row b j) (L.row b l) := by
  let A := dualCol (net a b i j l U V Z) L.col b
  let R := L.row b
  let D := A.submatrix R id
  have fix (k : I) (ki : k ≠ i) (kj : k ≠ j) (kl : k ≠ l) (t : I) :
      D t k = (1 : Matrix I I K) t k := by
    simp [D,A,R,dualCol,net,ab.symm,ki,kj,kl,← L.agree,Matrix.one_apply]
  have e : D.det = volume U V Z (L.row b i) (L.row b j) (L.row b l) := by
    rw [laplace D i j l ij il jl fix]
    simp [D,A,R,dualCol,net,ab.symm,ij.symm,il.symm,jl.symm,← L.agree,volume]
  have eq : D.submatrix (R⁻¹ : Perm I) id = A := by ext; simp [D]
  change A.det = _
  rw [← eq,det_permute,e,Perm.sign_inv]

theorem expand3 (a b i j l : I) (ab : a ≠ b) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) (U V Z : Matrix I I K) :
    placed (net a b i j l U V Z) =
      ∑ L : Latin I, if L.row a = 1 then
        (L.score : K) * volume U V Z (L.row b i) (L.row b j) (L.row b l) else 0 := by
  rw [exchange]
  symm
  refine Fintype.sum_of_injective Latin.col ?_ _ _ ?_ ?_
  · intro L M h
    apply Latin.byRow
    intro r k
    rw [L.agree,M.agree,h]
  · intro q h
    apply mul_eq_zero_of_right
    by_cases t : ∀ x, q x a = x
    · by_contra nz
      apply h
      apply missing q b
      intro r rb k m e
      change q k r = q m r at e
      by_contra kl
      have z : (dualCol (net a b i j l U V Z) q r).det = 0 := by
        rw [plain3 _ _ _ _ _ _ _ _ _ _ t rb]
        apply det_zero_of_column_eq kl
        intro x
        change (1 : Matrix I I K) x (q k r) = (1 : Matrix I I K) x (q m r)
        rw [e]
      exact nz (prod_eq_zero (mem_univ r) z)
    · obtain ⟨x,hx⟩ := not_forall.mp t
      exact prod_eq_zero (mem_univ a) (wrong3 a b i j l U V Z q x hx)
  · intro L
    by_cases t : L.row a = 1
    · have ha (x : I) : L.col x a = x := by rw [← L.agree,t]; rfl
      have d (r : I) : (dualCol (net a b i j l U V Z) L.col r).det =
          ((Perm.sign (L.row r) : ℤ) : K) *
          (if r = b then volume U V Z (L.row b i) (L.row b j) (L.row b l) else 1) := by
        by_cases e : r = b
        · subst r; rw [ite_eq_left rfl,triple_det _ _ _ _ _ ab ij il jl]
        rw [plain3 _ _ _ _ _ _ _ _ _ _ ha e,ite_eq_right e,mul_one]
        have u : (fun k => L.col k r) = ⇑(L.row r) := funext fun k => (L.agree r k).symm
        rw [u,det_permute',det_one,mul_one]
      simp only [t,ite_true,d,prod_mul_distrib,prod_ite_eq',mem_univ,Latin.score,sg,
        Int.cast_mul,Int.cast_prod,Int.cast_id]
      ring
    · have f : ¬∀ x, L.col x a = x := by
        intro hx
        exact t (Equiv.ext fun x => (L.agree a x).trans (hx x))
      obtain ⟨x,hx⟩ := not_forall.mp f
      rw [ite_eq_right t,prod_eq_zero (mem_univ a) (wrong3 a b i j l U V Z L.col x hx),mul_zero]

end PrimeRota.Two
