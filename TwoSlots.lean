module

public import Latin
public import Freeze

@[expose] public section

namespace PrimeRota.Two
open Finset Matrix Equiv ThreeMarks
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {K : Type*} [Field K]

lemma det_two (A : Matrix I I K) (i j : I) (ij : i ≠ j)
    (fix : ∀ k, k ≠ i → k ≠ j → ∀ t, A t k = (1 : Matrix I I K) t k) :
    A.det = A i i * A j j - A j i * A i j := by
  let f (r : Perm I) := ((Perm.sign r : ℤ) : K) * ∏ k, A (r k) k
  have supp (r : Perm I) (ne : f r ≠ 0) : r ∈ ({1,swap i j} : Finset (Perm I)) := by
    have h (k : I) (ki : k ≠ i) (kj : k ≠ j) : r k = k := by
      by_contra nk
      have q : A (r k) k = 0 := by rw [fix k ki kj, one_apply_ne nk]
      exact ne (by unfold f; rw [prod_eq_zero (f := fun l => A (r l) l) (mem_univ k) q,mul_zero])
    have u (x : I) (hx : x = i ∨ x = j) : r x = i ∨ r x = j := by
      by_contra! e
      have := r.injective (h _ e.1 e.2)
      grind
    have a := u i (.inl rfl)
    have b := u j (.inr rfl)
    have c := r.injective.ne ij
    simp only [mem_insert,mem_singleton]
    rcases a with a|a
    · left
      exact Equiv.ext fun k => by
        simp only [Perm.one_apply]
        by_cases p : k = i <;> by_cases t : k = j <;> grind
    · right
      exact Equiv.ext fun k => by rw [swap_apply_def]; grind
  have val (r : Perm I) (h : ∀ k, k ≠ i → k ≠ j → r k = k) :
      f r = ((Perm.sign r : ℤ) : K) * (A (r i) i * A (r j) j) := by
    unfold f
    rw [← mul_prod_erase _ _ (mem_univ i),prod_eq_single_of_mem j
      (mem_erase.mpr ⟨ij.symm,mem_univ _⟩)]
    intro k hk kj
    have ki := (mem_erase.mp hk).1
    rw [fix k ki kj,h k ki kj,one_apply_eq]
  have sw : (1 : Perm I) ≠ swap i j := fun q =>
    ij (by simpa using DFunLike.congr_fun q i)
  rw [det_apply',← sum_subset (f := f) (subset_univ {1,swap i j})
    (fun r _ hr => not_not.mp (mt (supp r) hr)),sum_insert (by simp [sw]),sum_singleton,
    val 1 (by intros; rfl), val (swap i j) (fun _ a b => swap_apply_of_ne_of_ne a b)]
  simp [Perm.sign_swap ij,sub_eq_add_neg]

/-- Row a is locked to the standard basis in order. Row b has two marked positions. -/
def grid (a b i j : I) (U V : Matrix I I K) : Cells I K := fun r k =>
  if r = a then lock 1 k else if r = b then
    if k = i then U else if k = j then V else 1
  else 1

def wedge (U V : Matrix I I K) (x y : I) : K :=
  U x x * V y y - U y x * V x y

lemma missing (q : Board I) (b : I)
    (h : ∀ r, r ≠ b → Function.Injective (fun k => q k r)) :
    q ∈ Set.range (Latin.col : Latin I → Board I) := by
  have all (r : I) : Function.Bijective (fun k => q k r) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_,rfl⟩
    by_cases e : r = b
    · subst r
      intro i j t
      have ex (x : I) : ∃ k, q k x = q i b ∧ (x = b → k = i) := by
        by_cases s : x = b
        · subst x; exact ⟨i,rfl,fun _ => rfl⟩
        obtain ⟨k,hk⟩ := (Finite.injective_iff_surjective.mp (h x s)) (q i b)
        exact ⟨k,hk,fun ne => (s ne).elim⟩
      choose f hf sf using ex
      have inj : Function.Injective f := by
        intro x y e
        exact (q (f y)).injective (by rw [hf y,← e,hf])
      obtain ⟨x,hx⟩ := (Finite.injective_iff_surjective.mp inj) j
      change q i b = q j b at t
      have bx := (q j).injective (show q j x = q j b by rw [← t,← hx,hf])
      exact (sf x bx).symm.trans hx
    · exact h r e
  exact ⟨⟨fun r => Equiv.ofBijective _ (all r),q,by intros; rfl⟩,rfl⟩


lemma wrong (a b i j : I) (U V : Matrix I I K) (q : Board I)
    (x : I) (e : q x a ≠ x) : (dualCol (grid a b i j U V) q a).det = 0 := by
  apply det_eq_zero_of_column_eq_zero x
  intro y
  by_cases t : y = x
  · subst y; simp [dualCol,grid,lock,Ne.symm e]
  · simp [dualCol,grid,lock,t]

omit [Fintype I] in
lemma plain_row (a b i j : I) (U V : Matrix I I K) (q : Board I) (r : I)
    (ha : ∀ x, q x a = x) (rb : r ≠ b) :
    dualCol (grid a b i j U V) q r =
    (1 : Matrix I I K).submatrix id (fun k => q k r) := by
  ext t k
  change grid a b i j U V r k t (q k r) = (1 : Matrix I I K) t (q k r)
  by_cases ra : r = a
  · subst r
    by_cases u : t = k
    · subst t; rw [ha k]; simp [grid,lock]
    · simp [grid,lock,ha,u]
  · simp [grid,ra,rb]

lemma double_det (a b i j : I) (ab : a ≠ b) (ij : i ≠ j)
    (U V : Matrix I I K) (L : Latin I) :
    (dualCol (grid a b i j U V) L.col b).det =
      ((Perm.sign (L.row b) : ℤ) : K) * wedge U V (L.row b i) (L.row b j) := by
  let A := dualCol (grid a b i j U V) L.col b
  let R := L.row b
  let D := A.submatrix R id
  have fix (k : I) (ki : k ≠ i) (kj : k ≠ j) (t : I) :
      D t k = (1 : Matrix I I K) t k := by
    simp [D,A,R,dualCol,grid,ab.symm,ki,kj,← L.agree,Matrix.one_apply]
  have e : D.det = wedge U V (L.row b i) (L.row b j) := by
    rw [det_two D i j ij fix]
    simp [D,A,R,dualCol,grid,ab.symm,ij.symm,← L.agree,wedge]
  have eq : D.submatrix (R⁻¹ : Perm I) id = A := by ext; simp [D]
  change A.det = _
  rw [← eq,det_permute,e,Perm.sign_inv]

theorem expand (a b i j : I) (ab : a ≠ b) (ij : i ≠ j) (U V : Matrix I I K) :
    placed (grid a b i j U V) =
      ∑ L : Latin I, if L.row a = 1 then
        (L.score : K) * wedge U V (L.row b i) (L.row b j) else 0 := by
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
      intro r rb k l e
      change q k r = q l r at e
      by_contra kl
      have z : (dualCol (grid a b i j U V) q r).det = 0 := by
        rw [plain_row _ _ _ _ _ _ _ _ t rb]
        apply det_zero_of_column_eq kl
        intro x
        change (1 : Matrix I I K) x (q k r) = (1 : Matrix I I K) x (q l r)
        rw [e]
      exact nz (prod_eq_zero (mem_univ r) z)
    · obtain ⟨x,hx⟩ := not_forall.mp t
      exact prod_eq_zero (mem_univ a) (wrong a b i j U V q x hx)
  · intro L
    by_cases t : L.row a = 1
    · have ha (x : I) : L.col x a = x := by rw [← L.agree,t]; rfl
      have d (r : I) : (dualCol (grid a b i j U V) L.col r).det =
          ((Perm.sign (L.row r) : ℤ) : K) *
          (if r = b then wedge U V (L.row b i) (L.row b j) else 1) := by
        by_cases e : r = b
        · subst r; rw [ite_eq_left rfl,double_det _ _ _ _ ab ij]
        rw [plain_row _ _ _ _ _ _ _ _ ha e,ite_eq_right e,mul_one]
        have u : (fun k => L.col k r) = ⇑(L.row r) := funext fun k => (L.agree r k).symm
        rw [u,det_permute',det_one,mul_one]
      simp only [t,ite_true,d,prod_mul_distrib,prod_ite_eq',mem_univ,Latin.score,sg,
        Int.cast_mul,Int.cast_prod,Int.cast_id]
      ring
    · have f : ¬∀ x, L.col x a = x := by
        intro hx
        exact t (Equiv.ext fun x => (L.agree a x).trans (hx x))
      obtain ⟨x,hx⟩ := not_forall.mp f
      rw [ite_eq_right t,prod_eq_zero (mem_univ a) (wrong a b i j U V L.col x hx),mul_zero]

end PrimeRota.Two
