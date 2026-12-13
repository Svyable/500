module

public import Rich

@[expose] public section

/-! Erase an arbitrary set of coordinates on which a pair agrees.
If the remaining binary box contains the pair, no third word survives. -/
set_option autoImplicit false
namespace Contact399
open Finset
open scoped Classical
variable {n : ℕ} {C : Finset (W n)} {x y q : W n} {I : Finset (Fin n)}

def survivors (C : Finset (W n)) (q : W n) (I : Finset (Fin n)) :=
  C.filter fun x => hits q x ⊆ I

theorem isolated_face (h : Trifferent C) (mx : x ∈ C) (my : y ∈ C) (ne : x ≠ y)
    (sub : I ⊆ agreements x y) (hx : hits q x ⊆ I) (hy : hits q y ⊆ I) :
    survivors C q I = {x,y} := by
  have e : q ∈ partners x y := by
    apply compatible.mpr
    intro i
    constructor
    · intro ix
      exact ix.trans (mem_filter.mp (sub (hx (mem_filter.mpr ⟨mem_univ _,ix⟩)))).2
    · intro iy
      exact iy.trans (mem_filter.mp (sub (hy (mem_filter.mpr ⟨mem_univ _,iy⟩)))).2.symm
  ext z
  rw [survivors,mem_filter,mem_insert,mem_singleton]
  exact ⟨fun a => (private_fiber h mx my ne e a.1).mp (a.2.trans sub),
    by rintro (rfl|rfl) <;> exact ⟨by assumption,by assumption⟩⟩

def freeMasks (x y : W n) (I : Finset (Fin n)) :=
  (univ : Finset (W n)).filter fun q => hits q x ⊆ I ∧ hits q y ⊆ I

theorem free_count (x y : W n) (I : Finset (Fin n)) :
    (freeMasks x y I).card = 3^I.card * 2^((agreements x y) \ I).card := by
  let A := agreements x y
  let S := fun i => univ.filter fun t : Fin 3 => (t = x i → i ∈ I) ∧ (t = y i → i ∈ I)
  have e : freeMasks x y I = Fintype.piFinset S := by
    ext q
    simp [freeMasks,hits,agreements,subset_iff,Fintype.mem_piFinset,S,forall_and]
  have each (i : Fin n) : (S i).card = (if i ∈ I then 3 else 1) *
      (if i ∈ A \ I then 2 else 1) := by
    have small : ∀ a b : Fin 3, (univ.filter fun t => t ≠ a ∧ t ≠ b).card =
        if a = b then 2 else 1 := by decide +kernel
    by_cases hi : i ∈ I
    · simp [S,hi]
    · simp [S,hi,small,A,agreements]
  rw [e,Fintype.card_piFinset]
  simp only [each,prod_mul_distrib,← prod_filter,prod_const,filter_mem_eq_inter,univ_inter,A]

theorem face_count (x y : W n) :
    (∑ I ∈ (agreements x y).powerset, ((freeMasks x y I).card:ℚ)) =
      (5:ℚ)^(agreements x y).card := by
  let A := agreements x y
  have expand := prod_add (fun _ => (3:ℚ)) (fun _ => (2:ℚ)) A
  simp only [prod_const,show (3:ℚ)+2 = 5 by norm_num] at expand
  rw [← show (5:ℚ)^A.card = 5^(agreements x y).card by rfl,expand]
  apply sum_congr rfl
  intro I _
  rw [free_count x y I,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
    Nat.cast_ofNat,Nat.cast_ofNat]

def sparse (C : Finset (W n)) (q : W n) :=
  univ.filter fun I => (survivors C q I).card = 2

noncomputable def census (C : Finset (W n)) : ℚ := ∑ q, ((sparse C q).card:ℚ)

private def flag (x y q : W n) (I : Finset (Fin n)) : ℚ :=
  if x ≠ y ∧ I ⊆ agreements x y ∧ q ∈ freeMasks x y I then 1 else 0

private theorem flag_total (x y : W n) :
    (∑ q, ∑ I, flag x y q I) = if x ≠ y then (5:ℚ)^(agreements x y).card else 0 := by
  rw [sum_comm]
  by_cases ne : x ≠ y
  · rw [ite_eq_left ne,← face_count]
    have eq : (agreements x y).powerset = univ.filter (fun I => I ⊆ agreements x y) := by
      ext; simp
    rw [eq,sum_filter]
    apply sum_congr rfl
    intro I _
    by_cases sub : I ⊆ agreements x y <;> simp [flag,ne,sub]
  · simp [flag,ne]

private theorem flag_cap (h : Trifferent C) (q : W n) (I : Finset (Fin n)) :
    (∑ x ∈ C, ∑ y ∈ C, flag x y q I) ≤
      if (survivors C q I).card = 2 then (2:ℚ) else 0 := by
  let D := survivors C q I
  have aux (x : W n) (mx : x ∈ C) (y : W n) (my : y ∈ C)
      (e : x ≠ y ∧ I ⊆ agreements x y ∧ q ∈ freeMasks x y I) :
      x ∈ D ∧ y ∈ D ∧ D.card = 2 := by
    obtain ⟨ne,sub,m⟩ := e
    obtain ⟨hx,hy⟩ := (mem_filter.mp m).2
    have eq : D = {x,y} := isolated_face h mx my ne sub hx hy
    simp [eq,ne]
  by_cases size : D.card = 2
  · rw [ite_eq_left size]
    have bd := offdiag C (fun x => x ∈ D)
    have eq : C.filter (fun x => x ∈ D) = D := by
      rw [filter_mem_eq_inter,inter_eq_right.mpr (show D ⊆ C from filter_subset _ _)]
    rw [eq,size] at bd
    apply le_trans _ (bd.le.trans (by norm_num))
    apply sum_le_sum
    intro x mx
    apply sum_le_sum
    intro y my
    unfold flag
    split
    next e =>
      obtain ⟨hx,hy,_⟩ := aux x mx y my e
      rw [ite_eq_left ⟨e.1,hx,hy⟩]
    · split <;> norm_num
  · rw [ite_eq_right size]
    apply sum_nonpos
    intro x mx
    apply sum_nonpos
    intro y my
    rw [flag,ite_eq_right (fun e => size (aux x mx y my e).2.2)]

theorem census_fifth (h : Trifferent C) :
    (∑ x ∈ C, ∑ y ∈ C, if x ≠ y then (5:ℚ)^(agreements x y).card else 0) ≤
      2 * census C := by
  simp_rw [← flag_total]
  unfold census sparse
  have swap (x : W n) : (∑ y ∈ C, ∑ q, ∑ I, flag x y q I) =
      ∑ q, ∑ I, ∑ y ∈ C, flag x y q I := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  simp_rw [swap]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro q _
  rw [sum_comm]
  apply le_trans (sum_le_sum (s := univ) fun I _ => flag_cap h q I)
  simp only [← sum_filter,sum_const,nsmul_eq_mul,mul_comm,le_refl]


theorem amplify (x y : W n) :
    (15667/10000:ℚ)^n * edge x y ≤ if x ≠ y then (5:ℚ)^(agreements x y).card else 0 := by
  by_cases ne : x ≠ y
  · rw [ite_eq_left ne,edge]
    split
    next m =>
      have cert : (15667/10000:ℚ)^100 ≤ (5/2:ℚ)^49 := by decide +kernel
      have step : (15667/10000:ℚ)^n ≤ (5/2:ℚ)^(agreements x y).card := by
        apply le_of_pow_le_pow_left₀ (by decide : (100:ℕ) ≠ 0)
          (pow_nonneg (by norm_num) _)
        rw [← pow_mul,mul_comm n 100,pow_mul]
        apply (pow_le_pow_left₀ (by norm_num) cert n).trans
        rw [← pow_mul,← pow_mul]
        apply pow_le_pow_right₀ (by norm_num)
        unfold Middle at m
        omega
      apply (mul_le_mul_of_nonneg_right step (pow_nonneg (by norm_num) _)).trans
      rw [← mul_pow,show (5/2:ℚ)*2 = 5 by norm_num]
    · rw [mul_zero]; exact pow_nonneg (by norm_num) _
  · simp [not_ne_iff.mp ne]

theorem face_bound (h : Trifferent C) :
    (15667/10000:ℚ)^n * (density C - 7*rho^n) * density C * 3^n ≤ 2 * census C := by
  have scale : density C * (3:ℚ)^n = C.card * 2^n := by
    unfold density
    rw [mul_assoc,← mul_pow,show (2/3:ℚ)*3 = 2 by norm_num]
  have lo : (density C - 7*rho^n) * density C * 3^n ≤ mass C := by
    rw [mul_assoc,scale]
    linarith only [localization h]
  rw [mul_assoc,mul_assoc,← mul_assoc (density C - 7*rho^n)]
  apply (mul_le_mul_of_nonneg_left lo (pow_nonneg (by norm_num) _)).trans
  apply le_trans _ (census_fifth h)
  simp only [mass,mul_sum]
  exact sum_le_sum fun x _ => sum_le_sum fun y _ => amplify x y

/-- A code above the threshold forces a large total count of partial
masks leaving exactly two words, with multiplicity for erased letters. -/
theorem many_faces (h : Trifferent C) (big : 8*rho^n ≤ density C) :
    4 * (15666/10000:ℚ)^n * 3^n ≤ census C := by
  have step := pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ 15666/10000)
    (by unfold rho; norm_num : (15666/10000:ℚ) ≤ 15667/10000*rho*rho) n
  rw [mul_pow,mul_pow] at step
  have d : rho^n ≤ density C - 7*rho^n := by linarith only [big]
  have le := mul_le_mul d big (mul_nonneg (by norm_num) (rho_pos n).le)
    ((rho_pos n).le.trans d)
  have e := mul_le_mul_of_nonneg_left le (pow_nonneg
    (by norm_num : (0:ℚ) ≤ 15667/10000) n)
  have r := pow_nonneg (by norm_num : (0:ℚ) ≤ 3) n
  linarith only [face_bound h,mul_le_mul_of_nonneg_right step r,mul_le_mul_of_nonneg_right e r]

theorem sparse_improvement (h : Trifferent C)
    (few : census C < 4 * (15666/10000:ℚ)^n * 3^n) :
    C.card * 200000^n < 8 * 299997^n := by
  have e : density C < 8*rho^n := lt_of_not_ge fun b => few.not_ge (many_faces h b)
  have t := mul_lt_mul_of_pos_right e (pow_pos (by norm_num : (0:ℚ) < 300000) n)
  unfold density at t
  rw [mul_assoc,mul_assoc (8:ℚ),← mul_pow,← mul_pow,
    show (2/3:ℚ) * 300000 = 200000 by norm_num,
    show rho * 300000 = 299997 by unfold rho; norm_num] at t
  exact_mod_cast t

end Contact399
