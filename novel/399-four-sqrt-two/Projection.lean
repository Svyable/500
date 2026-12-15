module

public import Census

@[expose] public section

/-! A lower bound on the signed projection moment for every ternary set. -/
set_option autoImplicit false
namespace Contact399
open Finset
open scoped Classical
variable {n : ℕ}

theorem coll_range (C : Finset (W n)) (I : Finset (Fin n)) :
    0 ≤ coll C I ∧ coll C I ≤ (C.card : ℚ)^2 := by
  unfold coll
  constructor
  · exact sum_nonneg fun x _ => sum_nonneg fun y _ => by split <;> norm_num
  calc
    _ ≤ ∑ _x ∈ C, ∑ _y ∈ C, (1:ℚ) :=
      sum_le_sum fun _ _ => sum_le_sum fun _ _ => by split <;> norm_num
    _ = _ := by simp [sq]

theorem projection (C : Finset (W n)) (I : Finset (Fin n)) :
    (C.card : ℚ)^2 * (1/3:ℚ)^I.card ≤ coll C I + C.card := by
  let f : W n → (↥I → Fin 3) := fun x i => x i
  let m := fun u => ((C.filter fun x => f x = u).card : ℚ)
  have total : ∑ u, m u = C.card := by
    simpa [m] using sum_fiberwise C f (fun _ => (1:ℚ))
  have same (x y : W n) : f x = f y ↔ Agree I x y :=
    ⟨fun h i hi => congrFun h ⟨i,hi⟩,fun h => funext fun i => h i i.property⟩
  have count : (∑ u, (m u ^ 2 - m u)) = coll C I := by
    calc
      _ = ∑ u, ∑ x ∈ C, ∑ y ∈ C, if x ≠ y ∧ f x = u ∧ f y = u then (1:ℚ) else 0 :=
        sum_congr rfl fun u _ => (offdiag C (fun x => f x = u)).symm
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro x _
        rw [sum_comm]
        apply sum_congr rfl
        intro y _
        by_cases h : x = y
        · simp [h]
        simp [h,ite_and,← same,eq_comm]
  rw [sum_sub_distrib,total] at count
  let b : ℚ := C.card * (1/3:ℚ)^I.card
  have e : 0 ≤ ∑ u, (m u ^ 2 - 2 * b * m u + b ^ 2) := by
    apply sum_nonneg
    intro u _
    nlinarith [sq_nonneg (m u - b)]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,total,sum_const,nsmul_eq_mul] at e
  simp only [card_univ,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,Nat.cast_pow,
    Nat.cast_ofNat] at e
  have unit : (3:ℚ)^I.card * (1/3:ℚ)^I.card = 1 := by rw [← mul_pow]; norm_num
  have cancel : (3:ℚ)^I.card * b^2 = (C.card : ℚ)^2 * (1/3:ℚ)^I.card := by
    unfold b
    linarith only [congrArg (fun x : ℚ => (C.card : ℚ)^2 * (1/3:ℚ)^I.card * x) unit]
  rw [cancel] at e
  unfold b at e
  linarith

theorem series (s : Finset (Fin n)) (z : ℚ) :
    (∑ I ∈ s.powerset, z^I.card) = (1 + z)^s.card := by
  simpa using (prod_one_add (f := fun _ => z) s).symm

theorem first (s : Finset (Fin n)) :
    (∑ I ∈ s.powerset, (I.card : ℚ) * (1/3:ℚ)^I.card) =
      (s.card : ℚ) / 4 * (4/3:ℚ)^s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have ne (I : Finset (Fin n)) (h : I ∈ s.powerset) : i ∉ I :=
      fun e => hi (mem_powerset.mp h e)
    have inj : Set.InjOn (fun I : Finset (Fin n) => insert i I) (↑s.powerset : Set (Finset (Fin n))) := by
      intro I mi J mj eq
      simpa [ne I mi,ne J mj] using congrArg (fun t : Finset (Fin n) => t.erase i) eq
    have disj : Disjoint s.powerset (s.powerset.image (insert i)) := by
      rw [disjoint_left]
      intro I m h
      obtain ⟨J,_,rfl⟩ := mem_image.mp h
      exact ne _ m (mem_insert_self ..)
    rw [powerset_insert,sum_union disj,sum_image inj,card_insert_of_notMem hi]
    have eq (I : Finset (Fin n)) (m : I ∈ s.powerset) :
        (((insert i I : Finset _).card : ℚ) * (1/3:ℚ)^(insert i I : Finset _).card) =
        ((I.card : ℚ) * (1/3:ℚ)^I.card + (1/3:ℚ)^I.card) * (1/3) := by
      rw [card_insert_of_notMem (ne I m),pow_succ,Nat.cast_add,Nat.cast_one]
      ring
    rw [sum_congr rfl eq,← sum_mul,sum_add_distrib,ih,series,pow_succ,Nat.cast_add,Nat.cast_one]
    norm_num
    ring


/-- Two geometric error terms dominate the smaller of the diagonal term
and the uniform pair count. Their product equals the product of those bounds. -/
theorem tilt {m b x u v : ℚ} (hx : 0 ≤ x) (hm : b ≤ x + m)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (he : u * v = b * m) : 2 * (b - x) ≤ u + v := by
  by_cases e : b ≤ x
  · linarith
  have hb : 0 ≤ b := by linarith
  have hh : (b-x)^2 ≤ u*v := by
    rw [he]
    nlinarith [mul_nonneg hx (show 0 ≤ b - x by linarith),
      mul_le_mul_of_nonneg_left (show b - x ≤ m by linarith) hb]
  by_contra! hn
  nlinarith [sq_nonneg (u-v), mul_pos (show 0 < 2*(b-x)-(u+v) by linarith)
    (show 0 < 2*(b-x)+(u+v) by linarith)]

theorem weighted {m b x u v : ℚ} {k n : ℕ} (kn : k ≤ n)
    (hx : 0 ≤ x) (hm : b ≤ x + m) (cap : x ≤ m^2) (hb : 0 ≤ b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (he : u * v = b * m) :
    ((k : ℚ) - 4) * b ≤ ((k : ℚ) - 4) * x + n / 2 * (u + v) +
      64 * m^2 * (1/4:ℚ)^k := by
  have hn : (0:ℚ) ≤ n := Nat.cast_nonneg _
  by_cases h : 4 ≤ k
  · have h1 : (4:ℚ) ≤ k := by exact_mod_cast h
    have h2 : (k:ℚ) ≤ n := by exact_mod_cast kn
    have ht := mul_le_mul_of_nonneg_left (tilt hx hm hu hv he) (sub_nonneg.mpr h1)
    have ha := mul_le_mul_of_nonneg_right (show (k:ℚ)-4 ≤ n by linarith) (add_nonneg hu hv)
    have hc := mul_nonneg (sq_nonneg m) (pow_nonneg (by norm_num : (0:ℚ) ≤ 1/4) k)
    linarith
  · have pos := mul_nonneg hn (add_nonneg hu hv)
    interval_cases k <;> norm_num <;> linarith [sq_nonneg m]

def U (m : ℚ) (n k : ℕ) := m^2 * (24/29:ℚ)^n * (5/9:ℚ)^k
def V (m : ℚ) (n k : ℕ) := m * (29/24:ℚ)^n * (3/5:ℚ)^k

theorem cost (C : Finset (W n)) (I : Finset (Fin n)) :
    ((I.card : ℚ) - 4) * ((C.card : ℚ)^2 * (1/3:ℚ)^I.card) ≤
    ((I.card : ℚ) - 4) * coll C I +
    (n : ℚ) / 2 * (U C.card n I.card + V C.card n I.card) +
    64 * (C.card : ℚ)^2 * (1/4:ℚ)^I.card := by
  have kn : I.card ≤ n := by simpa using I.card_le_univ
  have range := coll_range C I
  refine weighted kn range.1 (projection C I) range.2 ?_ ?_ ?_ ?_
  · exact mul_nonneg (sq_nonneg _) (pow_nonneg (by norm_num) _)
  · exact mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (by norm_num) _)) (pow_nonneg (by norm_num) _)
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)) (pow_nonneg (by norm_num) _)
  · unfold U V
    calc
      _ = (C.card : ℚ)^3 * ((24/29:ℚ)^n * (29/24:ℚ)^n) *
            ((5/9:ℚ)^I.card * (3/5:ℚ)^I.card) := by ring
      _ = _ := by rw [← mul_pow,← mul_pow]; norm_num; ring

theorem lower (C : Finset (W n)) :
    ((n : ℚ) / 4 - 4) * (C.card : ℚ)^2 * (4/3:ℚ)^n ≤
      (∑ I, ((I.card : ℚ) - 4) * coll C I) +
      (n : ℚ) / 2 * ((C.card : ℚ)^2 * (24/29:ℚ)^n * (14/9:ℚ)^n +
        C.card * (29/24:ℚ)^n * (8/5:ℚ)^n) +
      64 * (C.card : ℚ)^2 * (5/4:ℚ)^n := by
  have he := sum_le_sum (s := univ) fun I _ => cost C I
  have s (z : ℚ) : (∑ I : Finset (Fin n), z^I.card) = (1 + z)^n := by
    simpa using series (univ : Finset (Fin n)) z
  have f : (∑ I : Finset (Fin n), (I.card : ℚ) * (1/3:ℚ)^I.card) =
      (n : ℚ) / 4 * (4/3:ℚ)^n := by simpa using first (univ : Finset (Fin n))
  have lhs (I : Finset (Fin n)) :
      ((I.card : ℚ) - 4) * ((C.card : ℚ)^2 * (1/3:ℚ)^I.card) =
      (C.card : ℚ)^2 * ((I.card : ℚ) * (1/3:ℚ)^I.card) -
      4 * (C.card : ℚ)^2 * (1/3:ℚ)^I.card := by ring
  rw [sum_congr rfl (fun I _ => lhs I),sum_sub_distrib,← mul_sum,← mul_sum,f,s] at he
  simp only [U,V,sum_add_distrib,← mul_sum,s] at he
  norm_num at he ⊢
  linarith only [he]

end Contact399
