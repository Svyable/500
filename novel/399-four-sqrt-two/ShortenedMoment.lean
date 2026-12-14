module

public import SizeMoment
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

@[expose] public section

/-!
# Shortened-shortFiber signed moment

The small negative projection terms are bounded using the actual fixed
coordinates of a code shortFiber. All numerical thresholds use rationals.
-/
set_option autoImplicit false
namespace Contact399
open Finset
open scoped Classical

variable {n : ℕ} {C : Finset (W n)}

/-- Exact count of masks avoiding the prescribed symbols on I. -/
theorem prescribed_masks (I : Finset (Fin n)) (x : W n) :
    (univ.filter fun q : W n => ∀ i ∈ I, q i ≠ x i).card =
      2^I.card * 3^(n-I.card) := by
  classical
  let T := fun i : Fin n => if i ∈ I then (univ : Finset (Fin 3)).erase (x i) else univ
  have eq : (univ.filter fun q : W n => ∀ i ∈ I, q i ≠ x i) = Fintype.piFinset T := by
    ext q
    simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset]
    constructor
    · intro h i
      by_cases hi : i ∈ I
      · simpa [T,hi] using h i hi
      · simp [T,hi]
    · intro h i hi
      simpa [T,hi] using h i
  rw [eq,Fintype.card_piFinset]
  have each (i : Fin n) : (T i).card = if i ∈ I then 2 else 3 := by
    by_cases hi : i ∈ I <;> simp [T,hi,card_erase_of_mem]
  simp_rw [each]
  rw [Finset.prod_ite]
  have e1 : ((univ : Finset (Fin n)).filter fun i => i ∈ I) = I := by ext i; simp
  have e2 : ((univ : Finset (Fin n)).filter fun i => i ∉ I) = univ \ I := by ext i; simp
  rw [e1,e2,prod_const,prod_const,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]

noncomputable def shortFiber (C : Finset (W n)) (I : Finset (Fin n)) (x : W n) : Finset (W n) :=
  C.filter (Agree I x)

/-- A shortFiber has its own box-count budget; no shortening equivalence or
classification of small codes is required. -/
theorem fiber_cap (h : Trifferent C) (I : Finset (Fin n)) (x : W n) :
    ((shortFiber C I x).card : ℚ) ≤ 2 * (3/2:ℚ)^(n-I.card) := by
  classical
  let F := shortFiber C I x
  have hF : Trifferent F := by
    intro a ha b hb c hc ab ac bc
    exact h a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 c (mem_filter.mp hc).1 ab ac bc
  have cap (q : W n) : ((box F q).card : ℚ) ≤
      if (∀ i ∈ I, q i ≠ x i) then 2 else 0 := by
    split_ifs with hq
    · exact_mod_cast box_size hF q
    · have eq : box F q = ∅ := by
        rw [box,filter_eq_empty_iff]
        intro y hy ha
        have he : Agree I x y := (mem_filter.mp hy).2
        exact hq (fun i hi hqi => ha i ((he i hi).symm.trans hqi.symm))
      simp [eq]
  have counted : (F.card : ℚ) * 2^n ≤ 2 * (2:ℚ)^I.card * 3^(n-I.card) := by
    calc
      _ = ∑ q, ((box F q).card : ℚ) := (incidence F).symm
      _ ≤ ∑ q : W n, (if (∀ i ∈ I, q i ≠ x i) then (2:ℚ) else 0) :=
        sum_le_sum fun q _ => cap q
      _ = _ := by
        rw [← sum_filter,sum_const,nsmul_eq_mul,prescribed_masks]
        push_cast
        ring
  have kn : I.card ≤ n := by simpa using I.card_le_univ
  have fact : (2:ℚ)^n = (2:ℚ)^I.card * 2^(n-I.card) := by
    rw [← pow_add]
    congr 1
    omega
  have cancel : (2:ℚ)^(n-I.card) * (3/2:ℚ)^(n-I.card) = 3^(n-I.card) := by
    rw [← mul_pow]
    norm_num
  apply (mul_le_mul_iff_right₀ (pow_pos (by norm_num : (0:ℚ)<2) n)).mp
  have H : (F.card : ℚ) * 2^n ≤ (2 * (3/2:ℚ)^(n-I.card)) * 2^n := by
    calc
      _ ≤ _ := counted
      _ = _ := by
        rw [fact,← cancel]
        ring
  simpa only [mul_comm] using H

/-- Count ordered distinct pairs by their first word, excluding the diagonal. -/
theorem coll_fiber_sum (C : Finset (W n)) (I : Finset (Fin n)) :
    coll C I = ∑ x ∈ C, (((shortFiber C I x).card : ℚ) - 1) := by
  classical
  unfold coll
  apply sum_congr rfl
  intro x hx
  have he : C.filter (fun y => x ≠ y ∧ Agree I x y) = (shortFiber C I x).erase x := by
    ext y
    simp only [shortFiber,mem_filter,mem_erase]
    exact ⟨fun ⟨hy,hxy,ha⟩ => ⟨Ne.symm hxy,hy,ha⟩,
      fun ⟨hyx,hy,ha⟩ => ⟨hy,Ne.symm hyx,ha⟩⟩
  have hmem : x ∈ shortFiber C I x := by
    exact mem_filter.mpr ⟨hx,fun _ _ => rfl⟩
  have hcard : 1 ≤ (shortFiber C I x).card := card_pos.mpr ⟨x,hmem⟩
  rw [sum_boole,he,card_erase_of_mem hmem,Nat.cast_sub hcard,Nat.cast_one]

theorem coll_diagonal_cap (C : Finset (W n)) (I : Finset (Fin n)) :
    coll C I ≤ (C.card : ℚ)^2 - C.card := by
  rw [coll_fiber_sum]
  calc
    _ ≤ ∑ _x ∈ C, ((C.card : ℚ)-1) := by
      apply sum_le_sum
      intro x _
      have h : (shortFiber C I x).card ≤ C.card := card_filter_le _ _
      exact sub_le_sub_right (by exact_mod_cast h) _
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

theorem coll_shortened_cap (h : Trifferent C) (I : Finset (Fin n)) :
    coll C I ≤ (C.card : ℚ) * (2*(3/2:ℚ)^(n-I.card)-1) := by
  rw [coll_fiber_sum]
  calc
    _ ≤ ∑ _x ∈ C, (2*(3/2:ℚ)^(n-I.card)-1) :=
      sum_le_sum fun x _ => sub_le_sub_right (fiber_cap h I x) _
    _ = _ := by rw [sum_const,nsmul_eq_mul]

/-- Partition the projection sum by cardinality. -/
theorem sum_by_size (n : ℕ) (f : ℕ → ℚ) :
    (∑ I : Finset (Fin n), f I.card) =
      ∑ k ∈ range (n+1), (n.choose k : ℚ) * f k := by
  classical
  have hm (I : Finset (Fin n)) (_ : I ∈ (univ : Finset (Finset (Fin n)))) :
      I.card ∈ range (n+1) := by
    have h : I.card ≤ n := by simpa using I.card_le_univ
    exact mem_range.mpr (by omega)
  rw [← sum_fiberwise_of_maps_to' (g := fun I : Finset (Fin n) => I.card) hm f]
  apply sum_congr rfl
  intro k _
  have eq : ((univ : Finset (Finset (Fin n))).filter fun I => I.card = k) =
      (univ : Finset (Fin n)).powersetCard k := by
    ext I
    simp
  rw [sum_const,nsmul_eq_mul,eq,card_powersetCard,card_univ,Fintype.card_fin]

def fastChoose (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => fastChoose n k * (n-k) / (k+1)

theorem fastChoose_eq (n k : ℕ) : fastChoose n k = n.choose k := by
  induction k with
  | zero => simp [fastChoose]
  | succ k ih =>
    rw [fastChoose,ih,← Nat.choose_succ_right_eq]
    simp

def cutoff (n : ℕ) : ℕ := n/3+1

def aTerm (n k : ℕ) : ℚ :=
  if k < 2 then (k:ℚ)-4 else if k < 4 then 0
  else if k ≤ cutoff n then ((k:ℚ)-4)*(1/3:ℚ)^k else 0

def bTerm (n k : ℕ) : ℚ :=
  if k < 2 then 4-(k:ℚ) else if k < 4 then ((k:ℚ)-4)*(2*(3/2:ℚ)^(n-k)-1)
  else if k ≤ cutoff n then 4-(k:ℚ) else 0

/-- Use the diagonal bound for k=0,1, the shortened-shortFiber cap for k=2,3,
the projection lower bound for 4≤k≤cutoff, and drop the nonnegative tail. -/
theorem local_shortened (h : Trifferent C) (I : Finset (Fin n)) :
    aTerm n I.card * (C.card : ℚ)^2 + bTerm n I.card * C.card ≤
      ((I.card : ℚ)-4)*coll C I := by
  unfold aTerm bTerm
  by_cases h2 : I.card < 2
  · rw [ite_eq_left h2,ite_eq_left h2]
    have hneg : (I.card:ℚ)-4 ≤ 0 := by
      have hh : (I.card:ℚ) < 2 := by exact_mod_cast h2
      linarith
    have H := mul_le_mul_of_nonpos_left (coll_diagonal_cap C I) hneg
    nlinarith only [H]
  · rw [ite_eq_right h2,ite_eq_right h2]
    by_cases h4 : I.card < 4
    · rw [ite_eq_left h4,ite_eq_left h4]
      have hneg : (I.card:ℚ)-4 ≤ 0 := by
        have hh : (I.card:ℚ) < 4 := by exact_mod_cast h4
        linarith
      have H := mul_le_mul_of_nonpos_left (coll_shortened_cap h I) hneg
      nlinarith only [H]
    · rw [ite_eq_right h4,ite_eq_right h4]
      have hpos : 0 ≤ (I.card:ℚ)-4 := by
        have hh : (4:ℚ) ≤ I.card := by exact_mod_cast (show 4 ≤ I.card by omega)
        linarith
      by_cases hk : I.card ≤ cutoff n
      · rw [ite_eq_left hk,ite_eq_left hk]
        have H := mul_le_mul_of_nonneg_left (projection C I) hpos
        nlinarith only [H]
      · rw [ite_eq_right hk,ite_eq_right hk]
        simp only [zero_mul,zero_add]
        exact mul_nonneg hpos (coll_range C I).1

def accum (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | k+1 => accum f k + f k

theorem accum_eq (f : ℕ → ℚ) (k : ℕ) : accum f k = ∑ i ∈ range k, f i := by
  induction k with
  | zero => simp [accum]
  | succ k ih => rw [accum,ih,sum_range_succ]

def qa (n : ℕ) : ℚ := accum (fun k => (fastChoose n k : ℚ)*aTerm n k) (n+1)
def qb (n : ℕ) : ℚ := 8*2^n + accum (fun k => (fastChoose n k : ℚ)*bTerm n k) (n+1)
def quadratic (n : ℕ) (m : ℚ) : ℚ := qa n*m^2 + qb n*m - 8*3^n

/-- Actual trifferent codes satisfy the finite rational quadratic. -/
theorem shortened_quadratic (h : Trifferent C) : quadratic n C.card ≤ 0 := by
  have H := sum_le_sum (s := (univ : Finset (Finset (Fin n)))) fun I _ => local_shortened h I
  rw [sum_by_size n (fun k => aTerm n k * (C.card : ℚ)^2 + bTerm n k * C.card)] at H
  simp only [mul_add,← mul_assoc,sum_add_distrib,← sum_mul] at H
  have ha : (∑ k ∈ range (n+1), (n.choose k : ℚ)*aTerm n k) = qa n := by
    unfold qa
    rw [accum_eq]
    simp only [fastChoose_eq]
  have hb : (∑ k ∈ range (n+1), (n.choose k : ℚ)*bTerm n k) = qb n-8*2^n := by
    unfold qb
    rw [accum_eq]
    simp only [fastChoose_eq]
    ring
  rw [ha,hb] at H
  have hd : 0 ≤ (deviation C : ℚ) := by exact_mod_cast deviation_nonneg C
  unfold quadratic
  linarith only [H,signed_moment h,hd]

def thresholdLo : ℕ → ℕ
  | 23 => 13238
  | 24 => 19439
  | 25 => 28569
  | 26 => 42021
  | 27 => 61853
  | 28 => 91107
  | 29 => 134284
  | 30 => 198040
  | 31 => 292229
  | 32 => 431440
  | 33 => 637279
  | 34 => 941756
  | 35 => 1392308
  | 36 => 2059250
  | 37 => 3046848
  | 38 => 4509736
  | _ => 0

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem middle_guards (n : ℕ) (hn : 23 ≤ n) (hn' : n ≤ 38) :
    (n:ℚ)*(((thresholdLo n-1:ℕ):ℚ)*(2/3:ℚ)^n)^2 < 32 ∧
    0 ≤ qa n ∧ 0 ≤ 2*qa n*thresholdLo n + qb n ∧
    0 < quadratic n (thresholdLo n) := by
  interval_cases n <;> decide +kernel

theorem strict_shortened_middle (h : Trifferent C) (hn : 23 ≤ n) (hn' : n ≤ 38) :
    (n:ℚ)*density C^2 < 32 := by
  obtain ⟨hl,ha,hb,hq⟩ := middle_guards n hn hn'
  by_contra! bad
  have hm : thresholdLo n ≤ C.card := by
    by_contra! e
    have hcard : (C.card:ℚ) ≤ ((thresholdLo n-1:ℕ):ℚ) := by
      exact_mod_cast (show C.card ≤ thresholdLo n-1 by omega)
    have hd : density C ≤ ((thresholdLo n-1:ℕ):ℚ)*(2/3:ℚ)^n :=
      mul_le_mul_of_nonneg_right hcard (pow_nonneg (by norm_num) n)
    have H := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (density_bounds h).1 hd 2) (Nat.cast_nonneg (α := ℚ) n)
    exact (not_lt_of_ge bad) (H.trans_lt hl)
  have hmR : (thresholdLo n:ℚ) ≤ C.card := by exact_mod_cast hm
  have eq : quadratic n (C.card:ℚ) = quadratic n (thresholdLo n) +
      ((C.card:ℚ)-thresholdLo n)*(2*qa n*thresholdLo n + qb n) +
      qa n*((C.card:ℚ)-thresholdLo n)^2 := by unfold quadratic; ring
  have hh : 0 < quadratic n (C.card:ℚ) := by
    rw [eq]
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hq
      (mul_nonneg (sub_nonneg.mpr hmR) hb)) (mul_nonneg ha (sq_nonneg _))
  exact (not_lt_of_ge (shortened_quadratic h)) hh

theorem strict_shortened (h : Trifferent C) (hn : 23 ≤ n) : (n:ℚ)*density C^2 < 32 := by
  by_cases h39 : 39 ≤ n
  · exact strict_size h h39
  · exact strict_shortened_middle h hn (by omega)

end Contact399

namespace Trifference

/-- The strict leading bound for every unrestricted ternary trifferent
code of length at least 23. -/
theorem four_sqrt_two_23 (n : ℕ) (hn : 23 ≤ n) (C : Finset (Fin n → Fin 3))
    (h : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x ≠ y → x ≠ z → y ≠ z →
      ∃ i, x i ≠ y i ∧ x i ≠ z i ∧ y i ≠ z i) :
    Real.sqrt n * (C.card * (2/3:ℝ)^n) < 4 * Real.sqrt 2 := by
  have q := Contact399.strict_shortened (C := C) h hn
  unfold Contact399.density at q
  have qr := (Rat.cast_lt (K := ℝ)).mpr q
  push_cast at qr
  by_contra! bad
  have b := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (Real.sqrt_nonneg _)) bad 2
  rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
    Real.sq_sqrt (Nat.cast_nonneg n)] at b
  linarith only [b,qr]

end Trifference

#print axioms Contact399.prescribed_masks
#print axioms Contact399.fiber_cap
#print axioms Contact399.coll_fiber_sum
#print axioms Contact399.coll_shortened_cap
#print axioms Contact399.sum_by_size
#print axioms Contact399.shortened_quadratic
#print axioms Contact399.middle_guards
#print axioms Contact399.strict_shortened
#print axioms Trifference.four_sqrt_two_23

namespace Contact399
open Finset
open scoped Classical
variable {n : ℕ} {C : Finset (W n)}

theorem first_unit (s : Finset (Fin n)) :
    (∑ I ∈ s.powerset, (I.card : ℚ) * (1:ℚ)^I.card) =
      (s.card : ℚ) / 2 * (2:ℚ)^s.card := by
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
        (((insert i I : Finset _).card : ℚ) * (1:ℚ)^(insert i I : Finset _).card) =
        ((I.card : ℚ) * (1:ℚ)^I.card + (1:ℚ)^I.card) * 1 := by
      rw [card_insert_of_notMem (ne I m),pow_succ,Nat.cast_add,Nat.cast_one]
      ring
    rw [sum_congr rfl eq,← sum_mul,sum_add_distrib,ih,series,pow_succ,Nat.cast_add,Nat.cast_one]
    norm_num
    ring



-- Supporting lines to the signed moment at adjacent agreement counts.
theorem agreement_tangent (t b : ℚ) (ht : 0 ≤ t) (hb : 0 ≤ b)
    (line : ∀ a : ℕ, -b ≤ ((a:ℚ)/2 - 4 + t) * 2^a)
    (h : Trifferent C) :
    (8-t) * C.card * 2^n ≤ 8 * 3^n + b * (C.card:ℚ)^2 := by
  have point (x y : W n) :
      -b ≤ ∑ I : Finset (Fin n), (if x ≠ y ∧ Agree I x y then (1:ℚ) else 0) *
        ((I.card:ℚ) - 4 + t) := by
    by_cases e : x = y
    · simpa [e] using (neg_nonpos.mpr hb)
    let s := univ.filter (fun i => x i = y i)
    have eq (I : Finset (Fin n)) : Agree I x y ↔ I ∈ s.powerset := by
      simp [s,mem_powerset,subset_iff,Agree]
    have ne : (x ≠ y) = True := propext (iff_true_intro e)
    have u := first_unit s
    simp only [one_pow,mul_one] at u
    simp only [ne,true_and,eq,ite_mul,one_mul,zero_mul,sum_ite_mem,univ_inter,
      sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,card_powerset,
      Nat.cast_pow,Nat.cast_ofNat,u]
    linarith only [line s.card]
  have cap : (∑ I, coll C I) ≤ (C.card : ℚ) * 2^n := by
    have all : (∑ I, coll C I) = ∑ q, (((box C q).card : ℚ)^2 - (box C q).card) := by
      simpa only [true_and,ite_true,box] using
        exchange C Avoids (fun _ => True) (by simpa only [true_and] using (avoid_count (n := n)))
    rw [all,← incidence C]
    apply sum_le_sum
    intro q _
    have := box_size h q
    interval_cases (box C q).card <;> norm_num
  have swap (f : Finset (Fin n) → ℚ) :
      (∑ I, coll C I * f I) =
        ∑ x ∈ C, ∑ y ∈ C, ∑ I : Finset (Fin n),
          (if x ≠ y ∧ Agree I x y then (1:ℚ) else 0) * f I := by
    unfold coll
    simp only [sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm

  have bound := sum_le_sum (s := C) fun x _ => sum_le_sum (s := C) fun y _ => point x y
  rw [← swap (fun I => (I.card:ℚ) - 4 + t)] at bound
  simp only [sum_const,nsmul_eq_mul,mul_add,sum_add_distrib,← sum_mul] at bound
  have sm := signed_moment h
  rw [sum_congr rfl (fun I _ => mul_comm ((I.card:ℚ) - 4) (coll C I))] at sm
  have hd : 0 ≤ (deviation C : ℚ) := by exact_mod_cast deviation_nonneg C
  linarith only [bound,sm,hd,mul_le_mul_of_nonneg_right cap ht]

theorem tangent_test (h : Trifferent C) (t b : ℚ) (hb : 0 ≤ b)
    (cost : (8-t) * C.card * 2^n ≤ 8 * 3^n + b * (C.card:ℚ)^2)
    (guard : 0 < 8-t-2*b*(3/4:ℚ)^n ∧
      (n:ℚ)*64 < 32*(8-t-2*b*(3/4:ℚ)^n)^2) :
    (n:ℚ)*density C^2 < 32 := by
  have hm := density_bounds h
  have d : density C * 3^n = C.card * (2:ℚ)^n := by
    unfold density
    rw [mul_assoc,← mul_pow]
    norm_num
  have e : density C ^ 2 * (3/4:ℚ)^n * 3^n = (C.card:ℚ)^2 := by
    unfold density
    rw [mul_pow, pow_right_comm (2/3:ℚ) n 2, mul_assoc,← mul_pow,mul_assoc,← mul_pow]
    norm_num
  let A := 8-t-2*b*(3/4:ℚ)^n
  have lin : A * density C ≤ 8 := by
    apply (mul_le_mul_iff_left₀ (pow_pos (by norm_num : (0:ℚ) < 3) n)).mp
    have z := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm.2 hm.1)
      (mul_nonneg (mul_nonneg hb (pow_nonneg (by norm_num : (0:ℚ) ≤ 3/4) n))
        (pow_nonneg (by norm_num : (0:ℚ) ≤ 3) n))
    unfold A
    linarith only [cost,z,congrArg (fun x : ℚ => (8-t)*x) d,congrArg (fun x : ℚ => b*x) e]
  have sq := pow_le_pow_left₀ (mul_nonneg guard.1.le hm.1) lin 2
  apply (mul_lt_mul_iff_right₀ (pow_pos guard.1 2)).mp
  unfold A at sq
  linarith only [guard.2,mul_le_mul_of_nonneg_left sq (Nat.cast_nonneg (α := ℚ) n)]

theorem strict_all (h : Trifferent C) : (n:ℚ)*density C^2 < 32 := by
  by_cases hi : 23 ≤ n
  · exact strict_shortened h hi
  by_cases lo : n ≤ 7
  · have hn : (n:ℚ) ≤ 7 := by exact_mod_cast lo
    have hm := density_bounds h
    linarith only [hn,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.1 hm.2 2)
      (Nat.cast_nonneg (α := ℚ) n)]
  by_cases mid : n ≤ 14
  · apply tangent_test h (3/2) 8 (by norm_num)
    · apply agreement_tangent _ _ (by norm_num) (by norm_num) _ h
      intro a
      by_cases ha : 5 ≤ a
      · have aa : (5:ℚ) ≤ a := by exact_mod_cast ha
        exact le_trans (by norm_num : -(8:ℚ) ≤ 0)
          (mul_nonneg (by linarith) (pow_nonneg (by norm_num) _))
      · interval_cases a <;> decide +kernel
    · interval_cases n <;> decide +kernel
  · apply tangent_test h 0 64 (by norm_num)
    · apply agreement_tangent _ _ (by norm_num) (by norm_num) _ h
      intro a
      by_cases ha : 8 ≤ a
      · have aa : (8:ℚ) ≤ a := by exact_mod_cast ha
        exact le_trans (by norm_num : -(64:ℚ) ≤ 0)
          (mul_nonneg (by linarith) (pow_nonneg (by norm_num) _))
      · interval_cases a <;> decide +kernel
    · interval_cases n <;> decide +kernel

end Contact399

namespace Trifference

theorem four_sqrt_two_all (n : ℕ) (C : Finset (Fin n → Fin 3))
    (h : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x ≠ y → x ≠ z → y ≠ z →
      ∃ i, x i ≠ y i ∧ x i ≠ z i ∧ y i ≠ z i) :
    Real.sqrt n * (C.card * (2/3:ℝ)^n) < 4 * Real.sqrt 2 := by
  have q := Contact399.strict_all (C := C) h
  unfold Contact399.density at q
  have qr := (Rat.cast_lt (K := ℝ)).mpr q
  push_cast at qr
  by_contra! bad
  have b := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (Real.sqrt_nonneg _)) bad 2
  rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
    Real.sq_sqrt (Nat.cast_nonneg n)] at b
  linarith only [b,qr]

end Trifference

#print axioms Trifference.four_sqrt_two_all
