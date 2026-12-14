module
public import Signed

@[expose] public section

/-! Keep the full signed sum for each pair before estimating it. -/
set_option autoImplicit false
namespace Contact399
open Finset
open scoped Classical
variable {n : ℕ} {C : Finset (W n)}

theorem signed_cube (s : Finset (Fin n)) :
    (∑ I ∈ s.powerset, ((I.card : ℚ)-4)) =
      ((s.card : ℚ)/2-4)*2^s.card := by
  induction s using Finset.induction_on with
  | empty => norm_num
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
    have eq (I : Finset (Fin n)) (m : I ∈ s.powerset) :
        ((insert i I : Finset _).card : ℚ)-4 = ((I.card:ℚ)-4)+1 := by
      rw [card_insert_of_notMem (ne I m),Nat.cast_add,Nat.cast_one]
      ring
    rw [powerset_insert,sum_union disj,sum_image inj,sum_congr rfl eq,
      sum_add_distrib,ih,sum_const,nsmul_eq_mul,card_powerset,card_insert_of_notMem hi,
      Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,pow_succ]
    ring

theorem signed_floor (a : ℕ) : (-64:ℚ) ≤ ((a:ℚ)/2-4)*2^a := by
  by_cases ha : 8 ≤ a
  · have h : (8:ℚ) ≤ a := by exact_mod_cast ha
    exact le_trans (by norm_num : (-64:ℚ) ≤ 0)
      (mul_nonneg (by linarith) (pow_nonneg (by norm_num) _))
  · interval_cases a <;> decide +kernel

theorem pair_floor (x y : W n) :
    (-64:ℚ) ≤ ∑ I : Finset (Fin n),
      (if x ≠ y ∧ Agree I x y then (1:ℚ) else 0) * ((I.card:ℚ)-4) := by
  by_cases e : x = y
  · simp [e]
  let s := univ.filter (fun i => x i = y i)
  have eq (I : Finset (Fin n)) : Agree I x y ↔ I ∈ s.powerset := by
    simp [s,mem_powerset,subset_iff,Agree]
  have ne : (x ≠ y) = True := propext (iff_true_intro e)
  simp only [ne,true_and,eq,ite_mul,one_mul,zero_mul,sum_ite_mem,univ_inter,signed_cube]
  exact signed_floor s.card

theorem pair_density (h : Trifferent C) :
    density C ≤ 1 + 8*(3/4:ℚ)^n * density C^2 := by
  have swap (f : Finset (Fin n) → ℚ) :
      (∑ I, coll C I * f I) =
        ∑ x ∈ C, ∑ y ∈ C, ∑ I : Finset (Fin n),
          (if x ≠ y ∧ Agree I x y then (1:ℚ) else 0) * f I := by
    unfold coll
    simp only [sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  have b := sum_le_sum (s := C) fun x _ => sum_le_sum (s := C) fun y _ => pair_floor x y
  rw [← swap (fun I => (I.card:ℚ)-4)] at b
  simp only [sum_const,nsmul_eq_mul,mul_comm (coll C _) _] at b
  have d : (0:ℚ) ≤ deviation C := by exact_mod_cast deviation_nonneg C
  have f : 3^n * density C = (C.card : ℚ) * 2^n := by
    unfold density
    rw [mul_left_comm,← mul_pow]
    norm_num
  have g : 3^n * (3/4:ℚ)^n * density C^2 = (C.card:ℚ)^2 := by
    unfold density
    calc
      _ = (C.card:ℚ)^2 * (3 * (3/4:ℚ) * (2/3:ℚ)^2)^n := by
        rw [mul_pow,mul_pow,mul_pow,← pow_mul,← pow_mul]
        ring
      _ = _ := by norm_num
  apply (mul_le_mul_iff_right₀ (pow_pos (by norm_num : (0:ℚ) < 3) n)).mp
  linarith only [b,d,signed_moment h,f,g]

def roundedCap : ℕ → ℕ
  | 0 => 2
  | k+1 => 3 * roundedCap k / 2

/-- Only coordinates in s can witness a rainbow. Deleting each possible
symbol at one such coordinate counts every word exactly twice. -/
theorem restrict_cap (s : Finset (Fin n)) (F : Finset (W n))
    (h : ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, x ≠ y → x ≠ z → y ≠ z →
      ∃ i ∈ s, Rainbow (x i) (y i) (z i)) : F.card ≤ roundedCap s.card := by
  induction s using Finset.induction_on generalizing F with
  | empty =>
    change F.card ≤ 2
    by_contra! hh
    obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp (show 1 < F.card by omega)
    obtain ⟨z,hz,zy⟩ := exists_mem_ne (s := F.erase x)
      (by rw [card_erase_of_mem hx]; omega) y
    obtain ⟨zx,hz⟩ := mem_erase.mp hz
    obtain ⟨i,hi,_⟩ := h x hx y hy z hz xy zx.symm zy.symm
    exact notMem_empty i hi
  | @insert i s hi ih =>
    have cap (a : Fin 3) : (F.filter fun x => x i ≠ a).card ≤ roundedCap s.card := by
      apply ih
      intro x hx y hy z hz xy xz yz
      obtain ⟨mx,ax⟩ := mem_filter.mp hx
      obtain ⟨my,ay⟩ := mem_filter.mp hy
      obtain ⟨mz,az⟩ := mem_filter.mp hz
      obtain ⟨j,hj,r⟩ := h x mx y my z mz xy xz yz
      rcases mem_insert.mp hj with rfl|m
      · exact False.elim (three _ _ _ _ ax ay az r)
      · exact ⟨j,m,r⟩
    have each (x : W n) : (∑ a : Fin 3, if x i ≠ a then 1 else 0 : ℕ) = 2 := by
      rw [sum_boole]
      have eq : (univ.filter fun a => x i ≠ a) = univ.erase (x i) := by
        ext a; simp [ne_comm]
      rw [eq,card_erase_of_mem (mem_univ _)]
      simp
    have count : (∑ a : Fin 3, (F.filter fun x => x i ≠ a).card) = F.card*2 := by
      calc
        _ = ∑ a : Fin 3, ∑ x ∈ F, if x i ≠ a then 1 else 0 := by simp only [sum_boole,Nat.cast_id]
        _ = _ := by rw [sum_comm,sum_congr rfl (fun x _ => each x),sum_const,smul_eq_mul]
    have le := sum_le_sum (s := (univ : Finset (Fin 3))) fun a _ => cap a
    rw [count,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at le
    rw [card_insert_of_notMem hi,roundedCap]
    omega

def liftBound (n : ℕ) (m : ℚ) := 1 + 8*(3/4:ℚ)^n*m^2

theorem bootstrap (h : Trifferent C) {m : ℚ} (b : density C ≤ m) :
    density C ≤ liftBound n m :=
  (pair_density h).trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (density_bounds h).1 b 2)
      (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _))) _)

set_option maxHeartbeats 4000000 in
theorem strict_all (h : Trifferent C) : (n:ℚ)*density C^2 < 32 := by
  by_cases high : 29 ≤ n
  · exact strict_signed h high
  have finish (m : ℚ) (b : density C ≤ m) (q : (n:ℚ)*m^2 < 32) :
      (n:ℚ)*density C^2 < 32 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (density_bounds h).1 b 2)
      (Nat.cast_nonneg n)) q
  by_cases low : n ≤ 12
  · have cap : C.card ≤ roundedCap n := by
      simpa using restrict_cap univ C (fun x hx y hy z hz xy xz yz => by
        obtain ⟨i,r⟩ := h x hx y hy z hz xy xz yz
        exact ⟨i,mem_univ _,r⟩)
    apply finish ((roundedCap n:ℚ)*(2/3:ℚ)^n)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast cap) (pow_nonneg (by norm_num) _))
    interval_cases n <;> decide +kernel
  · apply finish _ (bootstrap h (bootstrap h (bootstrap h (density_bounds h).2)))
    interval_cases n <;> decide +kernel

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
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
    Real.sq_sqrt (Nat.cast_nonneg n)] at b
  linarith only [b,qr]

end Trifference
