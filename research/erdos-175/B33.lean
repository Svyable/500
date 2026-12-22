import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace B33
open Finset

def Hit (n : ℕ) := ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ^ 2 ∣ (2 * n).choose n

theorem twoCarries {p n i j : ℕ} (hp : p.Prime) (ho : Odd p)
    (hi : 0 < i) (hij : i < j)
    (a : p^i ≤ n % p^i + n % p^i) (b : p^j ≤ n % p^j + n % p^j) : Hit n := by
  refine ⟨p, hp, ho, ?_⟩
  rw [two_mul, hp.pow_dvd_iff_le_factorization (Nat.choose_pos (by omega)).ne',
    Nat.factorization_choose' (b := Nat.log p (n+n) + j + 1) hp (by omega)]
  apply one_lt_card.mpr
  exact ⟨i, mem_filter.mpr ⟨mem_Ico.mpr (by omega), a⟩,
    j, mem_filter.mpr ⟨mem_Ico.mpr (by omega), b⟩, by omega⟩

def Good (x y q : ℕ) : Prop := q ≤ x % q + x % q ∧ x % q + (y - x) ≤ q
instance (x y q : ℕ) : Decidable (Good x y q) := by unfold Good; infer_instance

theorem liftCarry {x y q n : ℕ} (h : Good x y q) (hx : x ≤ n) (hy : n < y) :
    q ≤ n % q + n % q := by
  unfold Good at h
  have e : n % q = x % q + (n-x) := by
    calc
      _ = (x + (n-x)) % q := by rw [Nat.add_sub_of_le hx]
      _ = (x % q + (n-x)) % q := by rw [Nat.mod_add_mod]
      _ = _ := Nat.mod_eq_of_lt (by omega)
  omega

theorem block {n x y : ℕ} (p i j : ℕ) (hx : x ≤ n) (hy : n < y)
    (h : p.Prime ∧ p % 2 = 1 ∧ 0 < i ∧ i < j ∧ Good x y (p^i) ∧ Good x y (p^j)) :
    Hit n := by
  obtain ⟨hp,ho,hi,hij,a,b⟩ := h
  exact twoCarries hp (Nat.odd_iff.mpr ho) hi hij (liftCarry a hx hy) (liftCarry b hx hy)

theorem bridge {n : ℕ} (ha : 787 ≤ n) (hb : n < 2082) : Hit n := by
  by_cases h847 : n < 847
  · exact block (x := 787) (y := 847) 11 2 3 (by omega) (by omega) (by decide)
  by_cases h861 : n < 861
  · exact block (x := 847) (y := 861) 41 1 2 (by omega) (by omega) (by decide)
  by_cases h891 : n < 891
  · exact block (x := 861) (y := 891) 3 4 5 (by omega) (by omega) (by decide)
  by_cases h902 : n < 902
  · exact block (x := 891) (y := 902) 41 1 2 (by omega) (by omega) (by decide)
  by_cases h903 : n < 903
  · exact block (x := 902) (y := 903) 7 1 3 (by omega) (by omega) (by decide)
  by_cases h912 : n < 912
  · exact block (x := 903) (y := 912) 19 1 2 (by omega) (by omega) (by decide)
  by_cases h968 : n < 968
  · exact block (x := 912) (y := 968) 11 2 3 (by omega) (by omega) (by decide)
  by_cases h1000 : n < 1000
  · exact block (x := 968) (y := 1000) 5 3 4 (by omega) (by omega) (by decide)
  by_cases h1007 : n < 1007
  · exact block (x := 1000) (y := 1007) 19 1 2 (by omega) (by omega) (by decide)
  by_cases h1029 : n < 1029
  · exact block (x := 1007) (y := 1029) 7 2 3 (by omega) (by omega) (by decide)
  by_cases h1089 : n < 1089
  · exact block (x := 1029) (y := 1089) 11 2 3 (by omega) (by omega) (by decide)
  by_cases h1125 : n < 1125
  · exact block (x := 1089) (y := 1125) 5 3 4 (by omega) (by omega) (by decide)
  by_cases h1458 : n < 1458
  · exact block (x := 1125) (y := 1458) 3 6 7 (by omega) (by omega) (by decide)
  by_cases h1521 : n < 1521
  · exact block (x := 1458) (y := 1521) 13 2 3 (by omega) (by omega) (by decide)
  by_cases h1539 : n < 1539
  · exact block (x := 1521) (y := 1539) 3 4 7 (by omega) (by omega) (by decide)
  by_cases h1558 : n < 1558
  · exact block (x := 1539) (y := 1558) 41 1 2 (by omega) (by omega) (by decide)
  by_cases h1715 : n < 1715
  · exact block (x := 1558) (y := 1715) 7 3 4 (by omega) (by omega) (by decide)
  by_cases h1875 : n < 1875
  · exact block (x := 1715) (y := 1875) 5 4 5 (by omega) (by omega) (by decide)
  exact block (x := 1875) (y := 2082) 3 6 7 (by omega) (by omega) (by decide)

set_option maxHeartbeats 4000000 in
theorem boundary : ¬ Hit 786 := by
  rintro ⟨p,hp,ho,hd⟩
  have hv := (hp.pow_dvd_iff_le_factorization (Nat.choose_pos (by decide)).ne').mp hd
  have hl : p < 40 := by
    by_contra! h
    have hh : 2*786 < p^2 := by nlinarith
    have hu : ((2*786).choose 786).factorization p ≤ 1 :=
      Nat.factorization_choose_le_one hh
    omega
  have hlog : Nat.log p (786+786) < 12 := by
    apply Nat.log_lt_of_lt_pow (by decide)
    exact lt_of_lt_of_le (by decide : 786+786 < 2^12) (Nat.pow_le_pow_left hp.two_le _)
  rw [two_mul, Nat.factorization_choose' hp hlog] at hv
  obtain ⟨i,hi,j,hj,hne⟩ := one_lt_card.mp hv
  simp only [mem_filter, mem_Ico] at hi hj
  have test : ∀ q : Fin 40, q.val.Prime → q.val % 2 = 1 →
      ∀ a b : Fin 12, 0 < a.val → 0 < b.val →
      q.val^a.val ≤ 786 % q.val^a.val + 786 % q.val^a.val →
      q.val^b.val ≤ 786 % q.val^b.val + 786 % q.val^b.val → a.val = b.val := by
    decide +kernel
  rw [Nat.odd_iff] at ho
  exact hne (test ⟨p,hl⟩ hp ho ⟨i,hi.1.2⟩ ⟨j,hj.1.2⟩
    hi.1.1 hj.1.1 hi.2 hj.2)

/-- Granville and Ramaré, Theorem 1*, in an integer form. -/
def GR : Prop := ∀ n : ℕ, 2082 ≤ n →
  ∃ p : ℕ, p.Prime ∧ n ≤ 5 * p^2 ∧ p^2 ∣ (2 * n).choose n

theorem last_of_GR (gr : GR) : IsGreatest {n : ℕ | ¬ Hit n} 786 := by
  refine ⟨boundary, ?_⟩
  intro n hn
  by_contra! h
  apply hn
  by_cases hsmall : n < 2082
  · exact bridge h hsmall
  obtain ⟨p,hp,hbound,hd⟩ := gr n (by omega)
  exact ⟨p,hp,hp.odd_of_ne_two (by rintro rfl; norm_num at hbound; omega),hd⟩

#print axioms bridge
#print axioms boundary
#print axioms last_of_GR
end B33
