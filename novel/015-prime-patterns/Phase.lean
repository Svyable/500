import Bitmap

/-!
Lower bounds for failed primality tests, even when a bounded number of
nonprimes is allowed. A column of bits in positions divisible by q can
be counted modulo 2^q - 1. Wraparound only weakens a lower bound.
-/
namespace PrimePatterns.Phase
open Finset Bitmap
set_option exponentiation.threshold 131072

private theorem ones {q i : ℕ} (hd : q ∣ i) :
    2 ^ i ≡ 1 [MOD 2 ^ q - 1] := by
  have h : 1 ≡ 2 ^ q [MOD 2 ^ q - 1] :=
    (Nat.modEq_iff_dvd' (Nat.two_pow_pos _)).mpr (dvd_refl _)
  obtain ⟨k, rfl⟩ := hd
  rw [Nat.pow_mul]
  simpa using h.symm.pow k

private theorem block_count {y q : ℕ} (h : ∀ i, y.testBit i = true → q ∣ i) (n : ℕ) :
    (y % 2^n) % (2^q-1) ≤ (points n y).card := by
  induction n with
  | zero => rw [Nat.pow_zero, Nat.mod_one, Nat.zero_mod]; exact Nat.zero_le _
  | succ n ih =>
    unfold points at *
    rw [range_add_one, filter_insert, Nat.mod_pow_succ]
    rcases Nat.mod_two_eq_zero_or_one (y / 2^n) with hh | hh
    · have he : y.testBit n ≠ true := by simp [Nat.testBit_eq_decide_div_mod_eq, hh]
      rw [ite_eq_right he, hh, Nat.mul_zero, Nat.add_zero]
      exact ih
    · have he : y.testBit n = true := by simp [Nat.testBit_eq_decide_div_mod_eq, hh]
      have hm := (ones (h n he)).add_left (y % 2^n)
      have hf : n ∉ (range n).filter (fun i => y.testBit i) :=
        fun hin => notMem_range_self (mem_filter.mp hin).1
      rw [ite_eq_left he, card_insert_of_notMem hf, hh, Nat.mul_one]
      unfold Nat.ModEq at hm
      rw [hm, ← Nat.mod_add_mod (y % 2^n)]
      exact le_trans (Nat.mod_le _ _) (Nat.add_le_add_right ih _)

def failed (A : Finset ℕ) (x p : ℕ) :=
  A.filter fun h => 97 < h ∧ p ∣ x+h

def column (y b q k : ℕ) := (y >>> b) &&& row q k

def lower (y b q k : ℕ) :=
  column y b q k % 2^131072 % (2^q-1)

theorem lower_bound {x y p b q : ℕ} (k : ℕ) (hq : 0 < q) (hp : p ∣ q)
    (hb : 97 < b) (he : p ∣ x+b) (hy : y < 2^131072) :
    lower y b q k ≤ (failed (points 131072 y) x p).card := by
  have spec (i : ℕ) (hi : (column y b q k).testBit i = true) :
      y.testBit (b+i) = true ∧ q ∣ i := by
    rw [column, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight, row_spec hq] at hi
    exact ⟨hi.1, hi.2.2⟩
  apply le_trans (block_count (fun i hi => (spec i hi).2) 131072)
  apply card_le_card_of_injOn (b + ·) _ (fun _ _ _ _ h => Nat.add_left_cancel h)
  intro i hi
  obtain ⟨ht,hd⟩ := spec i (mem_filter.mp hi).2
  have hl : b+i < 131072 := by
    by_contra! h
    have hh := Nat.testBit_lt_two_pow (lt_of_lt_of_le hy (Nat.pow_le_pow_right
      (by decide : 0 < 2) h))
    rw [hh] at ht
    exact Bool.false_ne_true ht
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hl,ht⟩, hb.trans_le (Nat.le_add_right b i),
    by rw [← Nat.add_assoc]; exact Nat.dvd_add he (dvd_trans hp hd)⟩

private theorem failed_sub {A : Finset ℕ} {p : ℕ} (x : ℕ) (hp : Nat.Prime p) (hl : p ≤ 97) :
    failed A x p ⊆ misses A x := by
  intro a ha
  obtain ⟨ham, hlt, hd⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨ham, fun h => (h.eq_one_or_self_of_dvd p hd).elim hp.ne_one (by omega)⟩

/-- Two distinct failed congruences can share at most one offset in
each block of pq consecutive positions. -/
theorem overlap {A : Finset ℕ} (x : ℕ) {p q : ℕ} (h : Nat.Coprime p q)
    (inside : ∀ a ∈ A, a ≤ 130951) :
    (failed A x p ∩ failed A x q).card ≤ 130951 / (p*q) + 1 := by
  let S := failed A x p ∩ failed A x q
  have hm : Set.MapsTo (fun a : ℕ => a / (p*q)) ↑S ↑(range (130951/(p*q)+1)) := by
    intro a ha
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (inside a (mem_filter.mp (mem_inter.mp ha).1).1)))
  have inj : Set.InjOn (fun a : ℕ => a / (p*q)) ↑S := by
    intro a ha b hb he
    have hit (u : ℕ) (hu : u ∈ S) : x+u ≡ 0 [MOD p*q] :=
      (Nat.modEq_and_modEq_iff_modEq_mul h).mp
        ⟨Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp (mem_inter.mp hu).1).2.2,
         Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp (mem_inter.mp hu).2).2.2⟩
    have hab : a ≡ b [MOD p*q] :=
      Nat.ModEq.add_left_cancel' x ((hit a ha).trans (hit b hb).symm)
    change a/(p*q) = b/(p*q) at he
    exact Nat.ext_div_modEq he hab
  simpa only [card_range] using card_le_card_of_injOn _ hm inj

def primes : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]

def modulus : ℕ := 2305567963945518424753102147331756070

private def step : ℕ → ℕ
  | 2 => 16
  | 3 => 27
  | 5 => 25
  | 7 => 49
  | p => p

private def floorCount : ℕ → ℕ
  | 59 => 207
  | 61 => 196
  | 67 => 173
  | 71 => 168
  | 73 => 162
  | 79 => 148
  | 83 => 139
  | 89 => 130
  | 97 => 120
  | _ => 225

def check (y : ℕ) : Bool :=
  primes.all fun p =>
    decide (Nat.Prime p ∧ p ≤ 97 ∧ 0 < step p ∧ p ∣ step p) &&
      (List.range p).all fun i =>
        decide ((98+i) % p = 62990 % p ∨
          floorCount p ≤ lower y (98+i) (step p) (Nat.log2 (131072 / step p) + 1))

set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

private theorem pair_cost {p q : ℕ} (hp : p ∈ primes) (hq : q ∈ primes)
    (hne : p ≠ q) (lp : floorCount p ≤ 224) (lq : floorCount q ≤ 224) :
    224 + (130951 / (p*q) + 1) < floorCount p + floorCount q := by
  have all : ∀ a ∈ primes, ∀ b ∈ primes, a ≠ b → floorCount a ≤ 224 → floorCount b ≤ 224 →
      224 + (130951 / (a*b) + 1) < floorCount a + floorCount b := by decide +kernel
  exact all p hp q hq hne lp lq

private theorem cost_of_exception {y x p : ℕ} (hc : check y = true)
    (hy : y < 2^131072) (hp : p ∈ primes) (bad : ¬ p ∣ x + 62990) :
    Nat.Prime p ∧ p ≤ 97 ∧ floorCount p ≤ (failed (points 131072 y) x p).card := by
  have ht := List.all_eq_true.mp hc p hp
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ht
  obtain ⟨⟨hpr,hl,hq,hpq⟩,hf⟩ := ht
  obtain ⟨i,hi,hdiv⟩ := neg_residue (x+98) p hpr.pos
  rw [Nat.add_assoc] at hdiv
  have h := of_decide_eq_true (hf i (List.mem_range.mpr hi))
  refine ⟨hpr,hl,?_⟩
  rcases h with he | hb
  · have heq : 98+i ≡ 62990 [MOD p] := he
    exact False.elim (bad (Nat.modEq_zero_iff_dvd.mp
      ((heq.add_left x).symm.trans (Nat.modEq_zero_iff_dvd.mpr hdiv))))
  · exact le_trans hb (lower_bound _ hq hpq (by omega) hdiv hy)

/-- The exception, if any, has to be above 53. -/
theorem forced {y x p : ℕ} (hc : check y = true) (hy : y < 2^131072)
    (hm : (misses (points 131072 y) x).card ≤ 224)
    (hp : p ∈ primes) (hl : p ≤ 53) : p ∣ x + 62990 := by
  by_contra hbad
  obtain ⟨hpr,h97,hcost⟩ := cost_of_exception hc hy hp hbad
  have big : ∀ p ∈ primes, p ≤ 53 → 224 < floorCount p := by decide +kernel
  exact Nat.not_lt_of_ge (hcost.trans ((card_le_card (failed_sub x hpr h97)).trans hm))
    (big p hp hl)

/-- Losing two different small-prime congruences exceeds the entire budget.
For larger primes in the table, a singleton loss alone can fit. -/
theorem unique_exception {y x : ℕ} (hc : check y = true) (hy : y < 2^131072)
    (hi : ∀ a ∈ points 131072 y, a ≤ 130951)
    (hm : (misses (points 131072 y) x).card ≤ 224)
    {p q : ℕ} (hp : p ∈ primes) (hq : q ∈ primes)
    (bp : ¬ p ∣ x + 62990) (bq : ¬ q ∣ x + 62990) : p = q := by
  by_contra hne
  obtain ⟨pp,lp,hp'⟩ := cost_of_exception hc hy hp bp
  obtain ⟨pq,lq,hq'⟩ := cost_of_exception hc hy hq bq
  let A := points 131072 y
  have sp : failed A x p ⊆ misses A x := failed_sub x pp lp
  have sq : failed A x q ⊆ misses A x := failed_sub x pq lq
  have ht := pair_cost hp hq hne (hp'.trans ((card_le_card sp).trans hm))
    (hq'.trans ((card_le_card sq).trans hm))
  have hu := (card_le_card (union_subset sp sq)).trans hm
  have hb := overlap x ((Nat.coprime_primes pp pq).mpr hne) hi
  have he := card_union_add_card_inter (failed A x p) (failed A x q)
  dsimp only [A] at hu he
  omega

/-- The permitted phases form at most one exceptional prime factor
of a fixed primorial. This is a necessary condition on an actual shift. -/
theorem restrict {y x : ℕ} (hc : check y = true) (hy : y < 2^131072)
    (hi : ∀ a ∈ points 131072 y, a ≤ 130951)
    (hm : (misses (points 131072 y) x).card ≤ 224) :
    ∃ p ∈ primes, modulus ∣ p * (x + 62990) := by
  have aux : ∃ p ∈ primes, ∀ q ∈ primes, q ∣ p * (x+62990) := by
    by_cases he : ∃ p ∈ primes, ¬ p ∣ x+62990
    · obtain ⟨p,hp,hbad⟩ := he
      refine ⟨p,hp,?_⟩
      intro q hq
      by_cases h : q ∣ x+62990
      · exact dvd_mul_of_dvd_right h _
      rw [unique_exception hc hy hi hm hq hp h hbad]
      exact dvd_mul_right _ _
    · push Not at he
      exact ⟨2, by decide +kernel, fun q hq => dvd_mul_of_dvd_right (he q hq) _⟩
  obtain ⟨p,hp,h⟩ := aux
  refine ⟨p,hp,?_⟩
  rw [show modulus = primes.prod by decide +kernel, ← Nat.modEq_zero_iff_dvd]
  have co : primes.Pairwise Nat.Coprime := by decide +kernel
  exact (Nat.modEq_list_prod_iff co).mpr (fun i =>
    Nat.modEq_zero_iff_dvd.mpr (h _ (primes.get_mem i)))

theorem bound {x : ℕ} (h : ∃ p ∈ primes, modulus ∣ p * (x + 62990)) :
    23768741896345550770650537601358310 ≤ x + 62990 := by
  obtain ⟨p,hp,hd⟩ := h
  have hp' : ∀ p ∈ primes, 0 < p ∧ p ≤ 97 := by decide +kernel
  obtain ⟨hpos,hle⟩ := hp' _ hp
  have hm := Nat.le_trans (Nat.le_of_dvd (Nat.mul_pos hpos (Nat.succ_pos _)) hd)
    (Nat.mul_le_mul_right _ hle)
  unfold modulus at hm
  omega

end PrimePatterns.Phase
