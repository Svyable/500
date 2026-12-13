import Spectrum

namespace ProofAtlas500.Trifference
open Finset

set_option exponentiation.threshold 2000 in
private theorem estimate {n : ℕ} (hn : 9000 ≤ n) :
    2^(5*(n/900)) * 3^(n-n/100) * 4000^n ≤ 2^(n-n/100) * 5999^n := by
  let t := n/900
  let m := n-n/100
  let j := n-9*t
  have hstep : 2^5 * 4000^9 * 12000^981 ≤ 5999^9 * 11998^981 := by decide
  have hk : (2^(5*t) * 4000^(9*t)) * 12000^(981*t) ≤ 5999^(9*t) * 11998^(981*t) := by
    simp only [pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left hstep _
  have hj : j ≤ 981*t := by unfold j t; omega
  have e : 2^(5*t) * 3^j * 4000^n ≤ 2^j * 5999^n := by
    have ht := stretch (by decide) (by decide) hk hj
    have en : n = j+9*t := by unfold j t; omega
    rw [show 12000 = 3*4000 by decide, show 11998 = 2*5999 by decide, mul_pow,mul_pow] at ht
    rw [en,pow_add,pow_add]
    convert ht using 1 <;> ring
  have hm : m ≤ j := by unfold m j t; omega
  change 2^(5*t) * 3^m * 4000^n ≤ 2^m * 5999^n
  rw [mul_right_comm, mul_comm (2^m)]
  rw [mul_right_comm, mul_comm (2^j)] at e
  exact stretch (by decide) (by decide) e hm

variable {n : ℕ} {C B : Finset (Word n)} {S : Finset (Fin n)}

theorem diverse_mono (sub : B ⊆ C) (S : Finset (Fin n)) (x : Word n) :
    diverse B S x ⊆ diverse C S x := by
  intro y hy
  obtain ⟨hy,h⟩ := mem_filter.mp hy
  refine mem_filter.mpr ⟨erase_subset_erase _ sub hy,h.trans_le (card_le_card ?_)⟩
  intro T ht
  obtain ⟨ht,hg⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨ht,hg.trans_le (card_le_card
    (filter_subset_filter _ (erase_subset_erase _ (erase_subset_erase _ sub))))⟩

/-- Every prescribed block works, with an exponentially small (relative
to the Elias scale) exceptional set of anchors. No distance assumption. -/
theorem diversity_bound (hn : 9000 ≤ n) (hc : Trifferent C) (hs : S.card = n/100) :
    (C.filter fun x => (diverse C S x).card < 2^(n/8)).card * 4000^n ≤
      257 * 5999^n := by
  obtain ⟨B,sub,ht,hd,hg⟩ := expurgate hc (7*n/50)
  have hv : (ball n (7*n/50)).card * 4000^n ≤ 5997^n :=
    entropy_test (p := 7) (q := 43) (by decide) (by decide) (by decide) n
  let E := fun A : Finset (Word n) => A.filter fun x => (diverse A S x).card < 2^(n/8)
  have e : E C ⊆ (C \ B) ∪ E B := by
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    by_cases h : x ∈ B
    · exact mem_union_right _ (mem_filter.mpr ⟨h,lt_of_le_of_lt (card_le_card
        (diverse_mono sub S x)) he⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩)
  have h1 : (C \ B).card * 4000^n ≤ 5999^n := by
    rw [card_sdiff_of_subset sub]
    apply le_trans _ (hv.trans (Nat.pow_le_pow_left (by decide) _))
    exact Nat.mul_le_mul_right _ (by omega)
  have h2 : (E B).card * 4000^n ≤ 256 * 5999^n := by
    have he := exceptional (by omega) ht hd hs
    rw [hs,width,pow_add] at he
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 2) (n := n-n/100))
    rw [mul_right_comm]
    apply (Nat.mul_le_mul_right _ he).trans
    convert Nat.mul_le_mul_left 256 (estimate hn) using 1 <;> ring
  apply (Nat.mul_le_mul_right _ ((card_le_card e).trans (card_union_le ..))).trans
  rw [add_mul]
  omega

def deficient (n : ℕ) (C : Finset (Word n)) : Prop :=
  ∃ S : Finset (Fin n), S.card = n/100 ∧ ∀ x ∈ C, (diverse C S x).card < 2^(n/8)

theorem deficient_beats : BeatsElias deficient := by
  refine ⟨5999,4000,by decide,by decide,257,9000,?_⟩
  rintro n hn C hc ⟨S,hs,h⟩
  have he := diversity_bound hn hc hs
  rwa [filter_true_of_mem h] at he

#print axioms diversity_bound
#print axioms deficient_beats
end ProofAtlas500.Trifference
