import Core

/-! Rate transfer to codes with many compatible triples at every anchor. -/
namespace ProofAtlas500.Trifference
open Finset

def blocks (n : ℕ) := (univ : Finset (Fin n)).powersetCard (n/100)

def pressured (n : ℕ) (C : Finset (Word n)) := far n C ∧ Dense C (blocks n)

private theorem stretch {a b c d m k : ℕ} (hab : b ≤ a) (ha : 0 < a)
    (h : c * a^k ≤ d * b^k) (hm : m ≤ k) : c * a^m ≤ d * b^m := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos ha (n := k-m))
  rw [mul_assoc,← pow_add,Nat.add_sub_of_le hm]
  apply h.trans
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  calc
    _ = b^m * b^(k-m) := by rw [← pow_add,Nat.add_sub_of_le hm]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab _)

set_option exponentiation.threshold 2000 in
private theorem base_estimate {n : ℕ} (hn : 400 ≤ n) :
    2^(n/400) * 3^(n-n/100) * 4000^n ≤ 2^(n-n/100) * 5997^n := by
  let t := n/400
  let m := n-n/100
  let j := n-4*t
  have hstep : 2 * 12000^796 * 4000^4 ≤ 11994^796 * 5997^4 := by decide
  have hk : (2^t * 4000^(4*t)) * 12000^(796*t) ≤ 5997^(4*t) * 11994^(796*t) := by
    simp only [pow_mul, ← mul_pow]
    apply Nat.pow_le_pow_left
    nlinarith only [hstep]
  have hj : j ≤ 796*t := by unfold j t; omega
  have e : 2^t * 3^j * 4000^n ≤ 2^j * 5997^n := by
    have ht := stretch (by decide) (by decide) hk hj
    have en : n = j+4*t := by unfold j t; omega
    rw [show 12000 = 3*4000 by decide, show 11994 = 2*5997 by decide, mul_pow,mul_pow] at ht
    rw [en,pow_add,pow_add]
    convert ht using 1 <;> ring
  have hm : m ≤ j := by unfold m j t; omega
  change 2^t * 3^m * 4000^n ≤ 2^m * 5997^n
  rw [mul_right_comm, mul_comm (2^m)]
  rw [mul_right_comm, mul_comm (2^j)] at e
  exact stretch (by decide) (by decide) e hm

/-- The discarded part has a strictly smaller exponential base. -/
theorem discard {n : ℕ} (hn : 400 ≤ n) {C : Finset (Word n)}
    (hc : Trifferent C) (hf : far n C) :
    ∃ B ⊆ C, Trifferent B ∧ pressured n B ∧
      (C.card - B.card) * 4000^n ≤ 4*5997^n := by
  have hs : ∀ S ∈ blocks n, S.card = n/100 := fun _ h => (mem_powersetCard.mp h).2
  have he : (blocks n).Nonempty := powersetCard_nonempty.mpr (by simp; omega)
  obtain ⟨B,sub,ht,hd,hr,hb⟩ := peel hn hs he hc hf
  refine ⟨B,sub,ht,⟨hd,hr⟩,?_⟩
  let m := n-n/100
  have gap : (C.card - B.card) * 2^m ≤ 4*2^(n/400)*3^m := by
    unfold m
    rw [Nat.sub_mul]
    omega
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 2) (n := m))
  rw [mul_right_comm]
  apply (Nat.mul_le_mul_right _ gap).trans
  rw [mul_assoc 4, mul_assoc 4, mul_assoc 4, mul_comm (5997^n)]
  exact Nat.mul_le_mul_left _ (base_estimate hn)

/-- Explicit consequence without the mask or truncation definitions. -/
def hasFans {n : ℕ} (C : Finset (Word n)) (S : Finset (Fin n)) (x : Word n) : Prop :=
  ∃ Y ⊆ C.erase x, 2^(n/8) ≤ Y.card ∧ ∀ y ∈ Y,
    ∃ Z ⊆ (C.erase x).erase y, 2^(n/20) < Z.card ∧
      ∀ z ∈ Z, (rain x y z).Nonempty ∧ rain x y z ⊆ S ∧
        distOff S x y ≤ distOff S x z ∧ scale n ≤ (extra S x y z).card

open scoped Classical in
theorem fans_everywhere {n : ℕ} (hn : 400 ≤ n) {C : Finset (Word n)}
    (hc : Trifferent C) (hp : pressured n C) (x) (hx : x ∈ C) :
    2^(n/400) * ((blocks n).filter fun S => ¬hasFans C S x).card ≤ (blocks n).card := by
  apply le_trans _ (hp.2 x hx)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro S h
  obtain ⟨hs,hno⟩ := mem_filter.mp h
  have sz : S.card = n/100 := (mem_powersetCard.mp hs).2
  refine mem_filter.mpr ⟨hs, fun hr => hno ?_⟩
  refine ⟨rich C S x, filter_subset .., many hn hp.1 sz hx hr, ?_⟩
  intro y hy
  obtain ⟨hy,large⟩ := mem_filter.mp hy
  obtain ⟨hyx,hy⟩ := mem_erase.mp hy
  refine ⟨fan C S x y, ?_,large,?_⟩
  · intro z hz
    obtain ⟨hz,hne,_⟩ := mem_filter.mp hz
    obtain ⟨hzy,hz⟩ := mem_erase.mp hz
    exact mem_erase.mpr ⟨hzy,mem_erase.mpr ⟨hne,hz⟩⟩
  intro z hz
  have g := gap hn hp.1 sz hy hz
  obtain ⟨hz,hne,d,r⟩ := mem_filter.mp hz
  obtain ⟨hzy,hz⟩ := mem_erase.mp hz
  obtain ⟨i,hi⟩ := hc x hx y hy z hz (Ne.symm hyx) (Ne.symm hne) (Ne.symm hzy)
  exact ⟨⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩,r,d,g⟩

/-- Combine expurgation and the simultaneous block estimate in a single
subcode. The two deletions have a combined cost of 5 (5997/4000)^n. -/
theorem core_bound {n : ℕ} (hn : 400 ≤ n) {C : Finset (Word n)} (hc : Trifferent C) :
    ∃ B ⊆ C, Trifferent B ∧ pressured n B ∧
      (C.card - B.card) * 4000^n ≤ 5*5997^n := by
  obtain ⟨A,sub,ht,hd,hg⟩ := expurgate hc (7*n/50)
  have hv : (ball n (7*n/50)).card * 4000^n ≤ 5997^n :=
    entropy_test (p := 7) (q := 43) (by decide) (by decide) (by decide) n
  obtain ⟨B,hsub,hB,hp,hb⟩ := discard hn ht hd
  refine ⟨B,hsub.trans sub,hB,hp,?_⟩
  have g : C.card - B.card ≤ (ball n (7*n/50)).card + (A.card - B.card) := by omega
  apply (Nat.mul_le_mul_right _ g).trans
  rw [add_mul]
  omega

theorem pressure_iff {a b : ℕ} (ha : 5997*b ≤ 4000*a) :
    Bound free a b ↔ Bound pressured a b := by
  constructor
  · rintro ⟨c,N,h⟩
    exact ⟨c,N,fun n hn C ht _ => h n hn C ht trivial⟩
  rintro ⟨c,N,h⟩
  refine ⟨c+5,max N 400,?_⟩
  intro n hn C hc _
  obtain ⟨B,sub,ht,hp,hb⟩ := core_bound (by omega) hc
  have gap : (C.card - B.card) * b^n ≤ 5*a^n := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 4000) (n := n))
    rw [mul_right_comm]
    apply (Nat.mul_le_mul_right _ hb).trans
    rw [mul_assoc, mul_assoc, ← mul_pow, ← mul_pow, mul_comm a]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha _)
  have h' := h n (by omega) B ht hp
  rw [Nat.sub_mul] at gap
  rw [add_mul]
  omega

theorem strict_pressure_iff : BeatsElias free ↔ BeatsElias pressured := by
  constructor
  · rintro ⟨a,b,hb,he,c,N,h⟩
    exact ⟨a,b,hb,he,c,N,fun n hn C hc _ => h n hn C hc trivial⟩
  · rintro ⟨a,b,hb,he,h⟩
    by_cases ha : 5997*b ≤ 4000*a
    · exact ⟨a,b,hb,he,(pressure_iff ha).mpr h⟩
    refine ⟨5997,4000,by decide,by decide,(pressure_iff (by decide)).mpr ?_⟩
    obtain ⟨c,N,hc⟩ := h
    refine ⟨c,N,?_⟩
    intro n hn C ht hf
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hb (n := n))
    rw [mul_right_comm, mul_assoc c, ← mul_pow]
    apply (Nat.mul_le_mul_right _ (hc n hn C ht hf)).trans
    rw [mul_assoc, ← mul_pow, mul_comm a, mul_comm 5997 b]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) _)

#print axioms discard
#print axioms fans_everywhere
#print axioms core_bound
#print axioms pressure_iff
#print axioms strict_pressure_iff
end ProofAtlas500.Trifference
