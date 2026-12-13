import Boxes

/-! Abundant third words after fixing a set of possible rainbow positions. -/
namespace ProofAtlas500.Trifference
open Finset
variable {n : ℕ} {C : Finset (Word n)} {S : Finset (Fin n)}
  {x y z : Word n}

def fan (C : Finset (Word n)) (S : Finset (Fin n)) (x y : Word n) :=
  (C.erase y).filter fun z => z ≠ x ∧ distOff S x y ≤ distOff S x z ∧ rain x y z ⊆ S

def rich (C : Finset (Word n)) (S : Finset (Fin n)) (x : Word n) :=
  (C.erase x).filter fun y => 2^(n/20) < (fan C S x y).card

def covered (C : Finset (Word n)) (S : Finset (Fin n)) (x : Word n) :=
  (rich C S x).biUnion (pairMasks S x)

def richAt (C : Finset (Word n)) (S : Finset (Fin n)) (x : Word n) : Prop :=
  2^(n-S.card) ≤ 4 * (covered C S x).card

def scale (n : ℕ) := n/20 + n/100 + 2

theorem gap (hn : 400 ≤ n) (hf : far n C) (hs : S.card = n/100)
    (hy : y ∈ C) (hz : z ∈ fan C S x y) :
    scale n ≤ (extra S x y z).card := by
  obtain ⟨hz,_,hd,hr⟩ := mem_filter.mp hz
  obtain ⟨ne,hz⟩ := mem_erase.mp hz
  have hg := hf y hy z hz (Ne.symm ne)
  have ht := triangle_bits S x y z hd
  rw [sdiff_eq_empty_iff_subset.mpr hr,card_empty] at ht
  have h := card_le_card_sdiff_add_card (s := supp y z) (t := S)
  unfold distOff at ht
  unfold scale
  omega

private def clash (C : Finset (Word n)) (S : Finset (Fin n)) (x y : Word n) :=
  (fan C S x y).biUnion fun z => pairMasks S x y ∩ accepts S z

theorem thin_subset {A : Finset (Word n)} (sub : A ⊆ fan C S x y) (hn : 400 ≤ n) (hf : far n C) (hs : S.card = n/100)
    (hy : y ∈ C) (hsmall : A.card ≤ 2^(n/20)) :
    4 * 2^S.card * (A.biUnion fun z => pairMasks S x y ∩ accepts S z).card ≤ (pairMasks S x y).card := by
  have localBound (z) (hz : z ∈ A) :
      2^(scale n) * (pairMasks S x y ∩ accepts S z).card ≤ (pairMasks S x y).card :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (gap hn hf hs hy (sub hz)))).trans (extra_count S x y z)
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0 < 2) (n := n/20))
  have fact : 2^(n/20) * (4 * 2^S.card) = 2^(scale n) := by
    rw [hs, mul_comm 4, ← mul_assoc, ← pow_add, scale, pow_add _ _ 2]
    rfl
  rw [← mul_assoc, fact]
  apply (Nat.mul_le_mul_left _ card_biUnion_le).trans
  rw [mul_sum]
  apply (sum_le_card_nsmul _ _ _ localBound).trans
  rw [smul_eq_mul]
  exact Nat.mul_le_mul_right _ hsmall

private theorem thin (hn : 400 ≤ n) (hf : far n C) (hs : S.card = n/100)
    (hy : y ∈ C) (hsmall : (fan C S x y).card ≤ 2^(n/20)) :
    4 * 2^S.card * (clash C S x y).card ≤ (pairMasks S x y).card := by
  exact thin_subset (Subset.refl _) hn hf hs hy hsmall

def rare (C : Finset (Word n)) (S : Finset (Fin n)) (x : Word n) :=
  ((C.erase x) \ rich C S x).biUnion (clash C S x)

theorem rare_bound (hn : 400 ≤ n) (hc : Trifferent C) (hf : far n C)
    (hs : S.card = n/100) (hx : x ∈ C) :
    4 * (rare C S x).card ≤ 2^(n-S.card) := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0 < 2) (n := S.card))
  rw [← pow_add, Nat.add_sub_of_le (by omega : S.card ≤ n), ← mul_assoc, mul_comm _ 4]
  unfold rare
  apply (Nat.mul_le_mul_left _ card_biUnion_le).trans
  rw [mul_sum]
  apply le_trans _ (partial_packing hc S hx)
  apply le_trans _ (sum_le_sum_of_subset (show (C.erase x) \ rich C S x ⊆ C.erase x from sdiff_subset))
  apply sum_le_sum
  intro y hy
  obtain ⟨hy,hr⟩ := mem_sdiff.mp hy
  apply thin hn hf hs (mem_erase.mp hy).2
  exact le_of_not_gt fun he => hr (mem_filter.mpr ⟨hy,he⟩)

def liveBox (C : Finset (Word n)) (S : Finset (Fin n)) (q : Word n) :=
  C.filter fun x => q ∈ accepts S x

/-- In a box containing x and two other words, choose the nearer of those
two outside S. The other is a third word in its fan. -/
theorem collision {q : Word n} (hx : x ∈ liveBox C S q)
    (hbig : 2 < (liveBox C S q).card) : q ∈ covered C S x ∪ rare C S x := by
  have h : 1 < ((liveBox C S q).erase x).card := by rw [card_erase_of_mem hx]; omega
  obtain ⟨y,hy,z,hz,hne⟩ := one_lt_card.mp h
  have usePair (a b) (ha : a ∈ (liveBox C S q).erase x) (hb : b ∈ (liveBox C S q).erase x)
      (ne : a ≠ b) (hd : distOff S x a ≤ distOff S x b) :
      q ∈ covered C S x ∪ rare C S x := by
    obtain ⟨hax,ha⟩ := mem_erase.mp ha
    obtain ⟨hbx,hb⟩ := mem_erase.mp hb
    obtain ⟨ha,hqa⟩ := mem_filter.mp ha
    obtain ⟨hb,hqb⟩ := mem_filter.mp hb
    have hqx := (mem_filter.mp hx).2
    have hp : q ∈ pairMasks S x a := mem_inter.mpr ⟨hqx,hqa⟩
    by_cases hrich : a ∈ rich C S x
    · exact mem_union_left _ (mem_biUnion.mpr ⟨a,hrich,hp⟩)
    have hfan : b ∈ fan C S x a := mem_filter.mpr
      ⟨mem_erase.mpr ⟨Ne.symm ne,hb⟩,hbx,hd,shared hqx hqa hqb⟩
    exact mem_union_right _ (mem_biUnion.mpr ⟨a,mem_sdiff.mpr
      ⟨mem_erase.mpr ⟨hax,ha⟩,hrich⟩,mem_biUnion.mpr ⟨b,hfan,mem_inter.mpr ⟨hp,hqb⟩⟩⟩)
  rcases le_total (distOff S x y) (distOff S x z) with e | e
  · exact usePair y z hy hz hne e
  · exact usePair z y hz hy (Ne.symm hne) e

theorem count_partners {Y : Finset (Word n)} (sub : Y ⊆ C.erase x) (hn : 400 ≤ n) (hf : far n C) (hs : S.card = n/100)
    (hx : x ∈ C) (hr : 2^(n-S.card) ≤ 4 * (Y.biUnion (pairMasks S x)).card) : 2^(n/8) ≤ Y.card := by
  let a := n - (7*n/50)
  have h (y) (hy : y ∈ Y) : (pairMasks S x y).card ≤ 2^a := by
    obtain ⟨hne,hy⟩ := mem_erase.mp (sub hy)
    have hd := hf x hx y hy (Ne.symm hne)
    have := card_le_card_sdiff_add_card (s := supp x y) (t := S)
    rw [pair_size]
    unfold a distOff
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hv : (Y.biUnion (pairMasks S x)).card ≤ Y.card * 2^a := by
    exact card_biUnion_le.trans (by rw [← smul_eq_mul]; exact sum_le_card_nsmul _ _ _ h)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 4 * 2^a from Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
  rw [mul_left_comm, mul_left_comm _ 4, ← pow_add, show (4:ℕ) = 2^2 by decide, ← pow_add]
  apply le_trans _ (le_trans hr (Nat.mul_le_mul_left 4 hv))
  apply Nat.pow_le_pow_right (by decide)
  unfold a
  omega

theorem many (hn : 400 ≤ n) (hf : far n C) (hs : S.card = n/100)
    (hx : x ∈ C) (hr : richAt C S x) : 2^(n/8) ≤ (rich C S x).card := by
  exact count_partners (filter_subset ..) hn hf hs hx hr

#print axioms rare_bound
#print axioms collision
#print axioms many
end ProofAtlas500.Trifference
