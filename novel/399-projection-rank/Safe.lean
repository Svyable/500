import Network

/-! Simultaneous avoidance of the partner and third-word lists. -/
namespace ProofAtlas500.Trifference.Network
open Finset
variable {n : ℕ} {C : Finset (Word n)} {x y z q : Word n} {S : Block n}

def excluded (S : Block n) (L : Lists n) (x y : Word n) :=
  (S.powerset.biUnion (L.Z x y)).filter fun z => scale n ≤ (extra S x y z).card

def forbidden (C : Finset (Word n)) (S : Block n) (L : Lists n) (x : Word n) :=
  (C.erase x).biUnion fun y => (excluded S L x y).biUnion fun z =>
    pairMasks S x y ∩ accepts S z

def usable (C : Finset (Word n)) (S : Block n) (L : Lists n) (x : Word n) :=
  accepts S x \ (((C.erase x) ∩ L.Y x).biUnion (pairMasks S x) ∪ forbidden C S L x)

def good (C : Finset (Word n)) (S : Block n) (L : Lists n) (q : Word n) :=
  C.filter fun x => q ∈ usable C S L x

private theorem cheap (hs : S.card = n/100) (L : Lists n) (x y : Word n) :
    4 * 2^S.card * ((excluded S L x y).biUnion fun z =>
      pairMasks S x y ∩ accepts S z).card ≤ (pairMasks S x y).card := by
  have hc : (excluded S L x y).card ≤ 2^(n/20) := by
    apply (card_filter_le ..).trans
    apply card_biUnion_le.trans
    apply (sum_le_card_nsmul _ _ (2^(n/25)) (fun T _ => L.smallZ x y T)).trans
    rw [smul_eq_mul,card_powerset,hs,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have localBound (z) (hz : z ∈ excluded S L x y) :
      2^(scale n) * (pairMasks S x y ∩ accepts S z).card ≤ (pairMasks S x y).card :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (mem_filter.mp hz).2)).trans (extra_count S x y z)
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0 < 2) (n := n/20))
  have fact : 2^(n/20) * (4 * 2^S.card) = 2^(scale n) := by
    rw [hs,mul_comm 4,← mul_assoc,← pow_add,scale,pow_add _ _ 2]
    rfl
  rw [← mul_assoc,fact]
  apply (Nat.mul_le_mul_left _ card_biUnion_le).trans
  rw [mul_sum]
  apply (sum_le_card_nsmul _ _ _ localBound).trans
  rw [smul_eq_mul]
  exact Nat.mul_le_mul_right _ hc

theorem usable_size (hn : 9000 ≤ n) (hc : Trifferent C) (hf : far n C)
    (hs : S.card = n/100) (L : Lists n) (hx : x ∈ C) :
    2^(n-S.card) ≤ 2 * (usable C S L x).card := by
  have hz : 4 * (forbidden C S L x).card ≤ 2^(n-S.card) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0 < 2) (n := S.card))
    rw [← pow_add,Nat.add_sub_of_le (by omega : S.card ≤ n),← mul_assoc,mul_comm _ 4]
    apply (Nat.mul_le_mul_left _ card_biUnion_le).trans
    rw [mul_sum]
    exact (sum_le_sum fun y _ => cheap hs L x y).trans (partial_packing hc S hx)
  let Y := (C.erase x) ∩ L.Y x
  have hy : 4 * (Y.biUnion (pairMasks S x)).card ≤ 2^(n-S.card) := by
    have hi (y) (h : y ∈ Y) : (pairMasks S x y).card ≤ 2^(n-7*n/50) := by
      obtain ⟨ne,hy⟩ := mem_erase.mp (mem_inter.mp h).1
      have := hf x hx y hy (Ne.symm ne)
      have := card_le_card_sdiff_add_card (s := supp x y) (t := S)
      rw [pair_size]
      unfold distOff
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have h := card_biUnion_le.trans (sum_le_card_nsmul _ _ _ hi)
    rw [smul_eq_mul] at h
    have hu : Y.card ≤ 2^(n/8) := (card_le_card inter_subset_right).trans (L.smallY x)
    apply (Nat.mul_le_mul_left _ (h.trans (Nat.mul_le_mul_right _ hu))).trans
    rw [← pow_add,show (4:ℕ) = 2^2 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h := card_le_card_sdiff_add_card (s := accepts S x)
    (t := Y.biUnion (pairMasks S x) ∪ forbidden C S L x)
  have := card_union_le (Y.biUnion (pairMasks S x)) (forbidden C S L x)
  rw [accepts_size] at h
  unfold usable
  change _ ≤ 2 * (accepts S x \ (Y.biUnion (pairMasks S x) ∪ forbidden C S L x)).card
  omega

theorem inside {L : Lists n} (hx : x ∈ good C S L q) : x ∈ liveBox C S q :=
  mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_sdiff.mp (mem_filter.mp hx).2).1⟩

theorem noY {L : Lists n} (hx : x ∈ good C S L q) (hy : y ∈ good C S L q)
    (ne : x ≠ y) : y ∉ L.Y x := by
  intro h
  apply (mem_sdiff.mp (mem_filter.mp hx).2).2
  exact mem_union_left _ (mem_biUnion.mpr ⟨y,mem_inter.mpr
    ⟨mem_erase.mpr ⟨Ne.symm ne,(mem_filter.mp hy).1⟩,h⟩,mem_inter.mpr
      ⟨(mem_filter.mp (inside hx)).2,(mem_filter.mp (inside hy)).2⟩⟩)

theorem noZ {L : Lists n} (hx : x ∈ good C S L q) (hy : y ∈ good C S L q)
    (hz : z ∈ good C S L q) (ne : x ≠ y)
    (hg : scale n ≤ (extra S x y z).card) : z ∉ L.Z x y (rain x y z) := by
  intro h
  have a := (mem_filter.mp (inside hx)).2
  have b := (mem_filter.mp (inside hy)).2
  have c := (mem_filter.mp (inside hz)).2
  have he : z ∈ excluded S L x y := mem_filter.mpr
    ⟨mem_biUnion.mpr ⟨_,mem_powerset.mpr (shared a b c),h⟩,hg⟩
  apply (mem_sdiff.mp (mem_filter.mp hx).2).2
  exact mem_union_right _ (mem_biUnion.mpr ⟨y,mem_erase.mpr ⟨Ne.symm ne,(mem_filter.mp hy).1⟩,
    mem_biUnion.mpr ⟨z,he,mem_inter.mpr ⟨mem_inter.mpr ⟨a,b⟩,c⟩⟩⟩)

theorem large_good {K : ℕ} (hn : 9000 ≤ n) (hc : Trifferent C) (hf : far n C)
    (hs : S.card = n/100) (L : Lists n)
    (hg : 2 * K * 3^(n-S.card) < C.card * 2^(n-S.card)) :
    ∃ q, K < (good C S L q).card := by
  by_contra! h
  have e : ∑ x ∈ C, (usable C S L x).card = ∑ q ∈ masks S, (good C S L q).card := by
    have he (x) : usable C S L x = (masks S).filter fun q => q ∈ usable C S L x := by
      ext q
      exact ⟨fun h => mem_filter.mpr ⟨allowed (mem_sdiff.mp h).1,h⟩,fun h => (mem_filter.mp h).2⟩
    conv_lhs => arg 2; ext x; rw [he x]
    simp only [good,card_filter]
    exact sum_comm
  have hb := sum_le_sum (s := C) fun _ hx => usable_size hn hc hf hs L hx
  rw [sum_const,smul_eq_mul,← mul_sum,e] at hb
  apply hg.not_ge
  apply hb.trans
  apply (Nat.mul_le_mul_left _ (sum_le_card_nsmul _ _ _ (fun q _ => h q))).trans
  rw [smul_eq_mul,masks_size]
  exact le_of_eq (by ring)

#print axioms large_good
end ProofAtlas500.Trifference.Network
