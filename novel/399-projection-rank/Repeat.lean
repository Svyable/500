import Pressure

/-! A sufficient condition for an exponential saving, expressed solely
in terms of repetitions of one exact set of rainbow coordinates. -/
namespace ProofAtlas500.Trifference
open Finset
variable {n : ℕ} {C : Finset (Word n)} {x y : Word n} {S : Finset (Fin n)}

/-- Multiplicity for a fixed pair and a fixed rainbow set. -/
def multiplicity (C : Finset (Word n)) (x y : Word n) (T : Finset (Fin n)) :=
  (((C.erase x).erase y).filter fun z => rain x y z = T).card

theorem repeat_set (hs : S.card = n/100) (hr : y ∈ rich C S x) :
    ∃ T ⊆ S, 2^(n/25) < multiplicity C x y T := by
  by_contra! h
  have allIn : ∀ z ∈ fan C S x y, rain x y z ∈ S.powerset :=
    fun _ hz => mem_powerset.mpr (mem_filter.mp hz).2.2.2
  have hg := sum_card_fiberwise_eq_card_filter (fan C S x y) S.powerset (rain x y)
  rw [filter_true_of_mem allIn] at hg
  have hu (T) (ht : T ∈ S.powerset) :
      ((fan C S x y).filter fun z => rain x y z = T).card ≤ 2^(n/25) := by
    apply le_trans _ (h T (mem_powerset.mp ht))
    unfold multiplicity
    apply card_le_card
    apply filter_subset_filter
    intro z hz
    obtain ⟨hz,hx,_⟩ := mem_filter.mp hz
    obtain ⟨hy,hz⟩ := mem_erase.mp hz
    exact mem_erase.mpr ⟨hy,mem_erase.mpr ⟨hx,hz⟩⟩
  have hb := sum_le_card_nsmul S.powerset _ _ hu
  rw [hg,smul_eq_mul,card_powerset,hs,← pow_add] at hb
  exact (not_lt_of_ge (hb.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show n/100+n/25 ≤ n/20 by omega)))) (mem_filter.mp hr).2

open scoped Classical in
/-- The original code need not satisfy any distance condition.
Above the threshold, one subcode works for all x, with the same large
pool of witnesses available in the original code. -/
theorem repeated {n : ℕ} (hn : 400 ≤ n) {C : Finset (Word n)}
    (hc : Trifferent C) :
    ∃ B ⊆ C, Trifferent B ∧ far n B ∧
      (C.card - B.card)*4000^n ≤ 5*5997^n ∧
      ∀ x ∈ B, 2^(n/400) * ((blocks n).filter fun S =>
        ¬ ∃ Y ⊆ B.erase x, 2^(n/8) ≤ Y.card ∧ ∀ y ∈ Y,
          ∃ T ⊆ S, T.Nonempty ∧ 2^(n/25) < multiplicity B x y T).card ≤
        (blocks n).card := by
  obtain ⟨B,sub,ht,hp,hsize⟩ := core_bound hn hc
  refine ⟨B,sub,ht,hp.1,hsize,?_⟩
  intro x hx
  apply le_trans _ (hp.2 x hx)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro S hs
  obtain ⟨hs,hno⟩ := mem_filter.mp hs
  have sz : S.card = n/100 := (mem_powersetCard.mp hs).2
  refine mem_filter.mpr ⟨hs, fun hr => hno ?_⟩
  refine ⟨rich B S x, filter_subset .., many hn hp.1 sz hx hr,?_⟩
  intro y hy
  obtain ⟨T,hT,hbig⟩ := repeat_set sz hy
  refine ⟨T,hT,?_,hbig⟩
  obtain ⟨hyx,hy⟩ := mem_erase.mp (mem_filter.mp hy).1
  obtain ⟨z,hz⟩ := card_pos.mp (lt_trans (Nat.pow_pos (by decide : 0 < 2)) hbig)
  obtain ⟨hz0,e⟩ := mem_filter.mp hz
  rw [← e]
  obtain ⟨hzy,hz⟩ := mem_erase.mp hz0
  obtain ⟨hzx,hz⟩ := mem_erase.mp hz
  obtain ⟨i,h⟩ := ht x hx y hy z hz (Ne.symm hyx) (Ne.symm hzx) (Ne.symm hzy)
  exact ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩

/-- Uniform cap on the number of third words realizing a small, nonempty
exact rainbow set. -/
def fewRepeats (n : ℕ) (C : Finset (Word n)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ∀ T : Finset (Fin n), T.Nonempty → T.card ≤ n/100 →
    multiplicity C x y T ≤ 2^(n/25)

theorem sparse_bound (hn : 400 ≤ n) (hc : Trifferent C) (h : fewRepeats n C) :
    C.card * 4000^n ≤ 5*5997^n := by
  classical
  obtain ⟨B,sub,_,_,he,hb⟩ := repeated hn hc
  suffices B = ∅ by simpa [this] using he
  by_contra hne
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr hne
  have p := hb x hx
  have hno (S) (hs : S ∈ blocks n) :
      ¬ ∃ Y ⊆ B.erase x, 2^(n/8) ≤ Y.card ∧ ∀ y ∈ Y,
        ∃ T ⊆ S, T.Nonempty ∧ 2^(n/25) < multiplicity B x y T := by
    rintro ⟨Y,hY,hcard,hh⟩
    obtain ⟨y,hy⟩ := card_pos.mp ((Nat.pow_pos (by decide : 0 < 2)).trans_le hcard)
    obtain ⟨T,hT,ht,hbig⟩ := hh y hy
    obtain ⟨hne',hy⟩ := mem_erase.mp (hY hy)
    have sz : S.card = n/100 := (mem_powersetCard.mp hs).2
    have small := h x (sub hx) y (sub hy) (Ne.symm hne') T ht ((card_le_card hT).trans_eq sz)
    apply (not_lt_of_ge (le_trans _ small)) hbig
    apply card_le_card
    exact filter_subset_filter _ (erase_subset_erase _ (erase_subset_erase _ sub))
  rw [filter_true_of_mem hno] at p
  have pos : (blocks n).Nonempty := powersetCard_nonempty.mpr (by simp; omega)
  have g : 2 ≤ 2^(n/400) := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 1 ≤ n/400 by omega)
  have := Nat.mul_le_mul_right (blocks n).card g
  have := card_pos.mpr pos
  omega

theorem sparse_beats : BeatsElias fewRepeats :=
  ⟨5997,4000,by decide,by decide,5,400,fun _ hn _ hc h => sparse_bound hn hc h⟩

#print axioms repeat_set
#print axioms repeated
#print axioms sparse_bound
#print axioms sparse_beats
end ProofAtlas500.Trifference
