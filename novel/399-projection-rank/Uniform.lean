import Collective

/-! One large subcode supporting closed families through each remaining
word on almost all blocks, with an explicit deletion budget. -/
namespace ProofAtlas500.Trifference.Network
open Finset
open scoped Classical
variable {n : ℕ} {A C : Finset (Word n)} {x : Word n} {S : Block n}

theorem transfer {F : Family n} (h : Closed C S F) (sub : A ⊆ C)
    (suppF : ∀ B ∈ F, B ⊆ A) : Closed A S F := by
  have he (x y : Word n) : A.filter (Realizes F x y) = C.filter (Realizes F x y) := by
    apply Subset.antisymm (filter_subset_filter _ sub)
    intro z hz
    obtain ⟨_,hr⟩ := mem_filter.mp hz
    obtain ⟨B,hB,_,_,hz'⟩ := hr.2.2.2
    exact mem_filter.mpr ⟨suppF B hB hz',hr⟩
  refine ⟨h.1,fun B hb => ⟨suppF B hb,(h.2.1 B hb).2⟩,?_,?_,?_⟩
  · intro B hb x hx
    apply (h.2.2.1 B hb x hx).trans_le
    apply card_le_card
    intro y hy
    obtain ⟨_,hr⟩ := mem_filter.mp hy
    obtain ⟨D,hd,_,hy'⟩ := hr.2
    exact mem_filter.mpr ⟨suppF D hd hy',hr⟩
  · intro a b hab
    rw [labels,he]
    exact h.2.2.2.1 a b hab
  · intro a b c hab
    apply (h.2.2.2.2 a b c hab).trans_le
    apply card_le_card
    intro z hz
    obtain ⟨_,hr,e⟩ := mem_filter.mp hz
    obtain ⟨B,hB,_,_,hz'⟩ := hr.2.2.2
    exact mem_filter.mpr ⟨suppF B hB hz',hr,e⟩

theorem enlarge {F : Family n} (h : Closed A S F) (sub : A ⊆ C) : Closed C S F := by
  refine ⟨h.1,fun B hb => ⟨(h.2.1 B hb).1.trans sub,(h.2.1 B hb).2⟩,?_,?_,?_⟩
  · exact fun B hb a ha => (h.2.2.1 B hb a ha).trans_le
      (card_le_card (filter_subset_filter _ sub))
  · exact fun a b hab => (h.2.2.2.1 a b hab).trans_le
      (card_le_card (image_mono _ (filter_subset_filter _ sub)))
  exact fun a b c hab => (h.2.2.2.2 a b c hab).trans_le
    (card_le_card (filter_subset_filter _ sub))

def Active (C : Finset (Word n)) (S : Block n) (x : Word n) : Prop :=
  ∃ F, Closed C S F ∧ ∃ B ∈ F, x ∈ B

noncomputable def misses (C : Finset (Word n)) (x : Word n) :=
  (blocks n).filter fun S => ¬ Active C S x

def packed (n : ℕ) (C : Finset (Word n)) : Prop :=
  far n C ∧ ∀ x ∈ C, 2^(n/10000) * (misses C x).card ≤ (blocks n).card

private noncomputable def freeSets (C : Finset (Word n)) (S : Block n) :=
  C.powerset.filter fun A => ¬ ∃ F, Closed A S F

private noncomputable def budget (C : Finset (Word n)) (S : Block n) :=
  (freeSets C S).sup Finset.card

private theorem step (hx : x ∈ C) (S : Block n) :
    (if ¬Active C S x then 1 else 0) + budget (C.erase x) S ≤ budget C S := by
  have hne : (freeSets (C.erase x) S).Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),?_⟩⟩
    rintro ⟨F,h⟩
    obtain ⟨B,hb⟩ := h.1
    have := card_le_card (h.2.1 B hb).1
    have := (h.2.1 B hb).2.1
    simp_all
  obtain ⟨A,ha,hm⟩ := exists_max_image _ Finset.card hne
  have h : budget (C.erase x) S ≤ A.card := Finset.sup_le hm
  obtain ⟨ha,hA⟩ := mem_filter.mp ha
  have sub := mem_powerset.mp ha
  have s := sub.trans (erase_subset ..)
  split
  next hn =>
    have hb : insert x A ∈ freeSets C S := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx s),?_⟩
      rintro ⟨F,hf⟩
      apply hA
      refine ⟨F,transfer hf (subset_insert ..) ?_⟩
      intro B hB a hu
      rcases mem_insert.mp ((hf.2.1 B hB).1 hu) with rfl|g
      · exact False.elim (hn ⟨F,enlarge hf (insert_subset hx s),B,hB,hu⟩)
      exact g
    apply le_trans _ (le_sup (f := Finset.card) hb)
    rw [card_insert_of_notMem (show x ∉ A from fun e => notMem_erase x C (sub e))]
    omega
  next =>
    rw [zero_add]
    exact h.trans (le_sup (f := Finset.card) (s := freeSets C S)
      (mem_filter.mpr ⟨mem_powerset.mpr s,hA⟩))

private theorem remove (hf : far n C) :
    ∃ B ⊆ C, packed n B ∧ (C.card-B.card) * (blocks n).card ≤
      2^(n/10000) * ∑ S ∈ blocks n, budget C S := by
  induction C using strongInductionOn with
  | _ C ih =>
    by_cases e : packed n C
    · exact ⟨C,Subset.refl _,e,by simp⟩
    have no : ¬∀ x ∈ C, 2^(n/10000) * (misses C x).card ≤ (blocks n).card :=
      fun h => e ⟨hf,h⟩
    push Not at no
    obtain ⟨x,hx,h⟩ := no
    have sub := erase_subset x C
    obtain ⟨B,hB,goodB,hb⟩ := ih _ (erase_ssubset hx)
      (fun a ha b hg => hf a (sub ha) b (sub hg))
    refine ⟨B,hB.trans sub,goodB,?_⟩
    have g := sum_le_sum (s := blocks n) (fun S _ => step hx S)
    rw [sum_add_distrib,← card_filter] at g
    have hg := Nat.mul_le_mul_left (2^(n/10000)) g
    rw [mul_add] at hg
    unfold misses at h
    have hcard := card_le_card hB
    rw [show C.card-B.card = ((C.erase x).card-B.card) + 1 by
      have := card_erase_add_one hx; omega,add_mul,one_mul]
    rw [add_comm]
    exact (Nat.add_le_add h.le hb).trans hg

set_option exponentiation.threshold 11000 in
private theorem stretch_rate (n : ℕ) : 2^(n/10000) * 11998^n ≤ 11999^n := by
  have h : 2 * 11998^10000 ≤ 11999^10000 := by decide
  let t := n/10000
  let u := n%10000
  have e : n = 10000*t + u := by unfold t u; omega
  change 2^t * 11998^n ≤ 11999^n
  rw [e,pow_add,pow_add,pow_mul,pow_mul,← mul_assoc,← mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left h _) (Nat.pow_le_pow_left (by decide) _)

theorem uniform (hn : 9000 ≤ n) (hc : Trifferent C) :
    ∃ B ⊆ C, Trifferent B ∧ packed n B ∧
      (C.card - B.card) * 8000^n ≤ (loss+1)*11999^n := by
  obtain ⟨A,sub,ht,hd,hg⟩ := expurgate hc (7*n/50)
  have hv : (ball n (7*n/50)).card * 4000^n ≤ 5997^n :=
    entropy_test (p := 7) (q := 43) (by decide) (by decide) (by decide) n
  obtain ⟨B,hB,hp,hb⟩ := remove hd
  have sb := hB.trans sub
  refine ⟨B,sb,fun a ha b h c g => hc a (sb ha) b (sb h) c (sb g),hp,?_⟩
  have h1 (S) (hs : S ∈ blocks n) : budget A S * 4000^n ≤ loss * 5999^n := by
    have hne : (freeSets A S).Nonempty := by
      refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),?_⟩⟩
      rintro ⟨F,h⟩
      obtain ⟨D,hD⟩ := h.1
      have := card_le_card (h.2.1 D hD).1
      have := (h.2.1 D hD).2.1
      simp_all
    obtain ⟨D,hD,hm⟩ := exists_max_image _ Finset.card hne
    apply (Nat.mul_le_mul_right _ (show budget A S ≤ D.card from Finset.sup_le hm)).trans
    obtain ⟨hs',no⟩ := mem_filter.mp hD
    have s := mem_powerset.mp hs'
    exact le_of_not_gt fun big => no (force hn
      (C := D) (fun a ha b h c g => ht a (s ha) b (s h) c (s g))
      (fun a ha b h => hd a (s ha) b (s h)) (mem_powersetCard.mp hs).2 big)
  have h2 : (A.card-B.card)*4000^n ≤ 2^(n/10000)*(loss*5999^n) := by
    have pos : (blocks n).Nonempty := powersetCard_nonempty.mpr (by simp; omega)
    apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr pos)
    rw [mul_right_comm]
    apply (Nat.mul_le_mul_right _ hb).trans
    rw [mul_assoc, sum_mul, mul_assoc, mul_comm (loss * _)]
    exact Nat.mul_le_mul_left _ (by rw [← smul_eq_mul]; exact sum_le_card_nsmul _ _ _ h1)
  have h3 : (C.card-B.card)*4000^n ≤ 2^(n/10000)*((loss+1)*5999^n) := by
    have e := Nat.mul_le_mul_right (4000^n) (show C.card-B.card ≤
      (ball n (7*n/50)).card + (A.card-B.card) by omega)
    apply e.trans
    rw [add_mul,add_mul,one_mul,mul_add]
    have h4 := (hv.trans (Nat.pow_le_pow_left (by decide : 5997 ≤ 5999) n)).trans
      (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0 < 2) (n := n/10000)))
    omega
  rw [show 8000 = 4000*2 by decide,mul_pow,← mul_assoc]
  apply (Nat.mul_le_mul_right _ h3).trans
  rw [mul_left_comm _ (loss+1),mul_assoc (loss+1),mul_assoc,← mul_pow]
  exact Nat.mul_le_mul_left _ (stretch_rate n)

theorem network_iff {a b : ℕ} (ha : 11999*b ≤ 8000*a) :
    Bound free a b ↔ Bound packed a b := by
  constructor
  · rintro ⟨c,N,h⟩
    exact ⟨c,N,fun n hn C ht _ => h n hn C ht trivial⟩
  rintro ⟨c,N,h⟩
  refine ⟨c+(loss+1),max N 9000,?_⟩
  intro n hn C hc _
  obtain ⟨B,sub,ht,hp,hb⟩ := uniform (by omega) hc
  have gap : (C.card - B.card) * b^n ≤ (loss+1)*a^n := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 8000) (n := n))
    rw [mul_right_comm]
    apply (Nat.mul_le_mul_right _ hb).trans
    rw [mul_assoc, mul_assoc, ← mul_pow, ← mul_pow, mul_comm a]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha _)
  have h' := h n (by omega) B ht hp
  rw [Nat.sub_mul] at gap
  rw [add_mul]
  omega

theorem strict_network_iff : BeatsElias free ↔ BeatsElias packed := by
  constructor
  · rintro ⟨a,b,hb,he,c,N,h⟩
    exact ⟨a,b,hb,he,c,N,fun n hn C hc _ => h n hn C hc trivial⟩
  · rintro ⟨a,b,hb,he,h⟩
    by_cases ha : 11999*b ≤ 8000*a
    · exact ⟨a,b,hb,he,(network_iff ha).mpr h⟩
    refine ⟨11999,8000,by decide,by decide,(network_iff (by decide)).mpr ?_⟩
    obtain ⟨c,N,hc⟩ := h
    refine ⟨c,N,?_⟩
    intro n hn C ht hf
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hb (n := n))
    rw [mul_right_comm, mul_assoc c, ← mul_pow]
    apply (Nat.mul_le_mul_right _ (hc n hn C ht hf)).trans
    rw [mul_assoc, ← mul_pow, mul_comm a, mul_comm 11999 b]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) _)

#print axioms uniform
#print axioms network_iff
#print axioms strict_network_iff
end ProofAtlas500.Trifference.Network
