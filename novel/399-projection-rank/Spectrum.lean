import Repeat

/-! Count distinct frequently realized rainbow sets inside one block. -/
namespace ProofAtlas500.Trifference
open Finset
variable {n : ℕ} {C Z : Finset (Word n)} {x y z w q : Word n} {S W T : Finset (Fin n)}

def popular (C : Finset (Word n)) (x y : Word n) (S : Finset (Fin n)) :=
  S.powerset.filter fun T => 2^(n/25) < multiplicity C x y T

def diverse (C : Finset (Word n)) (S : Finset (Fin n)) (x : Word n) :=
  (C.erase x).filter fun y => 2^(n/900) < (popular C x y S).card

private def light (C : Finset (Word n)) (S : Finset (Fin n)) (x y : Word n) :=
  (fan C S x y).filter fun z => multiplicity C x y (rain x y z) ≤ 2^(n/25)

private def bad (C : Finset (Word n)) (S : Finset (Fin n)) (x : Word n) :=
  (C.erase x).biUnion fun y => (light C S x y).biUnion fun z =>
    pairMasks S x y ∩ accepts S z

private theorem light_size (hs : S.card = n/100) :
    (light C S x y).card ≤ 2^(n/20) := by
  have ha : ∀ z ∈ light C S x y, rain x y z ∈ S.powerset :=
    fun _ hz => mem_powerset.mpr (mem_filter.mp (mem_filter.mp hz).1).2.2.2
  have hg := sum_card_fiberwise_eq_card_filter (light C S x y) S.powerset (rain x y)
  rw [filter_true_of_mem ha] at hg
  have hu (T) (_ : T ∈ S.powerset) :
      ((light C S x y).filter fun z => rain x y z = T).card ≤ 2^(n/25) := by
    by_cases h : multiplicity C x y T ≤ 2^(n/25)
    · apply le_trans _ h
      apply card_le_card
      apply filter_subset_filter
      intro z hz
      obtain ⟨hz,hx,_⟩ := mem_filter.mp (mem_filter.mp hz).1
      obtain ⟨hy,hz⟩ := mem_erase.mp hz
      exact mem_erase.mpr ⟨hy,mem_erase.mpr ⟨hx,hz⟩⟩
    have he : ∀ z ∈ light C S x y, ¬ rain x y z = T := by
      rintro z hz rfl
      exact h (mem_filter.mp hz).2
    rw [filter_false_of_mem he,card_empty]
    exact Nat.zero_le _
  have hb := sum_le_card_nsmul S.powerset _ _ hu
  rw [hg,smul_eq_mul,card_powerset,hs,← pow_add] at hb
  exact hb.trans (Nat.pow_le_pow_right (by decide) (by omega))

private theorem bad_bound (hn : 400 ≤ n) (hc : Trifferent C) (hf : far n C)
    (hs : S.card = n/100) (hx : x ∈ C) :
    4 * (bad C S x).card ≤ 2^(n-S.card) := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0 < 2) (n := S.card))
  rw [← pow_add, Nat.add_sub_of_le (by omega : S.card ≤ n), ← mul_assoc, mul_comm _ 4]
  unfold bad
  apply (Nat.mul_le_mul_left _ card_biUnion_le).trans
  rw [mul_sum]
  apply le_trans _ (partial_packing hc S hx)
  exact sum_le_sum fun y hy =>
    thin_subset (filter_subset ..) hn hf hs (mem_erase.mp hy).2 (light_size hs)

theorem same_set (he : rain x y z = rain x y w) :
    Disjoint (rain x z w) (supp x y) := by
  refine disjoint_left.mpr fun i hi hj => ?_
  have h := show i ∈ rain x y z ↔ i ∈ rain x y w by rw [he]
  have aux : ∀ a b c d : Fin 3, a ≠ b → a ≠ c → a ≠ d → c ≠ d →
      (b ≠ c ↔ b ≠ d) → False := by decide
  obtain ⟨ac,ad,cd⟩ := (mem_filter.mp hi).2
  have ab := (mem_filter.mp hj).2
  exact aux _ _ _ _ ab ac ad cd (by simpa [rain,ab,ac,ad] using h)

/-- Packing using only the coordinates where triples through x can separate. -/
private theorem restricted (hc : Trifferent C) (hx : x ∈ C) (hz : Z ⊆ C.erase x)
    (hr : ∀ z ∈ Z, ∀ w ∈ Z, rain x z w ⊆ W) :
    ∑ z ∈ Z, (pairMasks Wᶜ x z).card ≤ 2^W.card := by
  have dis : (↑Z : Set (Word n)).PairwiseDisjoint (pairMasks Wᶜ x) := by
    intro z h w g ne
    obtain ⟨nz,hz'⟩ := mem_erase.mp (hz h)
    obtain ⟨nw,hw'⟩ := mem_erase.mp (hz g)
    refine disjoint_left.mpr fun p hp hp' => ?_
    obtain ⟨i,hi⟩ := hc x hx z hz' w hw' (Ne.symm nz) (Ne.symm nw) ne
    have hj : i ∈ rain x z w := mem_filter.mpr ⟨mem_univ _,hi⟩
    obtain ⟨ha,hb⟩ := mem_inter.mp hp
    exact mem_compl.mp (shared ha hb (mem_inter.mp hp').2 hj) (hr z h w g hj)
  rw [← card_biUnion dis]
  have sub : Z.biUnion (pairMasks Wᶜ x) ⊆ accepts Wᶜ x :=
    biUnion_subset_iff_forall_subset.mpr fun _ _ => inter_subset_left
  have := card_le_univ W
  simp only [Fintype.card_fin] at this
  apply (card_le_card sub).trans
  rw [accepts_size,card_compl,Fintype.card_fin,Nat.sub_sub_self this]

theorem box_fiber (hc : Trifferent C) (hx : x ∈ liveBox C S q)
    (hz : Z ⊆ (liveBox C S q).erase x) (ht : ∀ z ∈ Z, rain x y z = T) :
    Z.card ≤ 2^(S \ supp x y).card := by
  have hsub : Z ⊆ C.erase x := hz.trans (erase_subset_erase _ (filter_subset ..))
  have hr (z) (h : z ∈ Z) (w) (g : w ∈ Z) : rain x z w ⊆ S \ supp x y := by
    have hq := shared (mem_filter.mp hx).2 (mem_filter.mp (mem_erase.mp (hz h)).2).2
      (mem_filter.mp (mem_erase.mp (hz g)).2).2
    exact fun _ hi => mem_sdiff.mpr ⟨hq hi,disjoint_left.mp
      (same_set ((ht z h).trans (ht w g).symm)) hi⟩
  apply le_trans _ (restricted hc (mem_filter.mp hx).1 hsub hr)
  simpa using (sum_le_sum (s := Z) (f := fun _ => 1)
    (g := fun z => (pairMasks (S \ supp x y)ᶜ x z).card)
    (fun z _ => by rw [pair_size]; exact Nat.one_le_pow _ _ (by decide)))

def width (n : ℕ) := 5*(n/900)+5

private theorem near_bound (hc : Trifferent C) (hx : x ∈ liveBox C S q)
    (k : ℕ) :
    (((liveBox C S q).erase x).filter fun y => distOff Sᶜ x y ≤ k).card ≤ 2^k := by
  let Z := ((liveBox C S q).erase x).filter fun y => distOff Sᶜ x y ≤ k
  have hz : Z ⊆ (liveBox C S q).erase x := filter_subset ..
  have hsub : Z ⊆ C.erase x := hz.trans (erase_subset_erase _ (filter_subset ..))
  have hr (z) (h : z ∈ Z) (w) (g : w ∈ Z) : rain x z w ⊆ S :=
    shared (mem_filter.mp hx).2 (mem_filter.mp (mem_erase.mp (hz h)).2).2
      (mem_filter.mp (mem_erase.mp (hz g)).2).2
  have h := restricted hc (mem_filter.mp hx).1 hsub hr
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 2) (n := S.card))
  change Z.card * 2^S.card ≤ _
  rw [← smul_eq_mul,← sum_const]
  apply le_trans _ (Nat.mul_le_mul_left _ h)
  rw [mul_sum]
  apply sum_le_sum
  intro z hz'
  have he : distOff Sᶜ x z ≤ k := (mem_filter.mp hz').2
  have hh : S.card ≤ n := by simpa using card_le_univ S
  rw [pair_size,card_compl,Fintype.card_fin,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem large_box (hc : Trifferent C) (hs : S.card = n/100)
    (hx : x ∈ liveBox C S q) (hg : q ∉ bad C S x)
    (hbig : 4 * 2^(width n) < (liveBox C S q).card) :
    q ∈ (diverse C S x).biUnion (pairMasks S x) := by
  let k := width n
  let A := (liveBox C S q).erase x
  let D := A \ A.filter fun y => distOff Sᶜ x y ≤ k
  have hd : 2^k + 1 < D.card := by
    have hb := near_bound hc hx k
    have h := card_le_card_sdiff_add_card (s := A)
      (t := A.filter fun y => distOff Sᶜ x y ≤ k)
    change A.card ≤ D.card + _ at h
    change (A.filter fun y => distOff Sᶜ x y ≤ k).card ≤ _ at hb
    have ha : A.card + 1 = (liveBox C S q).card := card_erase_add_one hx
    change 4 * 2^k < _ at hbig
    have := Nat.pow_pos (by decide : 0 < 2) (n := k)
    omega
  obtain ⟨y,hy,hymin⟩ := exists_min_image D (distOff S x) (card_pos.mp ((Nat.succ_pos _).trans hd))
  obtain ⟨ha,hn⟩ := mem_sdiff.mp hy
  have hk : k < distOff Sᶜ x y := lt_of_not_ge fun h => hn (mem_filter.mpr ⟨ha,h⟩)
  obtain ⟨hyx,hyq⟩ := mem_erase.mp ha
  have hp : q ∈ pairMasks S x y := mem_inter.mpr ⟨(mem_filter.mp hx).2,(mem_filter.mp hyq).2⟩
  have hyc : y ∈ C.erase x := mem_erase.mpr ⟨hyx,(mem_filter.mp hyq).1⟩
  refine mem_biUnion.mpr ⟨y,mem_filter.mpr ⟨hyc,?_⟩,hp⟩
  let Z := D.erase y
  have hsub : Z ⊆ A := (erase_subset ..).trans sdiff_subset
  have allIn (z) (hz : z ∈ Z) : rain x y z ∈ popular C x y S := by
    obtain ⟨nz,hzq⟩ := mem_erase.mp (hsub hz)
    obtain ⟨nzy,hzd⟩ := mem_erase.mp hz
    obtain ⟨hzc,hq⟩ := mem_filter.mp hzq
    have hr := shared (mem_filter.mp hx).2 (mem_filter.mp hyq).2 hq
    refine mem_filter.mpr ⟨mem_powerset.mpr hr,lt_of_not_ge fun hl => hg ?_⟩
    have hf : z ∈ fan C S x y := mem_filter.mpr
      ⟨mem_erase.mpr ⟨nzy,hzc⟩,nz,hymin z hzd,hr⟩
    exact mem_biUnion.mpr ⟨y,hyc,mem_biUnion.mpr
      ⟨z,mem_filter.mpr ⟨hf,hl⟩,mem_inter.mpr ⟨hp,hq⟩⟩⟩
  have hu (T) (_ : T ∈ popular C x y S) :
      (Z.filter fun z => rain x y z = T).card ≤ 2^(S \ supp x y).card :=
    box_fiber hc hx ((filter_subset ..).trans hsub) (fun _ h => (mem_filter.mp h).2)
  have hb := sum_le_card_nsmul (popular C x y S) _ _ hu
  rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem allIn,smul_eq_mul] at hb
  by_contra! h
  have hs' : (S \ supp x y).card + distOff Sᶜ x y = S.card := by
    rw [distOff,sdiff_compl,inter_comm,card_sdiff_add_card_inter]
  have small := hb.trans (Nat.mul_le_mul_right _ h)
  rw [← pow_add] at small
  have he : n/900 + (S \ supp x y).card ≤ k := by unfold k width at *; omega
  have hv := small.trans (Nat.pow_le_pow_right (by decide : 0 < 2) he)
  have he' : Z.card + 1 = D.card := card_erase_add_one hy
  omega

/-- For a single arbitrary block, all anchors with few diverse partners
can be counted together by charging only boxes of bounded occupancy. -/
theorem exceptional (hn : 400 ≤ n) (hc : Trifferent C) (hf : far n C)
    (hs : S.card = n/100) :
    (C.filter fun x => (diverse C S x).card < 2^(n/8)).card * 2^(n-S.card) ≤
      8 * 2^(width n) * 3^(n-S.card) := by
  let A := C.filter fun x => (diverse C S x).card < 2^(n/8)
  let U := fun x => accepts S x \ ((diverse C S x).biUnion (pairMasks S x) ∪ bad C S x)
  have h1 (x) (hx : x ∈ A) : 2^(n-S.card) ≤ 2 * (U x).card := by
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    have h : 4 * ((diverse C S x).biUnion (pairMasks S x)).card < 2^(n-S.card) :=
      lt_of_not_ge fun hg => (not_lt_of_ge (count_partners (filter_subset ..) hn hf hs hx hg)) he
    have hr := bad_bound hn hc hf hs hx
    have hm := card_le_card_sdiff_add_card (s := accepts S x)
      (t := (diverse C S x).biUnion (pairMasks S x) ∪ bad C S x)
    have hb := card_union_le ((diverse C S x).biUnion (pairMasks S x)) (bad C S x)
    rw [accepts_size] at hm
    unfold U
    omega
  have h2 (q) (_ : q ∈ masks S) : (A.filter fun x => q ∈ U x).card ≤ 4 * 2^(width n) := by
    have sub : (A.filter fun x => q ∈ U x) ⊆ liveBox C S q := by
      intro x h
      obtain ⟨hx,hq⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_sdiff.mp hq).1⟩
    by_contra! h
    obtain ⟨x,hx⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) h)
    have he := (mem_sdiff.mp (mem_filter.mp hx).2).2
    exact he (mem_union_left _ (large_box hc hs (sub hx)
      (fun hq => he (mem_union_right _ hq)) (h.trans_le (card_le_card sub))))
  have h3 : ∑ x ∈ A, (U x).card = ∑ q ∈ masks S, (A.filter fun x => q ∈ U x).card := by
    have e (x) : U x = (masks S).filter fun q => q ∈ U x := by
      ext q
      exact ⟨fun h => mem_filter.mpr ⟨allowed (mem_sdiff.mp h).1,h⟩,fun h => (mem_filter.mp h).2⟩
    conv_lhs => arg 2; ext x; rw [e x]
    simp only [card_filter]
    exact sum_comm
  have h4 := sum_le_sum h1
  rw [sum_const,smul_eq_mul,← mul_sum,h3] at h4
  apply h4.trans
  apply (Nat.mul_le_mul_left _ (sum_le_card_nsmul _ _ _ h2)).trans
  rw [smul_eq_mul,masks_size]
  exact le_of_eq (by ring)

#print axioms same_set
#print axioms box_fiber
#print axioms exceptional
end ProofAtlas500.Trifference
