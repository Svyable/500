import Safe

/-! Eight distance intervals suffice to make the extra-coordinate estimate
hold for all three choices of the distinguished pair. -/
namespace ProofAtlas500.Trifference.Network
open Finset
variable {n : ℕ} {C : Finset (Word n)} {x y z q : Word n} {S : Block n}

def band (n a : ℕ) : ℕ :=
  if 200*a ≤ 27*n then 0 else
  if 200*a ≤ 29*n then 1 else
  if 200*a ≤ 33*n then 2 else
  if 200*a ≤ 41*n then 3 else
  if 200*a ≤ 57*n then 4 else
  if 200*a ≤ 89*n then 5 else
  if 200*a ≤ 153*n then 6 else 7

theorem eight (a : ℕ) : band n a < 8 := by
  unfold band
  split_ifs <;> decide

set_option maxHeartbeats 1000000 in
private theorem band_gap {a b : ℕ} (ha : 26*n < 200*a) (hb : b ≤ n)
    (he : band n a = band n b) : 200*b + 25*n ≤ 400*a := by
  unfold band at he
  split_ifs at he <;> omega

private theorem bits (S : Block n) (x y z : Word n) (hr : rain x y z ⊆ S) :
    distOff S x z + distOff S y z ≤ distOff S x y + 2 * (extra S x y z).card := by
  let A := supp x y \ S
  let B := supp x z \ S
  have sub : supp y z \ S ⊆ (A \ B) ∪ (B \ A) := by
    intro i hi
    obtain ⟨hyz,ho⟩ := mem_sdiff.mp hi
    have ne := (mem_filter.mp hyz).2
    have h : i ∉ rain x y z := fun g => ho (hr g)
    simp only [A,B,rain,supp,mem_union,mem_sdiff,mem_filter,mem_univ,true_and,ho] at h ⊢
    grind
  have h2 := card_sdiff_add_card_inter A B
  have h3 := card_sdiff_add_card_inter B A
  rw [inter_comm] at h3
  have h4 := (card_le_card sub).trans (card_union_le ..)
  change B.card + (supp y z \ S).card ≤ A.card + 2 * (B \ A).card
  omega

def color (S : Block n) (x y : Word n) := band n (distOff S x y)

theorem swap_color (S : Block n) (x y : Word n) : color S x y = color S y x := by
  have e : supp x y = supp y x := by ext; simp [supp,ne_comm]
  rw [color,color,distOff,distOff,e]

theorem all_gaps (hn : 9000 ≤ n) (hf : far n C) (hs : S.card = n/100)
    {L : Lists n} (hx : x ∈ good C S L q) (hy : y ∈ good C S L q)
    (hz : z ∈ good C S L q) (xz : x ≠ z) (yz : y ≠ z)
    (a : color S x y = color S x z) (b : color S x y = color S y z) :
    rain x y z ⊆ S ∧ scale n ≤ (extra S x y z).card := by
  have hr := shared (mem_filter.mp (inside hx)).2 (mem_filter.mp (inside hy)).2
    (mem_filter.mp (inside hz)).2
  have lb (u) (hu : u ∈ good C S L q) (h : u ≠ z) : 26*n < 200*distOff S u z := by
    have := hf u (mem_filter.mp hu).1 z (mem_filter.mp hz).1 h
    have := card_le_card_sdiff_add_card (s := supp u z) (t := S)
    unfold distOff
    omega
  have ub : distOff S x y ≤ n := by simpa [distOff] using card_le_univ (supp x y \ S)
  have h1 := band_gap (lb x hx xz) ub a.symm
  have h2 := band_gap (lb y hy yz) ub b.symm
  have h3 := bits S x y z hr
  refine ⟨hr,?_⟩
  unfold scale
  omega

/-- When processing an ordered pair, the forbidden third words include
the near partners of the first endpoint. This handles short pairs in
another ordering of the same triangle. -/
def ban (C : Finset (Word n)) (S : Block n) (L : Lists n) (q x y : Word n) :=
  let A := (liveBox C S q).erase x
  let N := A.filter fun z => distOff Sᶜ x z ≤ width n
  let H := A.filter fun z => rain x y z ∈ L.U x y
  insert x (N ∪ (if width n < distOff Sᶜ x y then H else ∅))

theorem ban_size (hc : Trifferent C) (hs : S.card = n/100) {L : Lists n}
    (hx : x ∈ good C S L q) (y : Word n) :
    (ban C S L q x y).card ≤ 3 * 2^(width n) := by
  let A := (liveBox C S q).erase x
  let N := A.filter fun z => distOff Sᶜ x z ≤ width n
  let H := A.filter fun z => rain x y z ∈ L.U x y
  have hn : N.card ≤ 2^(width n) := near_bound hc (inside hx) _
  have hh : (if width n < distOff Sᶜ x y then H else ∅).card ≤ 2^(width n) := by
    split
    next h =>
      have hu (T) (_ : T ∈ L.U x y) :
          (A.filter fun z => rain x y z = T).card ≤ 2^(S \ supp x y).card :=
        box_fiber hc (inside hx) (filter_subset ..) (fun _ g => (mem_filter.mp g).2)
      have hb := sum_le_card_nsmul _ _ _ hu
      rw [sum_card_fiberwise_eq_card_filter,smul_eq_mul] at hb
      apply (hb.trans (Nat.mul_le_mul_right _ (L.smallU x y))).trans
      rw [← pow_add]
      have he : (S \ supp x y).card + distOff Sᶜ x y = S.card := by
        rw [distOff,sdiff_compl,inter_comm,card_sdiff_add_card_inter]
      apply Nat.pow_le_pow_right (by decide)
      unfold width at *
      omega
    simp
  let W := if width n < distOff Sᶜ x y then H else ∅
  have hg := card_union_le N W
  change W.card ≤ _ at hh
  have := Nat.pow_pos (by decide : 0 < 2) (n := width n)
  apply (card_insert_le x (N ∪ W)).trans
  omega

theorem past_ban {L : Lists n} (hy : y ∈ good C S L q) (hz : z ∈ good C S L q)
    (xy : x ≠ y) (xz : x ≠ z)
    (a : z ∉ ban C S L q x y) (b : y ∉ ban C S L q x z) :
    rain x y z ∉ L.U x y := by
  have big : width n < distOff Sᶜ x y := by
    exact lt_of_not_ge fun h => b (mem_insert_of_mem (mem_union_left _
      (mem_filter.mpr ⟨mem_erase.mpr ⟨xy.symm,inside hy⟩,h⟩)))
  intro h
  apply a
  unfold ban
  simp only [ite_eq_left big]
  exact mem_insert_of_mem (mem_union_right _
    (mem_filter.mpr ⟨mem_erase.mpr ⟨xz.symm,inside hz⟩,h⟩))

#print axioms all_gaps
#print axioms ban_size
end ProofAtlas500.Trifference.Network
