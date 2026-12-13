import Rate

/-!
Partial binary boxes. A mask is stored with zero padding on S. The
unconstrained positions in S impose no condition on the codewords.
-/
namespace ProofAtlas500.Trifference
open Finset
variable {n : ℕ} {C : Finset (Word n)} {S : Finset (Fin n)}

def masks (S : Finset (Fin n)) : Finset (Word n) :=
  Fintype.piFinset fun i => if i ∈ S then {0} else univ

def accepts (S : Finset (Fin n)) (x : Word n) : Finset (Word n) :=
  Fintype.piFinset fun i => if i ∈ S then {0} else univ.erase (x i)

def pairMasks (S : Finset (Fin n)) (x y : Word n) :=
  accepts S x ∩ accepts S y

def distOff (S : Finset (Fin n)) (x y : Word n) :=
  ((supp x y) \ S).card

def rain (x y z : Word n) :=
  univ.filter fun i => x i ≠ y i ∧ x i ≠ z i ∧ y i ≠ z i

private theorem mult {n : ℕ} (S : Finset (Fin n)) (b : ℕ) :
    (∏ i : Fin n, if i ∈ S then 1 else b) = b^(n-S.card) := by
  have eq : (univ.filter fun i => i ∉ S) = univ \ S := by ext; simp
  simp [prod_ite, eq, card_sdiff_of_subset (subset_univ S)]

theorem masks_size (S : Finset (Fin n)) : (masks S).card = 3^(n-S.card) := by
  rw [masks, Fintype.card_piFinset, ← mult S]
  exact prod_congr rfl fun i _ => by split <;> simp

theorem accepts_size (S : Finset (Fin n)) (x : Word n) :
    (accepts S x).card = 2^(n-S.card) := by
  rw [accepts, Fintype.card_piFinset, ← mult S]
  exact prod_congr rfl fun i _ => by split <;> simp [card_erase_of_mem]

theorem mem_accepts {x q : Word n} :
    q ∈ accepts S x ↔ ∀ i, if i ∈ S then q i = 0 else q i ≠ x i := by
  simp only [accepts, Fintype.mem_piFinset]
  exact forall_congr' fun i => by split <;> simp

theorem allowed {x q : Word n} (h : q ∈ accepts S x) : q ∈ masks S := by
  refine Fintype.mem_piFinset.mpr fun i => ?_
  have hi := mem_accepts.mp h i
  split <;> simp_all

private theorem three : ∀ a b c d : Fin 3,
    d ≠ a → d ≠ b → d ≠ c → a ≠ b → a ≠ c → b ≠ c → False := by decide

theorem shared {x y z q : Word n} (hx : q ∈ accepts S x) (hy : q ∈ accepts S y)
    (hz : q ∈ accepts S z) : rain x y z ⊆ S := by
  intro i hi
  by_contra ho
  obtain ⟨hab,hac,hbc⟩ := (mem_filter.mp hi).2
  apply three _ _ _ (q i) _ _ _ hab hac hbc
  · simpa [ho] using mem_accepts.mp hx i
  · simpa [ho] using mem_accepts.mp hy i
  · simpa [ho] using mem_accepts.mp hz i

private def options (S : Finset (Fin n)) (x y : Word n) (i : Fin n) : Finset (Fin 3) :=
  if i ∈ S then {0} else (univ.erase (x i)).erase (y i)

private theorem pair_pi (S : Finset (Fin n)) (x y : Word n) :
    pairMasks S x y = Fintype.piFinset (options S x y) := by
  ext q
  simp only [pairMasks,mem_inter,mem_accepts,Fintype.mem_piFinset,← forall_and]
  exact forall_congr' fun i => by unfold options; split <;> simp [and_comm]

private theorem option_size (S : Finset (Fin n)) (x y : Word n) (i : Fin n) :
    (options S x y i).card = if i ∉ S ∧ x i = y i then 2 else 1 := by
  by_cases hi : i ∈ S
  · simp [options,hi]
  by_cases e : x i = y i
  · simp [options,hi,e,card_erase_of_mem]
  simp only [options, ite_eq_right hi, e, and_false, ite_false]
  rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm e,mem_univ _⟩),
    card_erase_of_mem (mem_univ _)]
  decide

theorem pair_size (S : Finset (Fin n)) (x y : Word n) :
    (pairMasks S x y).card = 2^(n-S.card-distOff S x y) := by
  have e : (univ.filter fun i => i ∉ S ∧ x i = y i) =
      (univ \ S) \ (supp x y \ S) := by
    ext i
    by_cases hi : i ∈ S <;> simp [supp,hi]
  have sub : supp x y \ S ⊆ univ \ S := by intro i; simp
  rw [pair_pi,Fintype.card_piFinset]
  simp only [option_size, ← prod_filter,prod_const,e,card_sdiff_of_subset sub,
    card_sdiff_of_subset (subset_univ S),card_univ,Fintype.card_fin,distOff]

theorem pair_full (S : Finset (Fin n)) (x y : Word n) :
    (pairMasks S x y).card ≤ (pairMasks ∅ x y).card := by
  rw [pair_size,pair_size]
  simp only [distOff,card_empty,Nat.sub_zero,sdiff_empty]
  have := card_le_card_sdiff_add_card (s := supp x y) (t := S)
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Bits made compulsory by z that are still free for the pair x,y. -/
def extra (S : Finset (Fin n)) (x y z : Word n) :=
  (supp x z \ S) \ (supp x y \ S)

theorem extra_count (S : Finset (Fin n)) (x y z : Word n) :
    2^(extra S x y z).card * (pairMasks S x y ∩ accepts S z).card ≤
      (pairMasks S x y).card := by
  let F := fun i => options S x y i ∩ (if i ∈ S then {0} else univ.erase (z i))
  have pi : pairMasks S x y ∩ accepts S z = Fintype.piFinset F := by
    rw [pair_pi]
    ext q
    simp [accepts,F,Fintype.mem_piFinset,forall_and]
  let E := extra S x y z
  have e : 2^E.card = ∏ i : Fin n, if i ∈ E then 2 else (1 : ℕ) := by
    rw [← prod_filter,prod_const]; simp
  rw [e,pi,pair_pi,Fintype.card_piFinset,Fintype.card_piFinset,← prod_mul_distrib]
  apply Finset.prod_le_prod
  intro i _
  by_cases hi : i ∈ E
  · obtain ⟨h,hn⟩ := mem_sdiff.mp hi
    obtain ⟨hxz,ho⟩ := mem_sdiff.mp h
    have he : x i = y i := by
      by_contra ne
      exact hn (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,ne⟩,ho⟩)
    have hle : (F i).card ≤ 1 := by
      have sub : F i ⊆ options S x z i := by
        intro a
        simp [F,options,ho,← he,and_comm]
      apply (card_le_card sub).trans
      simp [option_size,(mem_filter.mp hxz).2]
    rw [ite_eq_left hi,option_size,ite_eq_left ⟨ho,he⟩]
    omega
  · rw [ite_eq_right hi,one_mul]
    exact card_le_card inter_subset_left

theorem triangle_bits (S : Finset (Fin n)) (x y z : Word n)
    (h : distOff S x y ≤ distOff S x z) :
    distOff S y z ≤ 2*(extra S x y z).card + (rain x y z \ S).card := by
  let A := supp x y \ S
  let B := supp x z \ S
  have sub : supp y z \ S ⊆ ((A \ B) ∪ (B \ A)) ∪ (rain x y z \ S) := by
    intro i hi
    obtain ⟨hyz,ho⟩ := mem_sdiff.mp hi
    have ne := (mem_filter.mp hyz).2
    simp only [A,B,rain,supp,mem_union,mem_sdiff,mem_filter,mem_univ,true_and,ho]
    grind
  have h2 := card_sdiff_add_card_inter A B
  have h3 := card_sdiff_add_card_inter B A
  rw [inter_comm] at h3
  have h4 := (card_le_card sub).trans (card_union_le ..)
  have h5 := card_union_le (A \ B) (B \ A)
  change A.card ≤ B.card at h
  change (supp y z \ S).card ≤ 2*(B \ A).card + _
  omega

theorem full_packing (hc : Trifferent C) {x : Word n} (hx : x ∈ C) :
    ∑ y ∈ C.erase x, (pairMasks ∅ x y).card ≤ 2^n := by
  have dis : (↑(C.erase x) : Set (Word n)).PairwiseDisjoint (pairMasks ∅ x) := by
    intro y hy z hz hn
    obtain ⟨hyx,hy⟩ := mem_erase.mp hy
    obtain ⟨hzx,hz⟩ := mem_erase.mp hz
    refine disjoint_left.mpr fun q hq hq' => ?_
    obtain ⟨i,a,b,c⟩ := hc x hx y hy z hz (Ne.symm hyx) (Ne.symm hzx) hn
    obtain ⟨ha,hb⟩ := mem_inter.mp hq
    have sub := shared ha hb (mem_inter.mp hq').2
    exact notMem_empty i (sub (mem_filter.mpr ⟨mem_univ _,a,b,c⟩))
  rw [← card_biUnion dis]
  have sub : (C.erase x).biUnion (pairMasks ∅ x) ⊆ accepts ∅ x :=
    biUnion_subset_iff_forall_subset.mpr fun _ _ => inter_subset_left
  exact (card_le_card sub).trans (by simp [accepts_size])

theorem partial_packing (hc : Trifferent C) (S : Finset (Fin n))
    {x : Word n} (hx : x ∈ C) :
    ∑ y ∈ C.erase x, (pairMasks S x y).card ≤ 2^n :=
  (sum_le_sum fun y _ => pair_full S x y).trans (full_packing hc hx)

#print axioms extra_count
#print axioms triangle_bits
#print axioms partial_packing
end ProofAtlas500.Trifference
