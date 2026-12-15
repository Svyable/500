import Profile

/-!
# The number of occupied levels

Choose just one witness difference for each level. Clearing their prime-to-p
parts once produces an obstruction against an arbitrary finite digit set.
This works even if the witnesses belong to different tiles.
-/

namespace Atlas426.Newman

variable {p k : ℕ} {A B : Finset ℤ} {C : Set ℤ} {S : Finset ℕ}

/-- A stride separates S if each progression of that stride inside C
avoids differences at all the indicated levels. -/
def Separates (p : ℕ) (S : Finset ℕ) (C : Set ℤ) (M : ℤ) : Prop :=
  ∀ j ∈ S, ∀ z : ℤ, Level p j z → ∀ x ∈ C, ∀ y ∈ C, x - y ≠ M * z

/-- For a realized level, any multiple of its p-free cofactor works,
provided the common multiplier remains prime to p. -/
theorem separates_of_cofactors (hp : p.Prime) {M : ℤ} (hm : ¬ (p : ℤ) ∣ M)
    (hw : ∀ j ∈ S, ∃ A : Finset ℤ, A.card = p ^ k ∧ Tiles A C ∧
      ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ ∃ u : ℤ, u ∣ M ∧ a - b = (p : ℤ)^j * u) :
    Separates p S C M := by
  intro j hj z hz x hx y hy
  obtain ⟨A,hc,ht,a,ha,b,hb,hab,u,⟨v,hv⟩,hu⟩ := hw j hj
  obtain ⟨w,hw',hz'⟩ := factor_level hz
  have hv' : ¬ (p : ℤ) ∣ v := fun hd => hm (hv.symm ▸ dvd_mul_of_dvd_right hd u)
  have hprod : ¬ (p : ℤ) ∣ v * w := fun hd =>
    ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hd).elim hv' hw'
  intro eq
  apply disjoint_mul hp hc ht ha hb hab hx hy hprod
  rw [eq, hv, hz', hu]
  ring

theorem common_stride (hp : p.Prime)
    (hw : ∀ j ∈ S, ∃ A : Finset ℤ, A.card = p ^ k ∧ Tiles A C ∧ j ∈ levels p A) :
    ∃ M : ℤ, ¬ (p : ℤ) ∣ M ∧ Separates p S C M := by
  classical
  have pick (j : S) : ∃ u : ℤ, ¬ (p : ℤ) ∣ u ∧
      ∃ A : Finset ℤ, A.card = p ^ k ∧ Tiles A C ∧
        ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ a - b = (p : ℤ)^j.val * u := by
    obtain ⟨A,hc,ht,hj⟩ := hw j.val j.property
    obtain ⟨a,ha,b,hb,h⟩ := (mem_levels hp).mp hj
    obtain ⟨u,hu,he⟩ := factor_level h
    exact ⟨u,hu,A,hc,ht,a,ha,b,hb,sub_ne_zero.mp ((level_iff hp).mp h).1,he⟩
  choose u hu using pick
  have ndvd (T : Finset S) : ¬ (p : ℤ) ∣ ∏ j ∈ T, u j := by
    induction T using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using (Nat.prime_iff_prime_int.mp hp).not_dvd_one
    | @insert j T hj ih =>
      rw [Finset.prod_insert hj]
      exact fun hd => ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hd).elim (hu j).1 ih
  refine ⟨_,ndvd Finset.univ,separates_of_cofactors (k := k) hp (ndvd Finset.univ) ?_⟩
  intro j hj
  let i : S := ⟨j,hj⟩
  obtain ⟨A,hc,ht,a,ha,b,hb,hn,he⟩ := (hu i).2
  exact ⟨A,hc,ht,a,ha,b,hb,hn,u i,Finset.dvd_prod_of_mem u (Finset.mem_univ i),he⟩

/-- The sharp capacity bound, including the case where several tiles
contribute the levels and the set S is any finite subcollection. -/
theorem capacity (hp : p.Prime) (hc : A.card = p ^ k) (ht : Tiles A C)
    (hw : ∀ j ∈ S, ∃ B : Finset ℤ, B.card = p ^ k ∧ Tiles B C ∧ j ∈ levels p B) :
    S.card ≤ k := by
  obtain ⟨M,_,hM⟩ := common_stride hp hw
  obtain ⟨B,hB,hd⟩ := digit_set hp S
  choose f hf using fun z : ℤ => (ht (M * z)).exists
  have hin : Set.MapsTo f B A := fun b _ => (hf b).1
  have hi : Set.InjOn f B := by
    intro a ha b hb e
    by_contra hn
    obtain ⟨j,hj,h⟩ := hd a ha b hb hn
    apply hM j hj _ h _ (hf a).2 _ (hf b).2
    rw [e, mul_sub]
    omega
  have h := Finset.card_le_card_of_injOn f hin hi
  rwa [hB,hc,Nat.pow_le_pow_iff_right hp.one_lt] at h

/-- Newman's individual tiling criterion for arbitrary signed tiles. -/
theorem newman_iff (hp : p.Prime) (hc : A.card = p ^ k) :
    (∃ C, Tiles A C) ↔ (levels p A).card = k := by
  constructor
  · rintro ⟨C,h⟩
    exact le_antisymm (capacity hp hc h fun _ hj => ⟨A,hc,h,hj⟩) (levels_lower hp hc)
  · intro h
    exact ⟨_,tiles_zerosAt hp (h.symm ▸ hc : A.card = p ^ (levels p A).card)
      (Finset.Subset.refl _)⟩

/-- Sharing any complement forces exact equality of the two level sets. -/
theorem same_levels (hp : p.Prime) (ha : A.card = p ^ k) (hb : B.card = p ^ k)
    (hta : Tiles A C) (htb : Tiles B C) : levels p A = levels p B := by
  have h : (levels p A ∪ levels p B).card ≤ k := by
    apply capacity hp ha hta
    intro j hj
    rcases Finset.mem_union.mp hj with h | h
    · exact ⟨A,ha,hta,h⟩
    · exact ⟨B,hb,htb,h⟩
  exact (Finset.eq_of_subset_of_card_le Finset.subset_union_left
    (h.trans (levels_lower hp ha))).trans
      (Finset.eq_of_subset_of_card_le Finset.subset_union_right
        (h.trans (levels_lower hp hb))).symm

/-- No finiteness hypothesis on the family. Self-pairs are included. -/
theorem family_iff (hp : p.Prime) {D : Set (Finset ℤ)} (hne : D.Nonempty)
    (hc : ∀ A ∈ D, A.card = p ^ k) :
    (∃ C, ∀ A ∈ D, Tiles A C) ↔
    ∃ S : Finset ℕ, S.card = k ∧ ∀ A ∈ D, levels p A = S := by
  constructor
  · rintro ⟨C,h⟩
    obtain ⟨A,hA⟩ := hne
    exact ⟨_, (newman_iff hp (hc A hA)).mp ⟨_,h A hA⟩,
      fun B hB => same_levels hp (hc B hB) (hc A hA) (h B hB) (h A hA)⟩
  · rintro ⟨S,hs,h⟩
    exact ⟨zerosAt p S, fun A hA => tiles_zerosAt hp (by rw [hc A hA,hs]) (h A hA).subset⟩

/-- One anchor suffices, even if the pairwise witnesses vary with the tile. -/
theorem anchor_iff (hp : p.Prime) {D : Set (Finset ℤ)} (hA : A ∈ D)
    (hc : ∀ B ∈ D, B.card = p ^ k) :
    (∃ C, ∀ B ∈ D, Tiles B C) ↔ ∀ B ∈ D, ∃ C, Tiles A C ∧ Tiles B C := by
  constructor
  · rintro ⟨C,h⟩ B hB
    exact ⟨C,h A hA,h B hB⟩
  · intro h
    apply (family_iff hp ⟨A,hA⟩ hc).mpr
    obtain ⟨C,ht,_⟩ := h A hA
    refine ⟨_,(newman_iff hp (hc A hA)).mp ⟨C,ht⟩,?_⟩
    intro B hB
    obtain ⟨_,ha,hb⟩ := h B hB
    exact same_levels hp (hc B hB) (hc A hA) hb ha

end Atlas426.Newman

#print axioms Atlas426.Newman.common_stride
#print axioms Atlas426.Newman.capacity
#print axioms Atlas426.Newman.newman_iff
#print axioms Atlas426.Newman.same_levels
#print axioms Atlas426.Newman.family_iff
#print axioms Atlas426.Newman.anchor_iff
