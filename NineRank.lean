module
public import Development
public import NineDual
@[expose] public section
namespace NinePiles
open Finset

/-- Position of each rank under a chronological ordering. -/
def rankChain (p : Equiv.Perm Rank) (m : Mask) : Prop :=
  (∀ i ∈ m, ∀ j ∈ m, i < j → p i < p j) ∨
  (∀ i ∈ m, ∀ j ∈ m, i < j → p j < p i)

theorem rankChain_cap (p : Equiv.Perm Rank) (x : Rank → ℤ)
    (hw : Monotone (x ∘ p)) (S : ℤ) (hcap : Piles.Cap (k := 3) x S)
    (m : Mask) (h : rankChain p m) : weight (gaps (x ∘ p)) m ≤ S := by
  rw [weight_gaps]
  let u := m.map p.toEmbedding
  have he : ∑ i ∈ m, (x ∘ p) i = ∑ j ∈ u, x j := by
    simp [u, sum_map]
  rw [he]
  apply hcap u
  rcases h with h | h
  · left
    intro a ha b hb hab
    obtain ⟨i,hi, rfl⟩ := mem_map.mp ha
    obtain ⟨j,hj, rfl⟩ := mem_map.mp hb
    have hn : i ≠ j := fun h => hab (congrArg p h)
    rcases lt_or_gt_of_ne hn with lt | gt
    · exact Or.inl ⟨h i hi j hj lt,hw lt.le⟩
    · exact Or.inr ⟨h j hj i hi gt,hw gt.le⟩
  · right
    intro a ha b hb hab
    obtain ⟨i,hi, rfl⟩ := mem_map.mp ha
    obtain ⟨j,hj, rfl⟩ := mem_map.mp hb
    have hn : i ≠ j := fun h => hab (congrArg p h)
    rcases lt_or_gt_of_ne hn with lt | gt
    · exact Or.inr ⟨h i hi j hj lt,hw lt.le⟩
    · exact Or.inl ⟨h j hj i hi gt,hw gt.le⟩

theorem rankRatio {ι : Type} [Fintype ι]
    (p : Equiv.Perm Rank) (x : Rank → ℤ)
    (hx : ∀ i, 0 ≤ x i) (hw : Monotone (x ∘ p)) (S : ℤ) (hcap : Piles.Cap (k := 3) x S)
    (m : ι → Mask) (c : ι → ℤ)
    (hc : ∀ i, 0 ≤ c i) (hm : ∀ i, c i ≠ 0 → rankChain p (m i))
    (hcover : ∀ j, scale * suffix j univ ≤ coverage m c j)
    (hcost : 6 * cost c ≤ 17 * scale) :
    6 * (∑ i, x i) ≤ 17 * S := by
  have hn := gaps_nonneg (x ∘ p) hw (hx (p 0))
  have h := affine_dual (gaps (x ∘ p)) m c (fun _ => 0) S hc
    (fun i hi => rankChain_cap p x hw S hcap _ (hm i hi))
    (fun j => ⟨le_refl _, hn j⟩) (fun j => Or.inl (hcover j))
  have ht : total (gaps (x ∘ p)) = ∑ i, x i := by
    unfold total
    rw [weight_gaps]
    exact Equiv.sum_comp p x
  rw [ht] at h
  simp only [mul_zero, sum_const_zero, add_zero] at h
  have hs : 0 ≤ S := by
    simpa using hcap ∅ (Or.inl (by simp [Piles.Chain]))
  have hp := mul_le_mul_of_nonneg_right hcost hs
  change 720720 * _ ≤ _ at h
  change 6 * cost c ≤ 17 * 720720 at hcost
  unfold scale at hp
  nlinarith only [h, hp]

/-- With the rank packet verified, the old grid theorem closes the large
budget branch at B=19. This is separate from the finite coverage obligation. -/
theorem large_budget_if_ratio (B r s S : ℤ)
    (hb : 19 ≤ B) (hr : 0 ≤ r ∧ r < 9)
    (hs : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3)
    (hr2 : s = 2 → 2 ≤ r) (hr3 : s = 3 → 5 ≤ r)
    (hratio : 6 * (9 * B + r) ≤ 17 * S) :
    3 * B + 3 + s ≤ S := ratio_cut B r s S hb hr hs hr2 hr3 hratio

#print axioms rankChain_cap
#print axioms rankRatio
end NinePiles
