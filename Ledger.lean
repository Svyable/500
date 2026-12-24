module
public import Slice
@[expose] public section
open Finset
namespace Piles.Slice
variable {k : ℕ} {w X Y : Idx k → ℤ} {S B T : ℤ}

def core (k : ℕ) (B T : ℤ) :=
  (range k).biUnion fun r => Ico ((r:ℤ)*B+2*T) ((r:ℤ)*B+B-2*T)

theorem core_size (hS : k*B ≤ S ∧ S ≤ k*B+T) (ht : 6*T < B) (ht0 : 0 ≤ T) :
    core k B T ⊆ board S ∧ ((core k B T).card:ℤ) = k*(B-4*T) := by
  have bp : 0 ≤ B := by omega
  constructor
  · apply biUnion_subset.mpr
    intro r hr a ha
    have hh := mul_le_mul_of_nonneg_right (show (r:ℤ)+1 ≤ k by have := mem_range.mp hr; omega) bp
    simp only [board,mem_Ico] at ha ⊢
    constructor
    · have := mul_nonneg (Int.natCast_nonneg r) bp; omega
    · linarith
  · unfold core
    rw [card_biUnion,Nat.cast_sum]
    · calc
        _ = ∑ _r ∈ range k, (B-4*T) := by
          apply sum_congr rfl
          intro r _
          rw [length _ _ (by omega)]
          ring
        _ = _ := by simp [mul_sub]
    · intro r _ s _ ne
      apply disjoint_left.mpr
      intro a ha hb
      simp only [mem_Ico] at ha hb
      rcases lt_or_gt_of_ne ne with h|h
      · have := mul_le_mul_of_nonneg_right (show (r:ℤ)+1 ≤ s by omega) bp; linarith
      · have := mul_le_mul_of_nonneg_right (show (s:ℤ)+1 ≤ r by omega) bp; linarith

def filled (X Y w : Idx k → ℤ) (y : ℤ) := (line Y w y).biUnion (seg X w)
def free (X Y w : Idx k → ℤ) (S y : ℤ) := board S \ filled X Y w y

theorem core_filled (L : Sweep X Y w S) (hs : 0 ≤ S)
    (hS : k*B ≤ S ∧ S ≤ k*B+T) (ht : 6*T < B) (ht0 : 0 ≤ T)
    {y} (hg : Good Y w S B T y) : core k B T ⊆ filled X Y w y := by
  intro a ha
  obtain ⟨r,hr,h⟩ := mem_biUnion.mp ha
  have hr2 : r ∈ (line Y w y).image (rk (line Y w y) X) := by rw [ranks_all L,good_size L hs hS ht ht0 hg]; exact hr
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hr2
  exact mem_biUnion.mpr ⟨i,hi,tile_core L hg hi (mem_Ico.mp h).1 (mem_Ico.mp h).2⟩

theorem free_size (L : Sweep X Y w S) (hs : 0 ≤ S) (y) :
    ((free X Y w S y).card:ℤ) = gap S Y w y := by
  have h : filled X Y w y ⊆ board S := biUnion_subset.mpr fun i _ => inside L i
  unfold free gap
  rw [card_sdiff_of_subset h,Nat.cast_sub (card_le_card h),board_size hs,filled,occupied L (Subset.refl _)]

theorem sum_lines (L : Sweep X Y w S) (f : Idx k → ℤ) :
    ∑ y ∈ board S, ∑ i ∈ line Y w y, f i = ∑ i, w i * f i := by
  unfold line
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have eq : (board S).filter (fun y => y ∈ seg Y w i) = seg Y w i := by
    ext a
    simp only [mem_filter,and_iff_right_iff_imp]
    intro h
    simp only [seg,board,mem_Ico] at h ⊢
    exact ⟨(L.y0 i).trans h.1,h.2.trans_le (L.y1 i)⟩
  rw [← sum_filter,eq,sum_const,nsmul_eq_mul,seg,length _ _ (by have := L.pos i; omega)]
  ring

theorem sum_gap (L : Sweep X Y w S) (hs : 0 ≤ S) :
    ∑ y ∈ board S, gap S Y w y = holes w S := by
  unfold gap holes
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,board_size hs,sum_lines L]
  simp only [sq]

/-- Holes charged to central good rows cannot be charged to good columns. -/
theorem joint (L : Sweep X Y w S) (M : Sweep Y X w S) (hs : 0 ≤ S)
    (hS : k*B ≤ S ∧ S ≤ k*B+T) (ht : 6*T < B) (ht0 : 0 ≤ T)
    (u v : Finset ℤ) (hu : u ⊆ core k B T) (hv : v ⊆ board S)
    (gv : ∀ x ∈ v, Good X w S B T x) :
    (∑ y ∈ u, gap S Y w y) + (∑ x ∈ v, gap S X w x) ≤ holes w S := by
  have sub : u ⊆ board S := hu.trans (core_size hS ht ht0).1
  have eq (x y) : x ∈ filled X Y w y ↔ y ∈ filled Y X w x := by
    simp only [filled,line,mem_biUnion,mem_filter,mem_univ,true_and]
    exact exists_congr fun _ => and_comm
  have bound (y) (hy : y ∈ u) : gap S Y w y ≤
      ∑ x ∈ board S \ v, (if y ∈ free Y X w S x then (1:ℤ) else 0) := by
    rw [← free_size L hs,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    apply Int.ofNat_le.mpr
    apply card_le_card
    intro x hx
    obtain ⟨hx,hf⟩ := mem_sdiff.mp hx
    have hn := mt (eq x y).mpr hf
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hx,fun h => hn (core_filled M hs hS ht ht0 (gv x h) (hu hy))⟩,
      mem_sdiff.mpr ⟨sub hy,hn⟩⟩
  have hh := sum_le_sum bound
  rw [sum_comm] at hh
  rw [← sum_gap M hs,← sum_sdiff hv]
  exact (add_le_add (hh.trans (by
    apply sum_le_sum
    intro x _
    rw [← free_size M hs,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact Int.ofNat_le.mpr (card_le_card fun _ h => (mem_filter.mp h).2))) le_rfl)

#print axioms joint
end Piles.Slice
