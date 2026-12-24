module
public import Defect
@[expose] public section
open Finset
namespace Piles.Slice
variable {k : ℕ} {w X Y : Idx k → ℤ} {S B T : ℤ}

def board (S : ℤ) := Ico (0:ℤ) S
def seg (X w : Idx k → ℤ) (i : Idx k) := Ico (X i) (X i+w i)
def line (Y w : Idx k → ℤ) (y : ℤ) := univ.filter fun i => y ∈ seg Y w i
def gap (S : ℤ) (Y w : Idx k → ℤ) (y : ℤ) := S - ∑ i ∈ line Y w y, w i
def energy (w : Idx k → ℤ) (B : ℤ) := ∑ i, (w i-B)^2
def holes (w : Idx k → ℤ) (S : ℤ) := S^2 - ∑ i, w i^2
def Good (Y w : Idx k → ℤ) (S B T y : ℤ) : Prop :=
  gap S Y w y ≤ T ∧ ∑ i ∈ line Y w y, |w i-B| ≤ T

structure Sweep (X Y w : Idx k → ℤ) (S : ℤ) : Prop where
  pos : ∀ i, 0 < w i
  x0 : ∀ i, 0 ≤ X i
  x1 : ∀ i, X i + w i ≤ S
  y0 : ∀ i, 0 ≤ Y i
  y1 : ∀ i, Y i + w i ≤ S
  sep : ∀ i j, i ≠ j → ∀ y ∈ seg Y w i, y ∈ seg Y w j →
    (X i + w i ≤ X j ∧ w j < w i) ∨ (X j + w j ≤ X i ∧ w i < w j)

theorem packing (x : Idx k → ℤ) (hp : ∀ i, 0 < x i) (cap : Cap x S) :
    ∃ X Y, Sweep X Y x S ∧ Sweep Y X x S := by
  obtain ⟨a,ha,ea,ra⟩ := positions (ups x) x S (fun u h => cap u (.inl h))
  obtain ⟨b,hb,eb,rb⟩ := positions (downs x) x S (fun u h => cap u (.inr h))
  let X := fun i => S - a i - x i
  refine ⟨X,b,⟨hp,fun i => by dsimp [X]; linarith [ea i],
    fun i => by dsimp [X]; linarith [ha i],hb,eb,?_⟩,
    ⟨hp,hb,eb,fun i => by dsimp [X]; linarith [ea i],
    fun i => by dsimp [X]; linarith [ha i],?_⟩⟩
  · intro i j ne y hi hj
    simp only [seg,mem_Ico] at hi hj
    dsimp [X]
    have aux (u v : Idx k) (lt : u < v) (h : b v < b u+x u) :
        a u + x u ≤ a v ∧ x u < x v := by
      have hl : x u < x v := lt_of_not_ge fun he => (not_lt_of_ge (rb u v ⟨lt,he⟩)) h
      exact ⟨ra u v ⟨lt,hl.le⟩,hl⟩
    rcases lt_or_gt_of_ne ne with h|h
    · have := aux i j h (by omega); omega
    · have := aux j i h (by omega); omega
  · intro i j ne y hi hj
    simp only [seg,mem_Ico,X] at hi hj
    have aux (u v : Idx k) (lt : u < v) (h : a v < a u+x u) :
        b u + x u ≤ b v ∧ x v < x u := by
      have hl : x v < x u := lt_of_not_ge fun he => (not_lt_of_ge (ra u v ⟨lt,he⟩)) h
      exact ⟨rb u v ⟨lt,hl.le⟩,hl⟩
    rcases lt_or_gt_of_ne ne with h|h
    · exact .inl (aux i j h (by omega))
    · exact .inr (aux j i h (by omega))

theorem length (a b : ℤ) (h : a ≤ b) : ((Ico a b).card : ℤ) = b-a := by
  rw [Int.card_Ico, Int.toNat_of_nonneg (by omega)]

theorem board_size (hs : 0 ≤ S) : ((board S).card : ℤ) = S := by
  simpa [board] using length 0 S hs

theorem inside (L : Sweep X Y w S) (i) : seg X w i ⊆ board S := by
  intro a ha
  simp only [seg,board,mem_Ico] at ha ⊢
  exact ⟨(L.x0 i).trans ha.1,ha.2.trans_le (L.x1 i)⟩

theorem apart (L : Sweep X Y w S) {y} {i j : Idx k}
    (hi : i ∈ line Y w y) (hj : j ∈ line Y w y) (ne : i ≠ j) :
    (X i + w i ≤ X j ∧ w j < w i) ∨ (X j + w j ≤ X i ∧ w i < w j) :=
  L.sep i j ne y (mem_filter.mp hi).2 (mem_filter.mp hj).2

theorem occupied (L : Sweep X Y w S) {y} {u : Finset (Idx k)} (hu : u ⊆ line Y w y) :
    ((u.biUnion (seg X w)).card : ℤ) = ∑ i ∈ u, w i := by
  rw [card_biUnion, Nat.cast_sum]
  · apply sum_congr rfl
    intro i _
    unfold seg
    rw [length _ _ (by have := L.pos i; omega)]
    ring
  · intro i hi j hj ne
    change Disjoint (seg X w i) (seg X w j)
    rw [disjoint_left]
    intro a ha hb
    simp only [seg,mem_Ico] at ha hb
    have := apart L (hu hi) (hu hj) ne
    omega

theorem gap_nonneg (L : Sweep X Y w S) (hs : 0 ≤ S) (y) : 0 ≤ gap S Y w y := by
  unfold gap
  rw [← occupied L (Subset.refl (line Y w y))]
  have h := card_le_card (show (line Y w y).biUnion (seg X w) ⊆ board S from
    biUnion_subset.mpr fun i _ => inside L i)
  have := board_size hs
  omega

def leftOf (u : Finset (Idx k)) (X : Idx k → ℤ) (i : Idx k) := u.filter fun j => X j < X i
def rk (u : Finset (Idx k)) (X : Idx k → ℤ) (i : Idx k) := (leftOf u X i).card

theorem prior (L : Sweep X Y w S) {y} {i} (hi : i ∈ line Y w y) :
    let u := line Y w y
    let v := leftOf u X i
    (∑ j ∈ v, w j) ≤ X i ∧ X i ≤ (∑ j ∈ v, w j) + gap S Y w y := by
  let u := line Y w y
  let v := leftOf u X i
  have hv : v ⊆ u := filter_subset _ _
  have left : v.biUnion (seg X w) ⊆ Ico 0 (X i) := by
    apply biUnion_subset.mpr
    intro j hj a ha
    have h := apart L (hv hj) hi (ne_of_apply_ne X (mem_filter.mp hj).2.ne)
    have lt : X j < X i := (mem_filter.mp hj).2
    simp only [seg,mem_Ico] at ha ⊢
    have := L.pos i
    exact ⟨(L.x0 j).trans ha.1,by omega⟩
  have right : (u \ v).biUnion (seg X w) ⊆ Ico (X i) S := by
    apply biUnion_subset.mpr
    intro j hj a ha
    have h := mem_sdiff.mp hj
    have hn : ¬ X j < X i := fun lt => h.2 (mem_filter.mpr ⟨h.1,lt⟩)
    simp only [seg,mem_Ico] at ha ⊢
    exact ⟨(le_of_not_gt hn).trans ha.1,ha.2.trans_le (L.x1 j)⟩
  have a : ((v.biUnion (seg X w)).card : ℤ) ≤ ((Ico 0 (X i)).card : ℤ) := by exact_mod_cast card_le_card left
  have b : (((u \ v).biUnion (seg X w)).card : ℤ) ≤ ((Ico (X i) S).card : ℤ) := by exact_mod_cast card_le_card right
  rw [occupied L hv,length _ _ (L.x0 i)] at a
  rw [occupied L (sdiff_subset : u \ v ⊆ u),length _ _ (by have := L.x1 i; have := L.pos i; omega)] at b
  have splitSum := sum_sdiff hv (f := w)
  change (∑ j ∈ v, w j) ≤ X i ∧ X i ≤ (∑ j ∈ v, w j) + (S - ∑ j ∈ u, w j)
  omega

theorem near {u : Finset (Idx k)} {y} (hg : Good Y w S B T y) (hu : u ⊆ line Y w y) :
    (u.card:ℤ)*B-T ≤ ∑ i ∈ u, w i ∧ (∑ i ∈ u, w i) ≤ (u.card:ℤ)*B+T := by
  have h := (abs_sum_le_sum_abs (fun i => w i-B) u).trans
    ((sum_le_sum_of_subset_of_nonneg hu (fun i _ _ => abs_nonneg _)).trans hg.2)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,abs_le] at h
  omega

theorem good_size (L : Sweep X Y w S) (hs : 0 ≤ S)
    (hS : k*B ≤ S ∧ S ≤ k*B+T) (ht : 6*T < B) (_ht0 : 0 ≤ T)
    {y} (hg : Good Y w S B T y) : (line Y w y).card = k := by
  have h := near hg (Subset.refl _)
  have h1 := hg.1
  have h0 := gap_nonneg L hs y
  unfold gap at h1 h0
  have bp : 0 < B := by omega
  rcases lt_trichotomy (line Y w y).card k with hl|he|hl
  · have := mul_le_mul_of_nonneg_right (show ((line Y w y).card:ℤ)+1 ≤ k by omega) bp.le
    linarith
  · exact he
  · have := mul_le_mul_of_nonneg_right (show (k:ℤ)+1 ≤ (line Y w y).card by omega) bp.le
    linarith

theorem rank_lt {u : Finset (Idx k)} {i} (hi : i ∈ u) :
    rk u X i < u.card := by
  apply card_lt_card
  exact ⟨filter_subset _ _,fun h => (lt_irrefl _) (mem_filter.mp (h hi)).2⟩

theorem rank_inj (L : Sweep X Y w S) (y) :
    Set.InjOn (rk (line Y w y) X) ↑(line Y w y) := by
  have aux (i j) (hi : i ∈ line Y w y) (h : X i < X j) :
      rk (line Y w y) X i < rk (line Y w y) X j := by
    apply card_lt_card
    constructor
    · intro a ha
      exact mem_filter.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp ha).2.trans h⟩
    · intro sub
      exact lt_irrefl _ (mem_filter.mp (sub (mem_filter.mpr ⟨hi,h⟩))).2
  intro i hi j hj eq
  by_contra ne
  rcases apart L hi hj ne with h|h
  · exact (aux i j hi (by have := L.pos i; omega)).ne eq
  · exact (aux j i hj (by have := L.pos j; omega)).ne eq.symm

theorem ranks_all (L : Sweep X Y w S) (y) :
    (line Y w y).image (rk (line Y w y) X) = range (line Y w y).card := by
  apply eq_of_subset_of_card_le
  · intro r hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    exact mem_range.mpr (rank_lt hi)
  · rw [card_image_of_injOn (rank_inj L y),card_range]

theorem tile_bound {y} (hg : Good Y w S B T y) {i} (hi : i ∈ line Y w y) :
    B-T ≤ w i ∧ w i ≤ B+T := by
  have h := near hg (singleton_subset_iff.mpr hi)
  simp only [card_singleton,Nat.cast_one,one_mul,sum_singleton] at h
  exact h

theorem tile_core (L : Sweep X Y w S) {y} (hg : Good Y w S B T y)
    {i} (hi : i ∈ line Y w y) {a : ℤ}
    (lo : (rk (line Y w y) X i:ℤ)*B+2*T ≤ a)
    (up : a < (rk (line Y w y) X i:ℤ)*B+B-2*T) : a ∈ seg X w i := by
  have h := near hg (show leftOf (line Y w y) X i ⊆ line Y w y from filter_subset _ _)
  have hp := prior L hi
  have ht := tile_bound hg hi
  have hg' := hg.1
  dsimp only at hp
  unfold rk at lo up
  rw [seg,mem_Ico]
  omega

/-- Two good slices more than one tile apart lose at least one unit per rank. -/
theorem gap_step (hk : 0 < k) (L : Sweep X Y w S) (M : Sweep Y X w S) (hs : 0 ≤ S)
    (hS : k*B ≤ S ∧ S ≤ k*B+T) (ht : 6*T < B) (ht0 : 0 ≤ T)
    {y z} (hy : Good Y w S B T y) (hz : Good Y w S B T z) (h : y+B+T ≤ z) :
    gap S Y w y + k ≤ gap S Y w z := by
  have ny := good_size L hs hS ht ht0 hy
  have nz := good_size L hs hS ht ht0 hz
  have pair (i : Idx k) (hi : i ∈ line Y w z) :
      ∃ j ∈ line Y w y, rk (line Y w y) X j = rk (line Y w z) X i := by
    apply mem_image.mp
    rw [ranks_all L,ny.trans nz.symm]
    exact mem_range.mpr (rank_lt hi)
  classical
  have : Nonempty (Idx k) := ⟨⟨0,Nat.mul_pos hk hk⟩⟩
  choose! f hf he using pair
  have hin : Set.InjOn f ↑(line Y w z) := by
    intro i hi j hj eq
    apply rank_inj L z hi hj
    rw [← he i hi,← he j hj,eq]
  have sub : (line Y w z).image f ⊆ line Y w y := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact hf i hi
  have aux (i) (hi : i ∈ line Y w z) : w i + 1 ≤ w (f i) := by
    have hj := hf i hi
    let a := (rk (line Y w z) X i:ℤ)*B+2*T
    have h1 : a ∈ seg X w i := tile_core L hz hi le_rfl (by dsimp [a]; omega)
    have h2 : a ∈ seg X w (f i) := tile_core L hy hj (by rw [he i hi])
      (by rw [he i hi]; dsimp [a]; omega)
    have h3 := (mem_filter.mp hi).2
    have h4 := (mem_filter.mp hj).2
    have hw := tile_bound hy hj
    simp only [seg,mem_Ico] at h3 h4
    have ne : i ≠ f i := by intro eq; rw [eq] at h3; omega
    have := M.sep i (f i) ne a h1 h2
    omega
  have hh := sum_le_sum aux
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,nz,← sum_image hin] at hh
  have bound := hh.trans (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => (L.pos i).le))
  unfold gap
  omega

#print axioms packing
#print axioms gap_step
end Piles.Slice
