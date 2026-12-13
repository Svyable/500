module

public import Balance

@[expose] public section

namespace MatchingGap.Cycles

open Finset Balance
open scoped Classical

def arcs (S : Finset ℕ) (g : ℕ → ℕ → ℕ) := ∑ i ∈ S, ∑ j ∈ S, g i j

private theorem add_vertex {S : Finset ℕ} {v : ℕ} (hv : v ∉ S) (g : ℕ → ℕ → ℕ) :
    arcs (insert v S) g =
      g v v + (∑ j ∈ S, (g v j + g j v)) + arcs S g := by
  unfold arcs
  simp_rw [sum_insert hv, sum_add_distrib]
  omega

/-- A loopless digraph with no directed triangle has at most floor(m²/2) arcs.
Delete both ends of a digon, or count opposite pairs when none exists. -/
theorem digraph (S : Finset ℕ) (g : ℕ → ℕ → ℕ)
    (cap : ∀ i ∈ S, ∀ j ∈ S, g i j ≤ 1)
    (loop : ∀ i ∈ S, g i i = 0)
    (tri : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, g i j + g j k + g k i ≤ 2) :
    2 * arcs S g ≤ S.card * S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases single : ∀ i ∈ S, ∀ j ∈ S, g i j + g j i ≤ 1
    · have bound : (∑ i ∈ S, ∑ j ∈ S, (g i j + g j i)) ≤
          ∑ _ ∈ S, ∑ _ ∈ S, (1:ℕ) := sum_le_sum fun i hi => sum_le_sum (single i hi)
      simp only [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] at bound
      rw [sum_comm (f := fun i j => g j i)] at bound
      unfold arcs
      omega
    push Not at single
    obtain ⟨u,hu,v,hv,hg⟩ := single
    have vu := cap v hv u hu
    have uv := cap u hu v hv
    have ne : v ≠ u := by
      rintro rfl
      have := loop v hv
      omega
    let T := (S.erase u).erase v
    have ht : T ⊂ S := by
      refine ⟨(erase_subset _ _).trans (erase_subset _ _), fun h => ?_⟩
      exact notMem_erase _ _ (h hv)
    have inductionBound := ih T ht (fun i hi j hj => cap i (ht.1 hi) j (ht.1 hj))
      (fun i hi => loop i (ht.1 hi))
      (fun i hi j hj k hk => tri i (ht.1 hi) j (ht.1 hj) k (ht.1 hk))
    have cross : (∑ i ∈ T, (g u i + g i u)) + (∑ i ∈ T, (g v i + g i v)) ≤ T.card * 2 := by
      rw [← sum_add_distrib]
      refine le_trans (sum_le_sum (g := fun _ => 2) ?_) (by simp)
      intro i hi
      have := tri u hu v hv i (ht.1 hi)
      have := tri v hv u hu i (ht.1 hi)
      omega
    have hu' : u ∉ insert v T := by simp [T, ne.symm]
    have hv' : v ∉ T := notMem_erase _ _
    have back : S = insert u (insert v T) := by
      unfold T
      rw [insert_erase (mem_erase.mpr ⟨ne,hv⟩), insert_erase hu]
    rw [back, add_vertex hu', add_vertex hv', loop u hu, loop v hv,
      sum_insert hv', card_insert_of_notMem hu', card_insert_of_notMem hv']
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega

/-- Any labelling of ordered pairs by edges for which each directed
triangle packs gives an inequality for all shifted matching-free families. -/
theorem cycle_cut {r n : ℕ} {F : Edge → Prop} (hf : Family n r F) (hn : 3*r ≤ n)
    (S : Finset ℕ) (E : ℕ → ℕ → Edge)
    (sizes : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (E i j).card = r)
    (fits : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i ≠ j → j ≠ k → k ≠ i →
      Fit (E i j) (E j k) (E k i)) :
    2 * arcs S (fun i j => flag (i ≠ j ∧ F (E i j))) ≤ S.card * S.card := by
  apply digraph
  · intros
    unfold flag
    split <;> omega
  · intros; simp [flag]
  · intro i hi j hj k hk
    have h : ¬ ((i ≠ j ∧ F (E i j)) ∧ (j ≠ k ∧ F (E j k)) ∧ (k ≠ i ∧ F (E k i))) := by
      rintro ⟨⟨ij,fi⟩,⟨jk,fj⟩,⟨ki,fk⟩⟩
      exact no_triple hf hn (sizes i hi j hj ij) (sizes j hj k hk jk) (sizes k hk i hi ki)
        (fits i hi j hj k hk ij jk ki) fi fj fk
    unfold flag
    split_ifs <;> first | omega | tauto

/-- Six blocks of length six. At checkpoint s+1 the count is
2(s+1) + [s=i] - [s=j]. Fill the rightmost positions in each block. -/
def level (i j t : ℕ) : ℕ :=
  if t = 0 then 0 else 2*t + (if t = i+1 then 1 else 0) - (if t = j+1 then 1 else 0)

def entries (i j : ℕ) : List ℕ :=
  (List.range 36).filter fun z =>
    decide (6 - z % 6 ≤ level i j (z/6+1) - level i j (z/6))

def label (i j : ℕ) : Edge := (entries i j).toFinset

def sample : Test := ⟨{6,12,18,24,30},fun _ => 1,3⟩

private def hits (i j t : ℕ) := ((entries i j).filter fun z => decide (z < t)).length

private theorem nodup (i j : ℕ) : (entries i j).Nodup :=
  List.nodup_range.filter _

private theorem bridge (i j t : ℕ) : height (label i j) t = hits i j t := by
  rw [height, label, ← filter_mem_eq_inter, List.filter_toFinset,
    List.toFinset_card_of_nodup ((nodup i j).filter _)]
  simp only [mem_range,hits]

set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

private theorem sizes : ∀ i ∈ List.range 5, ∀ j ∈ List.range 5, (entries i j).length = 12 := by
  decide +kernel

theorem layer {i j : ℕ} (hi : i ∈ range 5) (hj : j ∈ range 5) :
    label i j ∈ (range 37).powersetCard 12 := by
  apply mem_powersetCard.mpr
  constructor
  · intro z hz
    unfold label entries at hz
    have h := List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hz)).1
    exact mem_range.mpr (by omega)
  · rw [label, List.toFinset_card_of_nodup (nodup i j)]
    exact sizes i (List.mem_range.mpr (mem_range.mp hi)) j (List.mem_range.mpr (mem_range.mp hj))

private theorem check_triangles :
    ∀ i ∈ List.range 5, ∀ j ∈ List.range 5, ∀ k ∈ List.range 5, ∀ t ∈ List.range 36,
      hits i j t + hits j k t + hits k i t ≤ t := by decide +kernel

theorem triangles {i j k : ℕ} (hi : i ∈ range 5) (hj : j ∈ range 5) (hk : k ∈ range 5) :
    Fit (label i j) (label j k) (label k i) := by
  intro t
  by_cases ht : t < 36
  · rw [bridge, bridge, bridge]
    exact check_triangles i (by simpa using hi) j (by simpa using hj)
      k (by simpa using hk) t (List.mem_range.mpr ht)
  · have aux {u v : ℕ} (hu : u ∈ range 5) (hv : v ∈ range 5) : height (label u v) t ≤ 12 :=
      (card_le_card inter_subset_left).trans (mem_powersetCard.mp (layer hu hv)).2.le
    have := aux hi hj
    have := aux hj hk
    have := aux hk hi
    omega

private theorem check_mass :
    ∀ i ∈ List.range 5, ∀ j ∈ List.range 5, i ≠ j →
      3 ≤ ∑ t ∈ sample.times, sample.w t * (3 * hits i j t - t) ∧
      4 * (∑ t ∈ sample.times, sample.w t * (t - 3 * hits i j t)) < 15 := by decide +kernel

theorem active {i j : ℕ} (hi : i ∈ range 5) (hj : j ∈ range 5) (ne : i ≠ j) :
    Good sample (label i j) := by
  unfold Good pos neg up down
  simp_rw [bridge]
  exact check_mass i (by simpa using hi) j (by simpa using hj) ne

/-- Twenty directed positions, each weighted 2/3 by the balanced point.
The integral cap is 12. -/
theorem separated :
    Feasible 12 (point sample) ∧
    (∀ F, Family 37 12 F → arcs (range 5) (fun i j => flag (i ≠ j ∧ F (label i j))) ≤ 12) ∧
    (12:ℚ) < ∑ i ∈ range 5, ∑ j ∈ range 5, if i ≠ j then point sample (label i j) else 0 := by
  refine ⟨Balance.feasible _ _, ?_, ?_⟩
  · intro F hf
    have h := cycle_cut hf (by decide) (range 5) label
      (fun _ hi _ hj _ => (mem_powersetCard.mp (layer hi hj)).2)
      (fun _ hi _ hj _ hk _ _ _ => triangles hi hj hk)
    rw [card_range] at h
    omega
  · have eq : (∑ i ∈ range 5, ∑ j ∈ range 5, if i ≠ j then point sample (label i j) else 0) =
        ∑ i ∈ range 5, ∑ j ∈ range 5, if i ≠ j then (2:ℚ)/3 else 0 := by
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      by_cases h : i = j
      · simp [h]
      · simp [h, point, active hi hj h]
    rw [eq]
    decide +kernel

end MatchingGap.Cycles
