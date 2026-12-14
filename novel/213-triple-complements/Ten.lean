import General
open Finset
namespace Atlas213

/-- One triple on the first four points and four disjoint perfect matchings
on the other six, each extended by a different point. -/
private def blocks : Finset (Finset (Fin 10)) :=
  {{1,2,3},{0,9,4},{0,5,8},{0,6,7},{1,9,5},{1,6,4},{1,7,8},{2,9,6},{2,7,5},{2,8,4},{3,9,7},{3,8,6},{3,4,5}}

set_option maxHeartbeats 4000000 in
private theorem certificate :
    blocks.card = 13 ∧ (∀ e ∈ blocks, e.card = 3) ∧
      ∀ e ∈ blocks, ∀ f ∈ blocks, e ≠ f → (e ∩ f).card ≤ 1 := by
  decide +kernel

theorem tenRows {n : ℕ} (a r : ℤ) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hn : a*120 + r*13 ≤ n)
    (hl : (n:ℤ) ≤ (4*a+r)*210)
    (start : (4*a+r)*210 < 6*(a*120 + r*13+1)+n) :
    Exact 10 n 3 (4*a+r) (6*n + ((4*a+r)*210-n)/6) := by
  let s := (univ : Finset (Fin 10))
  let T := s.powersetCard 3
  obtain ⟨sz,three,sep⟩ := certificate
  have sub : blocks ⊆ T := fun e he => mem_powersetCard.mpr ⟨subset_univ _,three e he⟩
  let D := blocks
  let W := fun e => a + if e ∈ D then r else 0
  have mass (t : Finset (Fin 10)) :
      level t 3 W = level t 3 (fun _ => a) + (((t.powersetCard 3).filter (· ∈ D)).card:ℤ)*r := by
    unfold level W
    rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul]
  refine ramp (m := 10) (n := n) (k := 3) (by decide) (4*a+r) (a*120+r*13) W ?_ ?_ ?_ hn hl start
  · intro e _
    unfold W
    split <;> omega
  · intro t ht
    have h := (mem_powersetCard.mp ht).2
    have one : ((t.powersetCard 3).filter (· ∈ D)).card ≤ 1 := by
      apply card_le_one.mpr
      intro e he f hf
      obtain ⟨et,ed⟩ := mem_filter.mp he
      obtain ⟨ft,fd⟩ := mem_filter.mp hf
      by_contra ne
      have u := card_le_card (union_subset (mem_powersetCard.mp et).1 (mem_powersetCard.mp ft).1)
      have p := card_union_add_card_inter e f
      have q := sep e ed f fd ne
      have x := three e ed
      have y := three f fd
      omega
    rw [mass,uniformCap (k := 3) a t h]
    exact add_le_add le_rfl (by simpa using mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr one) hr)
  · have eq : T.filter (· ∈ D) = D := by
      ext e
      rw [mem_filter]
      exact ⟨And.right,fun h => ⟨sub h,h⟩⟩
    change level s 3 W = _
    rw [mass,eq,show D.card = 13 from sz]
    unfold level
    rw [sum_const,nsmul_eq_mul,card_powersetCard,show s.card = 10 from card_fin _,show (10:ℕ).choose 3 = 120 by decide]
    ring

theorem earlierSix : Exact 10 247 3 5 1615 := by
  exact tenRows (n := 247) 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)

/-- No family of fourteen distinct bonus triples fits with at most one per four rows. -/
theorem packingLimit (D : Finset (Finset (Fin 10))) (three : ∀ e ∈ D, e.card = 3)
    (cap : ∀ t : Finset (Fin 10), t.card = 4 → (D.filter (· ⊆ t)).card ≤ 1) :
    D.card ≤ 13 := by
  let A := fun i : Fin 10 => D.filter (i ∈ ·)
  have deg (i : Fin 10) : (A i).card ≤ 4 := by
    let B := fun j : Fin 10 => (A i).filter (j ∈ ·)
    have one (j : Fin 10) (hj : j ∈ univ.erase i) : (B j).card ≤ 1 := by
      have ji := (mem_erase.mp hj).1
      apply card_le_one.mpr
      intro e he f hf
      obtain ⟨a,je⟩ := mem_filter.mp he
      obtain ⟨b,jf⟩ := mem_filter.mp hf
      obtain ⟨ed,ie⟩ := mem_filter.mp a
      obtain ⟨fd,iff'⟩ := mem_filter.mp b
      have h : 1 < (e ∩ f).card :=
        one_lt_card.mpr ⟨j,mem_inter.mpr ⟨je,jf⟩,i,mem_inter.mpr ⟨ie,iff'⟩,ji⟩
      have u := card_union_add_card_inter e f
      have x := three e ed
      have y := three f fd
      have low := card_le_card (show e ⊆ e ∪ f from subset_union_left)
      by_cases k : (e ∪ f).card = 4
      · exact card_le_one.mp (cap _ k) (mem_filter.mpr ⟨ed,subset_union_left⟩)
          (mem_filter.mpr ⟨fd,subset_union_right⟩)
      exact (eq_of_subset_of_card_le (show e ⊆ e ∪ f from subset_union_left) (by omega)).trans
        (eq_of_subset_of_card_le (show f ⊆ e ∪ f from subset_union_right) (by omega)).symm
    have total : ∑ j ∈ univ.erase i, (B j).card = (A i).card * 2 := by
      calc
        _ = ∑ j ∈ univ.erase i, ∑ e ∈ A i, if j ∈ e then 1 else 0 := by simp [B]
        _ = ∑ _e ∈ A i, 2 := by
          rw [sum_comm]
          apply sum_congr rfl
          intro e he
          obtain ⟨ed,ie⟩ := mem_filter.mp he
          have eq : (univ.erase i).filter (· ∈ e) = e.erase i := by ext j; simp
          rw [sum_boole,eq,card_erase_of_mem ie,three e ed]
          rfl
        _ = _ := by simp
    have le := sum_le_sum one
    rw [total] at le
    simp at le
    omega
  have total : ∑ i, (A i).card = D.card * 3 := by
    calc
      _ = ∑ i : Fin 10, ∑ e ∈ D, if i ∈ e then 1 else 0 := by simp [A]
      _ = ∑ _e ∈ D, 3 := by
        rw [sum_comm]
        apply sum_congr rfl
        intro e he
        simp [three e he]
      _ = _ := by simp
  have le := sum_le_sum (s := univ) (fun i _ => deg i)
  rw [total] at le
  simp at le
  omega

#print axioms packingLimit
#print axioms tenRows
#print axioms earlierSix
end Atlas213
