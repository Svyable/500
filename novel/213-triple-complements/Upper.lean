import Count
open Finset
namespace Atlas213
variable {α : Type} [DecidableEq α]

/-- A maximum matching, represented by its indicator. -/
theorem matching (s : Finset α) :
    ∃ M : MatrixCounts α, (∀ e, 0 ≤ M e ∧ M e ≤ 1) ∧
      (∀ e, ¬ e ⊆ s → M e = 0) ∧
      (∀ i j k : α, i ≠ j → i ≠ k → j ≠ k → M {i,j} + M {i,k} + M {j,k} ≤ 1) ∧
      pairs s M = (s.card:ℤ)/2 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : 1 < s.card
    · obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp h
      let r := (s.erase x).erase y
      have hy' : y ∈ s.erase x := mem_erase.mpr ⟨ne.symm,hy⟩
      have hr : r.card + 2 = s.card := by
        dsimp [r]; rw [card_erase_of_mem hy',card_erase_of_mem hx]; omega
      have sub : r ⊆ s := (erase_subset _ _).trans (erase_subset _ _)
      obtain ⟨M,b,supp,tri,size⟩ := ih r (ssubset_iff_of_subset sub |>.mpr ⟨x,hx,by simp [r]⟩)
      let N := fun e => if e = ({x,y} : Finset α) then (1:ℤ) else M e
      have xr : x ∉ r := by simp [r]
      have yr : y ∉ r := by simp [r]
      have z {i j : α} (ij : i ≠ j) :
          N {i,j} = 0 ∨ (i ∈ r ∧ j ∈ r) ∨ (i=x ∧ j=y) ∨ (i=y ∧ j=x) := by
        by_cases eq : ({i,j} : Finset α) = {x,y}
        · have hi : i = x ∨ i = y := by
            have : i ∈ ({x,y} : Finset α) := eq ▸ mem_insert_self _ _
            simpa using this
          have hj : j = x ∨ j = y := by
            have : j ∈ ({x,y} : Finset α) := by rw [← eq]; simp
            simpa using this
          grind
        · by_cases ss : ({i,j} : Finset α) ⊆ r
          · exact .inr (.inl ⟨ss (by simp),ss (by simp)⟩)
          · exact .inl (by simp [N,eq,supp _ ss])
      have bn (e) : 0 ≤ N e ∧ N e ≤ 1 := by
        dsimp [N]
        split
        · decide
        · exact b _
      have ins (e : Finset α) (he : e ⊆ r) : N e = M e := by
        have : e ≠ {x,y} := by rintro rfl; exact xr (he (by simp))
        simp [N,this]
      refine ⟨N,bn,?_,?_,?_⟩
      · intro e he
        have ne' : e ≠ {x,y} := by rintro rfl; exact he (by simp [insert_subset_iff,hx,hy])
        simp [N,ne',supp e (fun es => he (es.trans sub))]
      · intro i j k ij ik jk
        by_cases allin : i ∈ r ∧ j ∈ r ∧ k ∈ r
        · obtain ⟨hi,hj,hk⟩ := allin
          rw [ins {i,j} (by simp [insert_subset_iff,hi,hj]),ins {i,k} (by simp [insert_subset_iff,hi,hk]),ins {j,k} (by simp [insert_subset_iff,hj,hk])]
          exact tri i j k ij ik jk
        have zi := z ij
        have zj := z ik
        have zk := z jk
        have ui := bn {i,j}
        have uj := bn {i,k}
        have uk := bn {j,k}
        grind
      · have se : s = insert x (insert y r) := by simp [r,insert_erase hy',insert_erase hx]
        have p : pairs r N = pairs r M :=
          sum_congr rfl (fun e he => ins e (mem_powersetCard.mp he).1)
        have xx : ∑ i ∈ r, N {x,i} = 0 := by
          apply sum_eq_zero
          intro i hi
          have := z (show x ≠ i by rintro rfl; contradiction)
          grind
        have yy : ∑ i ∈ r, N {y,i} = 0 := by
          apply sum_eq_zero
          intro i hi
          have := z (show y ≠ i by rintro rfl; contradiction)
          grind
        have xy : N {x,y} = 1 := by simp [N]
        conv_lhs => rw [se,pairs_insert (by simp [ne,xr]),pairs_insert yr,sum_insert yr,p,xx,yy,xy]
        omega
    · refine ⟨fun _ => 0,by simp,by simp,by simp,?_⟩
      simp only [pairs,sum_const_zero]
      omega

theorem offset (s : Finset α) (hs : 10 ≤ s.card) (a : ℤ) (F : MatrixCounts α)
    (ok : Free s a F) :
    gain s F ≤ peak s a ∧ gain s F ≤ max (cols s F) (base s a + 5) := by
  obtain ⟨M,_,_,tri,sz⟩ := matching s
  let f := fun e => F e - a + F ∅ * M e
  let v := fun i => F {i}
  have cap : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i ≠ j → i ≠ k → j ≠ k →
      f {i,j} + f {i,k} + f {j,k} + v i + v j + v k ≤ 1 := by
    intro i hi j hj k hk ij ik jk
    have e : ({i,j,k} : Finset α).card = 3 := card_eq_three.mpr ⟨i,j,k,ij,ik,jk,rfl⟩
    have t := ok.2 {i,j,k} (mem_powersetCard.mpr ⟨by simp [insert_subset_iff,hi,hj,hk],e⟩)
    rw [cols_three _ e,pair_three i j k ij ik jk,sum_insert (by simp [ij,ik]),
      sum_insert (by simpa using jk),sum_singleton] at t
    unfold f v
    linarith only [t,ok.1 {i,j,k},mul_le_mul_of_nonneg_left (tri i j k ij ik jk) (ok.1 ∅)]
  have cost : pairs s f = pairs s F - base s a + F ∅ * ((s.card:ℤ)/2) := by
    unfold f pairs base
    rw [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_powersetCard]
    unfold pairs at sz
    rw [sz,mul_comm a]
  have h := charged s (by omega) f v (fun i => ok.1 {i}) cap
  obtain ⟨p,q⟩ := small s F ok.1
  have u := ok.1 ∅
  have m : 5 ≤ (s.card:ℤ)/2 := by omega
  have l := mul_le_mul_of_nonneg_left m u
  have up := h.1
  rw [max_eq_left m] at up
  unfold v at *
  unfold peak
  constructor
  · linarith only [up,cost,p,l,u]
  · by_cases w : ∃ i ∈ s, 0 < F {i}
    · exact le_trans (by linarith only [h.2 w,cost,p,l,u] : gain s F ≤ base s a + 5) (le_max_right _ _)
    have z : ∑ i ∈ s, F {i} = 0 := sum_eq_zero (fun i hi =>
      le_antisymm (le_of_not_gt (fun ht => w ⟨i,hi,ht⟩)) (ok.1 _))
    by_cases b : F ∅ = 0
    · exact le_trans (by omega : gain s F ≤ cols s F) (le_max_left _ _)
    · have r := mul_le_mul_of_nonneg_right (show 1 ≤ F ∅ by omega)
        (show 0 ≤ (s.card:ℤ)/2 - 3 by omega)
      exact le_trans (by linarith only [r,cost,p,up,z] : gain s F ≤ base s a + 5) (le_max_right _ _)

end Atlas213
