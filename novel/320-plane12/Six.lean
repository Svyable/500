import Completion

/-! The incidence patterns of six flats with at most two on each line. -/
namespace ProofAtlas500.Plane12.ArcFamily
open Finset
variable {P : Type} [DecidableEq P] (D : ArcFamily P)

def fours := D.X.filter fun x => D.r x = 4
def omitted (x : P) := D.planes \ D.through x

theorem matching (ht : D.planes.card = 6) :
    (∀ x ∈ D.fours, (D.omitted x).card = 2) ∧
    (D.fours : Set P).PairwiseDisjoint D.omitted := by
  constructor
  · intro x hx
    have eq := (mem_filter.mp hx).2
    unfold r at eq
    unfold omitted
    rw [card_sdiff_of_subset (show D.through x ⊆ D.planes from filter_subset _ _)]
    omega
  · intro x hx y hy ne
    obtain ⟨hx,rx⟩ := mem_filter.mp hx
    obtain ⟨hy,ry⟩ := mem_filter.mp hy
    have bound := D.atMostTwo hx hy ne
    have eq : (D.through x).filter (fun A => y ∈ A) = D.through x ∩ D.through y := by
      ext A
      simp [through,and_assoc]
      tauto
    rw [eq] at bound
    have u := card_union_add_card_inter (D.through x) (D.through y)
    have sub : D.through x ∪ D.through y ⊆ D.planes :=
      union_subset (filter_subset _ _) (filter_subset _ _)
    unfold r at rx ry
    have all := eq_of_subset_of_card_le sub (by omega)
    apply disjoint_left.mpr
    intro A ha hb
    have hm := (mem_sdiff.mp ha).1
    rw [← all] at hm
    exact (mem_union.mp hm).elim (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).2

theorem pair_balance_general {A B : Finset P}
    (ha : A ∈ D.planes) (hb : B ∈ D.planes) (ne : A ≠ B) :
    ((A ∩ B).filter fun x => D.r x = 2).card + D.planes.card =
      ((A ∩ B).filter fun x => D.r x = 4).card + 6 := by
  have hl := D.pair A ha B hb ne
  have two : (D.onLine (A ∩ B)).card = 2 := by
    have le : ({A,B} : Finset (Finset P)) ⊆ D.onLine (A ∩ B) := by
      intro C hc
      rcases mem_insert.mp hc with rfl|h
      · exact mem_filter.mpr ⟨ha,inter_subset_left⟩
      · obtain rfl := mem_singleton.mp h
        exact mem_filter.mpr ⟨hb,inter_subset_right⟩
    have e := card_le_card le
    rw [card_pair ne] at e
    exact le_antisymm (D.capacity _ hl) e
  have eq : ∀ x ∈ A ∩ B, D.r x =
      3 - (if D.r x = 2 then (1 : ℤ) else 0) + (if D.r x = 4 then 1 else 0) := by
    intro x hx
    have lo := D.line_le hx
    have hi := D.four_limit (D.inside _ hl hx)
    rw [two] at lo
    split_ifs <;> omega
  have e := sum_congr rfl eq
  rw [D.line_total hl,two,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,
    D.four _ hl,sum_boole,sum_boole] at e
  omega

theorem pair_balance (ht : D.planes.card = 6) {A B : Finset P}
    (ha : A ∈ D.planes) (hb : B ∈ D.planes) (ne : A ≠ B) :
    ((A ∩ B).filter fun x => D.r x = 2).card =
      ((A ∩ B).filter fun x => D.r x = 4).card := by
  have := D.pair_balance_general ha hb ne
  omega

private theorem double_partner {x : P} {A : Finset P}
    (rx : D.r x = 2) : ∃ B ∈ D.planes, A ≠ B ∧ x ∈ B := by
  unfold r at rx
  obtain ⟨B,hb,ne⟩ := exists_mem_ne (show 1 < (D.through x).card by omega) A
  exact ⟨B,(mem_filter.mp hb).1,Ne.symm ne,(mem_filter.mp hb).2⟩

/-- If a plane missed every fourfold point it would contain three singleton
points. Joining two of them would force a fourfold point in the plane. -/
theorem meets_four (ht : D.planes.card = 6) {A : Finset P} (ha : A ∈ D.planes) :
    ∃ x ∈ D.fours, x ∈ A := by
  by_contra! miss
  have no : ∀ x ∈ A, D.r x ≠ 4 := fun x hx h =>
    miss x (mem_filter.mpr ⟨D.sub A ha hx,h⟩) hx
  have eq : ∀ x ∈ A, D.r x = 3 - 2 * (if D.r x = 1 then (1 : ℤ) else 0) := by
    intro x hx
    have pos := card_pos.mpr (show (D.through x).Nonempty from
      ⟨A,mem_filter.mpr ⟨ha,hx⟩⟩)
    have hi := D.four_limit (D.sub A ha hx)
    have bad : D.r x ≠ 2 := by
      intro rx
      obtain ⟨B,hb,ne,xb⟩ := D.double_partner (A := A) rx
      have h := card_pos.mpr (show ((A ∩ B).filter fun y => D.r y = 2).Nonempty from
        ⟨x,mem_filter.mpr ⟨mem_inter.mpr ⟨hx,xb⟩,rx⟩⟩)
      rw [D.pair_balance ht ha hb ne] at h
      obtain ⟨y,hy⟩ := card_pos.mp h
      exact no y (mem_inter.mp (mem_filter.mp hy).1).1 (mem_filter.mp hy).2
    have := no x hx
    unfold r at *
    split <;> omega
  have eq' : ∀ B ∈ D.planes, ((A ∩ B).card : ℤ) = 4 + if B = A then (9 : ℤ) else 0 := by
    intro B hb
    by_cases e : B = A
    · subst B; simp [D.thirteen A ha]
    · simp [e,D.four _ (D.pair A ha B hb (Ne.symm e))]
  have count := D.total A
  rw [sum_congr rfl eq,sum_congr rfl eq',sum_sub_distrib,← mul_sum,sum_boole,
    sum_add_distrib,sum_ite_eq',ite_eq_left ha,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    D.thirteen A ha,ht] at count
  have many : 1 < (A.filter fun x => D.r x = 1).card := by omega
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < (A.filter fun x => D.r x = 1).card)
  obtain ⟨y,hy,ne⟩ := exists_mem_ne many x
  obtain ⟨xa,rx⟩ := mem_filter.mp hx
  obtain ⟨ya,ry⟩ := mem_filter.mp hy
  obtain ⟨L,⟨hl,yl,xl⟩,_⟩ := D.join y (D.sub A ha ya) x (D.sub A ha xa) ne
  have sub := (D.meets L hl A ha).resolve_left fun h => ne
    (card_le_one.mp h.le y (mem_inter.mpr ⟨yl,ya⟩) x (mem_inter.mpr ⟨xl,xa⟩))
  have one := card_pos.mpr (show (D.onLine L).Nonempty from
    ⟨A,mem_filter.mpr ⟨ha,sub⟩⟩)
  have y' : y ∈ L.erase x := mem_erase.mpr ⟨ne,yl⟩
  have le : ∀ z ∈ (L.erase x).erase y, D.r z ≤ 3 := by
    intro z hz
    have := eq z (sub (mem_erase.mp (mem_erase.mp hz).2).2)
    split at this <;> omega
  have bound := sum_le_sum le
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem y',card_erase_of_mem xl,D.four L hl] at bound
  have tot := D.line_total hl
  rw [← sum_erase_add _ _ xl,← sum_erase_add _ _ y'] at tot
  omega

theorem two_or_three (ht : D.planes.card = 6) : D.fours.card = 2 ∨ D.fours.card = 3 := by
  obtain ⟨two,dis⟩ := D.matching ht
  have sub : D.fours.biUnion D.omitted ⊆ D.planes := by
    intro A h
    obtain ⟨_,_,h⟩ := mem_biUnion.mp h
    exact (mem_sdiff.mp h).1
  have hi := card_le_card sub
  rw [card_biUnion dis,sum_congr rfl two,sum_const,nsmul_eq_mul] at hi
  have sub' : D.planes ⊆ D.fours.biUnion D.through := by
    intro A ha
    obtain ⟨x,hx,xa⟩ := D.meets_four ht ha
    exact mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨ha,xa⟩⟩
  have lo := (card_le_card sub').trans card_biUnion_le
  have eq : ∀ x ∈ D.fours, (D.through x).card = 4 := by
    intro x hx
    have h := (mem_filter.mp hx).2
    unfold r at h
    omega
  rw [sum_congr rfl eq,sum_const,nsmul_eq_mul] at lo
  simp only [Nat.cast_id] at lo hi
  omega

#print axioms matching
#print axioms pair_balance_general
#print axioms pair_balance
#print axioms meets_four
#print axioms two_or_three
end ProofAtlas500.Plane12.ArcFamily
