import Fourth

namespace FourBias
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def star (H : Finset (Finset ι)) (i : ι) := H.filter (i ∈ ·)
def near (H : Finset (Finset ι)) (i : ι) := (star H i).biUnion id

omit [Fintype ι] in
theorem near_iff {H : Finset (Finset ι)} {i j : ι} :
    j ∈ near H i ↔ ∃ s ∈ H, i ∈ s ∧ j ∈ s := by
  simp [near,star,and_assoc]

/- In an even triple cover every vertex in an edge meets at least four
edges. Equality fixes its entire star. -/
omit [Fintype ι] in
theorem coverStar {H : Finset (Finset ι)}
    (size : ∀ s ∈ H, s.card = 4)
    (extend : ∀ s ∈ H, ∀ j ∈ s, ∃ t ∈ H, t ≠ s ∧ s.erase j ⊆ t)
    (i : ι) (s : Finset ι) (hs : s ∈ H) (hi : i ∈ s) :
    4 ≤ (star H i).card ∧ ((star H i).card = 4 →
      ∀ t ∈ star H i, 3 ≤ (s ∩ t).card) := by
  classical
  have ex (j : ι) : ∃ t, j ∈ s → t ∈ H ∧ t ≠ s ∧ s.erase j ⊆ t := by
    by_cases h : j ∈ s
    · obtain ⟨t,r⟩ := extend s hs j h
      exact ⟨t,fun _ => r⟩
    exact ⟨∅,by simp [h]⟩
  choose T spec using ex
  have absent (j : ι) (hj : j ∈ s) : j ∉ T j := by
    obtain ⟨a,b,c⟩ := spec j hj
    intro r
    have sub : s ⊆ T j := by
      rw [← insert_erase hj]
      exact insert_subset r c
    exact b (eq_of_subset_of_card_le sub (by rw [size _ a,size _ hs])).symm
  have inj : Set.InjOn T ↑(s.erase i) := by
    intro j hj k hk eq
    obtain ⟨_,hj⟩ := mem_erase.mp hj
    obtain ⟨_,hk⟩ := mem_erase.mp hk
    by_contra ne
    exact absent j hj (eq.symm ▸ (spec k hk).2.2 (mem_erase.mpr ⟨ne,hj⟩))
  let X := insert s ((s.erase i).image T)
  have sub : X ⊆ star H i := by
    refine insert_subset (mem_filter.mpr ⟨hs,hi⟩) ?_
    intro t ht
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    obtain ⟨ne,hj⟩ := mem_erase.mp hj
    exact mem_filter.mpr ⟨(spec j hj).1,(spec j hj).2.2 (mem_erase.mpr ⟨ne.symm,hi⟩)⟩
  have card : X.card = 4 := by
    have no : s ∉ (s.erase i).image T := by
      intro h
      obtain ⟨j,hj,r⟩ := mem_image.mp h
      exact (spec j (mem_erase.mp hj).2).2.1 r
    rw [show X = _ from rfl,card_insert_of_notMem no, card_image_of_injOn inj,
      card_erase_of_mem hi,size _ hs]
  refine ⟨card ▸ card_le_card sub,fun he t ht => ?_⟩
  rw [← eq_of_subset_of_card_le sub (by omega)] at ht
  rcases mem_insert.mp ht with rfl|ht
  · simp [size _ hs]
  obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
  have hj := (mem_erase.mp hj).2
  have w := card_le_card (inter_subset_inter (erase_subset j s) (spec j hj).2.2)
  simpa [card_erase_of_mem hj,size _ hs] using w

theorem noNine {H : Finset (Finset ι)}
    (size : ∀ s ∈ H, s.card = 4)
    (extend : ∀ s ∈ H, ∀ j ∈ s, ∃ t ∈ H, t ≠ s ∧ s.erase j ⊆ t)
    (all : ∀ i, ∃ s ∈ H, i ∈ s)
    (n : Fintype.card ι = 9) (m : H.card ≤ 9) : False := by
  have low (i : ι) : 4 ≤ (star H i).card := by
    obtain ⟨s,hs,hi⟩ := all i
    exact (coverStar size extend i s hs hi).1
  have total : ∑ i, (star H i).card = 4*H.card := by
    simp only [star,card_filter]
    rw [sum_comm]
    have a (s : Finset ι) (hs : s ∈ H) : (∑ i, if i ∈ s then 1 else 0) = 4 := by
      rw [sum_boole,show univ.filter (· ∈ s) = s by ext; simp,size s hs]; norm_num
    rw [sum_congr rfl a]
    simp [mul_comm]
  have exact4 (i : ι) : (star H i).card = 4 := by
    by_contra ne
    have r := sum_lt_sum (s:=univ) (fun j _ => low j) ⟨i,mem_univ _,lt_of_le_of_ne (low i) (Ne.symm ne)⟩
    simp only [sum_const,card_univ,n,smul_eq_mul,total] at r
    omega
  have overlap (s t : Finset ι) (hs : s ∈ H) (ht : t ∈ H)
      (i : ι) (a : i ∈ s) (b : i ∈ t) : 3 ≤ (s ∩ t).card :=
    (coverStar size extend i s hs a).2 (exact4 i) t (mem_filter.mpr ⟨ht,b⟩)
  have trans (i j k : ι) (ij : j ∈ near H i) (jk : k ∈ near H j) : k ∈ near H i := by
    obtain ⟨s,hs,a,b⟩ := near_iff.mp ij
    obtain ⟨t,ht,c,d⟩ := near_iff.mp jk
    by_cases u : i ∈ t
    · exact near_iff.mpr ⟨t,ht,u,d⟩
    by_cases v : k ∈ s
    · exact near_iff.mpr ⟨s,hs,a,v⟩
    obtain ⟨r,hr,ne,sub⟩ := extend s hs j b
    have h1 := overlap s t hs ht j b c
    have hx : (s ∩ t).erase j ⊆ r ∩ t := by
      intro z hz
      obtain ⟨neq,w⟩ := mem_erase.mp hz
      exact mem_inter.mpr ⟨sub (mem_erase.mpr ⟨neq,(mem_inter.mp w).1⟩),(mem_inter.mp w).2⟩
    have g := card_le_card hx
    rw [card_erase_of_mem (mem_inter.mpr ⟨b,c⟩)] at g
    obtain ⟨l,hl⟩ := card_pos.mp (show 0 < (r ∩ t).card by omega)
    have big := overlap r t hr ht l (mem_inter.mp hl).1 (mem_inter.mp hl).2
    have ir := sub (mem_erase.mpr ⟨show i ≠ j from fun e => u (e.symm ▸ c),a⟩)
    have jr : j ∉ r := by
      intro p
      have sb : s ⊆ r := by rw [← insert_erase b]; exact insert_subset p sub
      exact ne (eq_of_subset_of_card_le sb (by rw [size _ hr,size _ hs])).symm
    refine near_iff.mpr ⟨r,hr,ir,?_⟩
    by_contra kr
    have z : r ∩ t ⊆ (t.erase j).erase k := by
      intro x hx
      obtain ⟨p,q⟩ := mem_inter.mp hx
      exact mem_erase.mpr ⟨by rintro rfl; contradiction,mem_erase.mpr ⟨by rintro rfl; contradiction,q⟩⟩
    have l := card_le_card z
    rw [card_erase_of_mem (mem_erase.mpr ⟨show k ≠ j from fun e => v (e.symm ▸ b),d⟩),
        card_erase_of_mem c,size t ht] at l
    omega
  have many (i : ι) : 5 ≤ (near H i).card := by
    obtain ⟨s,hs,a⟩ := all i
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (s.erase i).card by
      rw [card_erase_of_mem a,size s hs]; decide)
    obtain ⟨ne,hj⟩ := mem_erase.mp hj
    obtain ⟨t,ht,ts,sub⟩ := extend s hs j hj
    have u : s ⊆ near H i := fun k m => near_iff.mpr ⟨s,hs,a,m⟩
    have v : t ⊆ near H i := fun k m =>
      near_iff.mpr ⟨t,ht,sub (mem_erase.mpr ⟨ne.symm,a⟩),m⟩
    by_contra! lt
    exact ts ((eq_of_subset_of_card_le v (by rw [size _ ht]; omega)).trans
      (eq_of_subset_of_card_le u (by rw [size _ hs]; omega)).symm)
  have any (i j : ι) : j ∈ near H i := by
    have r := card_union_add_card_inter (near H i) (near H j)
    have k := card_le_univ (near H i ∪ near H j)
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (near H i ∩ near H j).card by
      have := many i; have := many j; omega)
    obtain ⟨a,b⟩ := mem_inter.mp hx
    obtain ⟨s,hs,hj,hx⟩ := near_iff.mp b
    exact trans i x j a (near_iff.mpr ⟨s,hs,hx,hj⟩)
  obtain ⟨i,_⟩ := card_pos.mp (show 0 < (univ : Finset ι).card by simp [n])
  obtain ⟨s,hs,hi⟩ := all i
  have small : (near H i).card ≤ 8 := by
    have sub : near H i ⊆ s ∪ (star H i).biUnion (fun t => t \ s) := by
      intro x hx
      obtain ⟨t,ht,a,b⟩ := near_iff.mp hx
      by_cases v : x ∈ s
      · exact mem_union_left _ v
      exact mem_union_right _ (mem_biUnion.mpr ⟨t,mem_filter.mpr ⟨ht,a⟩,mem_sdiff.mpr ⟨b,v⟩⟩)
    have b (t) (ht : t ∈ star H i) : (t \ s).card ≤ 1 := by
      obtain ⟨p,q⟩ := mem_filter.mp ht
      have := overlap t s p hs i q hi
      have := card_sdiff_add_card_inter t s
      have := size t p
      omega
    have r := card_biUnion_le (s:=star H i) (t:=fun t => t \ s)
    have k := sum_le_sum b
    simp [exact4] at k
    exact le_trans (card_le_card sub) (le_trans (card_union_le _ _) (by rw [size _ hs]; omega))
  have w : near H i = univ := eq_univ_of_forall (any i)
  rw [w,card_univ,n] at small
  omega
end FourBias
