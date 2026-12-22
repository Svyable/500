import Links

/-! A parity obstruction for eleven blocks. A small star has exactly four
neighbors. Two adjacent small stars remove a complete five-vertex boundary. -/
namespace FourBias
open Finset
variable {ι : Type} [DecidableEq ι] {H : Finset (Finset ι)}

def Cycle4 (H : Finset (Finset ι)) : Prop :=
  (∀ s ∈ H, s.card = 4) ∧ ∀ t : Finset ι, t.card = 3 → 2 ∣ (H.filter (t ⊆ ·)).card

theorem Cycle4.next (h : Cycle4 H) (s : Finset ι) (hs : s ∈ H) (a : ι) (ha : a ∈ s) :
    ∃ t ∈ H, t ≠ s ∧ s.erase a ⊆ t := by
  have r := h.2 (s.erase a) (by rw [card_erase_of_mem ha,h.1 s hs])
  by_contra! no
  have one : H.filter (s.erase a ⊆ ·) = {s} := by
    ext t
    simp only [mem_filter,mem_singleton]
    exact ⟨fun p => by by_contra ne; exact no t p.1 ne p.2,
      by rintro rfl; exact ⟨hs,erase_subset _ _⟩⟩
  rw [one,card_singleton] at r
  omega

theorem star_sum (B : Finset (Finset ι)) (U : Finset ι) :
    ∑ i ∈ U, (star B i).card = ∑ s ∈ B, (s ∩ U).card := by
  simp only [star,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [sum_boole,show U.filter (· ∈ s) = s ∩ U by ext; simp [and_comm]]
  simp

theorem Cycle4.pair (h : Cycle4 H) {i j : ι} (ij : i ≠ j) (m : j ∈ near H i) :
    3 ≤ (star H i ∩ star H j).card ∧ star H i ≠ star H j := by
  obtain ⟨s,hs,hi,hj⟩ := near_iff.mp m
  have size : ((s.erase i).erase j).card = 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨ij.symm,hj⟩),card_erase_of_mem hi,h.1 _ hs]
  obtain ⟨a,b,ab,e⟩ := card_eq_two.mp size
  have step (x) (hx : x ∈ (s.erase i).erase j) :
      ∃ u ∈ star H i ∩ star H j, u ≠ s ∧ x ∉ u ∧ s.erase x ⊆ u := by
    obtain ⟨xj,m⟩ := mem_erase.mp hx
    obtain ⟨xi,m⟩ := mem_erase.mp m
    obtain ⟨u,p,q,r⟩ := h.next _ hs _ m
    refine ⟨u,mem_inter.mpr ⟨mem_filter.mpr ⟨p,r (mem_erase.mpr ⟨xi.symm,hi⟩)⟩,
      mem_filter.mpr ⟨p,r (mem_erase.mpr ⟨xj.symm,hj⟩)⟩⟩,q,?_,r⟩
    intro ux
    have z : s ⊆ u := by rw [← insert_erase m]; exact insert_subset ux r
    exact q (eq_of_subset_of_card_le z (by rw [h.1 _ hs,h.1 _ p])).symm
  have ha : a ∈ (s.erase i).erase j := by rw [e]; simp
  obtain ⟨u,p,q,r,_⟩ := step a ha
  obtain ⟨v,l,k,_,sub⟩ := step b (by rw [e]; simp)
  have uv : u ≠ v := by
    intro eq
    apply r
    rw [eq]
    exact sub (mem_erase.mpr ⟨ab, (mem_erase.mp (mem_erase.mp ha).2).2⟩)
  constructor
  · have m : ({u,v,s} : Finset (Finset ι)) ⊆ star H i ∩ star H j :=
      insert_subset p (insert_subset l (singleton_subset_iff.mpr (mem_inter.mpr
        ⟨mem_filter.mpr ⟨hs,hi⟩,mem_filter.mpr ⟨hs,hj⟩⟩)))
    simpa [uv,q,k] using card_le_card m
  · obtain ⟨t,ht,ne,sub⟩ := h.next _ hs _ hj
    intro g
    have b : t ∈ star H i := mem_filter.mpr ⟨ht,sub (mem_erase.mpr ⟨ij,hi⟩)⟩
    rw [g] at b
    have z : s ⊆ t := by rw [← insert_erase hj]; exact insert_subset (mem_filter.mp b).2 sub
    exact ne (eq_of_subset_of_card_le z (by rw [h.1 _ hs,h.1 _ ht])).symm

theorem Cycle4.neighbors (h : Cycle4 H) {i : ι} (k : (star H i).card = 4) :
    (near H i).card ≤ 5 := by
  let U := (near H i).erase i
  have v (j) (hj : j ∈ U) : 3 ≤ (star (star H i) j).card := by
    have eq : star (star H i) j = star H i ∩ star H j := by ext; simp [star,and_assoc]; tauto
    rw [eq]
    exact (h.pair (mem_erase.mp hj).1.symm (mem_erase.mp hj).2).1
  have w (s) (hs : s ∈ star H i) : (s ∩ U).card ≤ 3 := by
    have sub : s ∩ U ⊆ s.erase i := fun _ a =>
      mem_erase.mpr ⟨(mem_erase.mp (mem_inter.mp a).2).1,(mem_inter.mp a).1⟩
    apply (card_le_card sub).trans
    rw [card_erase_of_mem (mem_filter.mp hs).2,h.1 _ (mem_filter.mp hs).1]
  have r := (sum_le_sum v).trans ((star_sum _ _).le.trans (sum_le_sum w))
  simp only [sum_const,smul_eq_mul,k] at r
  have z := card_le_card (show near H i ⊆ insert i U by simp [U])
  have l := card_insert_le i U
  omega

theorem Cycle4.boundary (h : Cycle4 H) {i j : ι} (ij : i ≠ j) (m : j ∈ near H i)
    (a : (star H i).card = 4) (b : (star H j).card = 4) :
    ∃ C : Finset ι, C.card = 5 ∧ C.powersetCard 4 ⊆ H := by
  let D := star H i ∩ star H j
  let C := D.biUnion id
  obtain ⟨lo,ne⟩ := h.pair ij m
  have face (s) (hs : s ∈ D) : s ⊆ C := fun _ u => mem_biUnion.mpr ⟨s,hs,u⟩
  have big : 5 ≤ C.card := by
    by_contra! z
    have r : D.card ≤ 1 := card_le_one.mpr fun s hs t ht => by
      have eq (u) (hu : u ∈ D) : u = C :=
        eq_of_subset_of_card_le (face u hu) (by
          rw [h.1 _ (mem_filter.mp (mem_inter.mp hu).1).1]; omega)
      exact (eq s hs).trans (eq t ht).symm
    change 3 ≤ D.card at lo
    omega
  have left : C ⊆ near H i := by
    intro x hx
    obtain ⟨s,hs,r⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨s,(mem_inter.mp hs).1,r⟩
  have right : C ⊆ near H j := by
    intro x hx
    obtain ⟨s,hs,r⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨s,(mem_inter.mp hs).2,r⟩
  have ci := eq_of_subset_of_card_le left ((h.neighbors a).trans big)
  have cj := eq_of_subset_of_card_le right ((h.neighbors b).trans big)
  have sz := le_antisymm (ci ▸ h.neighbors a : C.card ≤ 5) big
  have sub : star H i ∪ star H j ⊆ C.powersetCard 4 := by
    intro s hs
    rcases mem_union.mp hs with hs|hs
    · rw [ci]
      exact mem_powersetCard.mpr ⟨fun x hx => mem_biUnion.mpr ⟨s,hs,hx⟩,h.1 _ (mem_filter.mp hs).1⟩
    · rw [cj]
      exact mem_powersetCard.mpr ⟨fun x hx => mem_biUnion.mpr ⟨s,hs,hx⟩,h.1 _ (mem_filter.mp hs).1⟩
  have card : (C.powersetCard 4).card = 5 := by rw [card_powersetCard,sz]; decide
  have big' : 5 ≤ (star H i ∪ star H j).card := by
    by_contra! l
    exact ne ((eq_of_subset_of_card_le subset_union_left (by omega)).trans
      (eq_of_subset_of_card_le subset_union_right (by omega)).symm)
  refine ⟨C,sz,?_⟩
  rw [← eq_of_subset_of_card_le sub (by omega)]
  exact union_subset (filter_subset _ _) (filter_subset _ _)

theorem Cycle4.strip (h : Cycle4 H) {C : Finset ι} (sz : C.card = 5)
    (sub : C.powersetCard 4 ⊆ H) : Cycle4 (H \ C.powersetCard 4) := by
  refine ⟨fun s hs => h.1 s (mem_sdiff.mp hs).1, fun t ht => ?_⟩
  let B := C.powersetCard 4
  have r : 2 ∣ (B.filter (t ⊆ ·)).card := by
    by_cases a : t ⊆ C
    · have eq : B.filter (t ⊆ ·) = (C \ t).image (fun i => insert i t) := by
        ext s
        constructor
        · intro p
          obtain ⟨hs,ts⟩ := mem_filter.mp p
          obtain ⟨sc,k⟩ := mem_powersetCard.mp hs
          have j : (s \ t).card = 1 := by rw [card_sdiff_of_subset ts,k,ht]
          obtain ⟨i,hi⟩ := card_eq_one.mp j
          have m := mem_sdiff.mp (show i ∈ s \ t by rw [hi]; simp)
          refine mem_image.mpr ⟨i,mem_sdiff.mpr ⟨sc m.1,m.2⟩,?_⟩
          simpa [hi] using sdiff_union_of_subset ts
        · intro p
          obtain ⟨i,m,rfl⟩ := mem_image.mp p
          obtain ⟨u,v⟩ := mem_sdiff.mp m
          exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset u a,by
            rw [card_insert_of_notMem v,ht]⟩,subset_insert _ _⟩
      have inj : Set.InjOn (fun i => insert i t) ↑(C \ t) := by
        intro i m j _ e
        change insert i t = insert j t at e
        have r : i ∈ insert j t := by rw [← e]; simp
        exact (mem_insert.mp r).resolve_right (mem_sdiff.mp m).2
      rw [eq,card_image_of_injOn inj,card_sdiff_of_subset a,sz,ht]
    · rw [filter_eq_empty_iff.mpr (show ∀ s ∈ B, ¬ t ⊆ s from fun s hs ts =>
        a (ts.trans (mem_powersetCard.mp hs).1)),card_empty]
      exact dvd_zero _
  have l : B.filter (t ⊆ ·) ⊆ H.filter (t ⊆ ·) := filter_subset_filter _ sub
  have eq : ((H \ B).filter (t ⊆ ·)) = H.filter (t ⊆ ·) \ B.filter (t ⊆ ·) := by
    ext; simp; tauto
  rw [eq,card_sdiff_of_subset l]
  have := h.2 _ ht
  omega

theorem Cycle4.findBoundary (h : Cycle4 H) (U : Finset ι) (inside : ∀ s ∈ H, s ⊆ U)
    (all : ∀ i ∈ U, ∃ s ∈ H, i ∈ s)
    (k : ℕ) (rate : ∀ i ∈ U, (star H i).card ≠ 4 → k ≤ (star H i).card)
    (bound : 4*H.card + (k-4)*(H.card/4) < k*U.card) :
    ∃ C : Finset ι, C.card = 5 ∧ C.powersetCard 4 ⊆ H := by
  by_contra none
  let L := U.filter fun i => (star H i).card = 4
  have alone (s) (hs : s ∈ H) : (s ∩ L).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    by_contra ne
    obtain ⟨a,b⟩ := mem_inter.mp hi
    obtain ⟨c,d⟩ := mem_inter.mp hj
    exact none (h.boundary ne (near_iff.mpr ⟨s,hs,a,c⟩) (mem_filter.mp b).2 (mem_filter.mp d).2)
  have few := sum_le_sum alone
  rw [← star_sum,sum_congr rfl (show ∀ i ∈ L, (star H i).card = 4 from
    fun _ u => (mem_filter.mp u).2)] at few
  simp at few
  have lower (i) (hi : i ∈ U) : k ≤ (star H i).card + if i ∈ L then k-4 else 0 := by
    obtain ⟨s,hs,m⟩ := all i hi
    have v := (coverStar h.1 h.next i s hs m).1
    by_cases w : (star H i).card = 4
    · rw [ite_eq_left (show i ∈ L from mem_filter.mpr ⟨hi,w⟩)]
      omega
    exact le_trans (rate i hi w) (Nat.le_add_right _ _)
  have r := sum_le_sum lower
  have a (s) (hs : s ∈ H) : (s ∩ U).card = 4 := by
    rw [inter_eq_left.mpr (inside s hs),h.1 s hs]
  rw [sum_add_distrib,star_sum,sum_congr rfl a,← sum_filter,
    show U.filter (· ∈ L) = L by ext; simp [L]] at r
  simp only [sum_const,smul_eq_mul] at r
  have q := Nat.mul_le_mul_left (k-4) (show L.card ≤ H.card/4 by omega)
  rw [Nat.mul_comm U.card, Nat.mul_comm H.card, Nat.mul_comm L.card] at r
  omega

theorem noSix (h : Cycle4 H) (m : H.card = 6) : False := by
  let U := H.biUnion id
  have inside (s) (hs : s ∈ H) : s ⊆ U := fun _ a => mem_biUnion.mpr ⟨s,hs,a⟩
  have all (i) (hi : i ∈ U) : ∃ s ∈ H, i ∈ s := mem_biUnion.mp hi
  have big : 6 ≤ U.card := by
    have r := card_le_card (show H ⊆ U.powersetCard 4 from fun s hs =>
      mem_powersetCard.mpr ⟨inside s hs,h.1 s hs⟩)
    rw [m,card_powersetCard] at r
    by_contra! l
    interval_cases U.card <;> contradiction
  have rate (i) (hi : i ∈ U) (ne : (star H i).card ≠ 4) : 5 ≤ (star H i).card := by
    obtain ⟨s,hs,v⟩ := all i hi
    have := (coverStar h.1 h.next i s hs v).1
    omega
  obtain ⟨C,k,sub⟩ := h.findBoundary U inside all 5 rate (by omega)
  have r := h.strip k sub
  have one : (H \ C.powersetCard 4).card = 1 := by
    rw [card_sdiff_of_subset sub,m,card_powersetCard,k]; decide
  obtain ⟨s,hs⟩ := card_eq_one.mp one
  rw [hs] at r
  have c := r.1 s (mem_singleton_self _)
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < s.card by omega)
  obtain ⟨t,ht,ne,_⟩ := r.next s (mem_singleton_self _) i hi
  exact ne (mem_singleton.mp ht)

/-- An even triple cover of nine vertices with all degrees positive and even
cannot have eleven edges. -/
theorem noEleven [Fintype ι] (h : Cycle4 H) (m : H.card = 11)
    (n : Fintype.card ι = 9) (all : ∀ i, ∃ s ∈ H, i ∈ s)
    (ev : ∀ i, 2 ∣ (star H i).card) : False := by
  have rate (i) (_ : i ∈ univ) (ne : (star H i).card ≠ 4) : 6 ≤ (star H i).card := by
    obtain ⟨s,hs,v⟩ := all i
    have := (coverStar h.1 h.next i s hs v).1
    have := ev i
    omega
  obtain ⟨C,k,sub⟩ := h.findBoundary univ (fun _ _ => subset_univ _) (fun i _ => all i) 6 rate
    (by rw [card_univ,n,m]; decide)
  exact noSix (h.strip k sub) (by rw [card_sdiff_of_subset sub,m,card_powersetCard,k]; decide)

#print axioms noEleven
end FourBias
