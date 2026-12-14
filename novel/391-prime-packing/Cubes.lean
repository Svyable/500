import Universal

/-! Finite density cubes, with the two translates strictly separated at each step. -/
namespace PrimePatterns.Selection
open Finset
open scoped Classical

inductive Cube : ℕ → Finset ℕ → Prop
  | point (x : ℕ) : Cube 0 {x}
  | split {d S} (h : Cube d S) (a b : ℕ)
      (sep : ∀ i ∈ S, ∀ j ∈ S, a+i < b+j) :
      Cube (d+1) (S.image (a + ·) ∪ S.image (b + ·))

theorem Cube.size {d S} (h : Cube d S) : S.card = 2^d := by
  induction h with
  | point => simp
  | @split d S _ a b sep ih =>
    have dis : Disjoint (S.image (a + ·)) (S.image (b + ·)) := by
      apply disjoint_left.mpr
      intro x h1 h2
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h1
      obtain ⟨j,hj,he⟩ := mem_image.mp h2
      exact (sep i hi j hj).ne he.symm
    rw [card_union_of_disjoint dis, card_image_of_injective _ (fun _ _ => Nat.add_left_cancel),
      card_image_of_injective _ (fun _ _ => Nat.add_left_cancel), ih, pow_succ, Nat.mul_two]

private theorem row (F : Finset ℕ) (P : ℕ → Prop) :
    toll F P ≤ 1 + ∑ u ∈ F ×ˢ F, if u.1 < u.2 ∧ P u.1 ∧ P u.2 then 1 else 0 := by
  let S := F.filter P
  change S.card ≤ _
  by_cases h : S.Nonempty
  · let i := S.min' h
    have hi : i ∈ S := min'_mem S h
    have hs : (S.erase i).image (fun j => (i,j)) ⊆
        (F ×ˢ F).filter (fun u => u.1 < u.2 ∧ P u.1 ∧ P u.2) := by
      intro u hu
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
      obtain ⟨hne,hj⟩ := mem_erase.mp hj
      have hlt : i < j := lt_of_le_of_ne (min'_le S j hj) (Ne.symm hne)
      exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hj).1⟩,
        hlt,(mem_filter.mp hi).2,(mem_filter.mp hj).2⟩
    have hh := card_le_card hs
    have hinj : Function.Injective (fun j : ℕ => (i,j)) := fun _ _ he => congrArg Prod.snd he
    rw [card_image_of_injective _ hinj,card_erase_of_mem hi] at hh
    conv_rhs at hh => rw [card_filter]
    omega
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    exact Nat.zero_le _

/-- Among m columns with more than twice as many marks as rows,
two columns share more than a 1/m² fraction of the rows. -/
private theorem two_columns (T : Finset ℕ) (m : ℕ) (P : ℕ → ℕ → Prop)
    (hh : 2*T.card < ∑ t ∈ T, toll (range m) (P t)) :
    ∃ i < m, ∃ j < m, i < j ∧
      T.card < (m*m)*toll T (fun t => P t i ∧ P t j) := by
  by_contra! h
  let F := range m
  let g := fun (t : ℕ) (u : ℕ × ℕ) =>
    if u.1 < u.2 ∧ P t u.1 ∧ P t u.2 then 1 else 0
  have hbound (u) (hu : u ∈ F ×ˢ F) : (m*m) * (∑ t ∈ T, g t u) ≤ T.card := by
    obtain ⟨i,j⟩ := u
    obtain ⟨hi,hj⟩ := mem_product.mp hu
    by_cases hlt : i < j
    · have he : (∑ t ∈ T, g t (i,j)) = toll T (fun t => P t i ∧ P t j) := by
        rw [toll,card_filter]
        apply sum_congr rfl
        intro t _
        simp only [g,hlt,true_and]
        by_cases hh' : P t i ∧ P t j
        · simp only [ite_eq_left hh']
        · simp only [ite_eq_right hh']
      rw [he]
      exact h i (mem_range.mp hi) j (mem_range.mp hj) hlt
    · simp [g,hlt]
  have hsum := sum_le_sum hbound
  rw [← Finset.mul_sum,sum_const,Nat.nsmul_eq_mul,card_product,show F.card = m from card_range _] at hsum
  have hm : 0 < m := by
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz,toll] at hh
  have ht := Nat.le_of_mul_le_mul_left hsum (Nat.mul_pos hm hm)
  have hb : (∑ t ∈ T, toll F (P t)) ≤ ∑ t ∈ T, (1 + ∑ u ∈ F ×ˢ F, g t u) :=
    sum_le_sum fun t _ => row F (P t)
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,Nat.mul_one,sum_comm] at hb
  exact hh.not_ge (hb.trans (by rw [Nat.two_mul]; exact Nat.add_le_add_left ht _))

/-- A finite test set for each dimension and each positive reciprocal density. -/
theorem cube_grid (d D : ℕ) (hD : 0 < D) :
    ∃ T : Finset ℕ, 0 < T.card ∧ (∀ i ∈ T, 1 ≤ i) ∧
      ∀ P : ℕ → Prop, T.card < D * toll T P →
        ∃ S ⊆ T, Cube d S ∧ ∀ i ∈ S, P i := by
  induction d generalizing D with
  | zero =>
    refine ⟨{1}, by simp, by simp, ?_⟩
    intro P hp
    have h : P 1 := by
      by_contra h
      rw [toll,card_filter,sum_singleton,ite_eq_right h] at hp
      simp at hp
    exact ⟨{1},Subset.rfl,Cube.point 1,by simpa using h⟩
  | succ d ih =>
    let m := 2*D
    have hm : 0 < m := Nat.mul_pos (by decide) hD
    obtain ⟨T,ht,hpos,hrec⟩ := ih (m*m) (Nat.mul_pos hm hm)
    let w := T.sup id
    have hi : ∀ t ∈ T, 1 ≤ t ∧ t ≤ w := fun t h => ⟨hpos t h,le_sup (f := id) h⟩
    let A := packed 0 w (range m) T
    have size : A.card = m*T.card := by
      unfold A
      rw [packed_size 0 _ hi,card_range]
    refine ⟨A, by rw [size]; exact Nat.mul_pos hm ht, ?_, ?_⟩
    · intro y hy
      obtain ⟨⟨i,t⟩,hu,rfl⟩ := mem_image.mp hy
      have := hpos t (mem_product.mp hu).2
      change 1 ≤ startAt 0 w i+t
      omega
    intro P hp
    let R := fun t i => P (startAt 0 w i + t)
    have hh : 2*T.card < ∑ t ∈ T, toll (range m) (R t) := by
      have hh' : 2*T.card < toll A P := by
        have he : A.card = D*(2*T.card) := by rw [size]; unfold m; ac_rfl
        rw [he] at hp
        exact Nat.lt_of_mul_lt_mul_left hp
      have he : toll A P = ∑ t ∈ T, toll (range m) (R t) := by
        let pred := fun u => P (put 0 w u)
        unfold A toll packed
        rw [filter_image,card_image_of_injOn ((inj 0 (range m) hi).mono (filter_subset pred _)),
          card_filter,sum_product,sum_comm]
        simp only [R,put,card_filter]
        rfl
      exact he ▸ hh'
    obtain ⟨i,him,j,hjm,hij,hboth⟩ := two_columns T m R hh
    obtain ⟨S,hs,hcube,he⟩ := hrec _ hboth
    let a := startAt 0 w i
    let b := startAt 0 w j
    have sep : ∀ u ∈ S, ∀ v ∈ S, a+u < b+v := by
      intro u hu v hv
      have h := Nat.mul_le_mul_right w (show i+1 ≤ j from hij)
      rw [Nat.succ_mul] at h
      have := (hi u (hs hu)).2
      have := (hi v (hs hv)).1
      change 0+i*w+u < 0+j*w+v
      omega
    refine ⟨_,?_,Cube.split hcube a b sep,?_⟩
    · intro u hu
      rcases mem_union.mp hu with hx | hx
      · obtain ⟨t,ht',rfl⟩ := mem_image.mp hx
        exact mem_image.mpr ⟨(i,t),mem_product.mpr ⟨mem_range.mpr him,hs ht'⟩,rfl⟩
      · obtain ⟨t,ht',rfl⟩ := mem_image.mp hx
        exact mem_image.mpr ⟨(j,t),mem_product.mpr ⟨mem_range.mpr hjm,hs ht'⟩,rfl⟩
    · intro u hu
      rcases mem_union.mp hu with hx | hx
      · obtain ⟨t,ht',rfl⟩ := mem_image.mp hx
        exact (he t ht').1
      · obtain ⟨t,ht',rfl⟩ := mem_image.mp hx
        exact (he t ht').2

end PrimePatterns.Selection
