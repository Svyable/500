module

public import Overlap

@[expose] public section

/-! A family separating exponential matching, even with pinning, from
the frequency condition used in the near-Elias reduction. -/
set_option autoImplicit false
namespace Contact399.Linear
open Finset
open ProofAtlas500.Trifference (supp)
open scoped Classical
variable {n t : ℕ} {B H : Finset (W n)} {x y : W n}

noncomputable def largeMasks (B H : Finset (W n)) (t : ℕ) :=
  univ.filter fun q => 3^(t-7*t/10) ≤ (lit B H q).card + 1

theorem pinned_link (s : Space B) (h : Space H) (sub : H ⊆ B) (len : n = 8400*t)
    (sz : H.card = 3^t) (mx : x ∈ B) (l : y ∈ link B H x) {I : Finset (Fin n)}
    (inc : I ⊆ agreements x y) (k : 12000*I.card ≤ n) (z : W n) :
    ∃ q ∈ largeMasks B H t, q ∈ partners x y ∧ Agree I q z ∧
      (∀ i ∉ I, q i = center x y i) ∧ 3^(t-I.card) ≤ (lit B H q).card+1 := by
  obtain ⟨q,p,a,b,r⟩ := center_pin mx s h sub l inc z
  rw [sz] at r
  have c : 3^(t-I.card) ≤ (lit B H q).card + 1 := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0 < 3) (n := I.card))
    rw [← pow_add,Nat.add_sub_of_le (by omega : I.card ≤ t)]
    exact r
  have d : 3^(t-7*t/10) ≤ 3^(t-I.card) := Nat.pow_le_pow_right (by decide) (by omega)
  exact ⟨q,mem_filter.mpr ⟨mem_univ _,d.trans c⟩,p,a,b,c⟩

theorem common (s : Space B) (h : Space H) (sub : H ⊆ B) (sz : H.card = 3^t)
    (mx : x ∈ B) :
    x ∈ largeMasks B H t ∧ 3^t ≤ (lit B H x).card + 1 := by
  have b := reflect_count (q := x) (I := ∅) s h sub mx (fun _ _ => rfl)
  rw [sz,card_empty,pow_zero,one_mul] at b
  exact ⟨mem_filter.mpr ⟨mem_univ _,(Nat.pow_le_pow_right (by decide : 0 < 3)
    (Nat.sub_le _ _)).trans b⟩,b⟩

theorem too_rare (s : Space B) (w : Band (Wide n) B) (len : n = 8400*t) (ht : 2 ≤ t)
    (sz : B.card = 9^t) (mx : x ∈ B) (my : y ∈ B)
    {Q : Finset (W n)} (large : ∀ q ∈ Q, 3 ≤ (endpoints B Q q).card) : ¬Live Q x y := by
  intro l
  have sub : Q ∩ partners x y ⊆ partners x y ∩ second B x := by
    intro q mq
    obtain ⟨m,p⟩ := mem_inter.mp mq
    have small : ({x,y} : Finset (W n)).card < (endpoints B Q q).card := by
      rw [card_pair l.distinct]
      exact large q m
    obtain ⟨u,mu,e⟩ := exists_mem_notMem_of_card_lt_card small
    simp only [mem_insert,mem_singleton,not_or] at e
    obtain ⟨mb,v,mv,live,c⟩ := mem_filter.mp mu
    have vx : v ≠ x := by
      intro eq
      subst v
      rw [partner_symm] at c
      exact e.2 (matched (tri s w) mx my l.distinct p mb (Ne.symm e.1) c)
    exact mem_inter.mpr ⟨p,mem_biUnion.mpr ⟨(u,v),
      mem_filter.mpr ⟨mem_product.mpr ⟨mb,mv⟩,e.1,vx,live.middle⟩,c⟩⟩
  have rare' := sparse s w len sz mx my l.middle
  have b := (Nat.mul_le_mul (card_le_card sub)
    (show 3 ≤ 3^(752*t) from Nat.le_self_pow (by omega) 3)).trans rare'
  rw [partner_count] at b
  have c : ((Q ∩ partners x y).card:ℚ) * 3 ≤ (3:ℚ)^(agreements x y).card := by exact_mod_cast b
  have d := mask_budget (n := n) (k := 1) (by omega)
  rw [pow_one] at d
  linarith only [l.frequent,c,mul_le_mul_of_nonneg_right d
    (pow_nonneg (by norm_num : (0:ℚ) ≤ 3) (agreements x y).card),
    pow_pos (by norm_num : (0:ℚ) < 3) (agreements x y).card]

/-- All quantifiers refer to one code, subspace of directions, and family
of masks. The numerical bases in Rich are deliberately kept separate. -/
theorem coexistence (t : ℕ) (ht : 40000 ≤ t) :
    ∃ B H : Finset (W (8400*t)),
      Space B ∧ Space H ∧ H ⊆ B ∧ H.card = 3^t ∧
      Trifferent B ∧ B.card = 9^t ∧ Balanced B ∧ ProofAtlas500.Trifference.far (8400*t) B ∧
      (∀ f : Fin 4 → Fin (8400*t), Function.Injective f → ∀ z, B.card = 81*countAt B f z) ∧
      (∀ x ∈ B, ∀ y ∈ B, x ≠ y →
        48*(8400*t) < 100*(supp x y).card ∧ 10*(supp x y).card < 7*(8400*t)) ∧
      (∀ x ∈ B, (link B H x).card+1 = 3^t ∧ x ∈ largeMasks B H t ∧
        3^t ≤ (lit B H x).card+1) ∧
      (∀ x ∈ B, ∀ y ∈ link B H x, y ≠ x ∧ Middle (8400*t) (agreements x y).card ∧
        ∀ I ⊆ agreements x y, 12000*I.card ≤ 8400*t → ∀ z,
          ∃ q ∈ largeMasks B H t, q ∈ partners x y ∧ Agree I q z ∧
            (∀ i ∉ I, q i = center x y i) ∧ 3^(t-I.card) ≤ (lit B H q).card+1) ∧
      (∀ q, ∀ x ∈ lit B H q, ∃ y ∈ lit B H q, y ∈ link B H x ∧ q ∈ partners x y) ∧
      (∀ x ∈ B, ∀ y ∈ B, x ≠ y → ∀ q ∈ B, ∀ r ∈ B,
        q ∈ partners x y → r ∈ partners x y → q = r) ∧
      (∀ x ∈ B, ∀ y ∈ B, Middle (8400*t) (agreements x y).card →
        (partners x y ∩ second B x).card * 3^(752*t) ≤ (partners x y).card) ∧
      ¬Rich (8400*t) B := by
  obtain ⟨C,D,sub,h,mid,dh,s,w,sz,full⟩ := paired_spaces ht rfl
  have good := tri s w
  refine ⟨C,D,s,h,sub,dh,good,sz,balanced s full,far s w,fun _ inj => exact_count s full inj,
    fun _ mx _ my => spaced s w mx my,
    fun _ mx => ⟨(link_size s h sub mx).trans dh,common s h sub dh mx⟩,?_,
    fun _ _ m => is_matched h m,fun _ mx _ my ne _ mq _ mr => unique_mask s good mx my ne mq mr,
    fun _ mx _ my => sparse s w rfl sz mx my,?_⟩
  · intro x mx y l
    exact ⟨(link_middle mid l).1,(link_middle mid l).2,fun _ inc k =>
      pinned_link s h sub rfl dh mx l inc k⟩
  rintro ⟨_,Q,deg,large⟩
  have pos : 0 < (neighbors C Q 0).card := by
    exact_mod_cast (pow_pos (by norm_num : (0:ℚ) < 1404/1000) _).trans_le (deg 0 s.zero).1
  obtain ⟨y,my⟩ := card_pos.mp pos
  obtain ⟨mb,l⟩ := mem_filter.mp my
  refine too_rare s w rfl (by omega) sz s.zero mb ?_ l
  intro q mq
  have lo : (3:ℚ) ≤ (1219/1000:ℚ)^6 := by norm_num
  exact_mod_cast (lo.trans (pow_le_pow_right₀ (by norm_num) (show 6 ≤ 8400*t by omega))).trans (large q mq)

end Contact399.Linear
