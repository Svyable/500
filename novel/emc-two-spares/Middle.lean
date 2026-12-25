import Far

/-! Removing one centre from an approximate cover. -/
open Finset Rainbow FarEMC
namespace MiddleEMC
variable {α : Type*} [DecidableEq α] {S C V : Finset α}
  {F : Finset (Finset α)} {k s : ℕ}

private abbrev inc (V : Finset α) := Function.Embedding.subtype (· ∈ V)

private theorem holes (c : C ⊆ S) (v : V ⊆ S \ C) :
    ∑ j ∈ C, (missing F (inc V) k j).card ≤ (star S C (k+1) \ F).card := by
  have off {i} (hi : i ∈ C) (T : Finset ↥V) : i ∉ T.map (inc V) := by
    intro h
    obtain ⟨x,_,rfl⟩ := mem_map.mp h
    exact (mem_sdiff.mp (v x.property)).2 hi
  rw [← card_sigma]
  apply card_le_card_of_injOn (fun z => insert z.1 (z.2.map (inc V)))
  · rintro ⟨j,T⟩ hz
    obtain ⟨hj,ht⟩ := mem_sigma.mp hz
    obtain ⟨hl,hn⟩ := mem_filter.mp ht
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩,hn⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl|h
      · exact c hj
      obtain ⟨y,_,rfl⟩ := mem_map.mp h
      exact (mem_sdiff.mp (v y.property)).1
    · simp only [card_insert_of_notMem (off hj T),card_map,(mem_powersetCard.mp hl).2]
    · intro h
      exact (mem_sdiff.mp ((mem_powersetCard.mp h).1 (mem_insert_self _ _))).2 hj
  rintro ⟨i,T⟩ hi ⟨j,U⟩ hj eq
  have a : i ∈ C := (mem_sigma.mp hi).1
  change insert i (T.map (inc V)) = insert j (U.map (inc V)) at eq
  have ij := (mem_insert.mp (eq ▸ mem_insert_self i (T.map (inc V)) :
    i ∈ insert j (U.map (inc V)))).resolve_right (off a U)
  subst j
  have e := congrArg (fun X : Finset α => X.erase i) eq
  simp only [erase_insert (off a T),erase_insert (off a U)] at e
  rw [map_injective (inc V) e]

private theorem budget (A B : Finset (Finset α)) :
    (A \ B).card + B.card = (B \ A).card + A.card := by
  rw [card_sdiff_add_card,card_sdiff_add_card,union_comm]

private theorem avoid {e : Finset α} (u : F ⊆ S.powersetCard (k+1))
    (he : e ∈ F \ star S C (k+1)) : e ⊆ S \ C := by
  obtain ⟨h,g⟩ := mem_sdiff.mp he
  by_contra bad
  exact g (mem_sdiff.mpr ⟨u h,fun a => bad (mem_powersetCard.mp a).1⟩)

private theorem one (lim : MatchingBound F s) (cs : C.card = s+1) :
    Covers C k 1 (loss (missing F (inc (S \ C)) k)) := by
  have l : MatchingBound (insert ∅ F) C.card := by
    intro A sub p
    have h := lim (A.erase ∅) (fun x hx => (mem_insert.mp
      (sub (mem_of_mem_erase hx))).resolve_left (mem_erase.mp hx).1)
      (fun x hx y hy => p x (mem_of_mem_erase hx) y (mem_of_mem_erase hy))
    have := card_le_card (show A ⊆ insert ∅ (A.erase ∅) by
      intro x hx
      by_cases z : x = ∅
      · exact mem_insert.mpr (.inl z)
      exact mem_insert.mpr (.inr (mem_erase.mpr ⟨z,hx⟩)))
    have := card_insert_le (∅ : Finset α) (A.erase ∅)
    omega
  have h := forced (b := inc (S \ C)) l (G := {∅}) (by simp) (by simp) (by simp)
    (fun x => (mem_sdiff.mp x.property).2) (by simp) k
  have e : missing (insert ∅ F) (inc (S \ C)) k = missing F (inc (S \ C)) k := by
    funext j
    ext X
    simp [missing]
  simpa only [e,card_singleton] using h

private theorem dropCost (u : F ⊆ S.powersetCard (k+1)) {j : α} :
    (F \ star S (C.erase j) (k+1)).card ≤ (F \ star S C (k+1)).card +
      ((S \ C).card.choose k - (missing F (inc (S \ C)) k j).card) := by
  let V := S \ C
  let L := TwoSpares.layer ↥V k
  let D := missing F (inc V) k j
  let g := fun T : Finset ↥V => insert j (T.map (inc V))
  have sub : F \ star S (C.erase j) (k+1) ⊆ (F \ star S C (k+1)) ∪ (L \ D).image g := by
    intro e he
    have a := avoid u he
    have f := (mem_sdiff.mp he).1
    have b := mem_powersetCard.mp (u f)
    have t : e.erase j ⊆ V := by
      intro x hx
      obtain ⟨ne,h⟩ := mem_erase.mp hx
      exact mem_sdiff.mpr ⟨b.1 h, fun m => (mem_sdiff.mp (a h)).2 (mem_erase.mpr ⟨ne,m⟩)⟩
    by_cases je : j ∈ e
    · let T := (e.erase j).subtype (· ∈ V)
      have lift : T.map (inc V) = e.erase j := subtype_map_of_mem (fun _ hx => t hx)
      have eq : g T = e := by unfold g; rw [lift,insert_erase je]
      refine mem_union_right _ (mem_image.mpr ⟨T,mem_sdiff.mpr ⟨?_,?_⟩,eq⟩)
      · refine mem_powersetCard.mpr ⟨subset_univ _,?_⟩
        rw [← card_map (f := inc V),lift,card_erase_of_mem je,b.2,Nat.add_sub_cancel]
      · intro m
        exact (mem_filter.mp m).2 (show g T ∈ F by rwa [eq])
    · rw [erase_eq_of_notMem je] at t
      exact mem_union_left _ (mem_sdiff.mpr ⟨f,fun h => (mem_sdiff.mp h).2
        (mem_powersetCard.mpr ⟨t,b.2⟩)⟩)
  have p := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_image_le (s := L \ D) (f := g)) _))
  rw [card_sdiff_of_subset (show D ⊆ L from filter_subset _ _)] at p
  simpa only [L,TwoSpares.layer,card_powersetCard,card_univ,Fintype.card_coe] using p

/-- For a near-extremal family, one centre can be removed at controlled cost. -/
theorem shrink {b d δ : ℕ} (u : F ⊆ S.powersetCard (k+1)) (lim : MatchingBound F s)
    (c : C ⊆ S) (cs : C.card = s+1)
    (room : (s+1)*(k+1)+b ≤ S.card) (steps : k ≤ d*b)
    (big : S.card.choose (k+1) - (S.card-s).choose (k+1) ≤ F.card+δ) :
    ∃ j ∈ C, (F \ star S (C.erase j) (k+1)).card + δ ≤
      (1+(s+1)*d)*((F \ star S C (k+1)).card+δ) := by
  let V := S \ C
  let D := missing F (inc V) k
  let N := V.card.choose k
  let E := (F \ star S C (k+1)).card+δ
  have h : Covers C k 1 (loss D) := one lim cs
  have a : ∀ i ∈ C, D i ⊆ TwoSpares.layer ↥V k := fun _ _ => filter_subset _ _
  have vc : V.card = S.card-C.card := card_sdiff_of_subset c
  have fit : C.card*k+b ≤ Fintype.card ↥V := by
    rw [Fintype.card_coe,vc,cs]
    rw [Nat.mul_add,Nat.mul_one] at room
    omega
  have low := lower h (Nat.le_of_add_right_le fit)
  rw [cost_loss a,Fintype.card_coe,Nat.mul_one] at low
  have up : ∑ i ∈ C, (D i).card ≤ N+E := by
    apply (holes (F := F) (k := k) c (Subset.refl V)).trans
    have p := budget (star S C (k+1)) F
    have cv := card_le_card c
    rw [size c,← vc] at p
    have eq : S.card-s = V.card+1 := by omega
    rw [eq,Nat.choose_succ_succ] at big
    rw [Nat.succ_eq_add_one k] at big
    have := Nat.choose_le_choose (k+1) (show V.card ≤ S.card by omega)
    unfold E N
    omega
  obtain ⟨j,hj,mx⟩ := exists_max_image C (fun i => (D i).card) (card_pos.mp (by omega))
  have m : N ≤ C.card * (D j).card := by
    apply low.trans
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using sum_le_sum mx
  have v := stability h hj fit steps
  rw [binary_variation D (a j hj),cost_loss a,Fintype.card_coe,Nat.mul_one] at v
  have pos : 0 < N := by
    apply Nat.choose_pos
    rw [Fintype.card_coe] at fit
    have := Nat.mul_le_mul_right k (show 1 ≤ C.card by omega)
    omega
  have small : N - (D j).card ≤ (s+1)*d*E := by
    apply Nat.le_of_mul_le_mul_left _ pos
    calc
      _ ≤ C.card * (D j).card * (N - (D j).card) := Nat.mul_le_mul_right _ m
      _ = C.card * ((D j).card * (N - (D j).card)) := Nat.mul_assoc ..
      _ ≤ C.card * (d*N*E) := Nat.mul_le_mul_left _ (v.trans
        (Nat.mul_le_mul_left _ (Nat.sub_le_iff_le_add.mpr (by rw [add_comm]; exact up))))
      _ = _ := by rw [cs]; ring
  refine ⟨j,hj,?_⟩
  rw [Nat.add_mul,one_mul]
  have q := dropCost (C := C) (j := j) u
  change _ ≤ _ + (N - (D j).card) at q
  exact (Nat.add_le_add_right (q.trans (Nat.add_le_add_left small _)) δ).trans
    (by unfold E; omega)

/-- A single escaping edge forces a full layer of holes. -/
theorem escape (u : F ⊆ S.powersetCard (k+1)) (lim : MatchingBound F s)
    (c : C ⊆ S) (cs : C.card = s) (room : (s+1)*(k+1) ≤ S.card)
    (out : ¬ F ⊆ star S C (k+1)) :
    (S.card-s-(k+1)).choose k ≤ (star S C (k+1) \ F).card := by
  obtain ⟨e,he,hn⟩ := not_subset.mp out
  have a := avoid (C := C) u (e := e) (mem_sdiff.mpr ⟨he,hn⟩)
  let W := (S \ C) \ e
  have wc : W.card = S.card-s-(k+1) := by
    rw [show W = (S \ C) \ e from rfl,card_sdiff_of_subset a,
      card_sdiff_of_subset c,cs,(mem_powersetCard.mp (u he)).2]
  have dis : Disjoint e C := disjoint_left.mpr fun _ hx => (mem_sdiff.mp (a hx)).2
  have h := forced (b := inc W) (C := C) (by rwa [cs] : MatchingBound F C.card)
    (G := {e}) (singleton_subset_iff.mpr he) (by simp) (by simpa using dis)
    (fun x => (mem_sdiff.mp (mem_sdiff.mp x.property).1).2)
    (by intro f hf x; rw [mem_singleton.mp hf]; exact (mem_sdiff.mp x.property).2) k
  have fit : C.card*k ≤ Fintype.card ↥W := by
    rw [cs,Fintype.card_coe,wc]
    rw [Nat.add_mul,Nat.mul_add,Nat.mul_one,one_mul] at room
    omega
  have low := lower h fit
  rw [cost_loss (D := missing F (inc W) k) (fun _ _ => filter_subset _ _),card_singleton,Nat.mul_one,
    Fintype.card_coe,wc] at low
  exact low.trans (holes c sdiff_subset)

/-- Either an s-cover exists, or every proposed (s+1)-cover has many exceptions
even after allowing a deficit δ below the star size. -/
theorem separation {b d δ : ℕ} (u : F ⊆ S.powersetCard (k+1)) (lim : MatchingBound F s)
    (c : C ⊆ S) (cs : C.card = s+1)
    (room : (s+1)*(k+1)+b ≤ S.card) (steps : k ≤ d*b)
    (big : S.card.choose (k+1) - (S.card-s).choose (k+1) ≤ F.card+δ) :
    (∃ j ∈ C, F ⊆ star S (C.erase j) (k+1)) ∨
    (S.card-s-(k+1)).choose k ≤ (1+(s+1)*d)*((F \ star S C (k+1)).card+δ) := by
  obtain ⟨j,hj,h⟩ := shrink u lim c cs room steps big
  by_cases z : F ⊆ star S (C.erase j) (k+1)
  · exact .inl ⟨j,hj,z⟩
  right
  have sub := (erase_subset j C).trans c
  have sz : (C.erase j).card = s := by rw [card_erase_of_mem hj,cs,Nat.add_sub_cancel]
  apply (escape u lim sub sz (Nat.le_of_add_right_le room) z).trans
  apply le_trans _ h
  have p := budget (star S (C.erase j) (k+1)) F
  rw [size sub,sz] at p
  omega
end MiddleEMC

#print axioms MiddleEMC.shrink
#print axioms MiddleEMC.escape
#print axioms MiddleEMC.separation
