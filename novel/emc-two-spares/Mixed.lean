import Moving

/-! Simultaneous occupancy of moving blocks with arbitrary fixed cores. -/
open Finset Rainbow TwoSpares
namespace MixedEMC

variable {α β ι : Type*} [DecidableEq β] [DecidableEq ι]
  {F : Finset (Finset β)} {I : Finset ι} {s : ℕ}

/-- A block can use any available edge. It is lost only if all choices fail. -/
def live (F : Finset (Finset β)) (B : Finset β) : Prop := ∃ e ∈ F, e ⊆ B

open scoped Classical in
noncomputable def hit (F : Finset (Finset β)) (B : Finset β) : ℕ := if live F B then 1 else 0

theorem occupancy (lim : MatchingBound F s) (ne : ∅ ∉ F) {B : ι → Finset β}
    (sep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (B i) (B j)) :
    ∑ i ∈ I, hit F (B i) ≤ s := by
  classical
  let A := I.filter fun i => live F (B i)
  let edge := fun i => if h : live F (B i) then Classical.choose h else ∅
  have data (i) (hi : i ∈ A) : edge i ∈ F ∧ edge i ⊆ B i := by
    have h := (mem_filter.mp hi).2
    unfold edge
    rw [dite_eq_left h]
    exact Classical.choose_spec h
  have dis (i) (hi : i ∈ A) (j) (hj : j ∈ A) (n : i ≠ j) : Disjoint (edge i) (edge j) :=
    (sep i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 n).mono (data i hi).2 (data j hj).2
  have inj : Set.InjOn edge ↑A := by
    intro i hi j hj eq
    by_contra n
    have a := dis i hi j hj n
    rw [← eq] at a
    have e : edge i = ∅ := disjoint_self.mp a
    exact ne (e ▸ (data i hi).1)
  have b : (A.image edge).card ≤ s := by
    apply lim
    · intro e he
      obtain ⟨i,hi,rfl⟩ := mem_image.mp he
      exact (data i hi).1
    intro e he f hf n
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hf
    exact dis i hi j hj (fun h => n (congrArg edge h))
  rw [card_image_of_injOn inj] at b
  simpa only [hit,sum_boole,Nat.cast_id] using b

variable [Fintype α] [DecidableEq α]

/-- Count live completions of one core in the common pool. -/
noncomputable def mass (F : Finset (Finset β)) (b : α ↪ β) (C : Finset β) (k : ℕ) :=
  ∑ X ∈ layer α k, hit F (C ∪ X.map b)

/-- Cores and cell sizes can differ across rows. The same permutation
moves every cell. Clear the binomial denominators with D. -/
theorem mixed (lim : MatchingBound F s) (ne : ∅ ∉ F) (b : α ↪ β)
    (C : ι → Finset β) (X : ι → Finset α)
    (cores : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (C i) (C j))
    (pool : ∀ i ∈ I, ∀ a, b a ∉ C i)
    (cells : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (X i) (X j))
    (w : ι → ℕ) (D : ℕ) (den : ∀ i ∈ I, w i * (Fintype.card α).choose (X i).card = D) :
    ∑ i ∈ I, w i * mass F b (C i) (X i).card ≤ D*s := by
  let g := fun i (U : Finset α) => hit F (C i ∪ U.map b)
  let P := Fintype.card (Equiv.Perm α)
  have cost (σ : Equiv.Perm α) : ∑ i ∈ I, g i ((X i).map σ.toEmbedding) ≤ s := by
    apply occupancy lim ne (B := fun i => C i ∪ ((X i).map σ.toEmbedding).map b)
    intro i hi j hj n
    have off (l) (hl : l ∈ I) (T : Finset α) : Disjoint (C l) (T.map b) := by
      apply disjoint_right.mpr
      intro x hx
      obtain ⟨a,_,rfl⟩ := mem_map.mp hx
      exact pool l hl a
    exact disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨cores i hi j hj n,off i hi _⟩,
        disjoint_union_right.mpr ⟨(off j hj _).symm,
          (disjoint_map _).mpr ((disjoint_map _).mpr (cells i hi j hj n))⟩⟩
  have row (i) (hi : i ∈ I) :
      P * (w i * mass F b (C i) (X i).card) =
      D * ∑ σ : Equiv.Perm α, g i ((X i).map σ.toEmbedding) := by
    rw [Nat.mul_left_comm,← den i hi,Nat.mul_assoc,average (g i) (X := X i) rfl]
    rfl
  apply Nat.le_of_mul_le_mul_left _ (show 0 < P from Fintype.card_pos)
  rw [mul_sum,sum_congr rfl row,← mul_sum,sum_comm,Nat.mul_left_comm]
  apply Nat.mul_le_mul_left
  simpa only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] using
    sum_le_sum (s := univ) (fun σ _ => cost σ)

/-- One flexible block with arbitrary outside core C competes against
a partition of the remaining pool into clique blocks. -/
theorem bridge (lim : MatchingBound F s) (ne : ∅ ∉ F)
    (b : α ↪ β) (C : Finset β) (off : ∀ x, b x ∉ C)
    {r q : ℕ} (hr : 0 < r) (room : s*r+q ≤ Fintype.card α) :
    (Fintype.card α).choose r * mass F b C q ≤
      s * (Fintype.card α).choose q *
        ((Fintype.card α).choose r - mass F b ∅ r) := by
  obtain ⟨Y,_,cy⟩ := exists_subset_card_eq (s := (univ : Finset α)) (n := q)
    (by rw [card_univ]; omega)
  obtain ⟨A,p,a,h,_⟩ := PartitionEMC.extend hr (A := ∅) (by simp [PartitionEMC.Block])
    (univ \ Y) (by simp) s (by rw [card_sdiff_of_subset (subset_univ _),card_univ]; omega)
  have dis (e) (he : e ∈ A) : Disjoint e Y :=
    disjoint_left.mpr fun _ hx => (mem_sdiff.mp (h e he hx)).2
  have out : Y ∉ A := by
    intro y
    have z : Y = ∅ := disjoint_self.mp (dis _ y)
    have := p.1 Y y
    simp [z] at this
    omega
  let core := fun e => if e = Y then C else ∅
  let w := fun e => if e = Y then (Fintype.card α).choose r else (Fintype.card α).choose q
  let D := (Fintype.card α).choose r * (Fintype.card α).choose q
  have cost := mixed (I := insert Y A) lim ne b core id
    (by
      intro i _ j _ n
      by_cases z : i = Y
      · subst i; simp [core,n.symm]
      simp [core,z])
    (by
      intro i _ x
      by_cases z : i = Y <;> simp [core,z,off])
    (by
      intro i hi j hj n
      rcases mem_insert.mp hi with rfl|l <;> rcases mem_insert.mp hj with rfl|m
      · exact False.elim (n rfl)
      · exact (dis _ m).symm
      · exact dis _ l
      exact p.2 i l j m n)
    w D (by
      intro i hi
      rcases mem_insert.mp hi with rfl|l
      · simp [w,D,cy]
      simp [w,D,p.1 i l,show i ≠ Y from fun e => out (e ▸ l),Nat.mul_comm])
  rw [sum_insert out] at cost
  have row (i) (hi : i ∈ A) : w i * mass F b (core i) (id i).card =
      (Fintype.card α).choose q * mass F b ∅ r := by
    simp [w,core,show i ≠ Y from fun e => out (e ▸ hi),p.1 i hi]
  rw [sum_congr rfl row,sum_const,nsmul_eq_mul,Nat.cast_id,a,id_eq,cy,
    show w Y = _ from ite_eq_left rfl,show core Y = C from ite_eq_left rfl] at cost
  rw [Nat.mul_sub_left_distrib]
  apply Nat.le_sub_of_add_le
  rw [Nat.mul_assoc s _ (mass F b ∅ r)]
  exact cost.trans (by unfold D; exact le_of_eq (by ring))

open scoped Classical in
noncomputable def traces (F : Finset (Finset β)) (C W : Finset β) (q : ℕ) :=
  (W.powersetCard q).filter fun T => live F (C ∪ T)

private abbrev inc (W : Finset β) := Function.Embedding.subtype (· ∈ W)

private theorem realize (W C : Finset β) (q : ℕ) :
    mass F (inc W) C q = (traces F C W q).card := by
  classical
  let L := (layer ↥W q).filter fun X => live F (C ∪ X.map (inc W))
  have eq : L.image (fun X => X.map (inc W)) = traces F C W q := by
    ext T
    constructor
    · intro h
      obtain ⟨X,hx,rfl⟩ := mem_image.mp h
      obtain ⟨a,b⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,?_⟩,b⟩
      · intro z hz
        obtain ⟨x,_,rfl⟩ := mem_map.mp hz
        exact x.property
      rw [card_map,(mem_powersetCard.mp a).2]
    intro h
    obtain ⟨a,b⟩ := mem_filter.mp h
    obtain ⟨u,v⟩ := mem_powersetCard.mp a
    let X := T.subtype (· ∈ W)
    have m : X.map (inc W) = T := subtype_map_of_mem fun _ l => u l
    exact mem_image.mpr ⟨X,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
      by rw [← card_map (f := inc W),m,v]⟩,by rwa [m]⟩,m⟩
  rw [← eq,card_image_of_injective _ (map_injective (inc W))]
  simp only [mass,hit,L,sum_boole,Nat.cast_id]

variable {S W C : Finset β} {r q : ℕ}

private theorem inside (u : F ⊆ S.powersetCard r) (W : Finset β) :
    traces F ∅ W r = W.powersetCard r ∩ F := by
  ext T
  simp only [traces,mem_filter,mem_inter,empty_union]
  refine and_congr_right fun h => ⟨?_,fun a => ⟨T,a,Subset.refl _⟩⟩
  rintro ⟨e,he,l⟩
  have z := eq_of_subset_of_card_le l ((mem_powersetCard.mp h).2.le.trans
    (mem_powersetCard.mp (u he)).2.ge)
  exact z ▸ he

/-- All outside edges compete for the same clique deficit. The trace
counts a tail once, regardless of the number of possible completions. -/
theorem trade (u : F ⊆ S.powersetCard r) (lim : MatchingBound F s)
    (hr : 0 < r) (off : Disjoint W C) (room : s*r+q ≤ W.card) :
    W.card.choose r * (traces F C W q).card ≤
      s * W.card.choose q * (W.powersetCard r \ F).card := by
  have ne : ∅ ∉ F := by
    intro h
    have := (mem_powersetCard.mp (u h)).2
    simp at this
    omega
  have h := bridge lim ne (inc W) C (fun x => disjoint_left.mp off x.property)
    hr (q := q) (by rwa [Fintype.card_coe])
  rw [realize,realize,inside u,Fintype.card_coe] at h
  have eq := card_sdiff_add_card_inter (W.powersetCard r) F
  rw [card_powersetCard] at eq
  rwa [show W.card.choose r - (W.powersetCard r ∩ F).card =
    (W.powersetCard r \ F).card by omega] at h

theorem compression (u : F ⊆ S.powersetCard r) (lim : MatchingBound F s)
    (hr : 0 < r) (hs : 1 ≤ s) (off : Disjoint W C)
    (hw : W.card+1 = (s+1)*r) :
    (traces F C W (r-1)).card ≤ (W.powersetCard r \ F).card := by
  have room : s*r+(r-1) ≤ W.card := by rw [Nat.add_mul,one_mul] at hw; omega
  have h := trade u lim hr off room
  have eq : W.card.choose r = s * W.card.choose (r-1) := by
    have a := Nat.choose_mul_right (m := s+1) hr.ne'
    rw [← hw,Nat.add_sub_cancel,Nat.add_mul,one_mul] at a
    have z : (W.card+1).choose r = W.card.choose (r-1) + W.card.choose r := by
      simpa only [Nat.succ_eq_add_one,show r-1+1 = r by omega] using
        Nat.choose_succ_succ W.card (r-1)
    omega
  rw [eq] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.mul_pos hs (Nat.choose_pos (by omega)))

/-- Any placement of the moving centres for which the trace pays for
all exterior edges suffices for the clique bound. -/
theorem clique_of_traces (u : F ⊆ S.powersetCard r) (lim : MatchingBound F s)
    (hr : 0 < r) (hs : 1 ≤ s) (off : Disjoint W C)
    (hw : W.card+1 = (s+1)*r)
    (paid : (F \ W.powersetCard r).card ≤ (traces F C W (r-1)).card) :
    F.card ≤ ((s+1)*r-1).choose r := by
  have l := paid.trans (compression u lim hr hs off hw)
  have a := card_sdiff_add_card_inter F (W.powersetCard r)
  have b := card_sdiff_add_card_inter (W.powersetCard r) F
  rw [inter_comm,card_powersetCard] at b
  rw [← hw,Nat.add_sub_cancel]
  omega

/-- Total weight of tests that can use the same missing edge. -/
def load (J : Finset ι) (W : ι → Finset β) (v : ι → ℕ) (e : Finset β) :=
  ∑ i ∈ J, if e ⊆ W i then v i else 0

omit [DecidableEq ι]

private theorem account (J : Finset ι) (W : ι → Finset β) (v : ι → ℕ)
    (sub : ∀ i ∈ J, W i ⊆ S) :
    ∑ i ∈ J, v i * ((W i).powersetCard r \ F).card =
    ∑ e ∈ S.powersetCard r \ F, load J W v e := by
  unfold load
  rw [sum_comm (s := S.powersetCard r \ F)]
  apply sum_congr rfl
  intro i hi
  have eq : (S.powersetCard r \ F).filter (· ⊆ W i) = (W i).powersetCard r \ F := by
    ext e
    simp only [mem_filter,mem_sdiff,mem_powersetCard]
    exact ⟨fun h => ⟨⟨h.2,h.1.1.2⟩,h.1.2⟩,fun h =>
      ⟨⟨⟨h.1.1.trans (sub i hi),h.1.2⟩,h.2⟩,h.1.1⟩⟩
  rw [← sum_filter,eq,sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm]

private theorem residual {G : Finset (Finset β)} (lim : MatchingBound F s)
    (ne : ∅ ∉ F) (p : MovingEMC.Packing F G) :
    MatchingBound (F.filter fun e => ∀ f ∈ G, Disjoint e f) (s-G.card) := by
  intro A sub pair
  have d (e) (he : e ∈ A) (f) (hf : f ∈ G) : Disjoint e f :=
    (mem_filter.mp (sub he)).2 f hf
  have z : Disjoint A G := by
    apply disjoint_left.mpr
    intro e he hg
    have eq : e = ∅ := disjoint_self.mp (d e he e hg)
    exact ne (eq ▸ p.1 hg)
  have l : (A ∪ G).card ≤ s := by
    apply lim
    · exact union_subset (sub.trans (filter_subset _ _)) p.1
    intro e he f hf n
    rcases mem_union.mp he with a|a <;> rcases mem_union.mp hf with b|b
    · exact pair _ a _ b n
    · exact d _ a _ b
    · exact (d _ b _ a).symm
    exact p.2 _ a _ b n
  rw [card_union_of_disjoint z] at l
  omega

/-- Reserve a different outside matching in every test. Only the
remaining slots are charged to the clique layer. -/
theorem reserved {G : Finset (Finset β)} (u : F ⊆ S.powersetCard r)
    (lim : MatchingBound F s) (hr : 0 < r) (pack : MovingEMC.Packing F G)
    (away : ∀ f ∈ G, Disjoint (C ∪ W) f)
    (off : Disjoint W C) (room : (s-G.card)*r+q ≤ W.card) :
    W.card.choose r * (traces F C W q).card ≤
      (s-G.card) * W.card.choose q * (W.powersetCard r \ F).card := by
  classical
  have ne : ∅ ∉ F := by
    intro h
    have := (mem_powersetCard.mp (u h)).2
    simp at this
    omega
  let R := F.filter fun e => ∀ f ∈ G, Disjoint e f
  have lift {e} (he : e ∈ F) (a : e ⊆ C ∪ W) : e ∈ R :=
    mem_filter.mpr ⟨he,fun f hf => (away f hf).mono_left a⟩
  have t : traces F C W q ⊆ traces R C W q := by
    intro X hx
    obtain ⟨a,e,he,b⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨a,e,lift he (b.trans (union_subset_union (Subset.refl C)
      (mem_powersetCard.mp a).1)),b⟩
  have d : W.powersetCard r \ R ⊆ W.powersetCard r \ F := by
    intro X hx
    obtain ⟨a,b⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨a,fun l => b (lift l ((mem_powersetCard.mp a).1.trans subset_union_right))⟩
  have ru : R ⊆ S.powersetCard r := (filter_subset _ _).trans u
  exact (Nat.mul_le_mul_left _ (card_le_card t)).trans
    ((trade ru (residual lim ne pack) hr off room).trans
      (Nat.mul_le_mul_left _ (card_le_card d)))

/-- Arbitrary moving centre tests and clique tests can share a single
budget. The correction is the exact positive excess above capacity L,
summed over the whole layer so it needs no knowledge of the absent edges. -/
theorem conditioned (u : F ⊆ S.powersetCard r) (lim : MatchingBound F s)
    (hr : 0 < r) (J : Finset ι) (C W : ι → Finset β) (q w : ι → ℕ)
    (G : ι → Finset (Finset β)) (pack : ∀ i ∈ J, MovingEMC.Packing F (G i))
    (away : ∀ i ∈ J, ∀ f ∈ G i, Disjoint (C i ∪ W i) f)
    (sub : ∀ i ∈ J, W i ⊆ S) (off : ∀ i ∈ J, Disjoint (W i) (C i))
    (room : ∀ i ∈ J, (s-(G i).card)*r+q i ≤ (W i).card) (L : ℕ) :
    ∑ i ∈ J, w i * ((W i).card.choose r * (traces F (C i) (W i) (q i)).card) ≤
      L*(S.card.choose r - F.card) +
      ∑ e ∈ S.powersetCard r, (load J W (fun i => w i * ((s-(G i).card)*(W i).card.choose (q i))) e - L) := by
  let v := fun i => w i * ((s-(G i).card)*(W i).card.choose (q i))
  have h (i) (hi : i ∈ J) := Nat.mul_le_mul_left (w i)
    (reserved u lim hr (pack i hi) (away i hi) (off i hi) (room i hi))
  apply (sum_le_sum h).trans
  have eq : ∑ i ∈ J, w i * ((s-(G i).card) * (W i).card.choose (q i) *
      ((W i).powersetCard r \ F).card) =
      ∑ e ∈ S.powersetCard r \ F, load J W v e := by
    rw [← account J W v sub]
    exact sum_congr rfl fun i _ => (Nat.mul_assoc ..).symm
  rw [eq]
  have cap := sum_le_sum (s := S.powersetCard r \ F) (fun e _ =>
    show load J W v e ≤ L + (load J W v e - L) by omega)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,card_sdiff_of_subset u,
    card_powersetCard,Nat.mul_comm _ L] at cap
  exact cap.trans (Nat.add_le_add_left (sum_le_sum_of_subset sdiff_subset) _)

/-- Arbitrary moving centre tests and clique tests can share a single
budget. The correction is the exact positive excess above capacity L,
summed over the whole layer so it needs no knowledge of the absent edges. -/
theorem moving (u : F ⊆ S.powersetCard r) (lim : MatchingBound F s)
    (hr : 0 < r) (J : Finset ι) (C W : ι → Finset β) (q w : ι → ℕ)
    (sub : ∀ i ∈ J, W i ⊆ S) (off : ∀ i ∈ J, Disjoint (W i) (C i))
    (room : ∀ i ∈ J, s*r+q i ≤ (W i).card) (L : ℕ) :
    ∑ i ∈ J, w i * ((W i).card.choose r * (traces F (C i) (W i) (q i)).card) ≤
      L*(S.card.choose r - F.card) +
      ∑ e ∈ S.powersetCard r, (load J W (fun i => w i * (s*(W i).card.choose (q i))) e - L) := by
  simpa using conditioned u lim hr J C W q w (fun _ => ∅)
    (by simp [MovingEMC.Packing]) (by simp) sub off (by simpa using room) L

/-- A sufficient inequality for the actual EMC target, allowing the
centres, pools, ranks of tails and integral weights to vary by test. -/
theorem certificate (u : F ⊆ S.powersetCard r) (lim : MatchingBound F s)
    (hr : 0 < r) (J : Finset ι) (C W : ι → Finset β) (q w : ι → ℕ)
    (G : ι → Finset (Finset β)) (pack : ∀ i ∈ J, MovingEMC.Packing F (G i))
    (away : ∀ i ∈ J, ∀ f ∈ G i, Disjoint (C i ∪ W i) f)
    (sub : ∀ i ∈ J, W i ⊆ S) (off : ∀ i ∈ J, Disjoint (W i) (C i))
    (room : ∀ i ∈ J, (s-(G i).card)*r+q i ≤ (W i).card) {L : ℕ} (pos : 0 < L)
    (pay : L * (S.card.choose r - max (((s+1)*r-1).choose r)
      (S.card.choose r - (S.card-s).choose r)) +
      (∑ e ∈ S.powersetCard r, (load J W (fun i => w i * ((s-(G i).card)*(W i).card.choose (q i))) e - L)) ≤
      ∑ i ∈ J, w i * ((W i).card.choose r * (traces F (C i) (W i) (q i)).card)) :
    F.card ≤ max (((s+1)*r-1).choose r) (S.card.choose r - (S.card-s).choose r) := by
  have p := Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right
    (pay.trans (conditioned u lim hr J C W q w G pack away sub off room L))) pos
  have z := card_le_card u
  rw [card_powersetCard] at z
  omega

/-- A ceiling on all weighted certificates. Each row can earn at
most a 1/s fraction of its total charge before overload. -/
theorem ceiling (F : Finset (Finset β)) (r s : ℕ) (hs : 1 ≤ s)
    (J : Finset ι) (C W : ι → Finset β) (q w : ι → ℕ)
    (d : ι → ℕ) (floor : ∀ i ∈ J, s ≤ d i)
    (sub : ∀ i ∈ J, W i ⊆ S) {L : ℕ} (pos : 0 < L) {D : ℕ}
    (pay : L*D +
      (∑ e ∈ S.powersetCard r, (load J W (fun i => w i * (d i*(W i).card.choose (q i))) e - L)) ≤
      ∑ i ∈ J, w i * ((W i).card.choose r * (traces F (C i) (W i) (q i)).card)) :
    s*D ≤ S.card.choose r := by
  let v := fun i => w i * (d i*(W i).card.choose (q i))
  classical
  have bound (i) (hi : i ∈ J) :
      s * (w i * ((W i).card.choose r * (traces F (C i) (W i) (q i)).card)) ≤
        v i * ((W i).powersetCard r \ ∅).card := by
    have a : (traces F (C i) (W i) (q i)).card ≤ (W i).card.choose (q i) := by
      rw [← card_powersetCard]
      exact card_le_card (filter_subset _ _)
    rw [sdiff_empty,card_powersetCard]
    apply (Nat.mul_le_mul_left s (Nat.mul_le_mul_left (w i)
      (Nat.mul_le_mul_left ((W i).card.choose r) a))).trans
    apply (Nat.mul_le_mul_right _ (floor i hi)).trans
    unfold v
    exact le_of_eq (by ring)
  have high := sum_le_sum bound
  rw [← mul_sum,account J W v sub,sdiff_empty] at high
  have cap := sum_le_sum (s := S.powersetCard r) (fun e _ =>
    show load J W v e ≤ L + (load J W v e - L) by omega)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,card_powersetCard,
    Nat.mul_comm _ L] at cap
  have z := (Nat.mul_le_mul_left s pay).trans (high.trans cap)
  rw [Nat.mul_add,Nat.mul_left_comm s L] at z
  have m := Nat.mul_le_mul_right (∑ e ∈ S.powersetCard r, (load J W v e - L)) hs
  rw [one_mul] at m
  apply Nat.le_of_mul_le_mul_left _ pos
  exact Nat.le_of_add_le_add_right ((Nat.add_le_add_left m _).trans z)

private theorem choose_step (n r : ℕ) (h : r ≤ n) :
    n * (n-1).choose r = (n-r)*n.choose r := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.succ_sub_one,Nat.mul_comm, Nat.mul_comm _ (Nat.choose _ _)]
    exact Nat.choose_mul_succ_eq n r

/-- Even a lossless weighted combination needs a test spending at least
half the matching budget at one spare point on the clique branch. -/
theorem half {n d : ℕ} (hs : 1 ≤ s) (hr : 2 ≤ r) (hn : n = (s+1)*r+1)
    (h : d*(n.choose r - (n-2).choose r) ≤ n.choose r) :
    2*d ≤ s+1 := by
  have sr := Nat.mul_le_mul_right r hs
  rw [Nat.add_mul,one_mul] at hn
  have a := choose_step n r (by omega)
  have b := choose_step (n-1) r (by omega)
  have id : (n*(n-1))*(n-2).choose r = ((n-1-r)*(n-r))*n.choose r := by
    rw [Nat.mul_assoc,show n-2 = n-1-1 by omega,b,Nat.mul_left_comm n,a,Nat.mul_assoc]
  have pos : 0 < n.choose r := Nat.choose_pos (by omega)
  have e : d*(n*(n-1)) ≤ n*(n-1) + d*((n-1-r)*(n-r)) := by
    apply Nat.le_of_mul_le_mul_right _ pos
    rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc d _ (n.choose r),← id]
    have z := Nat.mul_le_mul_left (n*(n-1)) h
    rw [Nat.mul_left_comm _ d,Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib] at z
    exact Nat.sub_le_iff_le_add.mp z
  have prod : r*(s*r+s*r+r+1) + (n-1-r)*(n-r) = n*(n-1) := by
    rw [hn,show s*r+r+1-1-r = s*r by omega,show s*r+r+1-r = s*r+1 by omega,
      Nat.add_sub_cancel]
    ring
  have bound : d*(r*(s*r+s*r+r+1)) ≤ n*(n-1) := by
    rw [← prod,Nat.mul_add] at e
    rw [← prod]
    exact Nat.le_of_add_le_add_right e
  have scale : d*(s*r+s*r+r+1) ≤ (s+1)*n := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < r by omega)
    rw [Nat.mul_left_comm,show r*((s+1)*n) = n*(n-1) by
      rw [hn,Nat.add_sub_cancel]; ring]
    exact bound
  by_contra bad
  have z := (Nat.mul_le_mul_right (s*r+s*r+r+1)
    (show s+2 ≤ 2*d by omega)).trans (by rw [Nat.mul_assoc])
  have eq : (s+2)*(s*r+s*r+r+1) + s = 2*((s+1)*n) + s*r := by rw [hn]; ring
  have := Nat.mul_le_mul_left s hr
  omega

/-- At n = (s+1)r+1, any certificate of the clique bound in this scheme
must reserve at least floor(s/2) disjoint edges in some positive-weight test. -/
theorem depth (F : Finset (Finset β)) (hr : 2 ≤ r) (hs : 2 ≤ s)
    (hn : S.card = (s+1)*r+1) (J : Finset ι) (C W : ι → Finset β) (q w : ι → ℕ)
    (G : ι → Finset (Finset β)) (sub : ∀ i ∈ J, W i ⊆ S)
    {L : ℕ} (pos : 0 < L)
    (pay : L*(S.card.choose r - (S.card-2).choose r) +
      (∑ e ∈ S.powersetCard r, (load J W
        (fun i => w i * ((s-(G i).card)*(W i).card.choose (q i))) e - L)) ≤
      ∑ i ∈ J, w i * ((W i).card.choose r * (traces F (C i) (W i) (q i)).card)) :
    ∃ i ∈ J, 0 < w i ∧ s/2 ≤ (G i).card := by
  by_contra bad
  let d := fun i => if w i = 0 then s else s-(G i).card
  have floor (i) (hi : i ∈ J) : s-s/2+1 ≤ d i := by
    unfold d
    split
    · omega
    · rename_i n
      have small : ¬ s/2 ≤ (G i).card := fun h => bad ⟨i,hi,Nat.pos_of_ne_zero n,h⟩
      omega
  have eq : (fun i => w i * ((s-(G i).card)*(W i).card.choose (q i))) =
      (fun i => w i * (d i*(W i).card.choose (q i))) := by
    funext i
    by_cases h : w i = 0 <;> simp [d,h]
  rw [eq] at pay
  have z := ceiling F r _ (by omega) J C W q w d floor sub pos pay
  have := half (by omega : 1 ≤ s) hr hn z
  omega


/-- Every missing edge must be covered by a tight positive test if
the combined bound is exact. -/
theorem pin (u : F ⊆ S.powersetCard r) (J : Finset ι) (W : ι → Finset β)
    (v score : ι → ℕ) (sub : ∀ i ∈ J, W i ⊆ S)
    (ok : ∀ i ∈ J, score i ≤ v i * ((W i).powersetCard r \ F).card)
    {L : ℕ} (pos : 0 < L)
    (pay : L*(S.card.choose r - F.card) +
      (∑ e ∈ S.powersetCard r, (load J W v e - L)) ≤ ∑ i ∈ J, score i)
    {e} (he : e ∈ S.powersetCard r \ F) :
    ∃ i ∈ J, e ⊆ W i ∧ 0 < v i ∧ score i = v i * ((W i).powersetCard r \ F).card := by
  let H := S.powersetCard r \ F
  have cap (x) (_ : x ∈ H) : load J W v x ≤ L + (load J W v x - L) := by omega
  have top : (∑ x ∈ H, (L + (load J W v x - L))) ≤ ∑ i ∈ J, score i := by
    unfold H
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,card_sdiff_of_subset u,
      card_powersetCard,Nat.mul_comm _ L]
    exact (Nat.add_le_add_left (sum_le_sum_of_subset sdiff_subset) _).trans pay
  have a := sum_le_sum ok
  have b := sum_le_sum cap
  have eq := account (F := F) (r := r) J W v sub
  have tight := (sum_eq_sum_iff_of_le ok).mp (le_antisymm a (eq.le.trans (b.trans top)))
  have l := (sum_eq_sum_iff_of_le cap).mp (le_antisymm b (top.trans (a.trans eq.le))) e he
  by_contra bad
  have z : load J W v e = 0 := by
    apply sum_eq_zero
    intro i hi
    split
    · rename_i p
      exact Nat.eq_zero_of_not_pos (fun h => bad ⟨i,hi,p,h,tight i hi⟩)
    rfl
  omega

private theorem narrow {n d : ℕ} (hr : 2 ≤ r) (room : d*r ≤ n)
    (cap : n ≤ (d+1)*r+1) (h : d*(n.choose r - (n-2).choose r) ≤ n.choose r) :
    d ≤ 1 := by
  by_contra bad
  have dr := Nat.mul_le_mul_right r (show 2 ≤ d by omega)
  rw [Nat.add_mul,one_mul] at cap
  have a := choose_step n r (by omega)
  have b := choose_step (n-1) r (by omega)
  have id : (n*(n-1))*(n-2).choose r = ((n-1-r)*(n-r))*n.choose r := by
    rw [Nat.mul_assoc,show n-2 = n-1-1 by omega,b,Nat.mul_left_comm n,a,Nat.mul_assoc]
  have e : d*(n*(n-1)) ≤ n*(n-1) + d*((n-1-r)*(n-r)) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos (by omega : r ≤ n))
    rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc d _ (n.choose r),← id]
    have z := Nat.mul_le_mul_left (n*(n-1)) h
    rw [Nat.mul_left_comm _ d,Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib] at z
    exact Nat.sub_le_iff_le_add.mp z
  let t := 2*n-r-1
  have prod : r*t + (n-1-r)*(n-r) = n*(n-1) := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show r+1 ≤ n by omega)
    unfold t
    rw [hj,show 2*(r+1+j)-r-1 = r+1+2*j by omega,show r+1+j-1-r = j by omega,
      show r+1+j-r = 1+j by omega,show r+1+j-1 = r+j by omega]
    ring
  have p : d*r*t ≤ n*(n-1) := by
    rw [← prod,Nat.mul_add,← Nat.mul_assoc] at e
    rw [← prod]
    exact Nat.le_of_add_le_add_right e
  have short : n ≤ 2*r+2 := by
    have z := Nat.mul_le_mul_right t (show 2*(n-1) ≤ 3*(d*r) by omega)
    have w : (2*t)*(n-1) ≤ (3*n)*(n-1) := by
      rw [Nat.mul_assoc 3 n,Nat.mul_right_comm 2 t]
      exact z.trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ p)
    have := Nat.le_of_mul_le_mul_right w (by omega)
    unfold t at this
    omega
  have z := (Nat.mul_le_mul_right t dr).trans (p.trans
    (Nat.mul_le_mul_right (n-1) short))
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show r+2 ≤ n by omega)
  have eq : (2*r)*t + (2+2*j) = (2*r+2)*(n-1) + 2*r*(1+j) := by
    unfold t
    rw [hj,show 2*(r+2+j)-r-1 = r+3+2*j by omega,show r+2+j-1 = r+1+j by omega]
    ring
  have := Nat.mul_le_mul_right (1+j) (show 4 ≤ 2*r by omega)
  omega

/-- On the full clique with two omitted points, any exact certificate
must leave exactly one free slot in a test covering both points. -/
theorem forcedDepth {P : Finset β} (hp : P ⊆ S) (cp : P.card = 2)
    (hr : 2 ≤ r) (hs : 1 ≤ s) (hn : S.card = (s+1)*r+1)
    (clique : F = (S \ P).powersetCard r)
    (J : Finset ι) (C W : ι → Finset β) (q w : ι → ℕ)
    (G : ι → Finset (Finset β)) (pack : ∀ i ∈ J, MovingEMC.Packing F (G i))
    (away : ∀ i ∈ J, ∀ f ∈ G i, Disjoint (C i ∪ W i) f)
    (sub : ∀ i ∈ J, W i ⊆ S) (off : ∀ i ∈ J, Disjoint (W i) (C i))
    (room : ∀ i ∈ J, (s-(G i).card)*r+q i ≤ (W i).card)
    {L : ℕ} (pos : 0 < L)
    (pay : L*(S.card.choose r - F.card) +
      (∑ e ∈ S.powersetCard r, (load J W
        (fun i => w i * ((s-(G i).card)*(W i).card.choose (q i))) e - L)) ≤
      ∑ i ∈ J, w i * ((W i).card.choose r * (traces F (C i) (W i) (q i)).card)) :
    ∃ i ∈ J, 0 < w i ∧ P ⊆ W i ∧ (G i).card+1 = s := by
  classical
  have base (A) (p : MovingEMC.Packing F A) :
      A.biUnion id ⊆ S \ P ∧ (A.biUnion id).card = A.card*r := by
    have u : A ⊆ (S \ P).powersetCard r := clique ▸ p.1
    constructor
    · intro x hx
      obtain ⟨e,h,xe⟩ := mem_biUnion.mp hx
      exact (mem_powersetCard.mp (u h)).1 xe
    have d : (↑A : Set _).PairwiseDisjoint id := fun i hi j hj ne => p.2 i hi j hj ne
    rw [card_biUnion d,sum_congr rfl (show ∀ e ∈ A, (id e).card = r from
      fun _ a => (mem_powersetCard.mp (u a)).2),sum_const,nsmul_eq_mul,Nat.cast_id]
  have lim : MatchingBound F s := by
    intro A a b
    obtain ⟨m,n⟩ := base A ⟨a,b⟩
    have z := card_le_card m
    rw [n,card_sdiff_of_subset hp,cp,hn] at z
    by_contra bad
    have := Nat.mul_le_mul_right r (show s+1 ≤ A.card by omega)
    have := Nat.mul_le_mul_right r (show 1 ≤ s+1 by omega)
    omega
  have u : F ⊆ S.powersetCard r := by
    rw [clique]
    intro e he
    obtain ⟨a,b⟩ := mem_powersetCard.mp he
    exact mem_powersetCard.mpr ⟨a.trans sdiff_subset,b⟩
  obtain ⟨e,pe,es,ce⟩ := exists_subsuperset_card_eq hp (n := r) (by omega)
    (by rw [Nat.add_mul,one_mul] at hn; omega)
  have he : e ∈ S.powersetCard r \ F := by
    refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨es,ce⟩,?_⟩
    rw [clique]
    intro h
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < P.card by omega)
    exact (mem_sdiff.mp ((mem_powersetCard.mp h).1 (pe hx))).2 hx
  let v := fun i => w i * ((s-(G i).card)*(W i).card.choose (q i))
  let score := fun i => w i * ((W i).card.choose r * (traces F (C i) (W i) (q i)).card)
  have ok (i) (hi : i ∈ J) : score i ≤ v i * ((W i).powersetCard r \ F).card := by
    unfold score v
    rw [Nat.mul_assoc (w i) _ ((W i).powersetCard r \ F).card]
    exact Nat.mul_le_mul_left _ (reserved u lim (by omega) (pack i hi)
      (away i hi) (off i hi) (room i hi))
  obtain ⟨i,hi,ew,vi,tight⟩ := pin u J W v score sub ok pos pay he
  have pw := pe.trans ew
  let d := s-(G i).card
  have wi : 0 < w i := Nat.pos_of_mul_pos_right vi
  have di : 0 < d := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_left vi)
  have qi : 0 < (W i).card.choose (q i) := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left vi)
  refine ⟨i,hi,wi,pw,?_⟩
  have cap : (W i).card ≤ (d+1)*r+1 := by
    obtain ⟨a,b⟩ := base _ (pack i hi)
    have sep : Disjoint (W i) ((G i).biUnion id) := by
      apply disjoint_left.mpr
      intro x hx h
      obtain ⟨f,hf,xf⟩ := mem_biUnion.mp h
      exact disjoint_left.mp (away i hi f hf) (mem_union_right _ hx) xf
    have l := card_le_card (union_subset (sub i hi) (a.trans sdiff_subset))
    rw [card_union_of_disjoint sep,b,hn] at l
    have eq : (s+1)*r = (d+1)*r+(G i).card*r := by
      rw [← Nat.add_mul,show d+1+(G i).card = s+1 by unfold d at *; omega]
    omega
  have eq : (W i).powersetCard r ∩ F = (W i \ P).powersetCard r := by
    rw [clique]
    ext T
    simp only [mem_inter,mem_powersetCard]
    constructor
    · rintro ⟨⟨a,b⟩,l,_⟩
      exact ⟨fun _ h => mem_sdiff.mpr ⟨a h,(mem_sdiff.mp (l h)).2⟩,b⟩
    rintro ⟨a,b⟩
    have m := a.trans (show W i \ P ⊆ W i from sdiff_subset)
    exact ⟨⟨m,b⟩,fun _ h => mem_sdiff.mpr ⟨sub i hi (m h),(mem_sdiff.mp (a h)).2⟩,b⟩
  have holes := card_sdiff_add_card_inter ((W i).powersetCard r) F
  rw [eq,card_powersetCard,card_powersetCard,card_sdiff_of_subset pw,cp] at holes
  have localBound : d*((W i).card.choose r - ((W i).card-2).choose r) ≤ (W i).card.choose r := by
    have a : (traces F (C i) (W i) (q i)).card ≤ (W i).card.choose (q i) := by
      rw [← card_powersetCard]
      exact card_le_card (filter_subset _ _)
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos wi qi)
    rw [show (W i).card.choose r - ((W i).card-2).choose r =
      ((W i).powersetCard r \ F).card by omega]
    calc
      _ = v i * ((W i).powersetCard r \ F).card := by unfold v d; ring
      _ = score i := tight.symm
      _ ≤ w i * ((W i).card.choose r * (W i).card.choose (q i)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ a)
      _ = _ := by ring
  have := narrow hr (show d*r ≤ (W i).card by exact Nat.le_of_add_right_le (room i hi)) cap localBound
  unfold d at *
  omega

/-- The clique is saturated. Omitting one clique point from an outside
edge leaves enough room for s entire matching blocks. -/
theorem cliqueSaturated {P : Finset β} (hp : P ⊆ S) (cp : P.card = 2)
    (hr : 2 ≤ r) (hn : S.card = (s+1)*r+1) :
    MovingEMC.Saturated S ((S \ P).powersetCard r) r s := by
  intro e he ne
  obtain ⟨a,b⟩ := mem_powersetCard.mp he
  have t : ((S \ P) ∩ e).card < r := by
    by_contra h
    have eq := eq_of_subset_of_card_le inter_subset_right
      (show e.card ≤ ((S \ P) ∩ e).card by omega)
    exact ne (mem_powersetCard.mpr ⟨eq ▸ (inter_subset_left : (S \ P) ∩ e ⊆ S \ P),b⟩)
  have room : s*r ≤ ((S \ P) \ e).card := by
    have := card_sdiff_add_card_inter (S \ P) e
    rw [card_sdiff_of_subset hp,cp,hn,Nat.add_mul,one_mul] at this
    omega
  obtain ⟨M,p,m,h,_⟩ := PartitionEMC.extend (r := r) (by omega) (A := ∅)
    (by simp [PartitionEMC.Block]) ((S \ P) \ e) (by simp) s room
  exact ⟨M,⟨fun f hf => mem_powersetCard.mpr ⟨(h f hf).trans sdiff_subset,p.1 f hf⟩,p.2⟩,m,
    fun f hf => disjoint_right.mpr fun _ hx => (mem_sdiff.mp (h f hf hx)).2⟩

/-- Sharp converse for the test system. Index tests by the missing edges
themselves, using a single-edge pool and s-1 reserved edges. This is an
attainment statement, not a bound on the number of missing edges. -/
theorem attain (u : F ⊆ S.powersetCard r) (hs : 1 ≤ s)
    (sat : MovingEMC.Saturated S F r s) :
    let J := S.powersetCard r \ F
    ∃ (C : Finset β → Finset β) (G : Finset β → Finset (Finset β)),
      (∀ e ∈ J, MovingEMC.Packing F (G e) ∧ (G e).card+1 = s ∧
        (∀ f ∈ G e, Disjoint (C e ∪ e) f) ∧ Disjoint e (C e) ∧
        (s-(G e).card)*r+0 ≤ e.card) ∧
      (S.card.choose r - F.card) +
        (∑ x ∈ S.powersetCard r, (load J id
          (fun e => (s-(G e).card)*e.card.choose 0) x - 1)) =
        ∑ e ∈ J, e.card.choose r * (traces F (C e) e 0).card := by
  classical
  intro J
  have data (e) (he : e ∈ J) :
      ∃ f M, f ∈ F ∧ MovingEMC.Packing F M ∧ M.card+1 = s ∧
        (∀ g ∈ M, Disjoint (f ∪ e) g) ∧ Disjoint e f := by
    obtain ⟨a,b⟩ := mem_sdiff.mp he
    obtain ⟨A,p,l,h⟩ := sat e a b
    obtain ⟨f,hf⟩ := card_pos.mp (show 0 < A.card by omega)
    exact ⟨f,A.erase f,p.1 hf,⟨(erase_subset _ _).trans p.1,fun x hx y hy =>
      p.2 x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)⟩,
      by rw [card_erase_add_one hf,l],fun g hg => disjoint_union_left.mpr
        ⟨p.2 f hf g (mem_of_mem_erase hg) (mem_erase.mp hg).1.symm,
          h g (mem_of_mem_erase hg)⟩,h f hf⟩
  choose! C G h using data
  have ce (e) (he : e ∈ J) : e.card = r :=
    (mem_powersetCard.mp (mem_sdiff.mp he).1).2
  refine ⟨C,G,?_,?_⟩
  · intro e he
    obtain ⟨_,m,l,a,b⟩ := h e he
    exact ⟨m,l,a,b,by rw [show s-(G e).card = 1 by omega,one_mul,ce e he]; omega⟩
  have zero (x) (hx : x ∈ S.powersetCard r) :
      load J id (fun e => (s-(G e).card)*e.card.choose 0) x - 1 = 0 := by
    have l (e) (he : e ∈ J) :
        (if x ⊆ id e then (s-(G e).card)*e.card.choose 0 else 0) =
          (if e = x then 1 else 0) := by
      have a := (h e he).2.2.1
      by_cases b : x ⊆ e
      · have eq := eq_of_subset_of_card_le b ((ce e he).le.trans (mem_powersetCard.mp hx).2.ge)
        rw [ite_eq_left (show x ⊆ id e from b),ite_eq_left eq.symm,Nat.choose_zero_right,mul_one]
        omega
      have n : e ≠ x := by rintro rfl; exact b (Subset.refl _)
      simp [b,n]
    unfold load
    rw [sum_congr rfl l,sum_ite_eq']
    split <;> rfl
  have one (e) (he : e ∈ J) : e.card.choose r * (traces F (C e) e 0).card = 1 := by
    have t : traces F (C e) e 0 = {∅} := by
      have l : live F (C e) := ⟨C e,(h e he).1,Subset.refl _⟩
      simp [traces,l]
    rw [t,card_singleton,ce e he,Nat.choose_self,mul_one]
  rw [sum_eq_zero zero,add_zero,sum_congr rfl one,sum_const,nsmul_eq_mul,Nat.cast_id,
    mul_one,show J.card = _ from card_sdiff_of_subset u,card_powersetCard]

end MixedEMC

#print axioms MixedEMC.occupancy
#print axioms MixedEMC.mixed
#print axioms MixedEMC.bridge
#print axioms MixedEMC.trade
#print axioms MixedEMC.compression
#print axioms MixedEMC.clique_of_traces
#print axioms MixedEMC.reserved
#print axioms MixedEMC.conditioned
#print axioms MixedEMC.moving
#print axioms MixedEMC.certificate
#print axioms MixedEMC.ceiling
#print axioms MixedEMC.half
#print axioms MixedEMC.depth
#print axioms MixedEMC.pin
#print axioms MixedEMC.forcedDepth
#print axioms MixedEMC.cliqueSaturated
#print axioms MixedEMC.attain
