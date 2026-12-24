import Rainbow

/-! A partition proof for arbitrary forbidden matching size. -/
namespace PartitionEMC
open Finset TwoSpares Rainbow

variable {α : Type*} [Fintype α] [DecidableEq α]
variable {F : Finset (Finset α)} {r m : ℕ}

def Block (r : ℕ) (A : Finset (Finset α)) : Prop :=
  (∀ e ∈ A, e.card = r) ∧ ∀ e ∈ A, ∀ f ∈ A, e ≠ f → Disjoint e f

omit [Fintype α] in
private theorem extend (hr : 0 < r) {A : Finset (Finset α)} (ha : Block r A)
    (U : Finset α) (dis : ∀ e ∈ A, Disjoint e U) (l : ℕ) (room : l*r ≤ U.card) :
    ∃ B : Finset (Finset α), Block r B ∧ B.card = l ∧ (∀ e ∈ B, e ⊆ U) ∧
      A ∩ B = ∅ ∧ Block r (A ∪ B) := by
  induction l generalizing A U with
  | zero => exact ⟨∅,by simp [Block],rfl,by simp,by simp,by simpa⟩
  | succ l ih =>
    rw [Nat.succ_mul] at room
    obtain ⟨T,st,ct⟩ := exists_subset_card_eq (s := U) (n := r) (by omega)
    have dt (e) (he : e ∈ A) := (dis e he).mono_right st
    have ht : T ∉ A := fun h => by
      have := disjoint_self.mp (dt T h)
      simp [this] at ct
      omega
    have add : Block r (insert T A) := by
      constructor
      · intro e h
        rcases mem_insert.mp h with rfl|a
        · exact ct
        exact ha.1 _ a
      intro e he f hf ne
      rcases mem_insert.mp he with rfl|a <;> rcases mem_insert.mp hf with rfl|b
      · contradiction
      · exact (dt _ b).symm
      · exact dt _ a
      · exact ha.2 _ a _ b ne
    have away (e) (he : e ∈ insert T A) : Disjoint e (U \ T) := by
      rcases mem_insert.mp he with rfl|a
      · exact disjoint_left.mpr (fun _ x y => (mem_sdiff.mp y).2 x)
      exact (dis _ a).mono_right sdiff_subset
    obtain ⟨B,hb,cb,sb,ib,ab⟩ := ih add _ away (by rw [card_sdiff_of_subset st,ct]; omega)
    have d := disjoint_left.mp (disjoint_iff_inter_eq_empty.mpr ib)
    have eq : A ∪ insert T B = insert T A ∪ B := by ext; simp
    have bt : Block r (insert T B) := by
      have sub : insert T B ⊆ insert T A ∪ B := by
        rw [← eq]; exact subset_union_right
      exact ⟨fun _ a => ab.1 _ (sub a),fun _ a _ b => ab.2 _ (sub a) _ (sub b)⟩
    refine ⟨insert T B,bt,by rw [card_insert_of_notMem (d (mem_insert_self _ _)),cb],?_,?_,eq.symm ▸ ab⟩
    · intro e he
      rcases mem_insert.mp he with rfl|a
      · exact st
      exact (sb _ a).trans sdiff_subset
    · apply disjoint_iff_inter_eq_empty.mp
      apply disjoint_left.mpr
      intro e a b
      rcases mem_insert.mp b with rfl|h
      · contradiction
      exact d (mem_insert_of_mem a) h

private def miss (F : Finset (Finset α)) (e : Finset α) : ℕ := if e ∈ F then 0 else 1

omit [Fintype α] in
private theorem compulsory (hf : MatchingBound F (m-1)) (hm : 1 ≤ m)
    {A : Finset (Finset α)} (ha : Block r A) (ca : A.card = m) :
    1 ≤ ∑ e ∈ A, miss F e := by
  have n : ¬ A ⊆ F := fun s => by have := hf A s ha.2; omega
  obtain ⟨e,he,ne⟩ := not_subset.mp n
  rw [← sum_erase_add _ _ he,show miss F e = 1 by simp [miss,ne]]
  omega

private theorem count (hf : MatchingBound F (m-1)) (hm : 1 ≤ m)
    (hu : F ⊆ layer α r) {A : Finset (Finset α)} (ha : Block r A) (ca : A.card = m) :
    (Fintype.card α).choose r ≤ m * ((Fintype.card α).choose r - F.card) ∧
    ((Fintype.card α).choose r = m * ((Fintype.card α).choose r - F.card) →
      (∑ e ∈ A, miss F e) = 1) := by
  let score := fun σ : Equiv.Perm α => ∑ e ∈ A, miss F (e.map σ.toEmbedding)
  have one (σ : Equiv.Perm α) : 1 ≤ score σ := by
    let B := A.image (fun e => e.map σ.toEmbedding)
    have cb : B.card = m := by rw [card_image_of_injective _ (map_injective σ.toEmbedding),ca]
    have hb : Block r B := by
      constructor
      · intro e he
        obtain ⟨x,hx,rfl⟩ := mem_image.mp he
        rw [card_map,ha.1 _ hx]
      intro e he f h ne
      obtain ⟨x,hx,rfl⟩ := mem_image.mp he
      obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      exact (disjoint_map _).mpr (ha.2 _ hx _ hy (fun eq => by rw [eq] at ne; contradiction))
    have b := compulsory hf hm hb cb
    unfold B at b
    rwa [sum_image (map_injective σ.toEmbedding).injOn] at b
  let N := (Fintype.card α).choose r
  let P := Fintype.card (Equiv.Perm α)
  have total : (∑ e ∈ layer α r, miss F e) = N - F.card := by
    have eq (e) : miss F e = if e ∉ F then 1 else 0 := by by_cases h : e ∈ F <;> simp [miss,h]
    simp only [eq,sum_boole,Nat.cast_id]
    rw [show (layer α r).filter (fun e => e ∉ F) = layer α r \ F by ext; simp,
      card_sdiff_of_subset hu]
    simp [N,layer]
  have b : N * (∑ σ, score σ) = P * (m * (N-F.card)) := by
    unfold score
    rw [sum_comm,mul_sum,sum_congr rfl (fun e he => average (miss F) (ha.1 e he)),total,
        sum_const,nsmul_eq_mul,Nat.cast_id,ca]
    unfold P
    ring
  have g := sum_le_sum (s := univ) (fun σ _ => one σ)
  simp only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,Nat.mul_one] at g
  constructor
  · apply Nat.le_of_mul_le_mul_left (c := P) _ Fintype.card_pos
    rw [← b,Nat.mul_comm P]
    exact Nat.mul_le_mul_left N g
  intro eq
  change N = m * (N-F.card) at eq
  rw [← eq,Nat.mul_comm P] at b
  have pos : 0 < N := Nat.choose_pos (by
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < A.card by omega)
    rw [← ha.1 e he]
    exact card_le_univ _)
  have strict := Nat.eq_of_mul_eq_mul_left pos b
  have all := (sum_eq_sum_iff_of_le (s := univ) (fun σ _ => one σ)).mp
    (by simp [strict,P])
  simpa [score] using (all (Equiv.refl α) (mem_univ _)).symm

/-- The partition bound, including the rigidity of every block at equality. -/
theorem partition_bound (hr : 0 < r) (hm : 1 ≤ m) (room : m*r ≤ Fintype.card α)
    (hu : F ⊆ layer α r) (hf : MatchingBound F (m-1)) :
    (Fintype.card α).choose r ≤ m * ((Fintype.card α).choose r - F.card) := by
  obtain ⟨A,a,c,_⟩ := extend hr (A := ∅) (by simp [Block]) (univ : Finset α)
    (by simp) m (by rwa [card_univ])
  exact (count hf hm hu a c).1

private theorem pairSum (hr : 0 < r) (hm : 2 ≤ m) (room : m*r ≤ Fintype.card α)
    (hu : F ⊆ layer α r) (hf : MatchingBound F (m-1))
    (tight : (Fintype.card α).choose r = m * ((Fintype.card α).choose r - F.card))
    {X Y X' Y' : Finset α} (cx : X.card = r) (cy : Y.card = r) (d : Disjoint X Y)
    (cx' : X'.card = r) (cy' : Y'.card = r) (d' : Disjoint X' Y') (same : X ∪ Y = X' ∪ Y') :
    miss F X + miss F Y ≤ 1 ∧ miss F X + miss F Y = miss F X' + miss F Y' := by
  let U := univ \ (X ∪ Y)
  have cu : (m-2)*r ≤ U.card := by
    unfold U
    rw [card_sdiff_of_subset (subset_univ _),card_univ,card_union_of_disjoint d,cx,cy,Nat.sub_mul]
    omega
  obtain ⟨B,hb,cb,sb,_⟩ := extend hr (A := ∅) (by simp [Block]) U (by simp) (m-2) cu
  have add (A : Finset (Finset α)) (ha : Block r A) (e : Finset α) (ce : e.card = r)
      (de : ∀ f ∈ A, Disjoint e f) : Block r (insert e A) ∧ e ∉ A := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro f h
      rcases mem_insert.mp h with rfl|a
      · exact ce
      exact ha.1 _ a
    · intro f u g v ne
      rcases mem_insert.mp u with rfl|a <;> rcases mem_insert.mp v with rfl|b
      · contradiction
      · exact (de _ b)
      · exact (de _ a).symm
      · exact ha.2 _ a _ b ne
    · intro he
      have := disjoint_self.mp (de _ he)
      simp [this] at ce
      omega
  have form (A D : Finset α) (a : A.card = r) (b : D.card = r)
      (ad : Disjoint A D) (eq : X ∪ Y = A ∪ D) :
      miss F A + miss F D + (∑ e ∈ B, miss F e) = 1 := by
    have z (e) (he : e ∈ B) : Disjoint (A ∪ D) e := by
      rw [← eq]
      exact disjoint_left.mpr (fun _ h t => (mem_sdiff.mp (sb e he t)).2 h)
    obtain ⟨h₁,n₁⟩ := add B hb D b (fun e he => (disjoint_union_left.mp (z e he)).2)
    obtain ⟨h₂,n₂⟩ := add (insert D B) h₁ A a (by
      intro e he
      rcases mem_insert.mp he with rfl|u
      · exact ad
      exact (disjoint_union_left.mp (z e u)).1)
    have v := (count hf (by omega) hu h₂ (by
      rw [card_insert_of_notMem n₂,card_insert_of_notMem n₁,cb]; omega)).2 tight
    rw [sum_insert n₂,sum_insert n₁] at v
    omega
  have := form X Y cx cy d rfl
  have := form X' Y' cx' cy' d' same
  omega

omit [Fintype α] in
private theorem crossing {X Y : Finset α} (cx : X.card = r) (cy : Y.card = r)
    (hx : X ∉ F) (hy : Y ∈ F) :
    ∃ A : Finset α, ∃ a b, a ≠ b ∧ a ∉ A ∧ b ∉ A ∧ A.card + 1 = r ∧
      insert a A ∉ F ∧ insert b A ∈ F := by
  induction n : (X \ Y).card using Nat.strong_induction_on generalizing X with
  | ind n ih =>
    have ne : ¬ X ⊆ Y := fun s => hx ((eq_of_subset_of_card_le s (by omega)).symm ▸ hy)
    obtain ⟨a,ha⟩ := sdiff_nonempty.mpr ne
    obtain ⟨xa,ya⟩ := mem_sdiff.mp ha
    obtain ⟨b,hb⟩ := sdiff_nonempty.mpr (show ¬ Y ⊆ X from fun s =>
      ne (eq_of_subset_of_card_le s (by omega)).symm.subset)
    obtain ⟨yb,xb⟩ := mem_sdiff.mp hb
    have nz : b ∉ X.erase a := fun u => xb (mem_erase.mp u).2
    by_cases ok : insert b (X.erase a) ∈ F
    · exact ⟨X.erase a,a,b,fun e => xb (e ▸ xa),notMem_erase _ _,nz,
        (card_erase_add_one xa).trans cx,by rwa [insert_erase xa],ok⟩
    have eq : insert b (X.erase a) \ Y = (X \ Y).erase a := by
      ext z
      simp only [mem_sdiff,mem_insert,mem_erase]
      by_cases zz : z = b
      · subst z; simp [yb]
      simp [zz,and_assoc]
    exact ih _ (by rw [eq,card_erase_of_mem ha]; have := card_pos.mpr ⟨a,ha⟩; omega)
      (by rw [card_insert_of_notMem nz,card_erase_add_one xa,cx]) ok rfl

def clique (r : ℕ) (a : α) := (univ.erase a).powersetCard r

private theorem spread (hr : 0 < r) (hm : 3 ≤ m) (room : m*r ≤ Fintype.card α)
    (hu : F ⊆ layer α r) (hf : MatchingBound F (m-1))
    (tight : (Fintype.card α).choose r = m * ((Fintype.card α).choose r - F.card))
    {a b : α} (ne : a ≠ b) {A : Finset α} (ca : A.card + 1 = r)
    (aa : a ∉ A) (ba : b ∉ A) (ma : insert a A ∉ F) (mb : insert b A ∈ F) :
    clique r a ⊆ F := by
  have move (U V : Finset α) (cu : U.card + 1 = r) (cv : V.card + 1 = r)
      (au : a ∉ U) (bu : b ∉ U) (av : a ∉ V) (bv : b ∉ V) (d : Disjoint U V)
      (u : insert a U ∉ F) (v : insert b U ∈ F) :
      insert a V ∉ F ∧ insert b V ∈ F := by
    have p := pairSum hr (by omega) room hu hf tight
      ((card_insert_of_notMem au).trans cu) ((card_insert_of_notMem bv).trans cv)
      (by simp [disjoint_insert_left,disjoint_insert_right,ne.symm,av,bu,d])
      ((card_insert_of_notMem bu).trans cu) ((card_insert_of_notMem av).trans cv)
      (by simp [disjoint_insert_left,disjoint_insert_right,ne,bv,au,d])
      (by ext; simp; tauto)
    by_cases e : insert a V ∈ F <;> by_cases f : insert b V ∈ F <;>
      simp [miss,u,v,e,f] at p ⊢
  have big := (Nat.mul_le_mul_right r hm).trans room
  have all (V : Finset α) (cv : V.card + 1 = r) (av : a ∉ V) (bv : b ∉ V) :
      insert a V ∉ F := by
    let R := insert a (insert b (A ∪ V))
    have h : R.card ≤ 2*r := by
      have := card_union_le A V
      have := card_insert_le b (A ∪ V)
      have := card_insert_le a (insert b (A ∪ V))
      unfold R
      omega
    obtain ⟨T,st,ct⟩ := exists_subset_card_eq (s := univ \ R) (n := r-1)
      (by rw [card_sdiff_of_subset (subset_univ _),card_univ]; omega)
    have z : Disjoint R T := disjoint_left.mpr (fun _ p q => (mem_sdiff.mp (st q)).2 p)
    simp only [R,disjoint_insert_left,disjoint_union_left] at z
    have mid := move A T ca (by omega) aa ba z.1 z.2.1 z.2.2.1 ma mb
    exact (move T V (by omega) cv z.1 z.2.1 av bv z.2.2.2.symm mid.1 mid.2).1
  intro X hx
  obtain ⟨s,c⟩ := mem_powersetCard.mp hx
  have ax : a ∉ X := fun h => (mem_erase.mp (s h)).1 rfl
  let R := insert a (insert b X)
  have small : R.card ≤ r+2 := by
    have := card_insert_le b X
    have := card_insert_le a (insert b X)
    unfold R
    omega
  obtain ⟨V,sv,cv⟩ := exists_subset_card_eq (s := univ \ R) (n := r-1)
    (by rw [card_sdiff_of_subset (subset_univ _),card_univ]; omega)
  have d : Disjoint R V := disjoint_left.mpr (fun _ p q => (mem_sdiff.mp (sv q)).2 p)
  simp only [R,disjoint_insert_left] at d
  have av := all V (by omega) d.1 d.2.1
  have p : Disjoint X (insert a V) := disjoint_insert_right.mpr ⟨ax,d.2.2⟩
  have ce := (card_insert_of_notMem d.1).trans (show V.card + 1 = r by omega)
  have q := (pairSum hr (by omega) room hu hf tight c ce p c ce p rfl).1
  by_contra missX
  simp [miss,missX,av] at q

private theorem ratio (hr : 0 < r) (hm : 1 ≤ m) :
    (m*r).choose r = m * ((m*r).choose r - (m*r-1).choose r) := by
  have h := Nat.choose_mul_right (m := m) hr.ne'
  have a : (m*r).choose r = (m*r-1).choose (r-1) + (m*r-1).choose r := by
    have big := Nat.mul_le_mul_right r hm
    simpa only [Nat.succ_eq_add_one,show m*r-1+1 = m*r by omega,
      show r-1+1 = r by omega] using Nat.choose_succ_succ (m*r-1) (r-1)
  rw [a,Nat.add_sub_cancel,← h,← a]

theorem clique_card (a : α) (r : ℕ) :
    (clique r a).card = (Fintype.card α-1).choose r := by
  rw [clique,card_powersetCard,card_erase_of_mem (mem_univ _),card_univ]

theorem clique_admissible (a : α) (hn : Fintype.card α = m*r) :
    clique r a ⊆ layer α r ∧ MatchingBound (clique r a) (m-1) := by
  refine ⟨fun _ u => mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp u).2⟩,?_⟩
  intro A sub h
  have dis : (↑A : Set _).PairwiseDisjoint id := fun i hi j hj ne => h i hi j hj ne
  have s : A.biUnion id ⊆ univ.erase a := by
    intro x hx
    obtain ⟨e,he,xe⟩ := mem_biUnion.mp hx
    exact (mem_powersetCard.mp (sub he)).1 xe
  have v := card_le_card s
  rw [card_biUnion dis,sum_congr rfl (show ∀ e ∈ A, (id e).card = r from
      fun _ p => (mem_powersetCard.mp (sub p)).2),sum_const,nsmul_eq_mul,Nat.cast_id,
      card_erase_of_mem (mem_univ _),card_univ,hn] at v
  have pos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨a⟩
  by_contra bad
  have := Nat.mul_le_mul_right r (show m ≤ A.card by omega)
  omega

theorem rigid (hr : 0 < r) (hm : 3 ≤ m) (room : m*r ≤ Fintype.card α)
    (hu : F ⊆ layer α r) (hf : MatchingBound F (m-1))
    (tight : (Fintype.card α).choose r = m * ((Fintype.card α).choose r - F.card)) :
    Fintype.card α = m*r ∧ ∃ a, F = clique r a := by
  have fit := (Nat.mul_le_mul_right r (show 1 ≤ m by omega)).trans room
  have pos := Nat.choose_pos (show r ≤ Fintype.card α by omega)
  have c : (layer α r).card = (Fintype.card α).choose r := by simp [layer]
  have non : 0 < F.card := by
    by_contra h
    rw [show F.card = 0 by omega,Nat.sub_zero] at tight
    have := Nat.mul_le_mul_right ((Fintype.card α).choose r) hm
    omega
  have small : F.card < (layer α r).card := by
    by_contra h
    rw [Nat.sub_eq_zero_of_le (show (Fintype.card α).choose r ≤ F.card by omega),
      Nat.mul_zero] at tight
    omega
  obtain ⟨X,hx⟩ := sdiff_nonempty_of_card_lt_card small
  obtain ⟨Y,hy⟩ := card_pos.mp non
  obtain ⟨A,a,b,ne,aa,ba,ca,ma,mb⟩ := crossing
    (mem_powersetCard.mp (mem_sdiff.mp hx).1).2 (mem_powersetCard.mp (hu hy)).2
    (mem_sdiff.mp hx).2 hy
  have sub := spread hr hm room hu hf tight ne ca aa ba ma mb
  have hn : Fintype.card α = m*r := by
    by_contra h
    obtain ⟨B,hb,cb,sb,_⟩ := extend hr (A := ∅) (by simp [Block]) (univ.erase a)
      (by simp) m (by rw [card_erase_of_mem (mem_univ _),card_univ]; omega)
    have v := hf B (fun e he => sub (mem_powersetCard.mpr ⟨sb e he,hb.1 e he⟩)) hb.2
    omega
  refine ⟨hn,a,(eq_of_subset_of_card_le sub ?_).symm⟩
  rw [clique_card,hn]
  rw [hn] at tight
  have eq := Nat.eq_of_mul_eq_mul_left (show 0 < m by omega)
    (tight.symm.trans (ratio hr (by omega)))
  have := card_le_card hu
  rw [c,hn] at this
  omega

/-- Arbitrary forbidden matching size, with all equality cases at the partition threshold. -/
theorem diagonal (hr : 0 < r) (hm : 3 ≤ m) (hn : Fintype.card α = m*r)
    (hu : F ⊆ layer α r) (hf : MatchingBound F (m-1)) :
    F.card ≤ (m*r-1).choose r ∧
    (F.card = (m*r-1).choose r ↔ ∃ a, F = clique r a) := by
  have v := partition_bound hr (by omega) hn.ge hu hf
  rw [hn] at v
  have h := ratio hr (show 1 ≤ m by omega)
  have q := Nat.le_of_mul_le_mul_left (h.symm.le.trans v) (show 0 < m by omega)
  have u := card_le_card hu
  rw [layer,card_powersetCard,card_univ,hn] at u
  refine ⟨by omega,?_⟩
  constructor
  · intro eq
    exact (rigid hr hm hn.ge hu hf (by rw [hn,eq]; exact h)).2
  · rintro ⟨a,rfl⟩
    rw [clique_card,hn]

theorem strict_above (hr : 0 < r) (hm : 3 ≤ m) (hn : m*r < Fintype.card α)
    (hu : F ⊆ layer α r) (hf : MatchingBound F (m-1)) :
    (Fintype.card α).choose r < m * ((Fintype.card α).choose r - F.card) :=
  lt_of_le_of_ne (partition_bound hr (by omega) hn.le hu hf)
    (fun e => hn.ne (rigid hr hm hn.le hu hf e).1.symm)

theorem maximum (α : Type*) [Fintype α] [DecidableEq α] {m r : ℕ}
    (hr : 0 < r) (hm : 3 ≤ m) (hn : Fintype.card α = m*r) :
    IsGreatest {q : ℕ | ∃ F : Finset (Finset α), F ⊆ layer α r ∧
      MatchingBound F (m-1) ∧ F.card = q} ((m*r-1).choose r) := by
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card α by
    rw [hn]; exact Nat.mul_pos (by omega) hr)
  have h := clique_admissible a hn
  refine ⟨⟨_,h.1,h.2,by rw [clique_card,hn]⟩,?_⟩
  rintro _ ⟨F,hu,hf,rfl⟩
  exact (diagonal hr hm hn hu hf).1

end PartitionEMC

#print axioms PartitionEMC.partition_bound
#print axioms PartitionEMC.rigid
#print axioms PartitionEMC.diagonal
#print axioms PartitionEMC.maximum
#print axioms PartitionEMC.strict_above
