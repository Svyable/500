import Moving

/-! Compatibility of residual intersecting families under matching exchanges. -/
open Finset Rainbow MovingEMC FarEMC
namespace ResidueEMC
variable {α : Type*} [DecidableEq α] {S e f g : Finset α}
  {F M A : Finset (Finset α)} {r s : ℕ}

def free (F A : Finset (Finset α)) :=
  F.filter fun e => ∀ f ∈ A, Disjoint e f

theorem intersect (lim : MatchingBound F s) (p : Packing F A) (a : A.card+1 = s)
    (h : e ∈ free F A) (k : f ∈ free F A) (he : e.Nonempty) (hf : f.Nonempty) :
    ¬ Disjoint e f := by
  intro d
  obtain ⟨b,c⟩ := extend p (mem_filter.mp h).1 he (mem_filter.mp h).2
  obtain ⟨v,w⟩ := extend b (mem_filter.mp k).1 hf (by
    intro y hy
    rcases mem_insert.mp hy with rfl|l
    · exact d.symm
    exact (mem_filter.mp k).2 _ l)
  have := lim _ v.1 v.2
  omega

/-- The residual can avoid each small forbidden set missing its centre. -/
def Flexible (F A : Finset (Finset α)) (r : ℕ) (x : α) : Prop :=
  ∀ Z : Finset α, Z.card ≤ r → x ∉ Z → ∃ e ∈ free F A, Disjoint e Z

private theorem exposed (p : Packing F M) (h : f ∈ M) :
    f ∈ free F (M.erase f) :=
  mem_filter.mpr ⟨p.1 h,fun g hg => p.2 f h g (mem_of_mem_erase hg) (mem_erase.mp hg).1.symm⟩

private theorem remove (p : Packing F M) (f) : Packing F (M.erase f) :=
  ⟨(erase_subset _ _).trans p.1,fun _ a _ b =>
    p.2 _ (mem_of_mem_erase a) _ (mem_of_mem_erase b)⟩

variable {x : α}

theorem centre (u : F ⊆ S.powersetCard r) (hr : 0 < r)
    (lim : MatchingBound F s) (p : Packing F A) (a : A.card+1 = s)
    (flex : Flexible F A r x) (h : e ∈ free F A) : x ∈ e := by
  have size (y) (hy : y ∈ free F A) := (mem_powersetCard.mp (u (mem_filter.mp hy).1)).2
  by_contra bad
  obtain ⟨z,hz,d⟩ := flex e (size e h).le bad
  exact intersect lim p a hz h (card_pos.mp (by rw [size z hz]; exact hr))
    (card_pos.mp (by rw [size e h]; exact hr)) d

/-- A centre cannot move when one reserved edge changes. A witness
avoids the proposed new centre and every newly reserved point. -/
theorem transport {B : Finset (Finset α)} {y : α}
    (u : F ⊆ S.powersetCard r) (hr : 0 < r) (lim : MatchingBound F s)
    (pb : Packing F B) (cb : B.card+1 = s)
    (old : Flexible F A r x) (new : Flexible F B r y)
    (fg : f ∈ A) (shared : ∃ z ∈ f, z ∈ g) (cg : g.card = r)
    (step : B ⊆ insert g A) (xf : x ∉ g) : x = y := by
  by_contra n
  obtain ⟨z,hz,kz⟩ := shared
  obtain ⟨T,hT,d⟩ := old (insert y (g.erase z))
    (by have := card_insert_le y (g.erase z); rw [card_erase_of_mem kz] at this; omega)
    (fun a => xf (mem_of_mem_erase ((mem_insert.mp a).resolve_left n)))
  have m : T ∈ free F B := by
    obtain ⟨l,b⟩ := mem_filter.mp hT
    refine mem_filter.mpr ⟨l,?_⟩
    intro h hh
    rcases mem_insert.mp (step hh) with rfl|a
    · apply disjoint_left.mpr
      intro w hw kw
      by_cases eq : w = z
      · exact disjoint_left.mp (b f fg) hw (eq.symm ▸ hz)
      exact disjoint_left.mp d hw (mem_insert_of_mem (mem_erase.mpr ⟨eq,kw⟩))
    exact b h a
  exact disjoint_left.mp d (centre u hr lim pb cb new m) (mem_insert_self _ _)

/-- Only reservations extendible to a full matching are tested. -/
def Local (F : Finset (Finset α)) (r s : ℕ) : Prop :=
  ∀ M, Packing F M → M.card = s → ∀ f ∈ M, ∃ x, Flexible F (M.erase f) r x

private def safe (F : Finset (Finset α)) (r : ℕ) (e : Finset α)
    (M : Finset (Finset α)) :=
  ∀ f ∈ M, ∃ x, Flexible F (M.erase f) r x ∧ x ∉ e

private theorem trap (u : F ⊆ S.powersetCard r) (hr : 0 < r)
    (lim : MatchingBound F s) (loc : Local F r s) (he : e ∈ F)
    (p : Packing F M) (sz : M.card = s) (avoid : safe F r e M) : False := by
  classical
  let R := F.powerset.filter fun L => Packing F L ∧ L.card = s ∧ safe F r e L
  let cost := fun L : Finset (Finset α) => (L.filter fun t => ¬ Disjoint t e).card
  obtain ⟨L,hL,minimal⟩ := exists_min_image R cost
    ⟨M,mem_filter.mpr ⟨mem_powerset.mpr p.1,p,sz,avoid⟩⟩
  obtain ⟨_,q,c,b⟩ := mem_filter.mp hL
  have non (t) (ht : t ∈ F) : t.Nonempty :=
    card_pos.mp (by rw [(mem_powersetCard.mp (u ht)).2]; exact hr)
  have hit : ∃ f ∈ L, ¬ Disjoint f e := by
    by_contra h
    obtain ⟨a,d⟩ := extend q he (non e he)
      (fun f hf => (of_not_not (fun n => h ⟨f,hf,n⟩)).symm)
    have := lim _ a.1 a.2
    omega
  obtain ⟨f,hf,hitf⟩ := hit
  obtain ⟨x,hx,xe⟩ := b f hf
  obtain ⟨g,hg,d⟩ := hx e (mem_powersetCard.mp (u he)).2.le xe
  have cf : (L.erase f).card+1 = s := (card_erase_add_one hf).trans c
  have xg := centre u hr lim (remove q f) cf hx hg
  have xf := centre u hr lim (remove q f) cf hx (exposed q hf)
  let K := insert g (L.erase f)
  obtain ⟨pk,ck⟩ := extend (remove q f) (mem_filter.mp hg).1
    (non g (mem_filter.mp hg).1) (mem_filter.mp hg).2
  have ks : K.card = s := ck.trans cf
  have fresh : g ∉ L.erase f := by
    intro h
    exact (non g (mem_filter.mp hg).1).ne_empty
      (disjoint_self.mp ((mem_filter.mp hg).2 g h))
  have keep : safe F r e K := by
    intro t ht
    rcases mem_insert.mp ht with rfl|l
    · unfold K
      rw [erase_insert fresh]
      exact ⟨_,hx,xe⟩
    have tl := mem_of_mem_erase l
    obtain ⟨a,ha,ae⟩ := b t tl
    have at' := centre u hr lim (remove q t) ((card_erase_add_one tl).trans c)
      ha (exposed q tl)
    have tk : t ∈ K := mem_insert_of_mem l
    obtain ⟨y,hy⟩ := loc K pk ks t tk
    have eq : a = y := by
      apply transport (f := f) (g := g) u hr lim (remove pk t)
        ((card_erase_add_one tk).trans ks) ha hy
        (mem_erase.mpr ⟨(mem_erase.mp l).1.symm,hf⟩) ⟨x,xf,xg⟩
        (mem_powersetCard.mp (u (mem_filter.mp hg).1)).2
      · intro z hz
        obtain ⟨n,m⟩ := mem_erase.mp hz
        rcases mem_insert.mp m with h|h
        · exact mem_insert.mpr (.inl h)
        exact mem_insert_of_mem (mem_erase.mpr ⟨n,mem_of_mem_erase h⟩)
      exact disjoint_right.mp ((mem_filter.mp hg).2 t l) at'
    exact ⟨y,hy,eq ▸ ae⟩
  have bad := minimal K (mem_filter.mpr ⟨mem_powerset.mpr pk.1,pk,ks,keep⟩)
  apply Nat.not_lt_of_ge bad
  apply card_lt_card
  constructor
  · intro z hz
    obtain ⟨m,n⟩ := mem_filter.mp hz
    rcases mem_insert.mp m with rfl|a
    · exact False.elim (n d)
    exact mem_filter.mpr ⟨mem_of_mem_erase a,n⟩
  intro h
  have t := (mem_filter.mp (h (mem_filter.mpr ⟨hf,hitf⟩))).1
  rcases mem_insert.mp t with rfl|a
  · exact hitf d
  exact (mem_erase.mp a).1 rfl

/-- The centres from any one full matching cover the entire family. -/
theorem global_cover (u : F ⊆ S.powersetCard r) (hr : 0 < r)
    (lim : MatchingBound F s) (loc : Local F r s)
    (p : Packing F M) (sz : M.card = s) :
    ∃ C ⊆ S, C.card = s ∧ F ⊆ star S C r := by
  classical
  by_cases v : Nonempty α
  · let : Nonempty α := v
    choose! c h using loc M p sz
    have mem (f) (hf : f ∈ M) : c f ∈ f :=
      centre u hr lim (remove p f) ((card_erase_add_one hf).trans sz) (h f hf) (exposed p hf)
    have inj : Set.InjOn c ↑M := by
      intro f hf g hg eq
      by_contra n
      exact disjoint_left.mp (p.2 f hf g hg n) (mem f hf) (eq.symm ▸ mem g hg)
    refine ⟨M.image c,?_,(card_image_of_injOn inj).trans sz,?_⟩
    · intro x hx
      obtain ⟨f,hf,rfl⟩ := mem_image.mp hx
      exact (mem_powersetCard.mp (u (p.1 hf))).1 (mem f hf)
    intro e he
    refine mem_sdiff.mpr ⟨u he,fun bad => trap u hr lim loc he p sz ?_⟩
    exact fun f hf => ⟨c f,h f hf,fun m =>
      (mem_sdiff.mp ((mem_powersetCard.mp bad).1 m)).2 (mem_image_of_mem c hf)⟩
  have z : F = ∅ := eq_empty_of_forall_notMem (by
    intro f hf
    obtain ⟨x,_⟩ := card_pos.mp (show 0 < f.card by rw [(mem_powersetCard.mp (u hf)).2]; omega)
    exact v ⟨x⟩)
  have := card_le_card p.1
  rw [z,card_empty] at this
  exact ⟨∅,empty_subset _,by rw [card_empty]; omega,by rw [z]; exact empty_subset _⟩

private theorem ground (u : F ⊆ S.powersetCard r) (p : Packing F A) :
    (S \ A.biUnion id).card = S.card-A.card*r := by
  have sub : A.biUnion id ⊆ S := by
    intro z hz
    obtain ⟨f,hf,h⟩ := mem_biUnion.mp hz
    exact (mem_powersetCard.mp (u (p.1 hf))).1 h
  have dis : (↑A : Set _).PairwiseDisjoint id := fun i hi j hj n => p.2 i hi j hj n
  rw [card_sdiff_of_subset sub,card_biUnion dis,
    sum_congr rfl (show ∀ f ∈ A, (id f).card = r from
      fun f hf => (mem_powersetCard.mp (u (p.1 hf))).2),sum_const,nsmul_eq_mul,Nat.cast_id]

/-- A blocked repair omits a complete layer in the link at x. -/
theorem deficit (u : F ⊆ S.powersetCard r) (p : Packing F A)
    (bad : ¬ Flexible F A r x) (hx : x ∈ S \ A.biUnion id) :
    ((free F A).filter (fun e => x ∈ e)).card +
      (S.card-A.card*r-1-r).choose (r-1) ≤ (S.card-A.card*r-1).choose (r-1) := by
  unfold Flexible at bad
  push Not at bad
  obtain ⟨Z,z,n,blocked⟩ := bad
  let V := (S \ A.biUnion id).erase x
  let L := (free F A).filter fun e => x ∈ e
  have vc : V.card = S.card-A.card*r-1 := by
    unfold V
    rw [card_erase_of_mem hx,ground u p]
  have inj : Set.InjOn (fun e : Finset α => e.erase x) ↑L := by
    intro e he f hf eq
    change e.erase x = f.erase x at eq
    rw [← insert_erase (mem_filter.mp he).2,eq,insert_erase (mem_filter.mp hf).2]
  have sub : L.image (fun e => e.erase x) ⊆ V.powersetCard (r-1) := by
    intro T ht
    obtain ⟨e,he,rfl⟩ := mem_image.mp ht
    obtain ⟨q,m⟩ := mem_filter.mp he
    obtain ⟨a,b⟩ := mem_filter.mp q
    obtain ⟨l,k⟩ := mem_powersetCard.mp (u a)
    refine mem_powersetCard.mpr ⟨?_,by rw [card_erase_of_mem m,k]⟩
    intro y hy
    obtain ⟨j,g⟩ := mem_erase.mp hy
    refine mem_erase.mpr ⟨j,mem_sdiff.mpr ⟨l g,?_⟩⟩
    intro t
    obtain ⟨f,hf,yf⟩ := mem_biUnion.mp t
    exact disjoint_left.mp (b f hf) g yf
  have d : Disjoint (L.image (fun e => e.erase x)) ((V \ Z).powersetCard (r-1)) := by
    apply disjoint_left.mpr
    intro T ht ku
    obtain ⟨e,he,rfl⟩ := mem_image.mp ht
    apply blocked e (mem_filter.mp he).1
    apply disjoint_left.mpr
    intro y hy yz
    have j : y ≠ x := fun a => n (a ▸ yz)
    exact (mem_sdiff.mp ((mem_powersetCard.mp ku).1 (mem_erase.mpr ⟨j,hy⟩))).2 yz
  have l := card_le_card (union_subset sub (show (V \ Z).powersetCard (r-1) ⊆
      V.powersetCard (r-1) by
    intro T h
    obtain ⟨a,b⟩ := mem_powersetCard.mp h
    exact mem_powersetCard.mpr ⟨a.trans sdiff_subset,b⟩))
  rw [card_union_of_disjoint d,card_image_of_injOn inj,card_powersetCard,
    card_powersetCard,vc] at l
  apply le_trans _ l
  apply Nat.add_le_add_left
  have := card_sdiff_add_card_inter V Z
  have := card_le_card (inter_subset_right : V ∩ Z ⊆ Z)
  exact Nat.choose_le_choose _ (by omega)

private theorem star_flex {C : Finset α} (u : F ⊆ S.powersetCard r) (hr : 0 < r)
    (hn : (s+1)*r ≤ S.card) (eq : F = star S C r) :
    Local F r s := by
  intro M p sz f hf
  let A := M.erase f
  let W := S \ A.biUnion id
  have a : A.card+1 = s := (card_erase_add_one hf).trans sz
  have room : r+r ≤ W.card := by
    have v : W.card = S.card-A.card*r := ground u (remove p f)
    rw [← a,Nat.add_mul,Nat.add_mul,one_mul] at hn
    omega
  obtain ⟨fs,cf⟩ := mem_powersetCard.mp (u (p.1 hf))
  have hit : ∃ x ∈ f, x ∈ C := by
    have m := p.1 hf
    rw [eq] at m
    by_contra bad
    exact (mem_sdiff.mp m).2 (mem_powersetCard.mpr ⟨fun y hy =>
      mem_sdiff.mpr ⟨fs hy,fun z => bad ⟨y,hy,z⟩⟩,cf⟩)
  obtain ⟨x,hx,xc⟩ := hit
  have xw : x ∈ W := by
    refine mem_sdiff.mpr ⟨fs hx,?_⟩
    intro h
    obtain ⟨g,hg,k⟩ := mem_biUnion.mp h
    exact disjoint_left.mp ((mem_filter.mp (exposed p hf)).2 g hg) hx k
  refine ⟨x,?_⟩
  intro Z z n
  have enough : r-1 ≤ ((W.erase x) \ Z).card := by
    have v := card_sdiff_add_card_inter (W.erase x) Z
    have := card_le_card (inter_subset_right : W.erase x ∩ Z ⊆ Z)
    rw [card_erase_of_mem xw] at v
    omega
  obtain ⟨T,t,c⟩ := exists_subset_card_eq enough
  have l : insert x T ⊆ W := insert_subset xw (t.trans (sdiff_subset.trans (erase_subset _ _)))
  have m : insert x T ∈ F := by
    rw [eq]
    refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨l.trans sdiff_subset,?_⟩,fun h =>
      (mem_sdiff.mp ((mem_powersetCard.mp h).1 (mem_insert_self _ _))).2 xc⟩
    rw [card_insert_of_notMem (show x ∉ T from fun h =>
      (mem_erase.mp (mem_sdiff.mp (t h)).1).1 rfl),c]
    omega
  refine ⟨insert x T,mem_filter.mpr ⟨m,?_⟩,disjoint_insert_left.mpr
    ⟨n,disjoint_left.mpr fun _ h => (mem_sdiff.mp (t h)).2⟩⟩
  intro g hg
  exact disjoint_left.mpr fun _ h k => (mem_sdiff.mp (l h)).2 (mem_biUnion.mpr ⟨g,hg,k⟩)

/-- For saturated families the local repair test exactly recognizes the
full star. The test ranges over extendible reservations only. -/
theorem recognition (u : F ⊆ S.powersetCard r) (hr : 0 < r)
    (hn : (s+1)*r ≤ S.card) (lim : MatchingBound F s)
    (sat : Saturated S F r s) :
    Local F r s ↔ ∃ C ⊆ S, C.card = s ∧ F = star S C r := by
  constructor
  · intro h
    obtain ⟨B,b,l,v,_⟩ := PartitionEMC.extend hr (A := ∅)
      (by simp [PartitionEMC.Block]) S (by simp) (s+1) hn
    have miss : ¬ B ⊆ F := by
      intro sub
      have := lim B sub b.2
      omega
    obtain ⟨e,he,ne⟩ := not_subset.mp miss
    obtain ⟨M,p,sz,_⟩ := sat e (mem_powersetCard.mpr ⟨v e he,b.1 e he⟩) ne
    obtain ⟨C,c,k,sub⟩ := global_cover u hr lim h p sz
    refine ⟨C,c,k,Subset.antisymm sub ?_⟩
    intro f hf
    by_contra bad
    obtain ⟨A,q,a,d⟩ := sat f (mem_sdiff.mp hf).1 bad
    obtain ⟨m,t⟩ := extend (F := star S C r) (M := A) ⟨q.1.trans sub,q.2⟩ hf
      (card_pos.mp (by rw [(mem_powersetCard.mp (mem_sdiff.mp hf).1).2]; exact hr)) d
    have := admissible S C r _ m.1 m.2
    omega
  rintro ⟨C,_,_,eq⟩
  exact star_flex u hr hn eq

/-- Every non-star saturated family admits a single reservation with
simultaneous degree loss at *every* available point. -/
theorem obstruction (u : F ⊆ S.powersetCard r) (hr : 0 < r)
    (hn : (s+1)*r ≤ S.card) (lim : MatchingBound F s)
    (sat : Saturated S F r s) (bad : ¬ ∃ C ⊆ S, C.card = s ∧ F = star S C r) :
    ∃ A, Packing F A ∧ A.card+1 = s ∧ (free F A).Nonempty ∧
      ∀ x ∈ S \ A.biUnion id, ((free F A).filter (fun e => x ∈ e)).card +
        (S.card-A.card*r-1-r).choose (r-1) ≤ (S.card-A.card*r-1).choose (r-1) := by
  have h := mt (recognition u hr hn lim sat).mp bad
  unfold Local at h
  push Not at h
  obtain ⟨M,p,sz,f,hf,b⟩ := h
  exact ⟨M.erase f,remove p f,(card_erase_add_one hf).trans sz,⟨f,exposed p hf⟩,
    fun x hx => deficit u (remove p f) (b x) hx⟩

end ResidueEMC
#print axioms ResidueEMC.intersect
#print axioms ResidueEMC.centre
#print axioms ResidueEMC.transport
#print axioms ResidueEMC.global_cover
#print axioms ResidueEMC.deficit
#print axioms ResidueEMC.recognition
#print axioms ResidueEMC.obstruction
