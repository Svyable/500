import Palette
open Finset Rainbow MovingEMC ResidueEMC FarEMC
namespace CoupleEMC
variable {α : Type*} [DecidableEq α] {F M K : Finset (Finset α)}
  {S e f g h : Finset α} {r s : ℕ} {x y : α}

def Complete (F M : Finset (Finset α)) (r : ℕ) (h : Finset α) :=
  ∃ V, Disjoint V (M.biUnion id) ∧ V.card = r-1 ∧ (h ∪ V).powersetCard r ⊆ F

def Good (F M : Finset (Finset α)) (r : ℕ) (h : Finset α) :=
  ∃ x, Flexible F (M.erase h) r x

/-- Only matchings that lose fewer than r original blocks are tested. -/
def Canonical (F L : Finset (Finset α)) (r s : ℕ) :=
  ∀ M, Packing F M → M.card = s → (L \ M).card < r → ∀ h ∈ M, Good F M r h ∨ Complete F M r h

private theorem memU (a : h ∈ M) : h ⊆ M.biUnion id :=
  fun _ hx => mem_biUnion.mpr ⟨h,a,hx⟩

private theorem swap (u : F ⊆ S.powersetCard r) (p : Packing F M)
    (hh : h ∈ M) (hx : x ∈ h) {V : Finset α}
    (v : Disjoint V (M.biUnion id)) (t : (h ∪ V).powersetCard r ⊆ F) (hy : y ∈ V) :
    insert y (h.erase x) ∈ free F (M.erase h) := by
  have out := disjoint_left.mp v hy
  refine mem_filter.mpr ⟨t (mem_powersetCard.mpr ⟨insert_subset (mem_union_right _ hy)
    ((erase_subset _ _).trans subset_union_left),?_⟩),?_⟩
  · rw [card_insert_of_notMem (show y ∉ h.erase x from fun l => out
      (memU hh (mem_of_mem_erase l))),card_erase_add_one hx,(mem_powersetCard.mp (u (p.1 hh))).2]
  intro b hb
  exact disjoint_insert_left.mpr ⟨fun m => out (memU (mem_of_mem_erase hb) m),
    ((mem_filter.mp (exposed p hh)).2 b hb).mono_left (erase_subset _ _)⟩

private theorem pin (u : F ⊆ S.powersetCard r) (hr : 3 ≤ r) (lim : MatchingBound F s)
    (p : Packing F M) (m : M.card = s) (hh : h ∈ M)
    (a : Flexible F (M.erase h) r x) : x ∈ h :=
  centre u (by omega) lim (remove p h) ((card_erase_add_one hh).trans m) a (exposed p hh)

private theorem cross
    (kg : K = insert g (M.erase f)) {T : Finset α}
    (a : T ∈ free F (K.erase h)) (d : Disjoint T f) :
    T ∈ free F (M.erase h) := by
  refine mem_filter.mpr ⟨(mem_filter.mp a).1,?_⟩
  intro b hb
  by_cases z : b = f
  · exact z.symm ▸ d
  exact (mem_filter.mp a).2 b (mem_erase.mpr ⟨(mem_erase.mp hb).1,
    kg.symm ▸ mem_insert_of_mem (mem_erase.mpr ⟨z,mem_of_mem_erase hb⟩)⟩)

private theorem conflict (u : F ⊆ S.powersetCard r) (hr : 3 ≤ r)
    (lim : MatchingBound F s) (p : Packing F M) (m : M.card = s)
    (hf : f ∈ M) (hh : h ∈ M.erase f)
    (a : Flexible F (M.erase h) r x) (b : Flexible F (M.erase f) r y)
    {z : α} (zf : z ∈ f) (zy : z ≠ y) (edge : insert z (h.erase x) ∈ F) : False := by
  have hl := mem_of_mem_erase hh
  have fh := p.2 h hl f hf (mem_erase.mp hh).1
  have xh := pin u hr lim p m hl a
  have yf := pin u hr lim p m hf b
  have cf := (card_erase_add_one hf).trans m
  have ch := (card_erase_add_one hl).trans m
  have fh' : f ∈ M.erase h := mem_erase.mpr ⟨(mem_erase.mp hh).1.symm,hf⟩
  obtain ⟨H,Hm,Hd⟩ := a (h.erase x) (by
    rw [card_erase_of_mem xh,(mem_powersetCard.mp (u (p.1 hl))).2]; omega) (notMem_erase _ _)
  have xH := centre u (by omega) lim (remove p h) ch a Hm
  obtain ⟨l,Hoff⟩ := mem_filter.mp Hm
  obtain ⟨B,Bm,Bd⟩ := b (insert z (H.erase x)) (by
    have := card_insert_le z (H.erase x)
    rw [card_erase_of_mem xH,(mem_powersetCard.mp (u l)).2] at this
    omega) (fun k => disjoint_right.mp (Hoff f fh') yf
      (mem_of_mem_erase ((mem_insert.mp k).resolve_left zy.symm)))
  obtain ⟨j,Boff⟩ := mem_filter.mp Bm
  have non (t) (ht : t ∈ F) : t.Nonempty :=
    card_pos.mp (by rw [(mem_powersetCard.mp (u ht)).2]; omega)
  obtain ⟨q,c⟩ := extend (remove (remove p f) h) l (non _ l)
    (fun _ k => Hoff _ (mem_erase.mpr ⟨(mem_erase.mp k).1,mem_of_mem_erase (mem_of_mem_erase k)⟩))
  have BH : Disjoint B H := by
    apply disjoint_right.mpr
    intro w hw t
    by_cases n : w = x
    · exact disjoint_left.mp (Boff h hh) t (n.symm ▸ xh)
    exact disjoint_left.mp Bd t (mem_insert_of_mem (mem_erase.mpr ⟨n,hw⟩))
  obtain ⟨q',c'⟩ := extend q j (non _ j) (by
    intro t ht
    rcases mem_insert.mp ht with rfl|k
    · exact BH
    exact Boff _ (mem_of_mem_erase k))
  obtain ⟨w,k⟩ := extend q' edge (non _ edge) (by
    intro t ht
    rcases mem_insert.mp ht with rfl|k
    · exact disjoint_insert_left.mpr ⟨(disjoint_insert_right.mp Bd).1,
        (Boff h hh).symm.mono_left (erase_subset _ _)⟩
    rcases mem_insert.mp k with rfl|v
    · exact disjoint_insert_left.mpr ⟨disjoint_right.mp (Hoff f fh') zf,Hd.symm⟩
    obtain ⟨n,o⟩ := mem_erase.mp v
    exact disjoint_insert_left.mpr ⟨disjoint_left.mp ((mem_filter.mp (exposed p hf)).2 t o) zf,
      (p.2 h hl t (mem_of_mem_erase o) n.symm).mono_left (erase_subset _ _)⟩)
  have := lim _ w.1 w.2
  have := card_erase_add_one hh
  omega

private theorem spare {V D : Finset α} (v : V.card = r-1) (hr : 3 ≤ r)
    (small : (V ∩ D).card ≤ 1) : ∃ z ∈ V, z ∉ D := by
  by_contra bad
  have l : V ⊆ D := fun z hz => of_not_not fun a => bad ⟨z,hz,a⟩
  rw [inter_eq_left.mpr l] at small
  omega

private theorem stable (u : F ⊆ S.powersetCard r) (hr : 3 ≤ r) (lim : MatchingBound F s)
    (can : ∀ h ∈ K, Good F K r h ∨ Complete F K r h) (p : Packing F M) (m : M.card = s)
    (hf : f ∈ M) (hh : h ∈ M.erase f)
    (kg : K = insert g (M.erase f)) (q : Packing F K) (k : K.card = s)
    (move : (∃ y, Flexible F (M.erase f) r y ∧ y ∈ g) ∨
      ((f \ g).card ≤ 1 ∧ (g \ f).card ≤ 1))
    (a : Flexible F (M.erase h) r x) : Flexible F (K.erase h) r x := by
  have hl := mem_of_mem_erase hh
  have xh := pin u hr lim p m hl a
  have hk : h ∈ K := kg.symm ▸ mem_insert_of_mem hh
  have gk : g ∈ K := kg.symm ▸ mem_insert_self _ _
  have fg : f ∈ M.erase h := mem_erase.mpr ⟨(mem_erase.mp hh).1.symm,hf⟩
  have gh : g ≠ h := by
    intro n
    have l := congrArg Finset.card kg
    rw [n,insert_eq_of_mem hh,card_erase_of_mem hf] at l
    have := card_pos.mpr ⟨f,hf⟩
    omega
  rcases can h hk with ⟨y,b⟩|⟨V,d,c,t⟩
  · have shared : ∃ z ∈ f, z ∈ g := by
      rcases move with ⟨z,j,l⟩|j
      · exact ⟨z,pin u hr lim p m hf j,l⟩
      have := card_sdiff_add_card_inter f g
      have := (mem_powersetCard.mp (u (p.1 hf))).2
      obtain ⟨z,zs⟩ := card_pos.mp (show 0 < (f ∩ g).card by omega)
      exact ⟨z,mem_inter.mp zs⟩
    have eq : x = y := by
      apply transport (f := f) (g := g) u (by omega) lim (remove q h)
        ((card_erase_add_one hk).trans k) a b fg shared
        (mem_powersetCard.mp (u (q.1 gk))).2
      · intro z hz
        obtain ⟨n,l⟩ := mem_erase.mp hz
        rw [kg] at l
        rcases mem_insert.mp l with j|j
        · exact mem_insert.mpr (.inl j)
        exact mem_insert_of_mem (mem_erase.mpr ⟨n,mem_of_mem_erase j⟩)
      exact disjoint_right.mp (q.2 g gk h hk gh) xh
    exact eq.symm ▸ b
  exfalso
  have zf (z) (hz : z ∈ V) : z ∈ f := by
    by_contra bad
    have l := swap u q hk xh d t hz
    have j := cross kg l (disjoint_insert_left.mpr ⟨bad,
      (p.2 h hl f hf (mem_erase.mp hh).1).mono_left (erase_subset _ _)⟩)
    have w := centre u (by omega) lim (remove p h) ((card_erase_add_one hl).trans m) a j
    exact disjoint_left.mp d hz (memU hk
      (((mem_insert.mp w).resolve_right (notMem_erase _ _)) ▸ xh))
  have zg (z) (hz : z ∈ V) : z ∉ g := fun l => disjoint_left.mp d hz (memU gk l)
  rcases move with ⟨y,j,l⟩|b
  · obtain ⟨z,hz⟩ := card_pos.mp (show 0 < V.card by omega)
    exact conflict u hr lim p m hf hh a j (zf z hz) (fun eq => zg z hz (eq.symm ▸ l))
      (mem_filter.mp (swap u q hk xh d t hz)).1
  have := card_le_card (show V ⊆ f \ g from fun z hz => mem_sdiff.mpr ⟨zf z hz,zg z hz⟩)
  omega

private theorem stillClique (u : F ⊆ S.powersetCard r) (hr : 3 ≤ r)
    (lim : MatchingBound F s) (p : Packing F M) (hf : f ∈ M) (hh : h ∈ M.erase f)
    (kg : K = insert g (M.erase f)) (q : Packing F K) (k : K.card = s)
    (sm : (g \ f).card ≤ 1) (a : Complete F M r h) : ¬ Good F K r h := by
  rintro ⟨x,b⟩
  obtain ⟨V,d,c,t⟩ := a
  have hk : h ∈ K := kg.symm ▸ mem_insert_of_mem hh
  have xh := pin u hr lim q k hk b
  obtain ⟨z,hz,zg⟩ := spare (D := g) c hr ((card_le_card
    (show V ∩ g ⊆ g \ f from fun _ l => mem_sdiff.mpr ⟨(mem_inter.mp l).2,
      disjoint_left.mp (d.mono_right (memU hf)) (mem_inter.mp l).1⟩)).trans sm)
  have l := swap u p (mem_of_mem_erase hh) xh d t hz
  have gk : g ∈ K := kg.symm ▸ mem_insert_self _ _
  have gh : g ≠ h := by
    intro n
    have e := congrArg Finset.card kg
    rw [n,insert_eq_of_mem hh,card_erase_of_mem hf] at e
    have := card_le_card (erase_subset f M)
    have := card_pos.mpr ⟨f,hf⟩
    have := lim M p.1 p.2
    omega
  have w := cross (M := K) (K := M) (g := f) (f := g)
    (by rw [kg,erase_insert (show g ∉ M.erase f by
          intro y
          have e := congrArg Finset.card kg
          rw [insert_eq_of_mem y,card_erase_of_mem hf] at e
          have := lim M p.1 p.2
          have := card_pos.mpr ⟨f,hf⟩
          omega),insert_erase hf]) l
    (disjoint_insert_left.mpr ⟨zg,(q.2 h hk g gk gh.symm).mono_left (erase_subset _ _)⟩)
  have j := centre u (by omega) lim (remove q h) ((card_erase_add_one hk).trans k) b w
  exact disjoint_left.mp d hz (memU (mem_of_mem_erase hh)
    (((mem_insert.mp j).resolve_right (notMem_erase _ _)) ▸ xh))

private def Clear (F M : Finset (Finset α)) (r : ℕ) (e : Finset α) :=
  ∀ h ∈ M, ¬ Disjoint h e → Good F M r h → ∃ x, Flexible F (M.erase h) r x ∧ x ∉ e

/-- If an edge misses the marked centres, it misses their entire blocks. -/
theorem isolation (u : F ⊆ S.powersetCard r) (hr : 3 ≤ r) (lim : MatchingBound F s)
    (can : Canonical F M r s) (p : Packing F M) (m : M.card = s) (he : e ∈ F)
    (safe : ∀ h ∈ M, ¬ Disjoint h e → Good F M r h →
      ∃ x, Flexible F (M.erase h) r x ∧ x ∉ e) :
    ∀ h ∈ M, Good F M r h → Disjoint h e := by
  classical
  intro h hh good
  by_contra hit
  let cost := fun A : Finset (Finset α) => (e ∩ A.biUnion id).card
  have ce := (mem_powersetCard.mp (u he)).2
  have initial : (M \ M).card + cost M ≤ r := by
    rw [sdiff_self]
    change (∅ : Finset (Finset α)).card + cost M ≤ r
    rw [card_empty,zero_add]
    exact (card_le_card inter_subset_left).trans_eq ce
  let R := F.powerset.filter fun A => Packing F A ∧ A.card = s ∧ (M \ A).card + cost A ≤ r ∧ Clear F A r e ∧
    ∃ b ∈ A, Good F A r b ∧ ¬ Disjoint b e
  obtain ⟨L,hL,minimal⟩ := exists_min_image R cost
    ⟨M,mem_filter.mpr ⟨mem_powerset.mpr p.1,p,m,initial,safe,h,hh,good,hit⟩⟩
  obtain ⟨_,a,c,budget,b,t,ht,j,d⟩ := mem_filter.mp hL
  have near : (M \ L).card < r := by
    obtain ⟨z,zt,ze⟩ := not_disjoint_iff.mp d
    have pos : 0 < cost L := card_pos.mpr ⟨z,mem_inter.mpr ⟨ze,memU ht zt⟩⟩
    omega
  have non (z) (hz : z ∈ F) : z.Nonempty :=
    card_pos.mp (by rw [(mem_powersetCard.mp (u hz)).2]; omega)
  have better (f) (hf : f ∈ L) (g) (hg : g ∈ free F (L.erase f))
      (new : g ∩ e ⊆ f) (lost : ∃ z ∈ f, z ∈ e ∧ z ∉ g)
      (move : (∃ y, Flexible F (L.erase f) r y ∧ y ∈ g) ∨
        ((f \ g).card ≤ 1 ∧ (g \ f).card ≤ 1))
      (type : ∀ z ∈ insert g (L.erase f), ¬ Disjoint z e → Good F (insert g (L.erase f)) r z →
        z ∈ L.erase f ∧ (Good F L r z ∨ (g \ f).card ≤ 1))
      (witness : ∀ z ∈ insert g (L.erase f), ¬ Disjoint z e →
        ∃ w ∈ L.erase f, Good F L r w ∧ ¬ Disjoint w e) : False := by
    let K := insert g (L.erase f)
    obtain ⟨q,k⟩ := extend (remove a f) (mem_filter.mp hg).1
      (non _ (mem_filter.mp hg).1) (mem_filter.mp hg).2
    have ks : K.card = s := k.trans ((card_erase_add_one hf).trans c)
    have met : ∃ z ∈ K, ¬ Disjoint z e := by
      by_contra bad
      obtain ⟨v,l⟩ := extend q he (non _ he)
        (fun z hz => (of_not_not (fun n => bad ⟨z,hz,n⟩)).symm)
      have := lim _ v.1 v.2
      change (insert e K).card = K.card+1 at l
      change (insert e K).card ≤ s at this
      omega
    obtain ⟨z,hz,n⟩ := met
    have decrease : cost K < cost L := by
      apply card_lt_card
      unfold K
      rw [biUnion_insert,id_eq]
      constructor
      · intro y hy
        obtain ⟨ye,m'⟩ := mem_inter.mp hy
        refine mem_inter.mpr ⟨ye,?_⟩
        rcases mem_union.mp m' with yg|yo
        · exact memU hf (new (mem_inter.mpr ⟨yg,ye⟩))
        obtain ⟨i,hi,yi⟩ := mem_biUnion.mp yo
        exact memU (mem_of_mem_erase hi) yi
      intro rev
      obtain ⟨y,yf,ye,yn⟩ := lost
      obtain ⟨i,hi,yi⟩ := mem_biUnion.mp ((mem_union.mp
        (mem_inter.mp (rev (mem_inter.mpr ⟨ye,memU hf yf⟩))).2).resolve_left yn)
      exact disjoint_left.mp ((mem_filter.mp (exposed a hf)).2 i hi) yf yi
    have close : (M \ K).card + cost K ≤ r := by
      have sub : M \ K ⊆ insert f (M \ L) := by
        intro y hy
        obtain ⟨ym,yk⟩ := mem_sdiff.mp hy
        by_cases e' : y = f
        · exact mem_insert.mpr (.inl e')
        exact mem_insert_of_mem (mem_sdiff.mpr ⟨ym,fun yl =>
          yk (mem_insert_of_mem (mem_erase.mpr ⟨e',yl⟩))⟩)
      have := (card_le_card sub).trans (card_insert_le _ _)
      omega
    have nearK : (M \ K).card < r := by
      obtain ⟨y,yz,ye⟩ := not_disjoint_iff.mp n
      have pos : 0 < cost K := card_pos.mpr ⟨y,mem_inter.mpr ⟨ye,memU hz yz⟩⟩
      omega
    have fix (w) (hw : w ∈ L.erase f) (dw : ¬ Disjoint w e) (gw : Good F L r w) :
        ∃ x, Flexible F (K.erase w) r x ∧ x ∉ e := by
      obtain ⟨x,hx,n⟩ := b w (mem_of_mem_erase hw) dw gw
      exact ⟨x,stable u hr lim (can K q ks nearK) a c hf hw rfl q ks move hx,n⟩
    have clear : Clear F K r e := by
      intro z hz n gz
      obtain ⟨l,alt⟩ := type z hz n gz
      apply fix z l n
      rcases alt with j'|small
      · exact j'
      rcases can L a c near z (mem_of_mem_erase l) with y|y
      · exact y
      exact False.elim (stillClique u hr lim a hf l rfl q ks small y gz)
    obtain ⟨w,hw,gw,dw⟩ := witness z hz n
    obtain ⟨x,hx,_⟩ := fix w hw dw gw
    have mn := minimal K (mem_filter.mpr ⟨mem_powerset.mpr q.1,q,ks,close,clear,w,
      mem_insert_of_mem hw,⟨x,hx⟩,dw⟩)
    apply Nat.not_lt_of_ge mn
    exact decrease
  by_cases all : ∀ f ∈ L, ¬ Disjoint f e → Good F L r f
  · obtain ⟨x,fx,n⟩ := b t ht d j
    obtain ⟨g,hg,ge⟩ := fx e ce.le n
    obtain ⟨z,zt,ze⟩ := not_disjoint_iff.mp d
    have mem (w) (hw : w ∈ insert g (L.erase t)) (k : ¬ Disjoint w e) :=
      (mem_insert.mp hw).resolve_left (fun eq => k (eq.symm ▸ ge))
    exact better t ht g hg (fun _ k => False.elim
      (disjoint_left.mp ge (mem_inter.mp k).1 (mem_inter.mp k).2))
      ⟨z,zt,ze,disjoint_right.mp ge ze⟩
      (.inl ⟨x,fx,centre u (by omega) lim (remove a t) ((card_erase_add_one ht).trans c) fx hg⟩)
      (fun w hw k _ => ⟨mem w hw k,.inl (all w (mem_of_mem_erase (mem w hw k)) k)⟩)
      (fun w hw k => ⟨w,mem w hw k,all w (mem_of_mem_erase (mem w hw k)) k,k⟩)
  push Not at all
  obtain ⟨f,hf,fe,no⟩ := all
  obtain ⟨V,o,k,l⟩ := (can L a c near f hf).resolve_left no
  obtain ⟨x,xf,xe⟩ := not_disjoint_iff.mp fe
  obtain ⟨y,yt,ye⟩ := not_disjoint_iff.mp d
  have n : t ≠ f := fun eq => no (eq ▸ j)
  have outside : ∃ z ∈ V, z ∉ e := by
    by_contra bad
    have sub : V ⊆ (e.erase x).erase y := fun z hz => mem_erase.mpr
      ⟨fun eq => disjoint_left.mp o hz (memU ht (eq.symm ▸ yt)),mem_erase.mpr
      ⟨fun eq => disjoint_left.mp o hz (memU hf (eq.symm ▸ xf)),of_not_not fun q => bad ⟨z,hz,q⟩⟩⟩
    have v := card_le_card sub
    rw [card_erase_of_mem (mem_erase.mpr ⟨show y ≠ x from fun eq =>
      disjoint_left.mp (a.2 t ht f hf n) yt (eq.symm ▸ xf),ye⟩),card_erase_of_mem xe] at v
    omega
  obtain ⟨z,hz,ne⟩ := outside
  let g := insert z (f.erase x)
  have hg := swap u a hf xf o l hz
  have sm : (g \ f).card ≤ 1 := by
    apply card_le_one.mpr
    have eq (w) (hw : w ∈ g \ f) : w = z := (mem_insert.mp (mem_sdiff.mp hw).1).resolve_right
      (fun m' => (mem_sdiff.mp hw).2 (mem_of_mem_erase m'))
    exact fun v hv w hw => (eq v hv).trans (eq w hw).symm
  have rev : (f \ g).card ≤ 1 := by
    have := card_sdiff_add_card_inter f g
    have v := card_sdiff_add_card_inter g f
    rw [inter_comm] at v
    have cf := (mem_powersetCard.mp (u (a.1 hf))).2
    have cg := (mem_powersetCard.mp (u (mem_filter.mp hg).1)).2
    change g.card = r at cg
    omega
  have gx : x ∉ g := fun h' => disjoint_left.mp o hz (memU hf
    (((mem_insert.mp h').resolve_right (notMem_erase _ _)) ▸ xf))
  apply better f hf g hg (fun _ w => mem_of_mem_erase
    ((mem_insert.mp (mem_inter.mp w).1).resolve_left (fun eq => ne (eq ▸ (mem_inter.mp w).2))))
    ⟨x,xf,xe,gx⟩ (.inr ⟨rev,sm⟩) _ (fun _ _ _ => ⟨t,mem_erase.mpr ⟨n,ht⟩,j,d⟩)
  intro w hw _ gw
  rcases mem_insert.mp hw with rfl|a'
  · have out : g ∉ L.erase f := fun a' => (non g (mem_filter.mp hg).1).ne_empty
      (disjoint_self.mp ((mem_filter.mp hg).2 g a'))
    unfold Good at gw
    rw [erase_insert out] at gw
    exact False.elim (no gw)
  exact ⟨a',.inr sm⟩

end CoupleEMC
#print axioms CoupleEMC.isolation
