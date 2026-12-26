import Residue
open Finset Rainbow MovingEMC FarEMC
namespace PaletteEMC
variable {α : Type*} [DecidableEq α] {F M A : Finset (Finset α)}
  {S e f : Finset α} {r s : ℕ} {V : Finset α → Finset α}

private abbrev U (A : Finset (Finset α)) := A.biUnion id

/-- Each block has its own external replacement set. -/
def Rich (F M : Finset (Finset α)) (V : Finset α → Finset α) (r : ℕ) :=
  ∀ f ∈ M, Disjoint (V f) (U M) ∧ (V f).card = r-1 ∧
    (f ∪ V f).powersetCard r ⊆ F

private theorem mono (a : A ⊆ M) : U A ⊆ U M := by
  intro x hx
  obtain ⟨g,h,k⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨g,a h,k⟩

private theorem sep (p : Packing F M) (a : A ⊆ M) (h : f ∈ M) (n : f ∉ A) :
    Disjoint f (U A) := by
  apply disjoint_left.mpr
  intro x hx k
  obtain ⟨g,hg,xg⟩ := mem_biUnion.mp k
  exact disjoint_left.mp (p.2 f h g (a hg) (fun z => n (z.symm ▸ hg))) hx xg

private theorem plus {T R : Finset α} (d : Disjoint T R) (e : Finset α) :
    (e ∩ (T ∪ R)).card = (e ∩ T).card + (e ∩ R).card := by
  rw [inter_union_distrib_left,card_union_of_disjoint
    (d.mono (inter_subset_right : e ∩ T ⊆ T) inter_subset_right)]

private def Rebuilt (F M A : Finset (Finset α)) (e : Finset α) :=
  ∃ B D, Packing F B ∧ B.card = A.card ∧ Disjoint (U B) e ∧
    U B ⊆ U A ∪ D ∧ Disjoint D (U M) ∧ D.card ≤ (e ∩ U A).card

private theorem add (u : F ⊆ S.powersetCard r) (hr : 0 < r)
    (p : Packing F M) (v : Rich F M V r) (a : A ⊆ M) (h : f ∈ M) (n : f ∉ A)
    (old : Rebuilt F M A e)
    (space : (e ∩ V f).card + (e ∩ U (insert f A)).card ≤ r-1) :
    Rebuilt F M (insert f A) e := by
  obtain ⟨B,D,b,c,d,l,m,z⟩ := old
  obtain ⟨o,k,t⟩ := v f h
  have sub : f ⊆ U M := fun _ hx => mem_biUnion.mpr ⟨f,h,hx⟩
  have j := sep p a h n
  have eq : (e ∩ U (insert f A)).card = (e ∩ f).card + (e ∩ U A).card := by
    rw [U,biUnion_insert,id_eq,plus j]
  have room : (e ∩ f).card ≤ ((V f \ e) \ D).card := by
    have i := card_sdiff_add_card_inter (V f) e
    rw [inter_comm] at i
    have := card_sdiff_add_card_inter (V f \ e) D
    have := card_le_card (inter_subset_right : (V f \ e) ∩ D ⊆ D)
    omega
  obtain ⟨T,st,ct⟩ := exists_subset_card_eq room
  have tv : T ⊆ V f := st.trans (sdiff_subset.trans sdiff_subset)
  have tm := o.mono_left tv
  have te : Disjoint T e := disjoint_left.mpr fun _ x =>
    (mem_sdiff.mp (mem_sdiff.mp (st x)).1).2
  have td : Disjoint T D := disjoint_left.mpr fun _ x => (mem_sdiff.mp (st x)).2
  let g := (f \ e) ∪ T
  have cg : g.card = r := by
    unfold g
    rw [card_union_of_disjoint (tm.symm.mono_left (sdiff_subset.trans sub)),ct,
      inter_comm,card_sdiff_add_card_inter,(mem_powersetCard.mp (u (p.1 h))).2]
  have gf : g ∈ F := t (mem_powersetCard.mpr ⟨union_subset
    (sdiff_subset.trans subset_union_left) (tv.trans subset_union_right),cg⟩)
  have gb : Disjoint g (U B) := by
    apply Disjoint.mono_right l
    exact disjoint_union_left.mpr ⟨(disjoint_union_right.mpr
      ⟨j,m.symm.mono_left sub⟩).mono_left sdiff_subset,
      disjoint_union_right.mpr ⟨tm.mono_right (mono a),td⟩⟩
  obtain ⟨pk,ck⟩ := extend b gf (card_pos.mp (by omega))
    (fun y hy => gb.mono_right fun _ hx => mem_biUnion.mpr ⟨y,hy,hx⟩)
  refine ⟨_,T ∪ D,pk,by rw [ck,c,card_insert_of_notMem n],?_,?_,
    disjoint_union_left.mpr ⟨tm,m⟩,by have := card_union_le T D; omega⟩
  · rw [U,biUnion_insert,id_eq]
    exact disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨sdiff_disjoint,te⟩,d⟩
  rw [U,biUnion_insert,id_eq,U,biUnion_insert,id_eq]
  exact union_subset (union_subset (sdiff_subset.trans (subset_union_left.trans subset_union_left))
    (subset_union_left.trans subset_union_right))
    (l.trans (union_subset_union subset_union_right subset_union_right))

private theorem rebuild (u : F ⊆ S.powersetCard r) (hr : 0 < r)
    (p : Packing F M) (v : Rich F M V r) (a : A ⊆ M) (ce : e.card = r)
    (spare : ∃ x ∈ e, x ∈ U M ∧ x ∉ U A) : Rebuilt F M A e := by
  induction A using Finset.induction_on with
  | empty => exact ⟨∅,∅,by simp [Packing],by simp [U]⟩
  | @insert f A n ih =>
    obtain ⟨x,hx,xm,xa⟩ := spare
    have h := a (mem_insert_self _ _)
    have b := (subset_insert f A).trans a
    apply add u hr p v b h n (ih b ⟨x,hx,xm,fun m => xa (mono (subset_insert f A) m)⟩)
    rw [← plus ((v f h).1.mono_right (mono a))]
    have strict : e ∩ (V f ∪ U (insert f A)) ⊂ e := by
      refine ⟨inter_subset_left,fun l => ?_⟩
      exact xa ((mem_union.mp (mem_inter.mp (l hx)).2).resolve_left
        (fun y => disjoint_left.mp (v f h).1 y xm))
    have := card_lt_card strict
    omega

/-- Every outside point of an edge belongs to the replacement set of
every matching block it hits. Process that block last. -/
theorem compatibility (u : F ⊆ S.powersetCard r) (hr : 0 < r)
    (lim : MatchingBound F s) (p : Packing F M) (sz : M.card = s)
    (v : Rich F M V r) (he : e ∈ F) (hf : f ∈ M) (hit : ¬ Disjoint f e) :
    e ⊆ U M ∪ V f := by
  have ce := (mem_powersetCard.mp (u he)).2
  obtain ⟨x,xf,xe⟩ := not_disjoint_iff.mp hit
  have n : f ∉ M.erase f := notMem_erase _ _
  have a := erase_subset f M
  have old := rebuild u hr p v a ce ⟨x,xe,mem_biUnion.mpr ⟨f,hf,xf⟩,
    disjoint_left.mp (sep p a hf n) xf⟩
  by_contra bad
  have space : (e ∩ V f).card + (e ∩ U (insert f (M.erase f))).card ≤ r-1 := by
    rw [insert_erase hf,← plus (v f hf).1,union_comm]
    have := card_lt_card (show e ∩ (U M ∪ V f) ⊂ e from
      ⟨inter_subset_left,fun l => bad (l.trans inter_subset_right)⟩)
    omega
  obtain ⟨B,_,q,c,d,_⟩ := add u hr p v a hf n old space
  rw [insert_erase hf] at c
  obtain ⟨t,k⟩ := extend q he (card_pos.mp (by omega))
    (fun y hy => d.symm.mono_right fun _ hx => mem_biUnion.mpr ⟨y,hy,hx⟩)
  have := lim _ t.1 t.2
  omega

private theorem volume (u : F ⊆ S.powersetCard r) (p : Packing F M) (a : A ⊆ M) :
    (U A).card = A.card*r := by
  have d : (↑A : Set _).PairwiseDisjoint id := fun i hi j hj n => p.2 i (a hi) j (a hj) n
  rw [U,card_biUnion d,sum_congr rfl (show ∀ e ∈ A, (id e).card = r from
    fun _ h => (mem_powersetCard.mp (u (p.1 (a h)))).2),sum_const,nsmul_eq_mul,Nat.cast_id]

private theorem layers (u : F ⊆ S.powersetCard r) (hr : 0 < r)
    (lim : MatchingBound F s) (p : Packing F M) (sz : M.card = s)
    (v : Rich F M V r) (a : A ⊆ M) {H : Finset (Finset α)} (sub : H ⊆ F)
    (support : ∀ e ∈ H, e ∩ U M ⊆ U A) :
    H.card ≤ (A.card*r+(r-1)).choose r := by
  classical
  induction A using Finset.induction_on generalizing H with
  | empty =>
    have empty : H = ∅ := by
      apply eq_empty_of_forall_notMem
      intro e he
      have l := support e he
      have zero : U (∅ : Finset (Finset α)) = ∅ := by simp [U]
      obtain ⟨q,c⟩ := extend p (sub he) (card_pos.mp (by
        rw [(mem_powersetCard.mp (u (sub he))).2]; exact hr)) (by
          intro g hg
          exact disjoint_left.mpr fun x hx y => (notMem_empty x)
            (zero ▸ l (mem_inter.mpr ⟨hx,mem_biUnion.mpr ⟨g,hg,y⟩⟩)))
      have := lim _ q.1 q.2
      omega
    rw [empty,card_empty]; exact Nat.zero_le _
  | @insert f A n ih =>
    have h := a (mem_insert_self _ _)
    have b := (subset_insert f A).trans a
    have rest := ih b (show H.filter (Disjoint f) ⊆ F from (filter_subset _ _).trans sub)
      (by
        intro e he x hx
        obtain ⟨l,d⟩ := mem_filter.mp he
        have m := support e l hx
        rw [U,biUnion_insert,id_eq] at m
        exact (mem_union.mp m).resolve_left (fun z => disjoint_left.mp d z (mem_inter.mp hx).1))
    let W := U (insert f A) ∪ V f
    have fs : f ⊆ W := (show f ⊆ U (insert f A) from fun _ hx =>
      mem_biUnion.mpr ⟨f,mem_insert_self _ _,hx⟩).trans subset_union_left
    have hit : H.filter (fun e => ¬ Disjoint f e) ⊆ star W f r := by
      intro e he
      obtain ⟨l,d⟩ := mem_filter.mp he
      refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨?_,(mem_powersetCard.mp (u (sub l))).2⟩,?_⟩
      · intro x hx
        rcases mem_union.mp (compatibility u hr lim p sz v (sub l) h d hx) with m|m
        · exact mem_union_left _ (support e l (mem_inter.mpr ⟨hx,m⟩))
        exact mem_union_right _ m
      intro m
      exact d (disjoint_right.mpr fun _ hx => (mem_sdiff.mp ((mem_powersetCard.mp m).1 hx)).2)
    have wc : W.card = (insert f A).card*r+(r-1) := by
      unfold W
      rw [card_union_of_disjoint ((v f h).1.symm.mono_left (mono a)),volume u p a,(v f h).2.1]
    have small := card_le_card hit
    rw [size fs,wc,(mem_powersetCard.mp (u (p.1 h))).2,
      show (insert f A).card*r+(r-1)-r = A.card*r+(r-1) by
        rw [card_insert_of_notMem n,Nat.add_mul,one_mul];omega] at small
    have high := Nat.choose_le_choose r (show A.card*r+(r-1) ≤ (insert f A).card*r+(r-1) by
      rw [card_insert_of_notMem n,Nat.add_mul];omega)
    have := card_filter_add_card_filter_not (s := H) (Disjoint f)
    omega

theorem clique_bound (u : F ⊆ S.powersetCard r) (hr : 0 < r)
    (lim : MatchingBound F s) (p : Packing F M) (sz : M.card = s)
    (v : Rich F M V r) : F.card ≤ ((s+1)*r-1).choose r := by
  have h := layers u hr lim p sz v (Subset.refl M) (Subset.refl F)
    (fun _ _ => inter_subset_right)
  rwa [sz,show s*r+(r-1) = (s+1)*r-1 by rw [Nat.add_mul,one_mul];omega] at h

/-- At equality the entire first layer can be recovered, whichever
block is placed first. -/
theorem first (u : F ⊆ S.powersetCard r) (hr : 0 < r)
    (lim : MatchingBound F s) (p : Packing F M) (sz : M.card = s)
    (v : Rich F M V r) (hf : f ∈ M) (eq : F.card = ((s+1)*r-1).choose r) :
    star (U M ∪ V f) f r ⊆ F := by
  classical
  have rest := layers u hr lim p sz v (erase_subset f M)
    (show F.filter (Disjoint f) ⊆ F from filter_subset _ _) (by
      intro e he x hx
      obtain ⟨g,hg,k⟩ := mem_biUnion.mp (mem_inter.mp hx).2
      have n : g ≠ f := by
        rintro rfl
        exact disjoint_left.mp (mem_filter.mp he).2 k (mem_inter.mp hx).1
      exact mem_biUnion.mpr ⟨g,mem_erase.mpr ⟨n,hg⟩,k⟩)
  have fs : f ⊆ U M ∪ V f := fun _ hx => mem_union_left _ (mem_biUnion.mpr ⟨f,hf,hx⟩)
  have sub : F.filter (fun e => ¬ Disjoint f e) ⊆ star (U M ∪ V f) f r := by
    intro e he
    obtain ⟨a,b⟩ := mem_filter.mp he
    refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨compatibility u hr lim p sz v a hf b,
      (mem_powersetCard.mp (u a)).2⟩,?_⟩
    intro h
    exact b (disjoint_right.mpr fun _ hx => (mem_sdiff.mp ((mem_powersetCard.mp h).1 hx)).2)
  have wc : (U M ∪ V f).card = (s+1)*r-1 := by
    rw [card_union_of_disjoint (v f hf).1.symm,volume u p (Subset.refl M),sz,
      (v f hf).2.1,Nat.add_mul,one_mul]
    omega
  have z : (M.erase f).card*r+(r-1) = (s+1)*r-1-r := by
    rw [← sz,← card_erase_add_one hf,Nat.add_mul,Nat.add_mul,one_mul]
    omega
  rw [z] at rest
  have cost := card_filter_add_card_filter_not (s := F) (Disjoint f)
  have rev : (star (U M ∪ V f) f r).card ≤ (F.filter (fun e => ¬ Disjoint f e)).card := by
    rw [size fs,wc,(mem_powersetCard.mp (u (p.1 hf))).2]
    omega
  rw [← eq_of_subset_of_card_le sub rev]
  exact filter_subset _ _

theorem agree (u : F ⊆ S.powersetCard r) (hr : 3 ≤ r)
    (lim : MatchingBound F s) (p : Packing F M) (sz : M.card = s)
    (v : Rich F M V r) (hf : f ∈ M) {g} (hg : g ∈ M)
    (eq : F.card = ((s+1)*r-1).choose r) : V f = V g := by
  apply eq_of_subset_of_card_le _ (by rw [(v g hg).2.1,(v f hf).2.1])
  intro x hx
  have cf := (mem_powersetCard.mp (u (p.1 hf))).2
  have cg := (mem_powersetCard.mp (u (p.1 hg))).2
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < f.card by omega)
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < g.card by omega)
  let W := U M ∪ V f
  have fs : f ⊆ W := fun _ k => mem_union_left _ (mem_biUnion.mpr ⟨f,hf,k⟩)
  have bs : b ∈ W := mem_union_left _ (mem_biUnion.mpr ⟨g,hg,hb⟩)
  have sub : ({x,a,b} : Finset α) ⊆ W := insert_subset (mem_union_right _ hx)
    (insert_subset (fs ha) (singleton_subset_iff.mpr bs))
  have small : ({x,a,b} : Finset α).card ≤ r := by
    have := card_insert_le x ({a,b} : Finset α)
    have := card_insert_le a ({b} : Finset α)
    rw [card_singleton] at this
    omega
  obtain ⟨T,h,l,c⟩ := exists_subsuperset_card_eq sub small (cf.ge.trans (card_le_card fs))
  have at' : a ∈ T := h (by simp)
  have bt : b ∈ T := h (by simp)
  have m : T ∈ F := first u (by omega) lim p sz v hf eq
    (mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨l,c⟩,fun q =>
      (mem_sdiff.mp ((mem_powersetCard.mp q).1 at')).2 ha⟩)
  have inc := compatibility u (by omega) lim p sz v m hg (fun d => disjoint_left.mp d hb bt)
  exact (mem_union.mp (inc (h (mem_insert_self _ _)))).resolve_left
    (disjoint_left.mp (v f hf).1 hx)

theorem rigid (u : F ⊆ S.powersetCard r) (hr : 3 ≤ r) (hs : 1 ≤ s)
    (lim : MatchingBound F s) (p : Packing F M) (sz : M.card = s)
    (v : Rich F M V r) (eq : F.card = ((s+1)*r-1).choose r) :
    ∃ W ⊆ S, W.card = (s+1)*r-1 ∧ F = W.powersetCard r := by
  obtain ⟨f,hf⟩ := card_pos.mp (show 0 < M.card by omega)
  let W := U M ∪ V f
  have wc : W.card = (s+1)*r-1 := by
    unfold W
    rw [card_union_of_disjoint (v f hf).1.symm,volume u p (Subset.refl M),sz,
      (v f hf).2.1,Nat.add_mul,one_mul]
    omega
  have sub : F ⊆ W.powersetCard r := by
    intro e he
    have ce := (mem_powersetCard.mp (u he)).2
    have hit : ∃ g ∈ M, ¬ Disjoint g e := by
      by_contra bad
      obtain ⟨a,b⟩ := extend p he (card_pos.mp (by omega))
        (fun g hg => (of_not_not (fun n => bad ⟨g,hg,n⟩)).symm)
      have := lim _ a.1 a.2
      omega
    obtain ⟨g,hg,d⟩ := hit
    unfold W
    rw [agree u hr lim p sz v hf hg eq]
    exact mem_powersetCard.mpr ⟨compatibility u (by omega) lim p sz v he hg d,ce⟩
  have l := eq_of_subset_of_card_le sub (by rw [card_powersetCard,wc,eq])
  refine ⟨W,?_,wc,l⟩
  intro x hx
  have big := Nat.mul_le_mul_right r (show 2 ≤ s+1 by omega)
  obtain ⟨T,a,b,c⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr hx)
    (n := r) (by rw [card_singleton];omega) (by omega)
  exact (mem_powersetCard.mp (u (show T ∈ F by rw [l]; exact mem_powersetCard.mpr ⟨b,c⟩))).1
    (singleton_subset_iff.mp a)
end PaletteEMC
#print axioms PaletteEMC.compatibility
#print axioms PaletteEMC.clique_bound
#print axioms PaletteEMC.first
#print axioms PaletteEMC.agree
#print axioms PaletteEMC.rigid

/-- Necessary simultaneous defects in any counterexample, after saturation. -/
theorem PaletteEMC.counterexample {α : Type*} [DecidableEq α] {S : Finset α}
    {F : Finset (Finset α)} {r s : ℕ} (hr : 0 < r) (hn : (s+1)*r ≤ S.card)
    (u : F ⊆ S.powersetCard r) (lim : MatchingBound F s)
    (big : max (((s+1)*r-1).choose r) (S.card.choose r - (S.card-s).choose r) < F.card) :
    ∃ G, F ⊆ G ∧ G ⊆ S.powersetCard r ∧ MatchingBound G s ∧ Saturated S G r s ∧
      (∃ A, Packing G A ∧ A.card+1 = s ∧ (ResidueEMC.free G A).Nonempty ∧
        ∀ x ∈ S \ A.biUnion id,
          ((ResidueEMC.free G A).filter (fun e => x ∈ e)).card +
          (S.card-A.card*r-1-r).choose (r-1) ≤ (S.card-A.card*r-1).choose (r-1)) ∧
      ∀ M, Packing G M → M.card = s → ∃ f ∈ M,
        ∀ V : Finset α, Disjoint V (M.biUnion id) → V.card = r-1 →
          ¬ (f ∪ V).powersetCard r ⊆ G := by
  classical
  obtain ⟨G,h,v,l,sat⟩ := saturate u lim
  have b := big.trans_le (card_le_card h)
  refine ⟨G,h,v,l,sat,ResidueEMC.obstruction v hr hn l sat ?_,?_⟩
  · rintro ⟨C,c,k,eq⟩
    rw [eq,size c,k] at b
    exact (Nat.not_le_of_gt b) (le_max_right _ _)
  intro M p m
  by_contra bad
  push Not at bad
  choose! V a using bad
  exact (Nat.not_le_of_gt b) ((PaletteEMC.clique_bound v hr l p m (V := V) a).trans
    (le_max_left _ _))

#print axioms PaletteEMC.counterexample
