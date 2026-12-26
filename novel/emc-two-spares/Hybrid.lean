import Couple
open Finset Rainbow MovingEMC ResidueEMC FarEMC CoupleEMC
namespace HybridEMC
open scoped Classical

private theorem down (n k : ℕ) : n * (n-1).choose k = (n-k)*n.choose k := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.succ_sub_one,Nat.mul_comm, Nat.mul_comm _ (Nat.choose _ _)]
    exact Nat.choose_mul_succ_eq n k

private theorem ratio {a b k r : ℕ} (ha : 0 < a) (ab : a ≤ b)
    (h : r*a.choose k ≤ b.choose k) :
    r*(a-1).choose k ≤ (b-1).choose k := by
  have z : b*(a-k) ≤ a*(b-k) := by
    rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm b a]
    exact Nat.sub_le_sub_left (Nat.mul_le_mul_right k ab) _
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos ha (ha.trans_le ab))
  calc
    _ = b*r*(a*(a-1).choose k) := by ac_rfl
    _ = b*(a-k)*(r*a.choose k) := by rw [down]; ac_rfl
    _ ≤ a*(b-k)*b.choose k := Nat.mul_le_mul z h
    _ = a*(b*(b-1).choose k) := by rw [down]; ac_rfl
    _ = _ := by ac_rfl

def blend (n r s t : ℕ) :=
  n.choose r - (n-t).choose r + ((s-t+1)*r-1).choose r

/-- A last maximizer cannot be interior. -/
theorem endpoints {n r s t : ℕ} (hr : 0 < r) (hn : (s+1)*r ≤ n) (ht : t ≤ s) :
    blend n r s t ≤ max (((s+1)*r-1).choose r) (n.choose r - (n-s).choose r) := by
  let P := blend n r s
  let R := range (s+1)
  obtain ⟨i,ii,hi⟩ := exists_max_image R P ⟨t,mem_range.mpr (by omega)⟩
  obtain ⟨j,hj,last⟩ := exists_max_image (R.filter fun j => P j = P i) id
    ⟨i,mem_filter.mpr ⟨ii,rfl⟩⟩
  obtain ⟨jr,eq⟩ := mem_filter.mp hj
  have js := mem_range.mp jr
  apply (hi t (mem_range.mpr (by omega))).trans
  rw [← eq]
  by_cases zero : j = 0
  · simp [P,blend,zero]
  by_cases top : j = s
  · simp [P,blend,top,Nat.choose_eq_zero_of_lt (show r-1 < r by omega)]
  exfalso
  have left := hi (j-1) (mem_range.mpr (by omega))
  rw [← eq] at left
  have right : P j ≤ P (j+1) := by
    let a := (s-j+1)*r-1
    let b := n-j
    have ra : r ≤ a := by
      have := Nat.mul_le_mul_right r (show 2 ≤ s-j+1 by omega)
      unfold a
      omega
    have ab : a ≤ b := by
      have h := Nat.mul_le_mul_left j hr
      unfold a b
      rw [show s-j+1 = s+1-j by omega,Nat.sub_mul]
      omega
    have l := telescope r r (a+r) hr (by omega)
    rw [Nat.add_sub_cancel] at l
    have ll := FarEMC.step (n := b+1) (by omega) hr
    rw [Nat.add_sub_cancel] at ll
    have ub := Nat.choose_le_choose r (show b+1 ≤ n by unfold b; omega)
    change blend n r s (j-1) ≤ blend n r s j at left
    unfold blend at left
    rw [show n-(j-1) = b+1 by unfold b; omega,
        show (s-(j-1)+1)*r-1 = a+r by
          rw [show s-(j-1)+1 = s-j+1+1 by omega,Nat.add_mul,one_mul]
          unfold a at *
          omega] at left
    change _ ≤ n.choose r - b.choose r + a.choose r at left
    have q := ratio (hr.trans_le ra) ab
      (show r*a.choose (r-1) ≤ b.choose (r-1) by omega)
    have g := gradient a r r hr ra
    have st := FarEMC.step (hr.trans_le (ra.trans ab)) hr
    change n.choose r - b.choose r + a.choose r ≤ blend n r s (j+1)
    unfold blend
    rw [show n-(j+1) = b-1 by unfold b; omega,
        show (s-(j+1)+1)*r-1 = a-r by
          unfold a
          rw [show s-(j+1)+1 = s-j by omega,Nat.add_mul,one_mul]
          omega]
    omega
  have next : j+1 ∈ R := mem_range.mpr (by omega)
  exact Nat.not_succ_le_self j (last (j+1)
    (mem_filter.mpr ⟨next,le_antisymm (hi _ next) (eq ▸ right)⟩))

variable {α : Type*} [DecidableEq α] {S : Finset α} {F M : Finset (Finset α)} {r s : ℕ}

/-- Delete the centres. Isolation leaves a clique problem on the remaining slots. -/
theorem split (u : F ⊆ S.powersetCard r) (hr : 3 ≤ r) (lim : MatchingBound F s)
    (can : Canonical F M r s) (p : Packing F M) (m : M.card = s) (hs : 0 < s) :
    F.card ≤ blend S.card r s (M.filter (Good F M r)).card := by
  classical
  obtain ⟨f,hf⟩ := card_pos.mp (m.symm ▸ hs : 0 < M.card)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < f.card by
    rw [(mem_powersetCard.mp (u (p.1 hf))).2]; omega)
  let : Nonempty α := ⟨x⟩
  let T := M.filter (Good F M r)
  let B := M \ T
  have tm : T ⊆ M := filter_subset _ _
  have bm : B ⊆ M := sdiff_subset
  have bc : B.card = s-T.card := (card_sdiff_of_subset tm).trans (by rw [m])
  have good : ∀ f ∈ T, ∃ x, Flexible F (M.erase f) r x :=
    fun _ h => (mem_filter.mp h).2
  choose! c h using good
  have mem (f) (hf : f ∈ T) : c f ∈ f :=
    centre u (by omega) lim (remove p f) ((card_erase_add_one (tm hf)).trans m)
      (h f hf) (exposed p (tm hf))
  let C := T.image c
  have cs : C ⊆ S := by
    intro y hy
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hy
    exact (mem_powersetCard.mp (u (p.1 (tm hg)))).1 (mem g hg)
  have cc : C.card = T.card := by
    apply card_image_of_injOn
    intro f hf g hg eq
    by_contra n
    exact disjoint_left.mp (p.2 f (tm hf) g (tm hg) n) (mem f hf) (eq.symm ▸ mem g hg)
  let H := F \ star S C r
  have into (e) (he : e ∈ F) (d : ∀ g ∈ T, Disjoint g e) : e ∈ H := by
    refine mem_sdiff.mpr ⟨he,fun bad => (mem_sdiff.mp bad).2 (mem_powersetCard.mpr
      ⟨?_,(mem_powersetCard.mp (u he)).2⟩)⟩
    intro y hy
    refine mem_sdiff.mpr ⟨(mem_powersetCard.mp (u he)).1 hy,?_⟩
    intro yc
    obtain ⟨g,hg,rfl⟩ := mem_image.mp yc
    exact disjoint_left.mp (d g hg) (mem g hg) hy
  have sep (e) (he : e ∈ H) (g) (hg : g ∈ T) : Disjoint g e := by
    obtain ⟨a,b⟩ := mem_sdiff.mp he
    apply isolation u hr lim can p m a _ g (tm hg) (mem_filter.mp hg).2
    intro w hw _ gw
    have wt : w ∈ T := mem_filter.mpr ⟨hw,gw⟩
    refine ⟨c w,h w wt,fun z => b (mem_sdiff.mpr ⟨u a,fun l => ?_⟩)⟩
    exact (mem_sdiff.mp ((mem_powersetCard.mp l).1 z)).2 (mem_image_of_mem c wt)
  have bound : MatchingBound H B.card := by
    intro A sub pair
    have l := lim (T ∪ A) (union_subset (tm.trans p.1) (sub.trans sdiff_subset))
    have d : Disjoint T A := by
      refine disjoint_left.mpr ?_
      intro g gt ga
      have z := disjoint_self.mp (sep g (sub ga) g gt)
      have k := (mem_powersetCard.mp (u (p.1 (tm gt)))).2
      change g = ∅ at z
      rw [z,card_empty] at k
      omega
    rw [card_union_of_disjoint d] at l
    suffices T.card + A.card ≤ s by omega
    apply l
    intro g hg w hw ne
    rcases mem_union.mp hg with a|a <;> rcases mem_union.mp hw with b|b
    · exact p.2 g (tm a) w (tm b) ne
    · exact sep w (sub b) g a
    · exact (sep g (sub a) w b).symm
    · exact pair g a w b ne
  have ds (f) (hf : f ∈ B) (g) (hg : g ∈ T) : Disjoint g f :=
    p.2 g (tm hg) f (bm hf) (fun eq => (mem_sdiff.mp hf).2 (eq ▸ hg))
  have pack : Packing H B := ⟨fun f hf => into f (p.1 (bm hf)) (ds f hf),
    fun g hg w hw => p.2 g (bm hg) w (bm hw)⟩
  have all : ∀ f ∈ B, Complete F M r f := fun f hf =>
    (can M p m (by simp; omega) f (bm hf)).resolve_left fun v =>
      (mem_sdiff.mp hf).2 (mem_filter.mpr ⟨bm hf,v⟩)
  unfold Complete at all
  choose! V v using all
  have rich : PaletteEMC.Rich H B V r := by
    intro f hf
    obtain ⟨o,k,q⟩ := v f hf
    refine ⟨o.mono_right ?_,k,?_⟩
    · intro y hy
      obtain ⟨g,hg,yg⟩ := mem_biUnion.mp hy
      exact mem_biUnion.mpr ⟨g,bm hg,yg⟩
    intro e he
    apply into e (q he)
    intro g hg
    exact (disjoint_union_right.mpr ⟨ds f hf g hg,o.symm.mono_left
      (fun _ a => mem_biUnion.mpr ⟨g,tm hg,a⟩)⟩).mono_right (mem_powersetCard.mp he).1
  have count := PaletteEMC.clique_bound (show H ⊆ S.powersetCard r from sdiff_subset.trans u)
    (by omega) bound pack rfl rich
  rw [bc] at count
  have total := card_sdiff_add_card_inter F (star S C r)
  have part := card_le_card (show F ∩ star S C r ⊆ star S C r from inter_subset_right)
  rw [size cs,cc] at part
  change F.card ≤ S.card.choose r - (S.card-T.card).choose r + ((s-T.card+1)*r-1).choose r
  change H.card + _ = _ at total
  omega

theorem canonical_bound (u : F ⊆ S.powersetCard r) (hr : 3 ≤ r)
    (hn : (s+1)*r ≤ S.card) (lim : MatchingBound F s)
    (can : Canonical F M r s) (p : Packing F M) (m : M.card = s) (hs : 0 < s) :
    F.card ≤ max (((s+1)*r-1).choose r) (S.card.choose r - (S.card-s).choose r) :=
  (split u hr lim can p m hs).trans (endpoints (by omega) hn
    ((card_filter_le _ _).trans_eq m))

/-- A complete residual clique must contain the exposed edge. -/
private theorem contains {f W : Finset α} (u : F ⊆ S.powersetCard r) (hr : 3 ≤ r)
    (lim : MatchingBound F s) (p : Packing F M) (m : M.card = s) (hf : f ∈ M)
    (d : Disjoint W ((M.erase f).biUnion id)) (k : W.card = 2*r-1)
    (q : W.powersetCard r ⊆ F) : Complete F M r f := by
  have cf := (mem_powersetCard.mp (u (p.1 hf))).2
  have fw : f ⊆ W := by
    by_contra n
    have small := card_lt_card (show W ∩ f ⊂ f from
      ⟨inter_subset_right,fun l => n (l.trans inter_subset_left)⟩)
    have := card_sdiff_add_card_inter W f
    obtain ⟨e,a,b⟩ := exists_subset_card_eq (show r ≤ (W \ f).card by omega)
    have he : e ∈ free F (M.erase f) := by
      refine mem_filter.mpr ⟨q (mem_powersetCard.mpr ⟨a.trans sdiff_subset,b⟩),?_⟩
      intro g hg
      exact d.mono (a.trans sdiff_subset) (fun _ z => mem_biUnion.mpr ⟨g,hg,z⟩)
    exact intersect lim (remove p f) ((card_erase_add_one hf).trans m) he (exposed p hf)
      (card_pos.mp (by omega)) (card_pos.mp (by omega))
      (disjoint_left.mpr fun _ z => (mem_sdiff.mp (a z)).2)
  refine ⟨W \ f,disjoint_left.mpr ?_,by rw [card_sdiff_of_subset fw];omega,?_⟩
  · intro x hx l
    obtain ⟨g,hg,xg⟩ := mem_biUnion.mp l
    by_cases eq : g = f
    · exact (mem_sdiff.mp hx).2 (eq ▸ xg : x ∈ f)
    exact disjoint_left.mp d (mem_sdiff.mp hx).1
      (mem_biUnion.mpr ⟨g,mem_erase.mpr ⟨eq,hg⟩,xg⟩)
  intro e he
  obtain ⟨a,b⟩ := mem_powersetCard.mp he
  exact q (mem_powersetCard.mpr ⟨a.trans (union_subset fw sdiff_subset),b⟩)

/-- Both defects occur on one and the same nonempty intersecting residual. -/
theorem coupled (u : F ⊆ S.powersetCard r) (hr : 3 ≤ r)
    (hn : (s+1)*r ≤ S.card) (lim : MatchingBound F s)
    (big : max (((s+1)*r-1).choose r) (S.card.choose r - (S.card-s).choose r) < F.card) :
    ∃ G, F ⊆ G ∧ G ⊆ S.powersetCard r ∧ MatchingBound G s ∧ Saturated S G r s ∧
      (∃ L, Packing G L ∧ L.card = s) ∧
      ∀ L, Packing G L → L.card = s →
      ∃ A, Packing G A ∧ A.card+1 = s ∧ (L \ A).card ≤ r ∧ (free G A).Nonempty ∧
        (∀ x ∈ S \ A.biUnion id,
          ((free G A).filter (fun e => x ∈ e)).card +
          (S.card-A.card*r-1-r).choose (r-1) ≤ (S.card-A.card*r-1).choose (r-1)) ∧
        ∀ W : Finset α, Disjoint W (A.biUnion id) → W.card = 2*r-1 →
          ¬ W.powersetCard r ⊆ G := by
  obtain ⟨G,h,v,l,sat,⟨A,a,k,⟨f,hf⟩,_⟩,_⟩ :=
    PaletteEMC.counterexample (by omega) hn u lim big
  obtain ⟨p,m⟩ := extend a (mem_filter.mp hf).1
    (card_pos.mp (by rw [(mem_powersetCard.mp (v (mem_filter.mp hf).1)).2];omega))
    (mem_filter.mp hf).2
  refine ⟨G,h,v,l,sat,⟨_,p,m.trans k⟩,?_⟩
  intro L pl sl
  have nc : ¬ Canonical G L r s := fun c =>
    (Nat.not_le_of_gt (big.trans_le (card_le_card h)))
      (canonical_bound v hr hn l c pl sl (by omega))
  unfold Canonical at nc
  push Not at nc
  obtain ⟨M,b,sz,near,g,hg,bad,miss⟩ := nc
  have localize : (L \ M.erase g).card ≤ r := by
    have sub : L \ M.erase g ⊆ insert g (L \ M) := by
      intro y hy
      obtain ⟨yl,yn⟩ := mem_sdiff.mp hy
      by_cases eq : y = g
      · exact mem_insert.mpr (.inl eq)
      exact mem_insert_of_mem (mem_sdiff.mpr ⟨yl,fun ym => yn (mem_erase.mpr ⟨eq,ym⟩)⟩)
    exact (card_le_card sub).trans ((card_insert_le _ _).trans near)
  refine ⟨M.erase g,remove b g,(card_erase_add_one hg).trans sz,localize,
    ⟨g,exposed b hg⟩,?_,?_⟩
  · intro x hx
    exact deficit v (remove b g) (fun flex => bad ⟨x,flex⟩) hx
  exact fun W d z q => miss (contains v hr l b sz hg d z q)

end HybridEMC
#print axioms HybridEMC.endpoints
#print axioms HybridEMC.split
#print axioms HybridEMC.canonical_bound
#print axioms HybridEMC.coupled
