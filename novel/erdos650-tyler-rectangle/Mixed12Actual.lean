import Mixed12FinalRankReplay

namespace Tyler650.Mixed12
open Finset

theorem real_profile_no_three_double (HT : ClosedTable)
    {L M R : Finset ℝ} {E : Finset Tyler650.Mixed13.Cell} {a b c : Tyler650.Mixed13.Cell}
    (hL : L.card=4) (hM : M.card=7) (hR : R.card=4)
    (hE : E⊆L.product R) (h12 : E.card=12)
    (hS : ∀ e∈E, Tyler650.Mixed13.csum e/2∈M)
    (hI : ∀ e∈E, ∀ e'∈E, Tyler650.Mixed13.cdiff e=Tyler650.Mixed13.cdiff e' → e=e')
    (hleft : ∀ l∈L, ∀ m∈M, l<m) (hright : ∀ m∈M, ∀ r∈R, m<r)
    (ha : a∈L.product R) (hb : b∈L.product R) (hc : c∈L.product R)
    (ha1 : (2*a.1+a.2)/3∈M) (ha2 : (a.1+2*a.2)/3∈M)
    (hb1 : (2*b.1+b.2)/3∈M) (hb2 : (b.1+2*b.2)/3∈M)
    (hc1 : (2*c.1+c.2)/3∈M) (hc2 : (c.1+2*c.2)/3∈M)
    (hab : Tyler650.Mixed13.cdiff a≠Tyler650.Mixed13.cdiff b)
    (hac : Tyler650.Mixed13.cdiff a≠Tyler650.Mixed13.cdiff c)
    (hbc : Tyler650.Mixed13.cdiff b≠Tyler650.Mixed13.cdiff c)
    (hsteps : ∀ e∈E, 2*Tyler650.Mixed13.cdiff a≠3*Tyler650.Mixed13.cdiff e ∧
      2*Tyler650.Mixed13.cdiff b≠3*Tyler650.Mixed13.cdiff e ∧
      2*Tyler650.Mixed13.cdiff c≠3*Tyler650.Mixed13.cdiff e) : False := by
  classical
  let u := L.orderEmbOfFin hL
  let v := R.orderEmbOfFin hR
  have pre (d : Tyler650.Mixed13.Cell) (hd : d∈L.product R) :
      ∃ z : Cell, rankPair u v z=d := by
    obtain ⟨hl,hr⟩ := mem_product.mp hd
    rw [←Finset.image_orderEmbOfFin_univ L hL] at hl
    rw [←Finset.image_orderEmbOfFin_univ R hR] at hr
    obtain ⟨i,_,hi⟩ := mem_image.mp hl
    obtain ⟨j,_,hj⟩ := mem_image.mp hr
    exact ⟨encode i j,by unfold rankPair; rw [ri_encode,ci_encode]; exact Prod.ext hi hj⟩
  let T : Finset Cell := univ.filter fun z => rankPair u v z∈E
  have hTimg : T.image (rankPair u v)=E := by
    ext d
    constructor
    · rintro hd
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hd
      exact (mem_filter.mp hz).2
    · intro hd
      obtain ⟨z,hz⟩ := pre d (hE hd)
      exact mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,by rwa [hz]⟩,hz⟩
  have hT12 : T.card=12 := by
    rw [←hTimg,card_image_of_injective _ (rankPair_inj u.strictMono v.strictMono)] at h12
    exact h12
  have hTinj : Set.InjOn (diff u v) T := by
    intro x hx y hy h
    apply rankPair_inj u.strictMono v.strictMono
    exact hI _ (mem_filter.mp (mem_coe.mp hx)).2 _ (mem_filter.mp (mem_coe.mp hy)).2 h
  have hMid (z : Cell) (hz : z∈T) : sum u v z/2∈M := hS _ (mem_filter.mp hz).2
  obtain ⟨a',ha'⟩ := pre a ha
  obtain ⟨b',hb'⟩ := pre b hb
  obtain ⟨c',hc'⟩ := pre c hc
  rw [←ha'] at ha1 ha2 hab hac hsteps
  rw [←hb'] at hb1 hb2 hab hbc hsteps
  rw [←hc'] at hc1 hc2 hac hbc hsteps
  exact rank_no_three_double HT u.strictMono v.strictMono hT12 hM hTinj hMid
    (fun m hm => hleft _ (L.orderEmbOfFin_mem hL 3) m hm)
    (fun m hm => hright m hm _ (R.orderEmbOfFin_mem hR 0))
    ha1 ha2 hb1 hb2 hc1 hc2 hab hac hbc (fun d hd => hsteps _ (mem_filter.mp hd).2)

/-- A middle-double row's two outer marks, reusing the certified straddle
theorem rather than proving the phase geometry again. -/
theorem actualDouble_outer {x N d : ℝ} {Pool : Finset ℝ}
    (h : Tyler650.Mixed13.ActualDouble x N Pool d) :
    ∃ p∈(Pool.filter fun a => a≤x+N).product (Pool.filter fun c => x+2*N<c),
      (2*p.1+p.2)/3∈(Pool.filter fun m => x+N<m ∧ m≤x+2*N) ∧
      (p.1+2*p.2)/3∈(Pool.filter fun m => x+N<m ∧ m≤x+2*N) ∧
      Tyler650.Mixed13.cdiff p=3*d := by
  obtain ⟨p,U,a,b,W,hs,ha,hb,hlo,hhi,hgap,hsub⟩ := h
  have hab : a<b := by linarith [W.positive]
  have ho := Tyler650.middle_double_outer W hs ha hb hab hlo hhi hgap
  refine ⟨(2*a-b,2*b-a),mem_product.mpr ⟨mem_filter.mpr ⟨hsub ho.1,ho.2.1⟩,
    mem_filter.mpr ⟨hsub ho.2.2.1,ho.2.2.2⟩⟩,?_,?_,?_⟩
  · change (2*(2*a-b)+(2*b-a))/3∈_
    rw [show (2*(2*a-b)+(2*b-a))/3=a by ring]
    exact mem_filter.mpr ⟨hsub ha,hlo,by linarith⟩
  · change ((2*a-b)+2*(2*b-a))/3∈_
    rw [show ((2*a-b)+2*(2*b-a))/3=b by ring]
    exact mem_filter.mpr ⟨hsub hb,by linarith,hhi⟩
  · unfold Tyler650.Mixed13.cdiff
    dsimp
    linarith

theorem actual_12_single_three_double_no_profile (HT : ClosedTable)
    {x N d1 d2 d3 : ℝ} {Pool T : Finset ℝ}
    (hL : (Pool.filter fun a => a≤x+N).card=4)
    (hM : (Pool.filter fun b => x+N<b ∧ b≤x+2*N).card=7)
    (hR : (Pool.filter fun c => x+2*N<c).card=4)
    (h12 : T.card=12)
    (hSingle : ∀ d∈T, ∃ b∈Pool, x+N<b ∧ b≤x+2*N ∧
      b-d∈Pool ∧ b-d≤x+N ∧ b+d∈Pool ∧ x+2*N<b+d)
    (hD1 : Tyler650.Mixed13.ActualDouble x N Pool d1)
    (hD2 : Tyler650.Mixed13.ActualDouble x N Pool d2)
    (hD3 : Tyler650.Mixed13.ActualDouble x N Pool d3)
    (h12d : d1≠d2) (h13d : d1≠d3) (h23d : d2≠d3)
    (hd1 : d1∉T) (hd2 : d2∉T) (hd3 : d3∉T) : False := by
  classical
  let L := Pool.filter fun a => a≤x+N
  let M := Pool.filter fun b => x+N<b ∧ b≤x+2*N
  let R := Pool.filter fun c => x+2*N<c
  let b : ℝ→ℝ := fun d => if h : d∈T then Classical.choose (hSingle d h) else 0
  have hB (d : ℝ) (hd : d∈T) : b d∈M ∧ b d-d∈L ∧ b d+d∈R := by
    have h := Classical.choose_spec (hSingle d hd)
    have he : b d=Classical.choose (hSingle d hd) := by simp [b,hd]
    rw [he]
    exact ⟨mem_filter.mpr ⟨h.1,h.2.1,h.2.2.1⟩,
      mem_filter.mpr ⟨h.2.2.2.1,h.2.2.2.2.1⟩,
      mem_filter.mpr ⟨h.2.2.2.2.2.1,h.2.2.2.2.2.2⟩⟩
  let cell (d : ℝ) : Tyler650.Mixed13.Cell := (b d-d,b d+d)
  let E := T.image cell
  have hcell : ∀ d∈T, cell d∈L.product R := by
    intro d hd
    exact mem_product.mpr ⟨(hB d hd).2.1,(hB d hd).2.2⟩
  have hdiffCell (d : ℝ) : Tyler650.Mixed13.cdiff (cell d)=2*d := by
    unfold Tyler650.Mixed13.cdiff cell
    ring
  have hE : E⊆L.product R := by
    intro e he
    obtain ⟨d,hd,rfl⟩ := mem_image.mp he
    exact hcell d hd
  have hE12 : E.card=12 := by
    have hinj : Set.InjOn cell T := by
      intro d _ d' _ h
      have hh := congrArg Tyler650.Mixed13.cdiff h
      rw [hdiffCell,hdiffCell] at hh
      linarith
    rw [show E.card=T.card from card_image_of_injOn hinj,h12]
  have hsums : ∀ e∈E, Tyler650.Mixed13.csum e/2∈M := by
    intro e he
    obtain ⟨d,hd,rfl⟩ := mem_image.mp he
    have he : Tyler650.Mixed13.csum (cell d)/2=b d := by unfold Tyler650.Mixed13.csum cell; ring
    rw [he]
    exact (hB d hd).1
  have hdiff : ∀ e∈E, ∀ e'∈E, Tyler650.Mixed13.cdiff e=Tyler650.Mixed13.cdiff e' → e=e' := by
    intro e he e' he' h
    obtain ⟨d,hd,rfl⟩ := mem_image.mp he
    obtain ⟨d',hd',rfl⟩ := mem_image.mp he'
    rw [hdiffCell,hdiffCell] at h
    rw [show d=d' by linarith]
  have hleft : ∀ a∈L, ∀ c∈M, a<c := by
    intro a ha c hc
    linarith [(mem_filter.mp ha).2,(mem_filter.mp hc).2.1]
  have hright : ∀ a∈M, ∀ c∈R, a<c := by
    intro a ha c hc
    linarith [(mem_filter.mp ha).2.2,(mem_filter.mp hc).2]
  obtain ⟨p,hp,hp1,hp2,hpd⟩ := actualDouble_outer hD1
  obtain ⟨q,hq,hq1,hq2,hqd⟩ := actualDouble_outer hD2
  obtain ⟨r,hr,hr1,hr2,hrd⟩ := actualDouble_outer hD3
  have hPQ : Tyler650.Mixed13.cdiff p≠Tyler650.Mixed13.cdiff q := by rw [hpd,hqd]; intro h; exact h12d (by linarith)
  have hPR : Tyler650.Mixed13.cdiff p≠Tyler650.Mixed13.cdiff r := by rw [hpd,hrd]; intro h; exact h13d (by linarith)
  have hQR : Tyler650.Mixed13.cdiff q≠Tyler650.Mixed13.cdiff r := by rw [hqd,hrd]; intro h; exact h23d (by linarith)
  have hsteps : ∀ e∈E, 2*Tyler650.Mixed13.cdiff p≠3*Tyler650.Mixed13.cdiff e ∧
      2*Tyler650.Mixed13.cdiff q≠3*Tyler650.Mixed13.cdiff e ∧
      2*Tyler650.Mixed13.cdiff r≠3*Tyler650.Mixed13.cdiff e := by
    intro e he
    obtain ⟨d,hd,rfl⟩ := mem_image.mp he
    rw [hdiffCell,hpd,hqd,hrd]
    refine ⟨?_,?_,?_⟩
    · intro h; apply hd1; rwa [show d1=d by linarith]
    · intro h; apply hd2; rwa [show d2=d by linarith]
    · intro h; apply hd3; rwa [show d3=d by linarith]
  exact real_profile_no_three_double HT hL hM hR hE hE12 hsums hdiff hleft hright hp hq hr
    hp1 hp2 hq1 hq2 hr1 hr2 hPQ hPR hQR hsteps

#print axioms real_profile_no_three_double
#print axioms actualDouble_outer
#print axioms actual_12_single_three_double_no_profile
end Tyler650.Mixed12
