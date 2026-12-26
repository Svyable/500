import OuterInventoryReplay

/-! # Two strict-short rows pin the three-by-three outer inventory.
All arithmetic is in the actual full common-origin open window. Two distinct
steps below N/2 force exact two-hit outer pairs. Shared outer marks and
endpoint completeness leave four affine templates, each with at most ten
long nonaligned labels. -/

open Finset Tyler650.WindowSymmetry Tyler650.ThreeMiddle
namespace Tyler650.TwoShort

theorem pair3 {P : Finset ℤ} (hP : P.card≤3) {a d b e : ℤ}
    (hd : 0<d) (he : 0<e)
    (h0 : a∈P) (h1 : a+d∈P) (h2 : a+2*d∈P)
    (hb : b∈P) (hb' : b+e∈P) : e=d∨e=2*d := by
  have hc : ({a,a+d,a+2*d}:Finset ℤ).card=3 := by
    rw [card_insert_of_notMem (by simp; omega),card_insert_of_notMem (by simp; omega),card_singleton]
  have hEq : ({a,a+d,a+2*d}:Finset ℤ)=P := by
    apply eq_of_subset_of_card_le
    · intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl|rfl <;> assumption
    · omega
  rw [←hEq] at hb hb'
  simp only [mem_insert,mem_singleton] at hb hb'
  rcases hb with h|h|h <;> rcases hb' with h'|h'|h' <;> omega

theorem fill3 {P : Finset ℤ} (hP : P.card≤3) {a b c : ℤ}
    (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (ha : a∈P) (hb : b∈P) (hc : c∈P) : P={a,b,c} := by
  symm
  apply eq_of_subset_of_card_le
  · intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl <;> assumption
  · rw [card_insert_of_notMem (by simp [hab,hac]),card_insert_of_notMem (by simp [hbc]),card_singleton]
    exact hP

theorem pairs_meet {P : Finset ℤ} (hP : P.card≤3) {a b d e : ℤ}
    (hd : 0<d) (he : 0<e) (ha : a∈P) (ha' : a+d∈P)
    (hb : b∈P) (hb' : b+e∈P) :
    ∃ u : ℤ,(u=a∨u=a+d)∧(u=b∨u=b+e) := by
  classical
  let A : Finset ℤ := {a,a+d}
  let B : Finset ℤ := {b,b+e}
  have hac : A.card=2 := by
    dsimp [A]
    rw [card_insert_of_notMem (by simp; omega),card_singleton]
  have hbc : B.card=2 := by
    dsimp [B]
    rw [card_insert_of_notMem (by simp; omega),card_singleton]
  have hsub : A∪B⊆P := by
    intro z hz
    simp only [A,B,mem_union,mem_insert,mem_singleton] at hz
    rcases hz with (rfl|rfl)|(rfl|rfl) <;> assumption
  have hnon : ¬Disjoint A B := by
    intro h
    have hh := card_le_card hsub
    rw [card_union_of_disjoint h,hac,hbc] at hh
    omega
  rw [disjoint_left] at hnon
  push Not at hnon
  simpa [A,B] using hnon

/-- The first two left marks are exactly the full row's first endpoints.
A third would force the other short gap to be twice this one, making
a fourth left mark unavoidable. -/
theorem short_left_data {S : Finset ℕ} {N d e : ℕ} {k : ℤ} {t : Bool}
    (hP : (leftPool S N k (phaseLength N t)).card≤3)
    (hd : d∈S) (he : e∈S) (dp : 0<d) (ep : 0<e)
    (ds : 2*d<N) (es : 2*e<N) (hne : d≠e) :
    let a := firstMiddle N d k-2*(d:ℤ)
    a∈leftPool S N k (phaseLength N t) ∧
    a+(d:ℤ)∈leftPool S N k (phaseLength N t) ∧
    a∈row d k (phaseLength N t) ∧ a+(d:ℤ)∈row d k (phaseLength N t) ∧
    0<a ∧ a≤(d:ℤ) ∧ N<3*d := by
  dsimp only
  let L := phaseLength N t
  let P := leftPool S N k L
  let b := firstMiddle N d k
  let a := b-2*(d:ℤ)
  have hL := phaseLength_ge N t
  have dn : 0<(d:ℤ) := by exact_mod_cast dp
  have en : 0<(e:ℤ) := by exact_mod_cast ep
  have hds : 2*(d:ℤ)<N := by exact_mod_cast ds
  have hes : 2*(e:ℤ)<N := by exact_mod_cast es
  have hne' : (d:ℤ)≠e := by exact_mod_cast hne
  have hb := first_middle_spec (k:=k) hL hd dp (by omega : d≤N)
  have hbN := (mem_filter.mp hb.1).2.1
  change (N:ℤ)<b at hbN
  have hprevN := (mem_filter.mp hb.2.2.1).2
  change b-(d:ℤ)≤(N:ℤ) at hprevN
  have haPos : 0<a := by dsimp [a]; omega
  have haRow : a∈row d k L := by
    have h := row_prev hb.2.2.2 (by change 0<b-(d:ℤ)-(d:ℤ); dsimp [a] at haPos; omega)
      (by change b-(d:ℤ)-(d:ℤ)<L; dsimp [L]; omega)
    simpa [a,b,show firstMiddle N d k-(d:ℤ)-(d:ℤ)=firstMiddle N d k-2*(d:ℤ) by ring] using h
  have ha'Row : a+(d:ℤ)∈row d k L := by
    convert hb.2.2.2 using 1
    dsimp [a,b]; ring
  have ha : a∈P := mem_filter.mpr ⟨row_mem_pool hd haRow,by dsimp [a]; omega⟩
  have ha' : a+(d:ℤ)∈P := mem_filter.mpr ⟨row_mem_pool hd ha'Row,by dsimp [a]; omega⟩
  have hle : a≤(d:ℤ) := by
    by_contra! hh
    have hthirdRow := row_prev haRow (by omega) (by have := (mem_row.mp haRow).2.1; omega)
    have hthird : a-(d:ℤ)∈P := mem_filter.mpr ⟨row_mem_pool hd hthirdRow,by dsimp [a]; omega⟩
    obtain ⟨z,hz,hz'⟩ := short_left_pair (k:=k) hL he ep (by omega : 2*e≤N)
    have hg := pair3 (P:=P) hP dn en hthird
      (by convert ha using 1; ring) (by convert ha' using 1; ring) hz hz'
    have h2 : (e:ℤ)=2*(d:ℤ) := hg.resolve_left (Ne.symm hne')
    have hfourPos : 0<a-2*(d:ℤ) := by dsimp [a]; omega
    have hfourRow := row_prev hthirdRow (by omega) (by have := (mem_row.mp haRow).2.1; omega)
    have hfour : a-2*(d:ℤ)∈P := by
      rw [show a-2*(d:ℤ)=a-(d:ℤ)-(d:ℤ) by ring]
      exact mem_filter.mpr ⟨row_mem_pool hd hfourRow,by dsimp [a]; omega⟩
    have hEq := fill3 (P:=P) hP (a:=a-(d:ℤ)) (b:=a) (c:=a+(d:ℤ))
      (by omega) (by omega) (by omega) hthird ha ha'
    rw [hEq] at hfour
    simp only [mem_insert,mem_singleton] at hfour
    omega
  refine ⟨ha,ha',haRow,ha'Row,haPos,hle,?_⟩
  have : (N:ℤ)<3*(d:ℤ) := by dsimp [a] at hle; omega
  exact_mod_cast this

/-- Two right hits, with the full right endpoint checked. Strict shortness
excludes the integer half-step seam. -/
theorem short_right_data {S : Finset ℕ} {N d e : ℕ} {k : ℤ} {t : Bool}
    (hP : (rightPool S N k (phaseLength N t)).card≤3)
    (hd : d∈S) (he : e∈S) (dp : 0<d) (ep : 0<e)
    (ds : 2*d<N) (es : 2*e<N) (hne : d≠e) (dlarge : N<3*d) :
    let c := lastMiddle N d k+(d:ℤ)
    c∈rightPool S N k (phaseLength N t) ∧ c+(d:ℤ)∈rightPool S N k (phaseLength N t) ∧
    c∈row d k (phaseLength N t) ∧ c+(d:ℤ)∈row d k (phaseLength N t) ∧
    c+(d:ℤ)<phaseLength N t ∧ phaseLength N t≤c+2*(d:ℤ) := by
  dsimp only
  let L := phaseLength N t
  let P := rightPool S N k L
  let m := lastMiddle N d k
  let c := m+(d:ℤ)
  have hL := phaseLength_ge N t
  have dn : 0<(d:ℤ) := by exact_mod_cast dp
  have en : 0<(e:ℤ) := by exact_mod_cast ep
  have hds : 2*(d:ℤ)<N := by exact_mod_cast ds
  have hes : 2*(e:ℤ)<N := by exact_mod_cast es
  have hlg : (N:ℤ)<3*(d:ℤ) := by exact_mod_cast dlarge
  have hm := last_middle_base (k:=k) hL hd dp (by omega : d≤N)
  have hmN := (mem_filter.mp hm.1).2.2
  change m≤2*(N:ℤ) at hmN
  have hcr := hm.2.2
  change 2*(N:ℤ)<c at hcr
  have hcRow : c∈row d k L := row_next hm.2.1 (by omega) (by change m+(d:ℤ)<L; omega)
  have hc'Row : c+(d:ℤ)∈row d k L := row_next hcRow (by omega) (by dsimp [c]; omega)
  have hc : c∈P := mem_filter.mpr ⟨row_mem_pool hd hcRow,hcr⟩
  have hc' : c+(d:ℤ)∈P := mem_filter.mpr ⟨row_mem_pool hd hc'Row,by omega⟩
  have hEnd : L≤c+2*(d:ℤ) := by
    by_contra! hh
    have hthirdRow := row_next hc'Row (by omega) (by omega)
    have hthird : c+2*(d:ℤ)∈P := by
      rw [show c+2*(d:ℤ)=c+(d:ℤ)+(d:ℤ) by ring]
      exact mem_filter.mpr ⟨row_mem_pool hd hthirdRow,by omega⟩
    have hnHalf : ¬IsHalfBoundary N e k t := fun h=>by have := h.2.1; omega
    obtain ⟨z,hz,hz',_,_,_⟩ := short_right_pair he ep (by omega : 2*e≤N) hnHalf
    have hg := pair3 (P:=P) hP dn en hc hc' hthird hz hz'
    have hne' : (e:ℤ)≠d := by exact_mod_cast Ne.symm hne
    rcases hg with h|h
    · exact hne' h
    · omega
  exact ⟨hc,hc',hcRow,hc'Row,(mem_row.mp hc'Row).2.1,hEnd⟩

theorem short_mid_rank {S : Finset ℕ} {N d : ℕ} {k : ℤ} {t : Bool}
    (hd : d∈S) (dp : 0<d) (ds : 2*d<N) (dl : N<3*d) :
    lastMiddle N d k-firstMiddle N d k=(d:ℤ)∨
      lastMiddle N d k-firstMiddle N d k=2*(d:ℤ) := by
  let b := firstMiddle N d k
  let c := lastMiddle N d k
  let L := phaseLength N t
  have hL := phaseLength_ge N t
  have hb := first_middle_spec (k:=k) hL hd dp (by omega : d≤N)
  have hc := last_middle_base (k:=k) hL hd dp (by omega : d≤N)
  have hbN := (mem_filter.mp hb.1).2.1
  change (N:ℤ)<b at hbN
  have hpN := (mem_filter.mp hb.2.2.1).2
  change b-(d:ℤ)≤(N:ℤ) at hpN
  have hcN := (mem_filter.mp hc.1).2.2
  change c≤2*(N:ℤ) at hcN
  have hds : 2*(d:ℤ)<N := by exact_mod_cast ds
  have hdl : (N:ℤ)<3*(d:ℤ) := by exact_mod_cast dl
  have dn : 0<(d:ℤ) := by exact_mod_cast dp
  have hbNext : b+(d:ℤ)∈row d k L := row_next hb.2.1 (by omega) (by omega)
  have hmid : b+(d:ℤ)∈middlePool S N k L :=
    mem_filter.mpr ⟨row_mem_pool hd hbNext,by omega,by omega⟩
  have hB := middle_le_last hL hd dp (by omega : d≤N) hmid hbNext
  change b+(d:ℤ)≤c at hB
  obtain ⟨q,hq⟩ := dvd_sub (mem_row.mp hc.2.1).2.2 (mem_row.mp hb.2.1).2.2
  have hq' : c-b=(d:ℤ)*q := by
    change k+c-(k+b)=(d:ℤ)*q at hq
    omega
  have hq1 : 1≤q := by
    by_contra! hn
    have h := mul_nonpos_of_nonneg_of_nonpos dn.le (show q≤0 by omega)
    omega
  have hq2 : q≤2 := by
    by_contra! hn
    have h := mul_le_mul_of_nonneg_left (show 3≤q by omega) dn.le
    rw [mul_comm (d:ℤ) 3] at h
    omega
  have he : q=1∨q=2 := by omega
  rcases he with rfl|rfl <;> simp_all [mul_comm,b,c]

set_option maxHeartbeats 2000000 in
/-- Pure endpoint arithmetic: small and large strict-short rows share
both outer sides. The smaller row must have three middle hits, the larger
two, and the outer ranks agree. -/
theorem four_templates {a A c C d e u v H : ℤ}
    (hd : 0<d) (hlt : d<e)
    (_ha : 0<a) (hA : 0<A) (haEnd : a≤d) (_hAEnd : A≤e)
    (hc : c+d<H) (hC : C+e<H) (hcEnd : H≤c+2*d) (hCEnd : H≤C+2*e)
    (hD : c-a=4*d∨c-a=5*d) (hE : C-A=4*e∨C-A=5*e)
    (hu : u=a∨u=a+d) (hu' : u=A∨u=A+e)
    (hv : v=c∨v=c+d) (hv' : v=C∨v=C+e) :
    (d=5*(e-d) ∧ e=6*(e-d) ∧ a=u ∧ A=u ∧ c=v-d ∧ C=v-e ∧ v-u=30*(e-d)) ∨
    (d=4*(e-d) ∧ e=5*(e-d) ∧ a=u ∧ A=u ∧ c=v ∧ C=v ∧ v-u=20*(e-d)) ∨
    (d=4*(e-d) ∧ e=5*(e-d) ∧ a=u-d ∧ A=u-e ∧ c=v-d ∧ C=v-e ∧ v-u=20*(e-d)) ∨
    (d=3*(e-d) ∧ e=4*(e-d) ∧ a=u-d ∧ A=u-e ∧ c=v ∧ C=v ∧ v-u=12*(e-d)) := by
  rcases hD with hD|hD <;> rcases hE with hE|hE <;>
    rcases hu with hu|hu <;> rcases hu' with hu'|hu' <;>
    rcases hv with hv|hv <;> rcases hv' with hv'|hv' <;> omega

def leftShape : Fin 4→Finset ℤ
  | 0 => {0,5,6}
  | 1 => {0,4,5}
  | 2 => {0,-4,-5}
  | _ => {0,-3,-4}
def rightShape : Fin 4→Finset ℤ
  | 0 => {30,25,24}
  | 1 => {20,24,25}
  | 2 => {20,16,15}
  | _ => {12,15,16}
def smallShape : Fin 4→ℤ
  | 0 => 5
  | 1 => 4
  | 2 => 4
  | _ => 3
def largeShape (i : Fin 4) : ℤ := smallShape i+1

def shapeGaps (i : Fin 4) : Finset ℤ :=
  (leftShape i ×ˢ rightShape i).image fun p=>p.2-p.1

def gapCandidates (i : Fin 4) : Finset ℤ :=
  (((shapeGaps i).image fun z=>3*z)∪((shapeGaps i).image fun z=>2*z)).filter
    fun z=>6*largeShape i<z ∧ z<18*smallShape i

def shortCandidates (i : Fin 4) : Finset ℤ :=
  ((leftShape i ×ˢ leftShape i).image fun p=>p.2-p.1).filter fun z=>0<z

theorem candidate_tables (i : Fin 4) :
    (gapCandidates i).card≤10 ∧ (shortCandidates i).card≤3 := by
  fin_cases i <;> decide +kernel

/-- Actual outer pools are forced to a translated, scaled template. -/
theorem actual_outer_templates {S : Finset ℕ} {N d e : ℕ} {k : ℤ} {t : Bool}
    (hl : (leftPool S N k (phaseLength N t)).card≤3)
    (hr : (rightPool S N k (phaseLength N t)).card≤3)
    (hd : d∈S) (he : e∈S) (dp : 0<d) (de : d<e) (es : 2*e<N) :
    ∃ i : Fin 4,∃ u : ℤ,∃ q : ℤ,0<q ∧ (d:ℤ)=q*smallShape i ∧ (e:ℤ)=q*largeShape i ∧
      N<3*d ∧ leftPool S N k (phaseLength N t)=(leftShape i).image (fun z=>u+q*z) ∧
      rightPool S N k (phaseLength N t)=(rightShape i).image (fun z=>u+q*z) := by
  let L := phaseLength N t
  let P := leftPool S N k L
  let Q := rightPool S N k L
  let a := firstMiddle N d k-2*(d:ℤ)
  let A := firstMiddle N e k-2*(e:ℤ)
  let c := lastMiddle N d k+(d:ℤ)
  let C := lastMiddle N e k+(e:ℤ)
  have ep : 0<e := by omega
  have ds : 2*d<N := by omega
  have dn : 0<(d:ℤ) := by exact_mod_cast dp
  have en : 0<(e:ℤ) := by exact_mod_cast ep
  have dlt : (d:ℤ)<(e:ℤ) := by exact_mod_cast de
  obtain ⟨ha,ha',_,_,haPos,haEnd,dlarge⟩ := short_left_data hl hd he dp ep ds es (ne_of_lt de)
  obtain ⟨hA,hA',_,_,hAPos,hAEnd,elarge⟩ := short_left_data hl he hd ep dp es ds (ne_of_gt de)
  obtain ⟨hc,hc',_,_,hcLt,hcEnd⟩ := short_right_data hr hd he dp ep ds es (ne_of_lt de) dlarge
  obtain ⟨hC,hC',_,_,hCLt,hCEnd⟩ := short_right_data hr he hd ep dp es ds (ne_of_gt de) elarge
  change a∈P at ha
  change a+(d:ℤ)∈P at ha'
  change A∈P at hA
  change A+(e:ℤ)∈P at hA'
  change c∈Q at hc
  change c+(d:ℤ)∈Q at hc'
  change C∈Q at hC
  change C+(e:ℤ)∈Q at hC'
  change 0<a at haPos
  change a≤(d:ℤ) at haEnd
  change 0<A at hAPos
  change A≤(e:ℤ) at hAEnd
  change c+(d:ℤ)<L at hcLt
  change L≤c+2*(d:ℤ) at hcEnd
  change C+(e:ℤ)<L at hCLt
  change L≤C+2*(e:ℤ) at hCEnd
  obtain ⟨u,hu,hu'⟩ := pairs_meet (P:=P) hl dn en ha ha' hA hA'
  obtain ⟨v,hv,hv'⟩ := pairs_meet (P:=Q) hr dn en hc hc' hC hC'
  have hD : c-a=4*(d:ℤ)∨c-a=5*(d:ℤ) := by
    have h := short_mid_rank (k:=k) (t:=t) hd dp ds dlarge
    dsimp [a,c]
    omega
  have hE : C-A=4*(e:ℤ)∨C-A=5*(e:ℤ) := by
    have h := short_mid_rank (k:=k) (t:=t) he ep es elarge
    dsimp [A,C]
    omega
  have hcases := four_templates dn dlt (a:=a) (A:=A) (c:=c) (C:=C) (u:=u) (v:=v) (H:=L)
    haPos hAPos haEnd hAEnd hcLt hCLt hcEnd hCEnd hD hE hu hu' hv hv'
  let q : ℤ := (e:ℤ)-(d:ℤ)
  have hq : 0<q := by dsimp [q]; omega
  have hfill (P' : Finset ℤ) (hP : P'.card≤3) (u x y : ℤ)
      (hu : u∈P') (hx : x∈P') (hy : y∈P')
      (hux : u≠x) (huy : u≠y) (hxy : x≠y) : P'={u,x,y} :=
    fill3 hP hux huy hxy hu hx hy
  rcases hcases with h|h|h|h
  · obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := h
    have hP : P={u,u+(d:ℤ),u+(e:ℤ)} := hfill P hl _ _ _ (by simpa [h3] using ha)
      (by simpa [h3] using ha') (by simpa [h4] using hA') (by omega) (by omega) (by omega)
    have hQ : Q={v,v-(d:ℤ),v-(e:ℤ)} := hfill Q hr _ _ _
      (by convert hc' using 1 <;> omega) (by simpa [h5] using hc) (by simpa [h6] using hC)
      (by omega) (by omega) (by omega)
    refine ⟨0,u,q,hq,?_,?_,dlarge,?_,?_⟩
    · change (d:ℤ)=q*5
      dsimp [q]; omega
    · change (e:ℤ)=q*6
      dsimp [q]; omega
    · change P=_
      rw [hP]
      have hx : u+q*(5)=u+(d:ℤ) := by dsimp [q]; omega
      have hy : u+q*(6)=u+(e:ℤ) := by dsimp [q]; omega
      simp [leftShape,hx,hy]
    · change Q=_
      rw [hQ]
      have hx : u+q*30=v := by dsimp [q]; omega
      have hy : u+q*25=v-(d:ℤ) := by dsimp [q]; omega
      have hz : u+q*24=v-(e:ℤ) := by dsimp [q]; omega
      simp [rightShape,hx,hy,hz]
  · obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := h
    have hP : P={u,u+(d:ℤ),u+(e:ℤ)} := hfill P hl _ _ _ (by simpa [h3] using ha)
      (by simpa [h3] using ha') (by simpa [h4] using hA') (by omega) (by omega) (by omega)
    have hQ : Q={v,v+(d:ℤ),v+(e:ℤ)} := hfill Q hr _ _ _ (by simpa [h5] using hc)
      (by simpa [h5] using hc') (by simpa [h6] using hC') (by omega) (by omega) (by omega)
    refine ⟨1,u,q,hq,?_,?_,dlarge,?_,?_⟩
    · change (d:ℤ)=q*4
      dsimp [q]; omega
    · change (e:ℤ)=q*5
      dsimp [q]; omega
    · change P=_
      rw [hP]
      have hx : u+q*(4)=u+(d:ℤ) := by dsimp [q]; omega
      have hy : u+q*(5)=u+(e:ℤ) := by dsimp [q]; omega
      simp [leftShape,hx,hy]
    · change Q=_
      rw [hQ]
      have hx : u+q*20=v := by dsimp [q]; omega
      have hy : u+q*24=v+(d:ℤ) := by dsimp [q]; omega
      have hz : u+q*25=v+(e:ℤ) := by dsimp [q]; omega
      simp [rightShape,hx,hy,hz]
  · obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := h
    have hP : P={u,u-(d:ℤ),u-(e:ℤ)} := hfill P hl _ _ _
      (by convert ha' using 1 <;> omega) (by simpa [h3] using ha) (by simpa [h4] using hA)
      (by omega) (by omega) (by omega)
    have hQ : Q={v,v-(d:ℤ),v-(e:ℤ)} := hfill Q hr _ _ _
      (by convert hc' using 1 <;> omega) (by simpa [h5] using hc) (by simpa [h6] using hC)
      (by omega) (by omega) (by omega)
    refine ⟨2,u,q,hq,?_,?_,dlarge,?_,?_⟩
    · change (d:ℤ)=q*4
      dsimp [q]; omega
    · change (e:ℤ)=q*5
      dsimp [q]; omega
    · change P=_
      rw [hP]
      have hx : u+ -(q*4)=u-(d:ℤ) := by dsimp [q]; omega
      have hy : u+ -(q*5)=u-(e:ℤ) := by dsimp [q]; omega
      simp [leftShape,hx,hy]
    · change Q=_
      rw [hQ]
      have hx : u+q*20=v := by dsimp [q]; omega
      have hy : u+q*16=v-(d:ℤ) := by dsimp [q]; omega
      have hz : u+q*15=v-(e:ℤ) := by dsimp [q]; omega
      simp [rightShape,hx,hy,hz]
  · obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := h
    have hP : P={u,u-(d:ℤ),u-(e:ℤ)} := hfill P hl _ _ _
      (by convert ha' using 1 <;> omega) (by simpa [h3] using ha) (by simpa [h4] using hA)
      (by omega) (by omega) (by omega)
    have hQ : Q={v,v+(d:ℤ),v+(e:ℤ)} := hfill Q hr _ _ _ (by simpa [h5] using hc)
      (by simpa [h5] using hc') (by simpa [h6] using hC') (by omega) (by omega) (by omega)
    refine ⟨3,u,q,hq,?_,?_,dlarge,?_,?_⟩
    · change (d:ℤ)=q*3
      dsimp [q]; omega
    · change (e:ℤ)=q*4
      dsimp [q]; omega
    · change P=_
      rw [hP]
      have hx : u+ -(q*3)=u-(d:ℤ) := by dsimp [q]; omega
      have hy : u+ -(q*4)=u-(e:ℤ) := by dsimp [q]; omega
      simp [leftShape,hx,hy]
    · change Q=_
      rw [hQ]
      have hx : u+q*12=v := by dsimp [q]; omega
      have hy : u+q*15=v+(d:ℤ) := by dsimp [q]; omega
      have hz : u+q*16=v+(e:ℤ) := by dsimp [q]; omega
      simp [rightShape,hx,hy,hz]

/-- Every long nonaligned step pays an outer difference, with multiplier
two for a one-center row and three for a double-center row. -/
theorem long_outer_gap {S : Finset ℕ} {N d : ℕ} {k : ℤ} {t : Bool}
    (hd : d∈S) (dp : 0<d) (du : d<N) (dl : N<2*d) :
    ∃ l∈leftPool S N k (phaseLength N t),∃ r∈rightPool S N k (phaseLength N t),
      r-l=2*(d:ℤ)∨r-l=3*(d:ℤ) := by
  by_cases hm : MultiMiddle S N d k (phaseLength N t)
  · let b := firstMiddle N d k
    have hL := phaseLength_ge N t
    have hb := first_middle_spec (k:=k) hL hd dp du.le
    have hsecond := first_middle_second (k:=k) hL hd dp du.le hm
    have hsecN := (mem_filter.mp hsecond).2.2
    change b+(d:ℤ)≤2*(N:ℤ) at hsecN
    have hbN := (mem_filter.mp hb.1).2.1
    change (N:ℤ)<b at hbN
    have dn : 0<(d:ℤ) := by exact_mod_cast dp
    have hdu : (d:ℤ)<N := by exact_mod_cast du
    have hdl : (N:ℤ)<2*(d:ℤ) := by exact_mod_cast dl
    have hnext : b+(d:ℤ)∈row d k (phaseLength N t) := row_next hb.2.1 (by omega) (by omega)
    have hright : b+(d:ℤ)+(d:ℤ)∈row d k (phaseLength N t) := row_next hnext (by omega) (by omega)
    exact ⟨b-(d:ℤ),hb.2.2.1,b+(d:ℤ)+(d:ℤ),
      mem_filter.mpr ⟨row_mem_pool hd hright,by omega⟩,Or.inr (by ring)⟩
  · have ha : ¬IsAligned N d k t := fun h=>by have := h.2.1; omega
    obtain ⟨b,_,hl,hr⟩ := single_middle_triple hd dp du.le hm ha
    exact ⟨b-(d:ℤ),hl,b+(d:ℤ),hr,Or.inl (by ring)⟩

theorem labels_at_most14 {S : Finset ℕ} {N d e : ℕ} {k : ℤ} {t : Bool}
    (hl : (leftPool S N k (phaseLength N t)).card≤3)
    (hr : (rightPool S N k (phaseLength N t)).card≤3)
    (steps : ∀ f∈S,0<f∧f≤N) (hd : d∈S) (he : e∈S) (de : d<e) (es : 2*e<N) :
    S.card≤14 := by
  classical
  obtain ⟨i,u,q,hq,hdq,heq,hN,hL,hR⟩ :=
    actual_outer_templates hl hr hd he (steps d hd).1 de es
  let U := S.filter fun f=>2*f≤N
  let T := S.filter fun f=>N<2*f ∧ f<N
  have hU : U.card≤(shortCandidates i).card := by
    have hx (f : ℕ) (hf : f∈U) : ∃ z∈shortCandidates i,(f:ℤ)=q*z := by
      have hfS := (mem_filter.mp hf).1
      obtain ⟨l,hl',hl''⟩ := short_left_pair (k:=k) (phaseLength_ge N t) hfS
        (steps f hfS).1 (mem_filter.mp hf).2
      rw [hL] at hl' hl''
      obtain ⟨a,ha,heA⟩ := mem_image.mp hl'
      obtain ⟨b,hb,heB⟩ := mem_image.mp hl''
      have heq' : (f:ℤ)=q*(b-a) := by rw [mul_sub]; linarith
      have hfPos : 0<(f:ℤ) := by exact_mod_cast (steps f hfS).1
      have hbPos : 0<b-a := by
        by_contra! hn
        have hh := mul_nonpos_of_nonneg_of_nonpos hq.le hn
        linarith
      exact ⟨b-a,mem_filter.mpr ⟨mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩,hbPos⟩,heq'⟩
    let f : ℕ→ℤ := fun a=>if h : a∈U then Classical.choose (hx a h) else 0
    have hf (a : ℕ) (ha : a∈U) : f a∈shortCandidates i ∧ (a:ℤ)=q*f a := by
      simp only [f,dif_pos ha]
      exact Classical.choose_spec (hx a ha)
    exact card_le_card_of_injOn f (fun a ha=>(hf a ha).1) (by
      intro a ha b hb h
      have h1 := (hf a ha).2
      have h2 := (hf b hb).2
      rw [h] at h1
      omega)
  have hT : T.card≤(gapCandidates i).card := by
    have hx (f : ℕ) (hf : f∈T) : ∃ z∈gapCandidates i,6*(f:ℤ)=q*z := by
      have hfS := (mem_filter.mp hf).1
      have hfl := (mem_filter.mp hf).2.1
      have hfu := (mem_filter.mp hf).2.2
      obtain ⟨l,hl',r,hr',hgap⟩ := long_outer_gap hfS (steps f hfS).1 hfu hfl
      rw [hL] at hl'
      rw [hR] at hr'
      obtain ⟨a,ha,heA⟩ := mem_image.mp hl'
      obtain ⟨b,hb,heB⟩ := mem_image.mp hr'
      have hD : b-a∈shapeGaps i := mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩
      have hDiff : r-l=q*(b-a) := by rw [mul_sub]; linarith
      have hfN : (f:ℤ)<N := by exact_mod_cast hfu
      have hfL : (N:ℤ)<2*(f:ℤ) := by exact_mod_cast hfl
      have hNs : (N:ℤ)<3*(d:ℤ) := by exact_mod_cast hN
      have hNe : 2*(e:ℤ)<N := by exact_mod_cast es
      have aux (z : ℤ) (hz : z∈((shapeGaps i).image fun p=>3*p)∪((shapeGaps i).image fun p=>2*p))
          (h : 6*(f:ℤ)=q*z) : z∈gapCandidates i := by
        refine mem_filter.mpr ⟨hz,?_,?_⟩
        · by_contra! hn
          have hh := mul_le_mul_of_nonneg_left hn hq.le
          rw [mul_left_comm q 6,←heq] at hh
          omega
        · by_contra! hn
          have hh := mul_le_mul_of_nonneg_left hn hq.le
          rw [mul_left_comm q 18,←hdq] at hh
          omega
      rcases hgap with h|h
      · have hh : 6*(f:ℤ)=q*(3*(b-a)) := by rw [mul_left_comm q 3,←hDiff]; omega
        exact ⟨_,aux _ (mem_union.mpr (Or.inl (mem_image_of_mem _ hD))) hh,hh⟩
      · have hh : 6*(f:ℤ)=q*(2*(b-a)) := by rw [mul_left_comm q 2,←hDiff]; omega
        exact ⟨_,aux _ (mem_union.mpr (Or.inr (mem_image_of_mem _ hD))) hh,hh⟩
    let f : ℕ→ℤ := fun a=>if h : a∈T then Classical.choose (hx a h) else 0
    have hf (a : ℕ) (ha : a∈T) : f a∈gapCandidates i ∧ 6*(a:ℤ)=q*f a := by
      simp only [f,dif_pos ha]
      exact Classical.choose_spec (hx a ha)
    exact card_le_card_of_injOn f (fun a ha=>(hf a ha).1) (by
      intro a ha b hb h
      have h1 := (hf a ha).2
      have h2 := (hf b hb).2
      rw [h] at h1
      omega)
  have hCover : S⊆(U∪T)∪{N} := by
    intro f hf
    by_cases h : 2*f≤N
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hf,h⟩))))
    by_cases h' : f<N
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hf,by omega,h'⟩))))
    exact mem_union.mpr (Or.inr (mem_singleton.mpr (by have := (steps f hf).2; omega)))
  have h1 := card_le_card hCover
  have h2 := card_union_le U T
  have h3 := card_union_le (U∪T) ({N}:Finset ℕ)
  rw [card_singleton] at h3
  have ht := candidate_tables i
  omega

/-- Actual natural-window profile cut, both phase conventions. -/
theorem actual_two_short_three_outer {S M : Finset ℕ} {N d e : ℕ} {x : ℝ}
    (hx : 1≤x) (steps : ∀ f∈S,0<f∧f≤N)
    (marks : ∀ m : ℕ, m∈M ↔ x<(m:ℝ) ∧ (m:ℝ)<x+3*(N:ℝ) ∧ ∃ f∈S,f∣m)
    (hl : (M.filter fun y : ℕ=>(y:ℝ)≤x+(N:ℝ)).card≤3)
    (hr : (M.filter fun y : ℕ=>x+2*(N:ℝ)<(y:ℝ)).card≤3)
    (hd : d∈S) (he : e∈S) (de : d<e) (es : 2*e<N) : S.card≤14 := by
  classical
  obtain ⟨k,t,hphase⟩ := phase_exists x
  have hL : (M.filter fun (y : ℕ) => (y:ℝ)≤x+(N:ℝ)).card=
      (leftPool S N k (phaseLength N t)).card := by
    apply actual_filtered_card hx hphase marks
    intro y
    exact_mod_cast (phase_cut_interval (m:=(y:ℤ)) (u:=(N:ℤ)) hphase)
  have hR : (M.filter fun (y : ℕ) => x+2*(N:ℝ)<(y:ℝ)).card=
      (rightPool S N k (phaseLength N t)).card := by
    apply actual_filtered_card hx hphase marks
    intro y
    have hh := phase_cut_interval (m:=(y:ℤ)) (u:=2*(N:ℤ)) hphase
    have hh' : (y:ℝ)≤x+2*(N:ℝ) ↔ (y:ℤ)-k≤2*(N:ℤ) := by exact_mod_cast hh
    simpa only [not_le] using not_congr hh'
  exact labels_at_most14 (by rw [←hL]; exact hl) (by rw [←hR]; exact hr) steps hd he de es

def controlS : Finset ℕ := {5,6}
set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem nonvacuous_control :
    (leftPool controlS 13 25 (phaseLength 13 false)).card=3 ∧
    (middlePool controlS 13 25 (phaseLength 13 false)).card=5 ∧
    (rightPool controlS 13 25 (phaseLength 13 false)).card=3 := by decide +kernel

#print axioms pair3
#print axioms fill3
#print axioms pairs_meet
#print axioms short_left_data
#print axioms short_right_data
#print axioms short_mid_rank
#print axioms four_templates
#print axioms candidate_tables
#print axioms actual_outer_templates
#print axioms long_outer_gap
#print axioms labels_at_most14
#print axioms actual_two_short_three_outer
#print axioms nonvacuous_control
end Tyler650.TwoShort
