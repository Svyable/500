import Rank546ClosedReplay

namespace Tyler650.Rank546Coverage
open Finset

theorem band_546_fifteen_single_no_double (hClosed : CoverageClosed) {L M R T : Finset ℝ}
    (hL : L.card=5) (hM : M.card=4) (hR : R.card=6) (hT : T.card=15)
    (hleft : ∀ a∈L, ∀ b∈M, a < b) (hright : ∀ b∈M, ∀ c∈R, b < c)
    (single : ∀ d∈T, ∃ b∈M, b-d∈L ∧ b+d∈R)
    {start finish N d₀ : ℝ} (hWidth : 3*N ≤ finish-start)
    (hSteps : ∀ d∈T, d ≤ N)
    (hLeftEnd : ∃ a∈L, a-start ≤ d₀)
    (hRightEnd : ∃ c∈R, finish-c ≤ d₀)
    (hDouble : ∃ b₁∈M, ∃ b₂∈M, d₀ ≤ b₂-b₁) : False := by
  classical
  let u := L.orderEmbOfFin hL
  let v := M.orderEmbOfFin hM
  let w := R.orderEmbOfFin hR
  let left (i : ℕ) : ℝ := if hi : i < 5 then u ⟨4-i,by omega⟩ else 0
  let mid (i : ℕ) : ℝ := if hi : i < 4 then v ⟨i,hi⟩ else 0
  let right (i : ℕ) : ℝ := if hi : i < 6 then w ⟨i,hi⟩ else 0
  have leftMem (i : ℕ) (hi : i < 5) : left i∈L := by
    simp only [left,dif_pos hi]
    exact L.orderEmbOfFin_mem hL _
  have midMem (i : ℕ) (hi : i < 4) : mid i∈M := by
    simp only [mid,dif_pos hi]
    exact M.orderEmbOfFin_mem hM _
  have rightMem (i : ℕ) (hi : i < 6) : right i∈R := by
    simp only [right,dif_pos hi]
    exact R.orderEmbOfFin_mem hR _
  have leftAnti (i j : ℕ) (hi : i < 5) (hj : j < 5) (hij : i < j) : left j < left i := by
    simp only [left,dif_pos hi,dif_pos hj]
    apply u.strictMono
    change 4-j < 4-i
    omega
  have midMono (i j : ℕ) (hi : i < 4) (hj : j < 4) (hij : i < j) : mid i < mid j := by
    simp only [mid,dif_pos hi,dif_pos hj]
    exact v.strictMono hij
  have rightMono (i j : ℕ) (hi : i < 6) (hj : j < 6) (hij : i < j) : right i < right j := by
    simp only [right,dif_pos hi,dif_pos hj]
    exact w.strictMono hij
  have leftPre (a : ℝ) (ha : a∈L) : ∃ i < 5, left i=a := by
    rw [←image_orderEmbOfFin_univ L hL] at ha
    obtain ⟨i,_,he⟩ := mem_image.mp ha
    refine ⟨4-i.val,by omega,?_⟩
    simp only [left,dif_pos (show 4-i.val < 5 by omega)]
    have heq : (⟨4-(4-i.val),by omega⟩:Fin 5)=i := by
      apply Fin.ext
      change 4-(4-i.val)=i.val
      omega
    rw [heq]
    exact he
  have midPre (a : ℝ) (ha : a∈M) : ∃ i < 4, mid i=a := by
    rw [←image_orderEmbOfFin_univ M hM] at ha
    obtain ⟨i,_,he⟩ := mem_image.mp ha
    exact ⟨i.val,i.isLt,by simpa [mid,i.isLt] using he⟩
  have rightPre (a : ℝ) (ha : a∈R) : ∃ i < 6, right i=a := by
    rw [←image_orderEmbOfFin_univ R hR] at ha
    obtain ⟨i,_,he⟩ := mem_image.mp ha
    exact ⟨i.val,i.isLt,by simpa [right,i.isLt] using he⟩
  let b : ℝ→ℝ := fun d => if hd : d∈T then Classical.choose (single d hd) else 0
  have hb (d : ℝ) (hd : d∈T) : b d∈M ∧ b d-d∈L ∧ b d+d∈R := by
    simp only [b,dif_pos hd]
    exact Classical.choose_spec (single d hd)
  let il : ℝ→ℕ := fun d => if hd : d∈T then Classical.choose (leftPre (b d-d) (hb d hd).2.1) else 0
  let im : ℝ→ℕ := fun d => if hd : d∈T then Classical.choose (midPre (b d) (hb d hd).1) else 0
  let ir : ℝ→ℕ := fun d => if hd : d∈T then Classical.choose (rightPre (b d+d) (hb d hd).2.2) else 0
  have hil (d : ℝ) (hd : d∈T) : il d < 5 ∧ left (il d)=b d-d := by
    simp only [il,dif_pos hd]
    exact Classical.choose_spec (leftPre (b d-d) (hb d hd).2.1)
  have him (d : ℝ) (hd : d∈T) : im d < 4 ∧ mid (im d)=b d := by
    simp only [im,dif_pos hd]
    exact Classical.choose_spec (midPre (b d) (hb d hd).1)
  have hir (d : ℝ) (hd : d∈T) : ir d < 6 ∧ right (ir d)=b d+d := by
    simp only [ir,dif_pos hd]
    exact Classical.choose_spec (rightPre (b d+d) (hb d hd).2.2)
  let cell (d : ℝ) : ℕ := 4*il d+im d
  have cellBound (d : ℝ) (hd : d∈T) :
      cell d < 20 ∧ cell d/4=il d ∧ cell d%4=im d := by
    have h1 := (hil d hd).1
    have h2 := (him d hd).1
    dsimp [cell]
    omega
  have cellInj : Set.InjOn cell T := by
    intro d hd e he h
    have h1 := cellBound d (mem_coe.mp hd)
    have h2 := cellBound e (mem_coe.mp he)
    have hl : il d=il e := by omega
    have hm : im d=im e := by omega
    have hld := (hil d (mem_coe.mp hd)).2
    have hle := (hil e (mem_coe.mp he)).2
    have hmd := (him d (mem_coe.mp hd)).2
    have hme := (him e (mem_coe.mp he)).2
    rw [hl] at hld
    rw [hm] at hmd
    linarith
  let F := T.image cell
  have hFcard : F.card=15 := by
    dsimp [F]
    rw [card_image_of_injOn cellInj,hT]
  have hFsub : F⊆range 20 := by
    intro p hp
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hp
    exact mem_range.mpr (cellBound d hd).1
  let H := range 20 \ F
  have hHcard : H.card=5 := by
    have h := card_sdiff_add_card_eq_card hFsub
    change H.card+F.card=(range 20).card at h
    rw [card_range,hFcard] at h
    omega
  have hHsub : H⊆range 20 := sdiff_subset
  have present (p : ℕ) (hp : p < 20) (hne : p∉H) : p∈F := by
    by_contra! hn
    exact hne (mem_sdiff.mpr ⟨mem_range.mpr hp,hn⟩)
  let dAt : ℕ→ℝ := fun p => if hp : p∈F then Classical.choose (mem_image.mp hp) else 0
  have dSpec (p : ℕ) (hp : p∈F) : dAt p∈T ∧ cell (dAt p)=p := by
    simp only [dAt,dif_pos hp]
    exact Classical.choose_spec (mem_image.mp hp)
  let f : ℕ→ℕ := fun p => if p∈F then ir (dAt p) else 6
  have fSpec (p : ℕ) (hp : p∈F) : f p=ir (dAt p) := by simp [f,hp]
  have coord (p : ℕ) (hp : p∈F) :
      left (p/4)=b (dAt p)-dAt p ∧ mid (p%4)=b (dAt p) ∧
        right (f p)=b (dAt p)+dAt p := by
    have hs := dSpec p hp
    have hc := cellBound (dAt p) hs.1
    rw [hs.2] at hc
    rw [hc.2.1,hc.2.2,fSpec p hp]
    exact ⟨(hil _ hs.1).2,(him _ hs.1).2,(hir _ hs.1).2⟩
  have fBound (p : ℕ) (hp : p∈F) : f p < 6 := by
    rw [fSpec p hp]
    exact (hir _ (dSpec p hp).1).1

  let x : ℕ→ℝ := fun i => if i < 5 then left (4-i) else if i < 9 then mid (i-5) else right (i-9)
  have xL (i : ℕ) (hi : i < 5) : x (4-i)=left i := by
    simp [x,show 4-i < 5 by omega,show 4-(4-i)=i by omega]
  have xM (i : ℕ) (hi : i < 4) : x (5+i)=mid i := by
    simp [x,show ¬(5+i < 5) by omega,show 5+i < 9 by omega]
  have xR (i : ℕ) (hi : i < 6) : x (9+i)=right i := by
    simp [x,show ¬(9+i < 5) by omega,show ¬(9+i < 9) by omega]
  have ordered (i : ℕ) (hi : i < 14) : x i < x (i+1) := by
    by_cases h : i < 4
    · have h' := leftAnti (4-(i+1)) (4-i) (by omega) (by omega) (by omega)
      simp [x,show i < 5 by omega,show i+1 < 5 by omega]
      simpa only [show 4-(i+1)=3-i by omega] using h'
    · by_cases he : i=4
      · subst i
        have h' := hleft _ (leftMem 0 (by decide)) _ (midMem 0 (by decide))
        simpa [x] using h'
      · by_cases hm : i < 8
        · have h' := midMono (i-5) (i+1-5) (by omega) (by omega) (by omega)
          simp [x,show ¬(i < 5) by omega,show i < 9 by omega,show ¬(i+1 < 5) by omega,show i+1 < 9 by omega]
          exact h'
        · by_cases he' : i=8
          · subst i
            have h' := hright _ (midMem 3 (by decide)) _ (rightMem 0 (by decide))
            simpa [x] using h'
          · have h' := rightMono (i-9) (i+1-9) (by omega) (by omega) (by omega)
            simp [x,show ¬(i < 5) by omega,show ¬(i < 9) by omega,show ¬(i+1 < 5) by omega,show ¬(i+1 < 9) by omega]
            exact h'
  have strict (i j : ℕ) : i < j → j < 15 → x i < x j := by
    induction j with
    | zero => intro h; omega
    | succ j ih =>
      intro h hj
      by_cases he : i=j
      · subst i
        exact ordered j (by omega)
      · exact lt_trans (ih (by omega) (by omega)) (ordered j (by omega))
  have markInj (i : ℕ) (hi : i < 15) (j : ℕ) (hj : j < 15) (he : x i=x j) : i=j := by
    by_contra! hn
    rcases lt_or_gt_of_ne hn with h|h
    · exact (ne_of_lt (strict i j h hj)) he
    · exact (ne_of_lt (strict j i h hi)) he.symm
  have hole (p : ℕ) (hp : p < 20) (hh : p∈H) : f p=6 := by
    simp [f,(mem_sdiff.mp hh).2]
  have rangeF (p : ℕ) (hp : p < 20) (hh : p∉H) : f p < 6 := fBound p (present p hp hh)
  have mono (p q : ℕ) (hpq : p < q) (hq : q < 20) (hp' : p∉H) (hq' : q∉H)
      (hsame : comparable p q) : f p < f q := by
    have hp : p < 20 := by omega
    have hP := present p hp hp'
    have hQ := present q hq hq'
    have hcp := coord p hP
    have hcq := coord q hQ
    have hfp := fBound p hP
    have hfq := fBound q hQ
    have hrightlt : right (f p) < right (f q) := by
      rcases hsame with hrow|hcol
      · have hm := midMono (p%4) (q%4) (by omega) (by omega) (by omega)
        rw [hrow,hcq.1] at hcp
        linarith [hcp.1,hcp.2.1,hcp.2.2,hcq.2.1,hcq.2.2]
      · have hl := leftAnti (p/4) (q/4) (by omega) (by omega) (by omega)
        rw [hcol,hcq.2.1] at hcp
        linarith [hcp.1,hcp.2.1,hcp.2.2,hcq.1,hcq.2.2]
    by_contra! hn
    rcases lt_or_eq_of_le hn with ht|ht
    · exact (lt_asymm hrightlt (rightMono _ _ hfq hfp ht))
    · rw [ht] at hrightlt
      exact lt_irrefl _ hrightlt
  have occupied (p : ℕ) (hp : p < 20) (hf : f p < 6) : p∈F := by
    by_contra! hn
    have he : f p=6 := by simp [f,hn]
    omega
  have ap (p : ℕ) (hp : p < 20) (hf : f p < 6) :
      x (4-p/4)-2*x (5+p%4)+x (9+f p)=0 := by
    have hP := occupied p hp hf
    have hc := coord p hP
    rw [xL _ (by omega),xM _ (by omega),xR _ hf]
    linarith [hc.1,hc.2.1,hc.2.2]
  have stepEq (p : ℕ) (hp : p < 20) (hf : f p < 6) :
      x (5+p%4)-x (4-p/4)=dAt p := by
    have hc := coord p (occupied p hp hf)
    rw [xL _ (by omega),xM _ (by omega)]
    linarith [hc.1,hc.2.1]
  have stepInj (p : ℕ) (hp : p < 20) (q : ℕ) (hq : q < 20)
      (hf : f p < 6) (hf' : f q < 6)
      (he : x (5+p%4)-x (4-p/4)=x (5+q%4)-x (4-q/4)) : p=q := by
    rw [stepEq p hp hf,stepEq q hq hf'] at he
    have h1 := (dSpec p (occupied p hp hf)).2
    have h2 := (dSpec q (occupied q hq hf')).2
    rw [he] at h1
    exact h1.symm.trans h2
  have safe := safe_prefix f x ap markInj stepInj
  have hc := coverage_to_survivors hClosed H hHsub hHcard f hole rangeF mono safe
  obtain ⟨c,hc,he⟩ := List.mem_map.mp hc
  have he' (p : ℕ) (hp : p < 20) : Tyler650.Rank546.atRank c p=f p := by
    change Tyler650.Rank546Support.atRank c.ranks p=f p
    rw [he]
    exact prefix_at f hp
  obtain ⟨a,ha,hEnd⟩ := hLeftEnd
  obtain ⟨i,hi,hia⟩ := leftPre a ha
  have hLeft : x 0-start ≤ d₀ := by
    have h0 : x 0=left 4 := by simpa using xL 4 (by decide)
    have hle : left 4 ≤ left i := by
      by_cases h : i=4
      · rw [h]
      · exact (leftAnti i 4 hi (by decide) (by omega)).le
    linarith
  obtain ⟨a',ha',hEnd'⟩ := hRightEnd
  obtain ⟨j,hj,hja⟩ := rightPre a' ha'
  have hRight : finish-x 14 ≤ d₀ := by
    have h14 : x 14=right 5 := by simpa using xR 5 (by decide)
    have hle : right j ≤ right 5 := by
      by_cases h : j=5
      · rw [h]
      · exact (rightMono j 5 hj (by decide) (by omega)).le
    linarith
  obtain ⟨b₁,hb₁,b₂,hb₂,hD⟩ := hDouble
  obtain ⟨u,hu,heu⟩ := midPre b₁ hb₁
  obtain ⟨v,hv,hev⟩ := midPre b₂ hb₂
  have hD' : d₀ ≤ x 8-x 5 := by
    have h5 : x 5=mid 0 := by simpa using xM 0 (by decide)
    have h8 : x 8=mid 3 := by simpa using xM 3 (by decide)
    have hu' : mid 0 ≤ mid u := by
      by_cases h : u=0
      · rw [h]
      · exact (midMono 0 u (by decide) hu (by omega)).le
    have hv' : mid v ≤ mid 3 := by
      by_cases h : v=3
      · rw [h]
      · exact (midMono v 3 hv (by decide) (by omega)).le
    linarith
  apply Tyler650.Rank546.survivor_no_double c x hc
    (start:=start) (finish:=finish) (N:=N) (d:=d₀)
  · intro p hp
    rw [he' p hp]
    by_cases h : p∈H
    · exact Or.inr (hole p hp h)
    · exact Or.inl (rangeF p hp h)
  · intro p hp hn
    rw [he' p hp] at hn ⊢
    exact ap p hp (rangeF p hp (by intro h; exact hn (hole p hp h)))
  · exact ordered
  · exact hWidth
  · intro p hp hn
    rw [he' p hp] at hn
    have hf := rangeF p hp (by intro h; exact hn (hole p hp h))
    rw [stepEq p hp hf]
    exact hSteps _ (dSpec p (occupied p hp hf)).1
  · exact hLeft
  · exact hRight
  · exact hD'

/-- Actual band consumer: fifteen center-single rows and a full
twice-middle row whose first and last marks meet the endpoint gap.
The latter two facts are the full-row extraction obligations. -/
theorem actual_546_fifteen_single_no_double (hClosed : CoverageClosed)
    {x N d₀ : ℝ} {Pool T : Finset ℝ}
    (hL : (Pool.filter fun y => y ≤ x+N).card=5)
    (hM : (Pool.filter fun y => x+N < y ∧ y ≤ x+2*N).card=4)
    (hR : (Pool.filter fun y => x+2*N < y).card=6)
    (hT : T.card=15)
    (hSingle : ∀ d∈T, ∃ b∈Pool, x+N < b ∧ b ≤ x+2*N ∧
      b-d∈Pool ∧ b-d ≤ x+N ∧ b+d∈Pool ∧ x+2*N < b+d)
    (hSteps : ∀ d∈T, d ≤ N)
    (hLeftEnd : ∃ y∈Pool, y-x ≤ d₀)
    (hRightEnd : ∃ y∈Pool, x+3*N-y ≤ d₀)
    (hDouble : ∃ a∈Pool, ∃ b∈Pool,
      x+N < a ∧ a ≤ x+2*N ∧ x+N < b ∧ b ≤ x+2*N ∧ d₀≤b-a) : False := by
  obtain ⟨a,ha,b,hb,ha₁,ha₂,hb₁,hb₂,hd⟩ := hDouble
  have hdN : d₀<N := by linarith
  apply band_546_fifteen_single_no_double hClosed hL hM hR hT
    (start:=x) (finish:=x+3*N) (N:=N) (d₀:=d₀)
  · intro a ha b hb
    have h1 := (mem_filter.mp ha).2
    have h2 := (mem_filter.mp hb).2.1
    linarith
  · intro b hb c hc
    have h1 := (mem_filter.mp hb).2.2
    have h2 := (mem_filter.mp hc).2
    linarith
  · intro d hd
    obtain ⟨b,hb,h1,h2,hl,hl',hr,hr'⟩ := hSingle d hd
    exact ⟨b,mem_filter.mpr ⟨hb,h1,h2⟩,mem_filter.mpr ⟨hl,hl'⟩,mem_filter.mpr ⟨hr,hr'⟩⟩
  · linarith
  · exact hSteps
  · obtain ⟨y,hy,he⟩ := hLeftEnd
    exact ⟨y,mem_filter.mpr ⟨hy,by linarith⟩,he⟩
  · obtain ⟨y,hy,he⟩ := hRightEnd
    exact ⟨y,mem_filter.mpr ⟨hy,by linarith⟩,he⟩
  · exact ⟨a,mem_filter.mpr ⟨ha,ha₁,ha₂⟩,b,mem_filter.mpr ⟨hb,hb₁,hb₂⟩,hd⟩

theorem actual_546_fifteen_single_no_double_closed
    {x N d₀ : ℝ} {Pool T : Finset ℝ}
    (hL : (Pool.filter fun y => y ≤ x+N).card=5)
    (hM : (Pool.filter fun y => x+N < y ∧ y ≤ x+2*N).card=4)
    (hR : (Pool.filter fun y => x+2*N < y).card=6)
    (hT : T.card=15)
    (hSingle : ∀ d∈T, ∃ b∈Pool, x+N < b ∧ b ≤ x+2*N ∧
      b-d∈Pool ∧ b-d ≤ x+N ∧ b+d∈Pool ∧ x+2*N < b+d)
    (hSteps : ∀ d∈T, d ≤ N)
    (hLeftEnd : ∃ y∈Pool, y-x ≤ d₀)
    (hRightEnd : ∃ y∈Pool, x+3*N-y ≤ d₀)
    (hDouble : ∃ a∈Pool, ∃ b∈Pool,
      x+N < a ∧ a ≤ x+2*N ∧ x+N < b ∧ b ≤ x+2*N ∧ d₀≤b-a) : False := actual_546_fifteen_single_no_double coverage_closed hL hM hR hT hSingle hSteps hLeftEnd hRightEnd hDouble

#print axioms actual_546_fifteen_single_no_double_closed
#print axioms band_546_fifteen_single_no_double
#print axioms actual_546_fifteen_single_no_double
end Tyler650.Rank546Coverage
