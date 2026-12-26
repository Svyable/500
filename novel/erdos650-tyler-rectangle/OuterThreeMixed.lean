import OuterThreeRatioReplay
import TwoShortOuterReplay

/-! # Three outer marks on each side: complete mixed-row inventory cut.
The actual fork consumer keeps the common origin and both open-window
phases. The affine layer is stronger: it needs only exact outer and
middle mark incidences, distinct single-row steps, and the long-step
inequalities. All middle coordinates are scaled by six. -/

open Finset Tyler650.WindowSymmetry Tyler650.ThreeMiddle
namespace Tyler650.OuterThree
abbrev Cell := ℤ×ℤ

def mid (p : Cell) : ℤ := 3*(p.1+p.2)
def low (p : Cell) : ℤ := 2*(2*p.1+p.2)
def high (p : Cell) : ℤ := 2*(p.1+2*p.2)
def diff (p : Cell) : ℤ := p.2-p.1

/-- Crossing two distinct equal midpoints produces two distinct
equal-difference cells. -/
theorem cross_of_mid {L R : Finset ℤ} {x y : Cell}
    (hx : x∈L×ˢR) (hy : y∈L×ˢR) (h : mid x=mid y) (hne : x≠y) :
    let a : Cell := (x.1,y.2)
    let b : Cell := (y.1,x.2)
    a∈L×ˢR  ∧  b∈L×ˢR  ∧  a≠b  ∧  diff a=diff b := by
  obtain ⟨hxL,hxR⟩ := mem_product.mp hx
  obtain ⟨hyL,hyR⟩ := mem_product.mp hy
  have h1 : x.1≠y.1 := by
    intro he
    apply hne
    exact Prod.ext he (by unfold mid at h; omega)
  exact ⟨mem_product.mpr ⟨hxL,hyR⟩,mem_product.mpr ⟨hyL,hxR⟩,
    fun he=>by
      have hh := congrArg (fun p : Cell=>p.1) he
      exact h1 hh,by unfold mid at h; simp [diff]; omega⟩

theorem full_mid_injective {L R : Finset ℤ}
    (hD : Set.InjOn diff (↑(L×ˢR) : Set Cell)) :
    Set.InjOn mid (↑(L×ˢR) : Set Cell) := by
  intro x hx y hy h
  by_contra hn
  obtain ⟨ha,hb,hab,he⟩ := cross_of_mid hx hy h hn
  exact hab (hD ha hb he)

/-- With at most one missing outer cell, every midpoint collision is
the crossed pair of a unique missing cell and a unique selected cell. -/
theorem crossed_hole {L R : Finset ℤ} {E : Finset Cell}
    (sub : E⊆L×ˢR) (holes : ((L×ˢR)\E).card≤1)
    (hD : Set.InjOn diff (↑E : Set Cell))
    {x y : Cell} (hx : x∈E) (hy : y∈E) (h : mid x=mid y) (hne : x≠y) :
    ∃ a∈(L×ˢR)\E,∃ b∈E,diff a=diff b  ∧ 
      ((x=(a.1,b.2) ∧ y=(b.1,a.2))∨(y=(a.1,b.2) ∧ x=(b.1,a.2))) := by
  let c : Cell := (x.1,y.2)
  let d : Cell := (y.1,x.2)
  obtain ⟨hc,hd,hcd,hgap⟩ := cross_of_mid (sub hx) (sub hy) h hne
  change c∈L×ˢR at hc
  change d∈L×ˢR at hd
  change c≠d at hcd
  change diff c=diff d at hgap
  by_cases hce : c∈E
  · have hde : d∉E := fun hh=>hcd (hD hce hh hgap)
    exact ⟨d,mem_sdiff.mpr ⟨hd,hde⟩,c,hce,hgap.symm,Or.inr ⟨by simp [d,c],by simp [d,c]⟩⟩
  · have hde : d∈E := by
      by_contra hh
      exact hcd (card_le_one.mp holes c (mem_sdiff.mpr ⟨hc,hce⟩)
        d (mem_sdiff.mpr ⟨hd,hh⟩))
    exact ⟨c,mem_sdiff.mpr ⟨hc,hce⟩,d,hde,hgap,Or.inl ⟨by simp [c,d],by simp [c,d]⟩⟩

theorem near_mid_card {L R : Finset ℤ} {E : Finset Cell}
    (sub : E⊆L×ˢR) (holes : ((L×ˢR)\E).card≤1)
    (hD : Set.InjOn diff (↑E : Set Cell)) :
    E.card≤(E.image mid).card+1 := by
  classical
  by_cases hI : Set.InjOn mid (↑E : Set Cell)
  · rw [card_image_of_injOn hI]; omega
  have hex : ∃ x∈E,∃ y∈E,mid x=mid y ∧ x≠y := by
    by_contra! hn
    exact hI (fun x hx y hy h=>hn x hx y hy h)
  obtain ⟨x,hx,y,hy,hxy,hne⟩ := hex
  obtain ⟨a,ha,b,hb,hgap,hpair⟩ := crossed_hole sub holes hD hx hy hxy hne
  let z : Cell := (a.1,b.2)
  have hz : z∈E := by
    rcases hpair with h|h
    · change (a.1,b.2)∈E
      rw [←h.1]; exact hx
    · change (a.1,b.2)∈E
      rw [←h.1]; exact hy
  have hI' : Set.InjOn mid (↑(E.erase z) : Set Cell) := by
    intro v hv w hw hm
    by_contra hn
    have hv' := mem_erase.mp hv
    have hw' := mem_erase.mp hw
    obtain ⟨a',ha',b',hb',hg',hp'⟩ := crossed_hole sub holes hD hv'.2 hw'.2 hm hn
    have hae : a'=a := card_le_one.mp holes _ ha' _ ha
    have hbe : b'=b := hD hb' hb (by rw [hae] at hg'; exact hg'.symm.trans hgap)
    rw [hae,hbe] at hp'
    rcases hp' with h|h
    · exact hv'.1 h.1
    · exact hw'.1 h.1
  have hh := card_le_card (image_subset_image (erase_subset z E) (f:=mid))
  rw [card_image_of_injOn hI',card_erase_of_mem hz] at hh
  omega

/-- The two full outer three-point sets control all double-center images. -/
theorem grid_images {L R : Finset ℤ} (hl : L.card=3) (hr : R.card=3)
    {F : Finset Cell} (sub : F⊆L×ˢR) :
    2*F.card≤(F.image low).card+(F.image high).card+4 := by
  classical
  let l := L.orderEmbOfFin hl
  let r := R.orderEmbOfFin hr
  let f : Fin 9 → Cell := fun i=>(l (OuterThreeRatio.cell i).1,r (OuterThreeRatio.cell i).2)
  have hinj : Function.Injective f := by
    intro a b h
    exact OuterThreeRatio.cell_injective (Prod.ext
      (l.injective (congrArg Prod.fst h)) (r.injective (congrArg Prod.snd h)))
  let E := (univ : Finset (Fin 9)).filter fun i=>f i∈F
  have him : E.image f=F := by
    ext p
    constructor
    · intro hp
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
      exact (mem_filter.mp hi).2
    · intro hp
      obtain ⟨hpL,hpR⟩ := mem_product.mp (sub hp)
      rw [←image_orderEmbOfFin_univ L hl] at hpL
      rw [←image_orderEmbOfFin_univ R hr] at hpR
      obtain ⟨a,_,ha⟩ := mem_image.mp hpL
      obtain ⟨b,_,hb⟩ := mem_image.mp hpR
      obtain ⟨i,hi⟩ := OuterThreeRatio.cell_surjective (a,b)
      have h : f i=p := by dsimp [f]; rw [hi]; exact Prod.ext ha hb
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h.symm ▸ hp⟩,h⟩
  have hcard : E.card=F.card := by rw [←him,card_image_of_injective _ hinj]
  have h := OuterThreeRatio.actual_grid_bound l r l.strictMono r.strictMono E
  have hall (g : Cell → ℤ) (g' : Fin 9 → ℤ) (he : ∀ i,g (f i)=2*g' i) :
      (F.image g).card=(E.image g').card := by
    rw [←him,image_image]
    have hEq : E.image (g∘f)=(E.image g').image (fun z=>2*z) := by
      rw [image_image]
      exact image_congr (fun i _=>he i)
    have hI : Function.Injective (fun z : ℤ=>2*z) := by
      intro a b hh
      change 2*a=2*b at hh
      omega
    rw [hEq,card_image_of_injective _ hI]
  have hlo := hall low (fun i=>2*l (OuterThreeRatio.cell i).1+r (OuterThreeRatio.cell i).2) (by
    intro i; rfl)
  have hhi := hall high (fun i=>l (OuterThreeRatio.cell i).1+2*r (OuterThreeRatio.cell i).2) (by
    intro i; rfl)
  rwa [hcard,←hlo,←hhi] at h

def fiber (F : Finset Cell) (w : ℤ) : Finset Cell :=
  F.filter fun p=>low p=w∨high p=w

theorem fiber_lo {F : Finset Cell} {N : ℕ} {w : ℤ}
    (str : ∀ p∈F,low p≤9*(N:ℤ) ∧ 9*(N:ℤ) < high p)
    (hw : w≤9*(N:ℤ)) {p : Cell} (hp : p∈fiber F w) : low p=w := by
  rcases (mem_filter.mp hp).2 with h|h
  · exact h
  · have hh := (str p (mem_filter.mp hp).1).2
    omega

theorem fiber_hi {F : Finset Cell} {N : ℕ} {w : ℤ}
    (str : ∀ p∈F,low p≤9*(N:ℤ) ∧ 9*(N:ℤ) < high p)
    (hw : 9*(N:ℤ) < w) {p : Cell} (hp : p∈fiber F w) : high p=w := by
  rcases (mem_filter.mp hp).2 with h|h
  · have hh := (str p (mem_filter.mp hp).1).1
    omega
  · exact h

theorem fiber_maps {L R : Finset ℤ} {F : Finset Cell} {N : ℕ}
    (sub : F⊆L×ˢR) (str : ∀ p∈F,low p≤9*(N:ℤ) ∧ 9*(N:ℤ) < high p)
    (w : ℤ) :
    Set.InjOn Prod.fst (↑(fiber F w) : Set Cell)  ∧ 
    Set.InjOn Prod.snd (↑(fiber F w) : Set Cell)  ∧ 
    (fiber F w).image Prod.fst⊆L  ∧  (fiber F w).image Prod.snd⊆R := by
  have hf : ∀ p∈fiber F w,p∈F := fun p hp=>(mem_filter.mp hp).1
  have hEq (a b : Cell) (ha : a∈fiber F w) (hb : b∈fiber F w) :
      low a=low b∨high a=high b := by
    by_cases h : w≤9*(N:ℤ)
    · exact Or.inl ((fiber_lo str h ha).trans (fiber_lo str h hb).symm)
    · exact Or.inr ((fiber_hi str (by omega) ha).trans (fiber_hi str (by omega) hb).symm)
  refine ⟨?_,?_,?_,?_⟩
  · intro a ha b hb h
    apply Prod.ext h
    rcases hEq a b ha hb with he|he
    · unfold low at he; omega
    · unfold high at he; omega
  · intro a ha b hb h
    apply Prod.ext _ h
    rcases hEq a b ha hb with he|he
    · unfold low at he; omega
    · unfold high at he; omega
  · intro l hl
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hl
    exact (mem_product.mp (sub (hf p hp))).1
  · intro r hr
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
    exact (mem_product.mp (sub (hf p hp))).2

theorem fiber_cap {L R : Finset ℤ} {F : Finset Cell} {N : ℕ}
    (hl : L.card=3) (sub : F⊆L×ˢR)
    (str : ∀ p∈F,low p≤9*(N:ℤ) ∧ 9*(N:ℤ) < high p) (w : ℤ) :
    (fiber F w).card≤3 := by
  obtain ⟨hi,_,hs,_⟩ := fiber_maps sub str w
  have h := card_le_card hs
  rwa [card_image_of_injOn hi,hl] at h

/-- A three-edge fiber is a complete affine matching of both outer
sets. Its extrema determine its center and the ratio of outer widths. -/
theorem fiber_full {L R : Finset ℤ} {F : Finset Cell} {N : ℕ}
    (hl : L.card=3) (hr : R.card=3) (sub : F⊆L×ˢR)
    (str : ∀ p∈F,low p≤9*(N:ℤ) ∧ 9*(N:ℤ) < high p)
    {w : ℤ} (hw : (fiber F w).card=3)
    {l0 l1 r0 r1 : ℤ} (hl0 : l0∈L) (hl1 : l1∈L) (hr0 : r0∈R) (hr1 : r1∈R)
    (hLb : ∀ l∈L,l0≤l ∧ l≤l1) (hRb : ∀ r∈R,r0≤r ∧ r≤r1) :
    (w=2*(2*l0+r1) ∧ r1-r0=2*(l1-l0))∨
      (w=2*(l0+2*r1) ∧ l1-l0=2*(r1-r0)) := by
  obtain ⟨hi,hj,hsubL,hsubR⟩ := fiber_maps sub str w
  have hL : (fiber F w).image Prod.fst=L := eq_of_subset_of_card_le hsubL
    (by rw [card_image_of_injOn hi,hw,hl])
  have hR : (fiber F w).image Prod.snd=R := eq_of_subset_of_card_le hsubR
    (by rw [card_image_of_injOn hj,hw,hr])
  obtain ⟨a,ha,ha0⟩ := mem_image.mp (hL.symm ▸ hl0)
  obtain ⟨b,hb,hb1⟩ := mem_image.mp (hL.symm ▸ hl1)
  obtain ⟨c,hc,hc0⟩ := mem_image.mp (hR.symm ▸ hr0)
  obtain ⟨d,hd,hd1⟩ := mem_image.mp (hR.symm ▸ hr1)
  have hmem (p : Cell) (hp : p∈fiber F w) := mem_product.mp (sub (mem_filter.mp hp).1)
  have haB := hRb a.2 (hmem a ha).2
  have hbB := hRb b.2 (hmem b hb).2
  have hcB := hLb c.1 (hmem c hc).1
  have hdB := hLb d.1 (hmem d hd).1
  by_cases h : w≤9*(N:ℤ)
  · have haE := fiber_lo str h ha
    have hbE := fiber_lo str h hb
    have hcE := fiber_lo str h hc
    have hdE := fiber_lo str h hd
    unfold low at haE hbE hcE hdE
    exact Or.inl ⟨by omega,by omega⟩
  · have haE := fiber_hi str (by omega) ha
    have hbE := fiber_hi str (by omega) hb
    have hcE := fiber_hi str (by omega) hc
    have hdE := fiber_hi str (by omega) hd
    unfold high at haE hbE hcE hdE
    exact Or.inr ⟨by omega,by omega⟩

/-- Two different full fibers are incompatible, including opposite signs
(the two width ratios would both be two). -/
theorem full_fiber_unique {L R : Finset ℤ} {F : Finset Cell} {N : ℕ}
    (hl : L.card=3) (hr : R.card=3) (sub : F⊆L×ˢR)
    (str : ∀ p∈F,low p≤9*(N:ℤ) ∧ 9*(N:ℤ) < high p)
    {l0 l1 r0 r1 w z : ℤ} (hl0 : l0∈L) (hl1 : l1∈L) (hr0 : r0∈R) (hr1 : r1∈R)
    (hLb : ∀ l∈L,l0≤l ∧ l≤l1) (hRb : ∀ r∈R,r0≤r ∧ r≤r1) (hwidth : l0 < l1)
    (hw : (fiber F w).card=3) (hz : (fiber F z).card=3) : w=z := by
  have h1 := fiber_full hl hr sub str hw hl0 hl1 hr0 hr1 hLb hRb
  have h2 := fiber_full hl hr sub str hz hl0 hl1 hr0 hr1 hLb hRb
  rcases h1 with h|h <;> rcases h2 with h'|h' <;> omega

/-- Every edge requiring an outside center cannot be six or more when
there are at most two outside marks. -/
theorem two_outside_cap {L R : Finset ℤ} {F : Finset Cell} {N : ℕ} {O : Finset ℤ}
    (hl : L.card=3) (hr : R.card=3) (sub : F⊆L×ˢR)
    (str : ∀ p∈F,low p≤9*(N:ℤ) ∧ 9*(N:ℤ) < high p)
    {l0 l1 r0 r1 : ℤ} (hl0 : l0∈L) (hl1 : l1∈L) (hr0 : r0∈R) (hr1 : r1∈R)
    (hLb : ∀ l∈L,l0≤l ∧ l≤l1) (hRb : ∀ r∈R,r0≤r ∧ r≤r1) (hwidth : l0 < l1)
    (hO : O.card≤2) (pay : ∀ p∈F,low p∈O∨high p∈O) : F.card≤5 := by
  classical
  by_contra! hn
  have hcap (w : ℤ) := fiber_cap hl sub str w
  by_cases h2 : O.card=2
  · obtain ⟨w,z,hwz,hEq⟩ := card_eq_two.mp h2
    have hs : F⊆fiber F w∪fiber F z := by
      intro p hp
      have hh := pay p hp
      rw [hEq] at hh
      simp only [mem_insert,mem_singleton] at hh
      rcases hh with (h|h)|(h|h)
      · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hp,Or.inl h⟩))
      · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hp,Or.inl h⟩))
      · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hp,Or.inr h⟩))
      · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hp,Or.inr h⟩))
    have hsum := (card_le_card hs).trans (card_union_le _ _)
    have hw : (fiber F w).card=3 := by linarith [hcap w,hcap z]
    have hz : (fiber F z).card=3 := by linarith [hcap w,hcap z]
    exact hwz (full_fiber_unique hl hr sub str hl0 hl1 hr0 hr1 hLb hRb hwidth hw hz)
  · have h1 : O.card≤1 := by omega
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < F.card by omega)
    obtain ⟨w,hw⟩ : O.Nonempty := by
      rcases pay p hp with h|h
      · exact ⟨low p,h⟩
      · exact ⟨high p,h⟩
    have hs : F⊆fiber F w := by
      intro q hq
      refine mem_filter.mpr ⟨hq,?_⟩
      rcases pay q hq with h|h
      · exact Or.inl (card_le_one.mp h1 _ h _ hw)
      · exact Or.inr (card_le_one.mp h1 _ h _ hw)
    have h := card_le_card hs
    have hh := hcap w
    omega

/-- A double lower center cannot be a single midpoint unless the single
uses a strictly smaller left mark; upper is the reflected statement. -/
theorem low_min_outside {L R : Finset ℤ} {E F : Finset Cell} {N : ℕ}
    (subE : E⊆L×ˢR) (hr : ∀ r∈R,2*(N:ℤ) < r)
    (hhigh : ∀ p∈F,high p≤12*(N:ℤ)) {l0 : ℤ} (hmin : ∀ l∈L,l0≤l)
    {p : Cell} (hp : p∈F) (hle : p.1=l0) : low p∉E.image mid := by
  intro h
  obtain ⟨q,hq,he⟩ := mem_image.mp h
  obtain ⟨ql,qr⟩ := mem_product.mp (subE hq)
  have h1 := hmin q.1 ql
  have h2 := hr q.2 qr
  have h3 := hhigh p hp
  unfold mid low at he
  unfold high at h3
  omega

theorem high_max_outside {L R : Finset ℤ} {E F : Finset Cell} {N : ℕ}
    (subE : E⊆L×ˢR) (hl : ∀ l∈L,l≤(N:ℤ))
    (hlow : ∀ p∈F,6*(N:ℤ) < low p) {r1 : ℤ} (hmax : ∀ r∈R,r≤r1)
    {p : Cell} (hp : p∈F) (hle : p.2=r1) : high p∉E.image mid := by
  intro h
  obtain ⟨q,hq,he⟩ := mem_image.mp h
  obtain ⟨ql,qr⟩ := mem_product.mp (subE hq)
  have h1 := hmax q.2 qr
  have h2 := hl q.1 ql
  have h3 := hlow p hp
  unfold mid high at he
  unfold low at h3
  omega

/-- With one outside center, six double edges would fill a complete
three-by-two (or two-by-three) grid, forcing two distinct outside extrema. -/
theorem one_outside_cap {L R M : Finset ℤ} {E F : Finset Cell} {N : ℕ}
    (hl : L.card=3) (hr : R.card=3) (subE : E⊆L×ˢR) (subF : F⊆L×ˢR)
    (hlN : ∀ l∈L,l≤(N:ℤ)) (hrN : ∀ r∈R,2*(N:ℤ) < r)
    (str : ∀ p∈F,low p≤9*(N:ℤ) ∧ 9*(N:ℤ) < high p)
    (hM : ∀ p∈F,low p∈M ∧ high p∈M)
    (hB : ∀ m∈M,6*(N:ℤ) < m ∧ m≤12*(N:ℤ))
    {l0 r1 : ℤ} (hl0 : l0∈L) (hr1 : r1∈R)
    (hmin : ∀ l∈L,l0≤l) (hmax : ∀ r∈R,r≤r1)
    (hO : (M\E.image mid).card≤1) : F.card≤5 := by
  classical
  let O := M\E.image mid
  have hlow (p : Cell) (hp : p∈F) (he : p.1=l0) : low p∈O :=
    mem_sdiff.mpr ⟨(hM p hp).1,low_min_outside subE hrN
      (fun q hq=>(hB _ (hM q hq).2).2) hmin hp he⟩
  have hhigh (p : Cell) (hp : p∈F) (he : p.2=r1) : high p∈O :=
    mem_sdiff.mpr ⟨(hM p hp).2,high_max_outside subE hlN
      (fun q hq=>(hB _ (hM q hq).1).1) hmax hp he⟩
  by_contra! hn
  by_cases he : ∃ p∈F,p.1=l0
  · obtain ⟨p,hp,hep⟩ := he
    have hno (q : Cell) (hq : q∈F) : q.2≠r1 := by
      intro heq
      have hh := card_le_one.mp hO _ (hlow p hp hep) _ (hhigh q hq heq)
      have hs1 := (str p hp).1
      have hs2 := (str q hq).2
      omega
    let T := L×ˢ(R.erase r1)
    have hsub : F⊆T := by
      intro q hq
      obtain ⟨ha,hb⟩ := mem_product.mp (subF hq)
      exact mem_product.mpr ⟨ha,mem_erase.mpr ⟨hno q hq,hb⟩⟩
    have ht : T.card=6 := by simp [T,card_product,hl,card_erase_of_mem hr1,hr]
    have hEq : F=T := eq_of_subset_of_card_le hsub (by omega)
    obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (by rw [card_erase_of_mem hr1,hr]; decide)
    have haF : (l0,a)∈F := by rw [hEq]; exact mem_product.mpr ⟨hl0,ha⟩
    have hbF : (l0,b)∈F := by rw [hEq]; exact mem_product.mpr ⟨hl0,hb⟩
    have hh := card_le_one.mp hO _ (hlow _ haF rfl) _ (hlow _ hbF rfl)
    simp [low] at hh
    exact hab (by omega)
  · have hno (q : Cell) (hq : q∈F) : q.1≠l0 := fun hh=>he ⟨q,hq,hh⟩
    let T := (L.erase l0)×ˢR
    have hsub : F⊆T := by
      intro q hq
      obtain ⟨ha,hb⟩ := mem_product.mp (subF hq)
      exact mem_product.mpr ⟨mem_erase.mpr ⟨hno q hq,ha⟩,hb⟩
    have ht : T.card=6 := by simp [T,card_product,hr,card_erase_of_mem hl0,hl]
    have hEq : F=T := eq_of_subset_of_card_le hsub (by omega)
    obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (by rw [card_erase_of_mem hl0,hl]; decide)
    have haF : (a,r1)∈F := by rw [hEq]; exact mem_product.mpr ⟨ha,hr1⟩
    have hbF : (b,r1)∈F := by rw [hEq]; exact mem_product.mpr ⟨hb,hr1⟩
    have hh := card_le_one.mp hO _ (hhigh _ haF rfl) _ (hhigh _ hbF rfl)
    simp [high] at hh
    exact hab (by omega)

/-- The maximum-difference cell, if selected as a single row, forces the
whole single-center pool to have diameter strictly below N/2. -/
theorem midpoint_small {L R : Finset ℤ} {E : Finset Cell} {N : ℕ}
    (sub : E⊆L×ˢR) (single : ∀ p∈E,diff p≤2*(N:ℤ))
    {l0 l1 r0 r1 : ℤ} (hl1 : l1≤(N:ℤ)) (hr0 : 2*(N:ℤ) < r0)
    (hLb : ∀ l∈L,l0≤l ∧ l≤l1) (hRb : ∀ r∈R,r0≤r ∧ r≤r1)
    (hmax : (l0,r1)∈E) :
    ∀ a∈E.image mid,∀ b∈E.image mid,b-a < 3*(N:ℤ) := by
  have h := single (l0,r1) hmax
  unfold diff at h
  intro a ha b hb
  obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
  have hpL := hLb p.1 (mem_product.mp (sub hp)).1
  have hpR := hRb p.2 (mem_product.mp (sub hp)).2
  have hqL := hLb q.1 (mem_product.mp (sub hq)).1
  have hqR := hRb q.2 (mem_product.mp (sub hq)).2
  unfold mid
  omega

theorem max_cell_omitted_mid_inj {L R : Finset ℤ} {E : Finset Cell}
    (sub : E⊆L×ˢR) (holes : ((L×ˢR)\E).card≤1)
    (hD : Set.InjOn diff (↑E : Set Cell))
    {l0 r1 : ℤ} (hl0 : l0∈L) (hr1 : r1∈R)
    (hmin : ∀ l∈L,l0≤l) (hmax : ∀ r∈R,r≤r1)
    (hnot : (l0,r1)∉E) : Set.InjOn mid (↑E : Set Cell) := by
  have hmiss : (l0,r1)∈(L×ˢR)\E := mem_sdiff.mpr ⟨mem_product.mpr ⟨hl0,hr1⟩,hnot⟩
  have hmax_unique (p : Cell) (hp : p∈L×ˢR) (he : diff p=diff (l0,r1)) : p=(l0,r1) := by
    have h1 := hmin _ (mem_product.mp hp).1
    have h2 := hmax _ (mem_product.mp hp).2
    apply Prod.ext <;> simp [diff] at he ⊢ <;> omega
  have hD' : Set.InjOn diff (↑(L×ˢR) : Set Cell) := by
    intro p hp q hq he
    by_cases hpE : p∈E
    · by_cases hqE : q∈E
      · exact hD hpE hqE he
      · have hqe := card_le_one.mp holes q (mem_sdiff.mpr ⟨hq,hqE⟩) _ hmiss
        exact (hmax_unique p hp (he.trans (congrArg diff hqe))).trans hqe.symm
    · have hpe := card_le_one.mp holes p (mem_sdiff.mpr ⟨hp,hpE⟩) _ hmiss
      exact hpe.trans (hmax_unique q hq (he.symm.trans (congrArg diff hpe))).symm
  exact fun p hp q hq=>full_mid_injective hD' (sub hp) (sub hq)

/-- The complete outer-tight long-row problem. There are at most thirteen
ordinary labels, even with the entire middle inventory available. The
thirteen bound is an upper bound, not a sharpness claim. -/
theorem mixed_at_most13 {L R M : Finset ℤ} {E F : Finset Cell} {N : ℕ}
    (hl : L.card=3) (hr : R.card=3) (hm : M.card≤9)
    (subE : E⊆L×ˢR) (subF : F⊆L×ˢR)
    (hlN : ∀ l∈L,l≤(N:ℤ)) (hrN : ∀ r∈R,2*(N:ℤ) < r)
    (hD : Set.InjOn diff (↑E : Set Cell))
    (single : ∀ p∈E,diff p≤2*(N:ℤ) ∧ mid p∈M)
    (double : ∀ p∈F,3*(N:ℤ)≤high p-low p ∧ low p∈M ∧ high p∈M)
    (hB : ∀ m∈M,6*(N:ℤ) < m ∧ m≤12*(N:ℤ)) :
    E.card+F.card≤13 := by
  classical
  let C := E.image mid
  let O := M\C
  have hC : C⊆M := by
    intro c hc
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hc
    exact (single p hp).2
  have hM (p : Cell) (hp : p∈F) : low p∈M ∧ high p∈M := (double p hp).2
  have str (p : Cell) (hp : p∈F) : low p≤9*(N:ℤ) ∧ 9*(N:ℤ) < high p := by
    have h := (double p hp).1
    have ha := (hB _ (hM p hp).1).1
    have hb := (hB _ (hM p hp).2).2
    omega
  have hDis : Disjoint (F.image low) (F.image high) := disjoint_left.mpr (by
    intro z hz hz'
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨q,hq,h⟩ := mem_image.mp hz'
    have h1 := (str p hp).1
    have h2 := (str q hq).2
    omega)
  have hUnion : (F.image low)∪(F.image high)⊆M := by
    intro z hz
    rcases mem_union.mp hz with h|h
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      exact (hM p hp).1
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      exact (hM p hp).2
  have hCard := card_le_card hUnion
  rw [card_union_of_disjoint hDis] at hCard
  have hGrid := grid_images hl hr subF
  have hF : F.card≤6 := by omega
  have hE := card_le_card subE
  rw [card_product,hl,hr] at hE
  have hO := card_sdiff_add_card_eq_card hC
  change O.card+C.card=M.card at hO
  have hLne : L.Nonempty := card_pos.mp (by omega)
  have hRne : R.Nonempty := card_pos.mp (by omega)
  let l0 := L.min' hLne
  let l1 := L.max' hLne
  let r0 := R.min' hRne
  let r1 := R.max' hRne
  have hl0 : l0∈L := min'_mem _ _
  have hl1 : l1∈L := max'_mem _ _
  have hr0 : r0∈R := min'_mem _ _
  have hr1 : r1∈R := max'_mem _ _
  have hLb (l : ℤ) (h : l∈L) : l0≤l ∧ l≤l1 := ⟨min'_le _ _ h,le_max' _ _ h⟩
  have hRb (r : ℤ) (h : r∈R) : r0≤r ∧ r≤r1 := ⟨min'_le _ _ h,le_max' _ _ h⟩
  have hwidth : l0 < l1 := by
    obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (by omega : 1 < L.card)
    have h1 := hLb a ha
    have h2 := hLb b hb
    omega
  have pay (hmax : (l0,r1)∈E) (p : Cell) (hp : p∈F) : low p∈O∨high p∈O := by
    have hsmall := midpoint_small subE (fun q hq=>(single q hq).1)
      (hlN l1 hl1) (hrN r0 hr0) hLb hRb hmax
    by_cases h : low p∈C
    · right
      refine mem_sdiff.mpr ⟨(hM p hp).2,?_⟩
      intro h'
      have hh := hsmall _ h _ h'
      have hd := (double p hp).1
      omega
    · exact Or.inl (mem_sdiff.mpr ⟨(hM p hp).1,h⟩)
  by_contra! hn
  have h8 : 8≤E.card := by omega
  have holes : ((L×ˢR)\E).card≤1 := by
    have hh := card_sdiff_add_card_eq_card subE
    rw [card_product,hl,hr] at hh
    omega
  by_cases h9 : E.card=9
  · have hEq : E=L×ˢR := eq_of_subset_of_card_le subE (by rw [card_product,hl,hr,h9])
    have hD' := hD
    rw [hEq] at hD'
    have hI := full_mid_injective hD'
    have hI' : Set.InjOn mid (↑E : Set Cell) := by rwa [hEq]
    have hCC : C.card=9 := by dsimp [C]; rw [card_image_of_injOn hI',h9]
    have hmax : (l0,r1)∈E := hEq.symm ▸ mem_product.mpr ⟨hl0,hr1⟩
    obtain ⟨p,hp⟩ := card_pos.mp (by omega : 0 < F.card)
    have hhh : O.card=0 := by omega
    have hh := pay hmax p hp
    rw [card_eq_zero.mp hhh] at hh
    simp at hh
  · have hE8 : E.card=8 := by omega
    have hCC : 7≤C.card := by have := near_mid_card subE holes hD; change E.card≤C.card+1 at this; omega
    by_cases hC8 : 8≤C.card
    · have hO1 : O.card≤1 := by omega
      have hf := one_outside_cap hl hr subE subF hlN hrN str hM hB hl0 hr1
        (fun l h=>(hLb l h).1) (fun r h=>(hRb r h).2) hO1
      omega
    · have hC7 : C.card=7 := by omega
      have hO2 : O.card≤2 := by omega
      have hmax : (l0,r1)∈E := by
        by_contra hnot
        have hi := max_cell_omitted_mid_inj subE holes hD hl0 hr1
          (fun l h=>(hLb l h).1) (fun r h=>(hRb r h).2) hnot
        have hh : C.card=E.card := card_image_of_injOn hi
        omega
      have hf := two_outside_cap hl hr subF str hl0 hl1 hr0 hr1 hLb hRb hwidth hO2 (pay hmax)
      omega

/-- Exact common-origin normalized window: all sixteen-label inventories
with both outer pools of size three are excluded, with no shortness or
overall row-length assumption. -/
theorem normalized_three_outer_at_most15 {S : Finset ℕ} {N : ℕ} {k : ℤ} {t : Bool}
    (hN : 0 < N) (steps : ∀ d∈S,0 < d ∧ d≤N)
    (hPool : (pool S k (phaseLength N t)).card≤15)
    (hl : (leftPool S N k (phaseLength N t)).card≤3)
    (hr : (rightPool S N k (phaseLength N t)).card≤3) : S.card≤15 := by
  classical
  by_contra! hn
  have hInv := normalized_deficient_inventory hN steps (by omega) hPool
  dsimp only at hInv
  let H := phaseLength N t
  let L := leftPool S N k H
  let R := rightPool S N k H
  let B := middlePool S N k H
  let M := B.image (fun z=>6*z)
  have hL : L.card=3 := by
    change L.card≤3 at hl
    have hh := hInv.1
    change 3≤L.card at hh
    omega
  have hR : R.card=3 := by
    change R.card≤3 at hr
    have h := hInv.2.2.2.1
    change 3≤R.card at h
    omega
  have hB : B.card≤9 := hInv.2.2.1
  have hM : M.card≤9 := card_image_le.trans hB
  have hLb (l : ℤ) (h : l∈L) : l≤(N:ℤ) := (mem_filter.mp h).2
  have hRb (r : ℤ) (h : r∈R) : 2*(N:ℤ) < r := (mem_filter.mp h).2
  have hMb (m : ℤ) (h : m∈M) : 6*(N:ℤ) < m ∧ m≤12*(N:ℤ) := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp h
    have hh := (mem_filter.mp hb).2
    omega
  let V := S.filter fun d=>2*d < N
  have hV : V.card≤1 := by
    apply card_le_one.mpr
    intro d hd e he
    by_contra hne
    rcases lt_or_gt_of_ne hne with h|h
    · have hh := Tyler650.TwoShort.labels_at_most14 hl hr steps
        (mem_filter.mp hd).1 (mem_filter.mp he).1 h (mem_filter.mp he).2
      omega
    · have hh := Tyler650.TwoShort.labels_at_most14 hl hr steps
        (mem_filter.mp he).1 (mem_filter.mp hd).1 h (mem_filter.mp hd).2
      omega
  let T := S.filter fun d=>N≤2*d ∧ ¬MultiMiddle S N d k H ∧ ¬IsAligned N d k t
  let U := S.filter fun d=>N≤2*d ∧ MultiMiddle S N d k H
  have hCover : S⊆((T∪U)∪V)∪{N} := by
    intro d hd
    by_cases h : 2*d < N
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hd,h⟩))))
    by_cases hm : MultiMiddle S N d k H
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_union.mpr
        (Or.inr (mem_filter.mpr ⟨hd,by omega,hm⟩))))))
    by_cases ha : IsAligned N d k t
    · exact mem_union.mpr (Or.inr (mem_singleton.mpr ha.2.1))
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_union.mpr
        (Or.inl (mem_filter.mpr ⟨hd,by omega,hm,ha⟩))))))
  have hT (d : ℕ) (hd : d∈T) : ∃ b∈B,b-(d:ℤ)∈L ∧ b+(d:ℤ)∈R := by
    have hh := mem_filter.mp hd
    exact single_middle_triple hh.1 (steps d hh.1).1 (steps d hh.1).2 hh.2.2.1 hh.2.2.2
  let b : ℕ → ℤ := fun d=>if h : d∈T then Classical.choose (hT d h) else 0
  let f : ℕ → Cell := fun d=>(b d-(d:ℤ),b d+(d:ℤ))
  let E := T.image f
  have hb (d : ℕ) (hd : d∈T) : b d∈B  ∧  b d-(d:ℤ)∈L  ∧  b d+(d:ℤ)∈R := by
    simp only [b,dif_pos hd]
    exact Classical.choose_spec (hT d hd)
  have hf (d : ℕ) : diff (f d)=2*(d:ℤ) := by simp [diff,f]; ring
  have hfinj : Function.Injective f := by
    intro a b he
    have hh := congrArg diff he
    rw [hf,hf] at hh
    omega
  have hEC : E.card=T.card := card_image_of_injective _ hfinj
  have hEsub : E⊆L×ˢR := by
    intro p hp
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨(hb d hd).2.1,(hb d hd).2.2⟩
  have hD : Set.InjOn diff (↑E : Set Cell) := by
    intro p hp q hq h
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hp
    obtain ⟨e,he,rfl⟩ := mem_image.mp hq
    rw [hf,hf] at h
    exact congrArg f (by omega)
  have hSingle (p : Cell) (hp : p∈E) : diff p≤2*(N:ℤ) ∧ mid p∈M := by
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hp
    have hh : (d:ℤ)≤N := by exact_mod_cast (steps d (mem_filter.mp hd).1).2
    refine ⟨by rw [hf]; omega,mem_image.mpr ⟨b d,(hb d hd).1,?_⟩⟩
    simp [mid,f]; ring
  let c : ℕ → ℤ := fun d=>firstMiddle N d k
  let g : ℕ → Cell := fun d=>(c d-(d:ℤ),c d+2*(d:ℤ))
  let F := U.image g
  have hu (d : ℕ) (hd : d∈U) : c d∈B  ∧  c d+(d:ℤ)∈B  ∧ 
      c d-(d:ℤ)∈L  ∧  c d+2*(d:ℤ)∈R := by
    have hh := mem_filter.mp hd
    have dp := (steps d hh.1).1
    have du := (steps d hh.1).2
    have hH := phaseLength_ge N t
    have hb := first_middle_spec (k:=k) hH hh.1 dp du
    have hs := first_middle_second (k:=k) hH hh.1 dp du hh.2.2
    have hbN := (mem_filter.mp hb.1).2.1
    change (N:ℤ) < c d at hbN
    have hsN := (mem_filter.mp hs).2.2
    change c d+(d:ℤ)≤2*(N:ℤ) at hsN
    have hdN : (d:ℤ)≤N := by exact_mod_cast du
    have hdl : (N:ℤ)≤2*(d:ℤ) := by exact_mod_cast hh.2.1
    have hdLt : (d:ℤ) < N := by omega
    have dn : 0 < (d:ℤ) := by exact_mod_cast dp
    have hsR : c d+(d:ℤ)∈row d k H := row_next hb.2.1 (by omega) (by omega)
    have hr' := row_next hsR (by omega) (by omega)
    have hr'' : c d+2*(d:ℤ)∈row d k H := by
      rw [show c d+2*(d:ℤ)=c d+(d:ℤ)+(d:ℤ) by ring]
      exact hr'
    exact ⟨hb.1,hs,hb.2.2.1,mem_filter.mpr ⟨row_mem_pool hh.1 hr'',by omega⟩⟩
  have hg (d : ℕ) : diff (g d)=3*(d:ℤ) := by simp [diff,g]; ring
  have hginj : Function.Injective g := by
    intro a b he
    have hh := congrArg diff he
    rw [hg,hg] at hh
    omega
  have hFC : F.card=U.card := card_image_of_injective _ hginj
  have hFsub : F⊆L×ˢR := by
    intro p hp
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨(hu d hd).2.2.1,(hu d hd).2.2.2⟩
  have hDouble (p : Cell) (hp : p∈F) : 3*(N:ℤ)≤high p-low p ∧ low p∈M ∧ high p∈M := by
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hp
    have hdl : (N:ℤ)≤2*(d:ℤ) := by exact_mod_cast (mem_filter.mp hd).2.1
    have hlow : low (g d)=6*c d := by simp [low,g]; ring
    have hhigh : high (g d)=6*(c d+(d:ℤ)) := by simp [high,g]; ring
    rw [hlow,hhigh]
    exact ⟨by omega,mem_image_of_mem _ (hu d hd).1,mem_image_of_mem _ (hu d hd).2.1⟩
  have hMix := mixed_at_most13 hL hR hM hEsub hFsub hLb hRb hD hSingle hDouble hMb
  rw [hEC,hFC] at hMix
  have h1 := card_le_card hCover
  have h2 := card_union_le T U
  have h3 := card_union_le (T∪U) V
  have h4 := card_union_le ((T∪U)∪V) ({N}:Finset ℕ)
  rw [card_singleton] at h4
  omega

/-- Full actual natural-window endpoint: both open start phases, and all
strict-short/aligned boundary cases included. -/
theorem actual_three_outer_at_most15 {S M : Finset ℕ} {N : ℕ} {x : ℝ}
    (hx : 1≤x) (hN : 0 < N) (steps : ∀ d∈S,0 < d ∧ d≤N)
    (marks : ∀ m : ℕ,m∈M ↔ x < (m:ℝ) ∧ (m:ℝ) < x+3*(N:ℝ) ∧ ∃ d∈S,d∣m)
    (hPool : M.card≤15)
    (hl : (M.filter fun (y : ℕ)=>(y:ℝ)≤x+(N:ℝ)).card≤3)
    (hr : (M.filter fun (y : ℕ)=>x+2*(N:ℝ) < (y:ℝ)).card≤3) :
    S.card≤15 := by
  classical
  obtain ⟨k,t,hphase⟩ := phase_exists x
  have hPC := actual_pool_card hx hphase marks
  have hL : (M.filter fun (y : ℕ)=>(y:ℝ)≤x+(N:ℝ)).card=
      (leftPool S N k (phaseLength N t)).card := by
    apply actual_filtered_card hx hphase marks
    intro y
    exact_mod_cast (phase_cut_interval (m:=(y:ℤ)) (u:=(N:ℤ)) hphase)
  have hR : (M.filter fun (y : ℕ)=>x+2*(N:ℝ) < (y:ℝ)).card=
      (rightPool S N k (phaseLength N t)).card := by
    apply actual_filtered_card hx hphase marks
    intro y
    have hh := phase_cut_interval (m:=(y:ℤ)) (u:=2*(N:ℤ)) hphase
    have hh' : (y:ℝ)≤x+2*(N:ℝ) ↔ (y:ℤ)-k≤2*(N:ℤ) := by exact_mod_cast hh
    simpa only [not_le] using not_congr hh'
  exact normalized_three_outer_at_most15 hN steps (by rw [←hPC]; exact hPool)
    (by rw [←hL]; exact hl) (by rw [←hR]; exact hr)

#print axioms normalized_three_outer_at_most15
#print axioms actual_three_outer_at_most15
#print axioms cross_of_mid
#print axioms full_mid_injective
#print axioms crossed_hole
#print axioms near_mid_card
#print axioms grid_images
#print axioms fiber_maps
#print axioms fiber_cap
#print axioms fiber_full
#print axioms full_fiber_unique
#print axioms two_outside_cap
#print axioms low_min_outside
#print axioms high_max_outside
#print axioms one_outside_cap
#print axioms midpoint_small
#print axioms max_cell_omitted_mid_inj
#print axioms mixed_at_most13
end Tyler650.OuterThree
