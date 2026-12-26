import DominoCoreReplay

/-! # Exact three-by-three affine image loss
For three distinct marks on each side, the combined images of 2L+R and
L+2R have at least fourteen points (counted separately). No difference
injectivity or window assumptions are required. The eighteen possible
collision equations have at most four zeros except the two AP/ratio-two
patterns, whose exact full image loss is also four. -/
open Finset Tyler650.Domino
namespace Tyler650.OuterThreeRatio

def pos (x : V) : Prop := 0<x.1∧0<x.2.1∧0<x.2.2.1∧0<x.2.2.2

def good (v : V) : Prop :=
  0≤v.1∧0≤v.2.1∧0≤v.2.2.1∧0≤v.2.2.2∧
  (0<v.1∨0<v.2.1∨0<v.2.2.1∨0<v.2.2.2)
instance (v : V) : Decidable (good v) := by unfold good; infer_instance

theorem good_positive (v x : V) (hv : good v) (hx : pos x) : 0<ev v x := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := hv
  obtain ⟨x1,x2,x3,x4⟩ := hx
  have g1 := mul_nonneg h1 x1.le
  have g2 := mul_nonneg h2 x2.le
  have g3 := mul_nonneg h3 x3.le
  have g4 := mul_nonneg h4 x4.le
  unfold ev
  rcases h5 with h|h|h|h
  · have := mul_pos h x1; linarith
  · have := mul_pos h x2; linarith
  · have := mul_pos h x3; linarith
  · have := mul_pos h x4; linarith

def forms : List V := [(2,0,-1,0),(2,0,0,-1),(2,0,-1,-1),(0,2,-1,0),(0,2,0,-1),(0,2,-1,-1),(2,2,-1,0),(2,2,0,-1),(2,2,-1,-1),(1,0,-2,0),(1,0,0,-2),(1,0,-2,-2),(0,1,-2,0),(0,1,0,-2),(0,1,-2,-2),(1,1,-2,0),(1,1,0,-2),(1,1,-2,-2)]
def form (i : ℕ) : V := (forms[i]?).getD vz

def groups : List (List (List (ℕ×ℤ))) := [
  [],
  [],
  [[(0,2),(2,(-2))],[(1,2),(2,(-2))]],
  [],
  [],
  [[(3,2),(5,(-2))],[(4,2),(5,(-2))]],
  [[(0,(-2)),(6,2)],[(5,(-2)),(6,2)],[(2,(-2)),(6,2)]],
  [[(1,(-2)),(7,2)],[(2,(-2)),(7,2)],[(4,(-2)),(7,2)]],
  [[(6,2),(8,(-2))],[(5,(-2)),(8,2)],[(2,(-2)),(8,2)]],
  [[(0,1),(9,(-2))],[(6,1),(9,(-2))],[(4,(-2)),(8,2),(9,(-4))]],
  [[(1,1),(10,(-2))],[(7,1),(10,(-2))],[(2,2),(9,(-1)),(10,(-3))],[(3,(-2)),(8,2),(10,(-4))]],
  [[(9,1),(11,(-1))],[(10,1),(11,(-1))],[(0,1),(11,(-2))],[(1,1),(11,(-2))]],
  [[(3,1),(12,(-2))],[(1,(-2)),(8,2),(12,(-4))],[(8,1),(10,(-2)),(12,(-2))]],
  [[(4,1),(13,(-2))],[(7,1),(13,(-2))],[(5,2),(12,(-1)),(13,(-3))],[(0,(-2)),(8,2),(13,(-4))],[(8,1),(9,(-2)),(13,(-2))],[(0,1),(5,(-1)),(10,(-2)),(13,2)],[(5,2),(9,(-1)),(10,1),(13,(-4))]],
  [[(12,1),(14,(-1))],[(3,1),(14,(-2))],[(4,1),(14,(-2))],[(5,1),(14,(-2))],[(13,1),(14,(-1))],[(8,1),(14,(-2))]],
  [[(9,(-1)),(15,1)],[(11,(-1)),(15,1)],[(12,(-1)),(15,1)],[(0,2),(3,2),(15,(-4))],[(6,1),(15,(-2))],[(0,6),(1,(-4)),(5,2),(15,(-4))],[(1,(-6)),(4,(-6)),(8,8),(15,(-4))],[(2,2),(3,6),(4,(-4)),(15,(-4))],[(2,2),(10,(-3)),(13,1),(15,(-1))],[(14,(-1)),(15,1)],[(8,2),(10,(-3)),(15,(-1))],[(8,2),(13,(-3)),(15,(-1))]],
  [[(10,(-1)),(16,1)],[(11,(-1)),(16,1)],[(13,(-1)),(16,1)],[(7,1),(16,(-2))],[(1,2),(4,2),(16,(-4))],[(8,2),(15,(-1)),(16,(-3))],[(0,(-2)),(3,(-2)),(8,4),(16,(-4))],[(1,3),(5,4),(12,(-2)),(16,(-6))],[(2,4),(4,3),(9,(-2)),(16,(-6))],[(8,2),(9,(-1)),(16,(-3))],[(8,2),(12,(-1)),(16,(-3))],[(2,5),(5,3),(9,(-4)),(16,(-6))]],
  [[(15,1),(17,(-1))],[(8,1),(17,(-2))],[(6,1),(17,(-2))],[(16,1),(17,(-1))],[(11,(-1)),(17,1)],[(0,1),(13,2),(17,(-2))],[(4,1),(9,2),(17,(-2))],[(0,2),(4,2),(17,(-4))],[(2,2),(5,2),(17,(-4))],[(0,2),(5,2),(17,(-4))],[(2,2),(3,2),(17,(-4))],[(5,2),(9,3),(12,(-1)),(17,(-3))],[(2,2),(12,3),(13,1),(17,(-4))],[(1,2),(3,2),(17,(-4))],[(1,2),(5,2),(17,(-4))],[(1,1),(12,2),(17,(-2))],[(2,2),(4,2),(17,(-4))],[(3,1),(10,2),(17,(-2))]]
]
def group (i : ℕ) : List (List (ℕ×ℤ)) := (groups[i]?).getD []
def sumV : List (ℕ×ℤ)→V
  | [] => vz
  | p::ps => va (vm p.2 (form p.1)) (sumV ps)

theorem groups_valid : ∀ g∈groups,∀ c∈g,good (sumV c) := by decide +kernel

theorem group_valid {i : ℕ} {c : List (ℕ×ℤ)} (hc : c∈group i) : good (sumV c) := by
  cases he : groups[i]? with
  | none => simp [group,he] at hc
  | some g =>
    exact groups_valid g (List.mem_of_getElem? he) c (by simpa [group,he] using hc)

theorem ev_sum_zero (x : V) (ts : List (ℕ×ℤ))
    (h : ∀ p∈ts,ev (form p.1) x=0) : ev (sumV ts) x=0 := by
  induction ts with
  | nil => exact ev_zero x
  | cons p ps ih =>
    rw [sumV,ev_add,ev_mul,h p (by simp),ih (fun q hq=>h q (by simp [hq]))]
    ring

def safeNext (xs : List ℕ) (i : ℕ) : Bool :=
  !(group i).any (fun c=>c.all (fun p=>(xs++[i]).contains p.1))
def next (xs : List ℕ) : List (List ℕ) :=
  ((List.range 18).filter fun i=>(xs.all fun j=>decide (j < i)) && safeNext xs i).map
    (fun i=>xs++[i])
def enumerate : ℕ→List (List ℕ)
  | 0 => [[]]
  | n+1 => (enumerate n).flatMap next

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem coverage : enumerate 5=[[0,1,3,4,8],[9,10,12,13,17]] := by decide +kernel

theorem safe_of_zero (x : V) (hx : pos x) (xs : List ℕ) (i : ℕ)
    (h : ∀ j∈xs++[i],ev (form j) x=0) : safeNext xs i=true := by
  unfold safeNext
  cases he : (group i).any (fun c=>c.all (fun p=>(xs++[i]).contains p.1)) with
  | false => rfl
  | true =>
    obtain ⟨c,hc,ht⟩ := List.any_eq_true.mp he
    have hz := ev_sum_zero x c (fun p hp=>h p.1
      (List.contains_iff_mem.mp (List.all_eq_true.mp ht p hp)))
    exact (ne_of_gt (good_positive (sumV c) x (group_valid hc) hx) hz).elim

theorem enum_complete (x : V) (hx : pos x)
    (f : ℕ→ℕ) (hr : ∀ i<5,f i<18) (hz : ∀ i<5,ev (form (f i)) x=0)
    (hm : ∀ i j : ℕ,i<j→j<5→f i<f j) :
    ∀ n≤5,(List.range n).map f∈enumerate n := by
  intro n
  induction n with
  | zero => simp [enumerate]
  | succ n ih =>
    intro hn
    rw [enumerate,List.range_succ,List.map_append,List.map_singleton]
    apply List.mem_flatMap.mpr
    refine ⟨(List.range n).map f,ih (by omega),?_⟩
    unfold next
    apply List.mem_map.mpr
    refine ⟨f n,List.mem_filter.mpr ⟨List.mem_range.mpr (hr n (by omega)),?_⟩,rfl⟩
    apply Bool.and_eq_true_iff.mpr
    constructor
    · apply List.all_eq_true.mpr
      intro j hj
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
      exact decide_eq_true (hm i n (List.mem_range.mp hi) (by omega))
    · apply safe_of_zero x hx
      intro j hj
      rcases List.mem_append.mp hj with h|h
      · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
        exact hz i (by have := List.mem_range.mp hi; omega)
      · simp only [List.mem_singleton] at h
        rw [h]
        exact hz n (by omega)

def zeroSet (x : V) : Finset ℕ := (range 18).filter fun i=>ev (form i) x=0

theorem exceptional_or_small (x : V) (hx : pos x) :
    (zeroSet x).card≤4 ∨
    x.2.1=x.1∧x.2.2.1=2*x.1∧x.2.2.2=2*x.1 ∨
    x.2.1=x.1∧2*x.2.2.1=x.1∧2*x.2.2.2=x.1 := by
  classical
  by_cases hcap : (zeroSet x).card≤4
  · exact Or.inl hcap
  right
  obtain ⟨U,hU,hCard⟩ := exists_subset_card_eq (show 5≤(zeroSet x).card by omega)
  let e := U.orderEmbOfFin hCard
  let f : ℕ→ℕ := fun i=>if hi : i<5 then e ⟨i,hi⟩ else 0
  have hmem (i : ℕ) (hi : i<5) : f i∈zeroSet x := by
    simp only [f,dif_pos hi]
    exact hU (U.orderEmbOfFin_mem hCard _)
  have hr (i : ℕ) (hi : i<5) : f i<18 := mem_range.mp (mem_filter.mp (hmem i hi)).1
  have hz (i : ℕ) (hi : i<5) : ev (form (f i)) x=0 := (mem_filter.mp (hmem i hi)).2
  have hm (i j : ℕ) (hij : i<j) (hj : j<5) : f i<f j := by
    simp only [f,dif_pos hj,dif_pos (show i<5 by omega)]
    exact e.strictMono hij
  have hh := enum_complete x hx f hr hz hm 5 le_rfl
  rw [coverage] at hh
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
  have hzero (i : ℕ) (hi : i∈(List.range 5).map f) : ev (form i) x=0 := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact hz j (List.mem_range.mp hj)
  rcases hh with h|h
  · left
    have h0 := hzero 0 (by rw [h]; decide)
    have h1 := hzero 1 (by rw [h]; decide)
    have h3 := hzero 3 (by rw [h]; decide)
    norm_num [form,forms,ev] at h0 h1 h3
    omega
  · right
    have h9 := hzero 9 (by rw [h]; decide)
    have h10 := hzero 10 (by rw [h]; decide)
    have h12 := hzero 12 (by rw [h]; decide)
    norm_num [form,forms,ev] at h9 h10 h12
    omega

def cell : Fin 9→Fin 3×Fin 3 := ![(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2)]
theorem cell_injective : Function.Injective cell := by decide +kernel
theorem cell_surjective : Function.Surjective cell := by decide +kernel

def af : Fin 3→V := ![vz,(1,0,0,0),(1,1,0,0)]
def bf : Fin 3→V := ![vz,(0,0,1,0),(0,0,1,1)]
def low (i : Fin 9) : V := va (vm 2 (af (cell i).1)) (bf (cell i).2)
def high (i : Fin 9) : V := va (af (cell i).1) (vm 2 (bf (cell i).2))
def imageForm (s : Bool) (i : Fin 9) : V := if s then high i else low i
structure Choice where
  side : Bool
  i : Fin 9
  j : Fin 9
  deriving DecidableEq

def choices : List Choice := [⟨false,1,3⟩,⟨false,2,4⟩,⟨false,2,3⟩,⟨false,4,6⟩,⟨false,5,7⟩,⟨false,5,6⟩,⟨false,1,6⟩,⟨false,2,7⟩,⟨false,2,6⟩,⟨true,1,3⟩,⟨true,2,4⟩,⟨true,2,3⟩,⟨true,4,6⟩,⟨true,5,7⟩,⟨true,5,6⟩,⟨true,1,6⟩,⟨true,2,7⟩,⟨true,2,6⟩]
def choiceAt (c : ℕ) : Choice := (choices[c]?).getD ⟨false,0,0⟩

theorem choices_complete : ∀ s : Bool,∀ i j : Fin 9,i<j→
    (cell i).1<(cell j).1→(cell j).2<(cell i).2→
    ∃ c∈range 18,choiceAt c=⟨s,i,j⟩ := by decide +kernel
theorem choice_form : ∀ c∈range 18,
    form c=vs (imageForm (choiceAt c).side (choiceAt c).j)
      (imageForm (choiceAt c).side (choiceAt c).i) := by decide +kernel

theorem af_strict (x : V) (hx : pos x) : StrictMono fun i=>ev (af i) x := by
  intro i j h
  obtain ⟨hp,hq,_,_⟩ := hx
  fin_cases i <;> fin_cases j <;> norm_num [af,vz,ev] at * <;> omega
theorem bf_strict (x : V) (hx : pos x) : StrictMono fun i=>ev (bf i) x := by
  intro i j h
  obtain ⟨_,_,hp,hq⟩ := hx
  fin_cases i <;> fin_cases j <;> norm_num [bf,vz,ev] at * <;> omega

theorem cell_order : ∀ i j : Fin 9,i<j→
    (cell i).1<(cell j).1∨(cell i).1=(cell j).1∧(cell i).2<(cell j).2 := by decide +kernel

def coll (f : Fin 9→ℤ) : Finset (Fin 9×Fin 9) :=
  (univ ×ˢ univ).filter fun p=>p.1<p.2∧f p.1=f p.2

theorem image_deficit (f : Fin 9→ℤ) : 9≤(univ.image f).card+(coll f).card := by
  classical
  let U : Finset (Fin 9) := univ
  let B := U.filter fun i=>∃ j : Fin 9, j < i ∧ f j=f i
  let G := U\B
  let j : Fin 9→Fin 9 := fun i=>if hi : i∈B then Classical.choose (mem_filter.mp hi).2 else 0
  have hj (i : Fin 9) (hi : i∈B) : j i < i ∧ f (j i)=f i := by
    simp only [j,dif_pos hi]
    exact Classical.choose_spec (mem_filter.mp hi).2
  have hB : B.card≤(coll f).card := by
    apply card_le_card_of_injOn (fun i=>(j i,i))
    · intro i hi
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_univ _⟩,hj i hi⟩
    · intro i hi k hk he
      exact congrArg Prod.snd he
  have hG : G.card≤(U.image f).card := by
    apply card_le_card_of_injOn f
    · intro i hi
      exact mem_image.mpr ⟨i,(mem_sdiff.mp hi).1,rfl⟩
    · intro i hi k hk he
      by_contra! hne
      rcases lt_or_gt_of_ne hne with h|h
      · exact (mem_sdiff.mp hk).2 (mem_filter.mpr ⟨mem_univ _,i,h,he⟩)
      · exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,k,h,he.symm⟩)
  have hsub : B⊆U := fun i hi=>(mem_filter.mp hi).1
  have hsum := card_sdiff_add_card_eq_card hsub
  change G.card+B.card=U.card at hsum
  have hu : U.card=9 := by simp [U]
  change 9≤(U.image f).card+(coll f).card
  omega

theorem coll_has_choice (x : V) (hx : pos x) (s : Bool) {p : Fin 9×Fin 9}
    (hp : p∈coll (fun i=>ev (imageForm s i) x)) :
    ∃ c∈zeroSet x,choiceAt c=⟨s,p.1,p.2⟩ := by
  obtain ⟨_,hlt,he⟩ := mem_filter.mp hp
  have hleft : (cell p.1).1<(cell p.2).1 := by
    rcases cell_order p.1 p.2 hlt with h|⟨h1,h2⟩
    · exact h
    · have hh := bf_strict x hx h2
      have heq : af (cell p.1).1=af (cell p.2).1 := congrArg af h1
      cases s <;> simp [imageForm,low,high,ev_add,ev_mul,heq] at he <;> linarith
  have hright : (cell p.2).2<(cell p.1).2 := by
    by_contra! hn
    have ha := af_strict x hx hleft
    have hb := (bf_strict x hx).monotone hn
    cases s <;> simp [imageForm,low,high,ev_add,ev_mul] at he <;> linarith
  obtain ⟨c,hc,hEq⟩ := choices_complete s p.1 p.2 hlt hleft hright
  refine ⟨c,mem_filter.mpr ⟨hc,?_⟩,hEq⟩
  rw [choice_form c hc,hEq,ev_sub]
  exact sub_eq_zero.mpr he.symm

theorem coll_le_zero_side (x : V) (hx : pos x) (s : Bool) :
    (coll (fun i=>ev (imageForm s i) x)).card≤
      ((zeroSet x).filter fun c=>(choiceAt c).side=s).card := by
  classical
  let P := coll (fun i=>ev (imageForm s i) x)
  let f : Fin 9×Fin 9→ℕ := fun p=>if hp : p∈P then Classical.choose (coll_has_choice x hx s hp) else 0
  have hf (p : Fin 9×Fin 9) (hp : p∈P) :
      f p∈zeroSet x∧choiceAt (f p)=⟨s,p.1,p.2⟩ := by
    simp only [f,dif_pos hp]
    exact Classical.choose_spec (coll_has_choice x hx s hp)
  apply card_le_card_of_injOn f
  · intro p hp
    exact mem_filter.mpr ⟨(hf p hp).1,by rw [(hf p hp).2]⟩
  · intro p hp q hq hh
    have he : (⟨s,p.1,p.2⟩:Choice)=⟨s,q.1,q.2⟩ := by
      rw [←(hf p hp).2,←(hf q hq).2,hh]
    exact Prod.ext (congrArg Choice.i he) (congrArg Choice.j he)

theorem scale_image (f : Fin 9→V) (x y : V) (c : ℤ)
    (hc : c≠0) (h : ∀ i,ev (f i) x=c*ev (f i) y) :
    (univ.image fun i=>ev (f i) x).card=(univ.image fun i=>ev (f i) y).card := by
  have he : (univ.image fun i=>ev (f i) x)=
      (univ.image fun i=>ev (f i) y).image (fun z=>c*z) := by
    rw [image_image]
    apply image_congr
    intro i _
    exact h i
  rw [he,card_image_of_injective]
  intro a b he'
  exact mul_left_cancel₀ hc he'

theorem special_cards :
    (univ.image fun i=>ev (low i) (1,1,2,2)).card=5 ∧
    (univ.image fun i=>ev (high i) (1,1,2,2)).card=9 ∧
    (univ.image fun i=>ev (low i) (2,2,1,1)).card=9 ∧
    (univ.image fun i=>ev (high i) (2,2,1,1)).card=5 := by decide +kernel

theorem full_image_bound (x : V) (hx : pos x) :
    14≤(univ.image fun i=>ev (low i) x).card+
      (univ.image fun i=>ev (high i) x).card := by
  classical
  rcases exceptional_or_small x hx with hcap|h|h
  · let Z := zeroSet x
    let ZL := Z.filter fun c=>(choiceAt c).side=false
    let ZR := Z.filter fun c=>(choiceAt c).side=true
    have hDis : Disjoint ZL ZR := disjoint_left.mpr (by
      intro c hl hr
      have h1 := (mem_filter.mp hl).2
      have h2 := (mem_filter.mp hr).2
      rw [h1] at h2
      contradiction)
    have hUnion : ZL∪ZR=Z := by
      ext c
      simp only [ZL,ZR,mem_union,mem_filter]
      cases (choiceAt c).side <;> simp
    have hSum : ZL.card+ZR.card=Z.card := by rw [←card_union_of_disjoint hDis,hUnion]
    have hL := coll_le_zero_side x hx false
    have hR := coll_le_zero_side x hx true
    have hcL := image_deficit (fun i=>ev (low i) x)
    have hcR := image_deficit (fun i=>ev (high i) x)
    change (coll (fun i=>ev (low i) x)).card≤ZL.card at hL
    change (coll (fun i=>ev (high i) x)).card≤ZR.card at hR
    change Z.card≤4 at hcap
    omega
  · obtain ⟨h1,h2,h3⟩ := h
    have he (v : V) : ev v x=x.1*ev v (1,1,2,2) := by
      simp [ev,h1,h2,h3]; ring
    rw [scale_image low x (1,1,2,2) x.1 (ne_of_gt hx.1) (fun i=>he (low i)),
      scale_image high x (1,1,2,2) x.1 (ne_of_gt hx.1) (fun i=>he (high i)),
      special_cards.1,special_cards.2.1]
  · obtain ⟨h1,h2,h3⟩ := h
    have h1' : x.1=2*x.2.2.1 := h2.symm
    have h2' : x.2.1=2*x.2.2.1 := by omega
    have h3' : x.2.2.2=x.2.2.1 := by omega
    have he (v : V) : ev v x=x.2.2.1*ev v (2,2,1,1) := by
      simp [ev,h1',h2',h3']; ring
    rw [scale_image low x (2,2,1,1) x.2.2.1 (ne_of_gt hx.2.2.1) (fun i=>he (low i)),
      scale_image high x (2,2,1,1) x.2.2.1 (ne_of_gt hx.2.2.1) (fun i=>he (high i)),
      special_cards.2.2.1,special_cards.2.2.2]

theorem sub_image_bound (x : V) (hx : pos x) (E : Finset (Fin 9)) :
    2*E.card≤(E.image fun i=>ev (low i) x).card+
      (E.image fun i=>ev (high i) x).card+4 := by
  classical
  let T : Finset (Fin 9) := univ\E
  have hu : E∪T=univ := by ext i; simp [T]
  have hcard : T.card+E.card=9 := by
    have h := card_sdiff_add_card_eq_card (subset_univ E)
    simpa [T] using h
  have aux (f : Fin 9→ℤ) : (univ.image f).card≤(E.image f).card+T.card := by
    rw [←hu,image_union]
    exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  have h := full_image_bound x hx
  have hl := aux (fun i=>ev (low i) x)
  have hr := aux (fun i=>ev (high i) x)
  omega

/-- Actual integer marks, with no phase or distinct-difference premise. -/
theorem actual_grid_bound (l r : Fin 3→ℤ) (hl : StrictMono l) (hr : StrictMono r)
    (E : Finset (Fin 9)) :
    2*E.card≤(E.image fun i=>2*l (cell i).1+r (cell i).2).card+
      (E.image fun i=>l (cell i).1+2*r (cell i).2).card+4 := by
  let x : V := (l 1-l 0,l 2-l 1,r 1-r 0,r 2-r 1)
  have hx : pos x := by
    have l1 := hl (by decide : (0:Fin 3)<1)
    have l2 := hl (by decide : (1:Fin 3)<2)
    have r1 := hr (by decide : (0:Fin 3)<1)
    have r2 := hr (by decide : (1:Fin 3)<2)
    exact ⟨by dsimp [x]; omega,by dsimp [x]; omega,by dsimp [x]; omega,by dsimp [x]; omega⟩
  have ha (i : Fin 3) : ev (af i) x=l i-l 0 := by
    fin_cases i <;> simp [af,vz,ev,x] <;> ring
  have hb (i : Fin 3) : ev (bf i) x=r i-r 0 := by
    fin_cases i <;> simp [bf,vz,ev,x] <;> ring
  have hlow : (E.image fun i=>2*l (cell i).1+r (cell i).2)=
      (E.image fun i=>ev (low i) x).image (fun z=>z+2*l 0+r 0) := by
    rw [image_image]
    apply image_congr
    intro i _
    simp [low,ev_add,ev_mul,ha,hb]; ring
  have hhigh : (E.image fun i=>l (cell i).1+2*r (cell i).2)=
      (E.image fun i=>ev (high i) x).image (fun z=>z+l 0+2*r 0) := by
    rw [image_image]
    apply image_congr
    intro i _
    simp [high,ev_add,ev_mul,ha,hb]; ring
  have hI1 : Function.Injective (fun z : ℤ=>z+2*l 0+r 0) := by
    intro a b h
    change a+2*l 0+r 0=b+2*l 0+r 0 at h
    omega
  have hI2 : Function.Injective (fun z : ℤ=>z+l 0+2*r 0) := by
    intro a b h
    change a+l 0+2*r 0=b+l 0+2*r 0 at h
    omega
  rw [hlow,hhigh,card_image_of_injective _ hI1,card_image_of_injective _ hI2]
  exact sub_image_bound x hx E

#print axioms groups_valid
#print axioms coverage
#print axioms exceptional_or_small
#print axioms choices_complete
#print axioms choice_form
#print axioms full_image_bound
#print axioms sub_image_bound
#print axioms actual_grid_bound
end Tyler650.OuterThreeRatio
