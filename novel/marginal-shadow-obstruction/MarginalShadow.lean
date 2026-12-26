import ZongIntegerPowers
import Mathlib.Algebra.BigOperators.Group.Finset.Pi

/-! A finite same-shadow obstruction. Reverse one directed triangle while
leaving an additional edge fixed. Even all projection multiplicities and
diagonal weighted sum bins agree, whereas difference injectivity changes.
The tensor lift uses the existing native word-image count and additive
integer separator. This is not a new sum-difference exponent bound. -/
open Finset IntGHZ ZongIntegerBridge ZongIntegerPowers
namespace MarginalShadow

abbrev Edge := ℤ×ℤ
def graphG : Finset Edge := {(0,1),(1,3),(3,0),(2,3)}
def graphH : Finset Edge := {(1,0),(3,1),(0,3),(2,3)}

def fstProj (p : Edge) : ℤ := p.1
def sndProj (p : Edge) : ℤ := p.2
def sumProj (p : Edge) : ℤ := p.1+p.2
def diffProj (p : Edge) : ℤ := p.1-p.2

def hist {V W : Type*} [DecidableEq W] (G : Finset V) (p : V→W) (z : W) : ℕ :=
  (G.filter (fun e=>p e=z)).card

/-- Equality of the full projected multiset, not just its support size. -/
theorem base_projections :
    graphG.val.map fstProj=graphH.val.map fstProj ∧
      graphG.val.map sndProj=graphH.val.map sndProj ∧
      graphG.val.map sumProj=graphH.val.map sumProj := by decide

theorem hist_eq_of_multiset_eq {V W : Type*} [DecidableEq W]
    {G H : Finset V} {p : V→W} (h : G.val.map p=H.val.map p) (z : W) :
    hist G p z=hist H p z := by
  have he := congrArg (Multiset.count z) h
  change (G.val.filter (fun a=>p a=z)).card=(H.val.filter (fun a=>p a=z)).card
  simpa only [Multiset.count_map,Multiset.countP_eq_card_filter,eq_comm] using he

theorem base_histograms :
    (∀ z, hist graphG fstProj z=hist graphH fstProj z) ∧
      (∀ z, hist graphG sndProj z=hist graphH sndProj z) ∧
      (∀ z, hist graphG sumProj z=hist graphH sumProj z) :=
  ⟨hist_eq_of_multiset_eq base_projections.1,
    hist_eq_of_multiset_eq base_projections.2.1,
    hist_eq_of_multiset_eq base_projections.2.2⟩

/-- Every diagonal weighted sum bin also sees the same unordered edge
multiset, even with arbitrary symmetric endpoint weights. -/
theorem unordered_bin_shadow :
    graphG.val.map (fun p => (sumProj p,min p.1 p.2,max p.1 p.2)) =
    graphH.val.map (fun p => (sumProj p,min p.1 p.2,max p.1 p.2)) := by decide

theorem base_difference_counts :
    graphG.card=4 ∧ graphH.card=4 ∧ (graphG.image diffProj).card=3 ∧
      (graphH.image diffProj).card=4 := by decide

/-- No global injectivity needed: filter cardinality under an injective
image map transfers each output fiber exactly. -/
theorem image_hist_eq {V W Z : Type*} [DecidableEq W] [DecidableEq Z]
    (G : Finset V) (f : V→W) (p : W→Z) (hf : Set.InjOn f (G:Set V)) (z : Z) :
    hist (G.image f) p z=hist G (p∘f) z := by
  classical
  have he : (G.image f).filter (fun y=>p y=z) =
      (G.filter (fun x=>p (f x)=z)).image f := by
    ext y
    simp only [mem_filter,mem_image]
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,hp⟩
      exact ⟨x,⟨hx,hp⟩,rfl⟩
    · rintro ⟨x,⟨hx,hp⟩,rfl⟩
      exact ⟨⟨x,hx,rfl⟩,hp⟩
  unfold hist
  rw [he]
  exact card_image_of_injOn (hf.mono (show G.filter (fun x=>p (f x)=z) ⊆ G from filter_subset _ _))

def words (G : Finset Edge) (k : ℕ) :=
  Fintype.piFinset (fun _ : Fin k=>G)

def wordProj {k : ℕ} (p : Edge→ℤ) (w : Fin k→Edge) : Vec (Fin k) :=
  fun i=>p (w i)

/-- Exactly the full Cartesian product of all local fibers. -/
theorem word_hist_eq_prod (G : Finset Edge) (p : Edge→ℤ) (k : ℕ) (z : Vec (Fin k)) :
    hist (words G k) (wordProj p) z = ∏ i, hist G p (z i) := by
  classical
  unfold hist
  have he : (words G k).filter (fun w=>wordProj p w=z) =
      Fintype.piFinset (fun i : Fin k=>G.filter (fun e=>p e=z i)) := by
    ext w
    simp only [words,mem_filter,Fintype.mem_piFinset,wordProj,funext_iff]
    exact ⟨fun h i=>⟨h.1 i,h.2 i⟩,fun h=>⟨fun i=>(h i).1,fun i=>(h i).2⟩⟩
  rw [he,Fintype.card_piFinset]

/-- The native cardinality count and exact product fiber ledger use the
same Cartesian word family. -/
theorem word_count (G : Finset Edge) (p : Edge→ℤ) (k : ℕ) :
    ((words G k).image (wordProj p)).card=(G.image p).card^k :=
  ZongIntegerPowers.word_image_card G p k

/-- Passing the common integer separator over a word projection preserves its
fibers. A scalar has either no preimage or one common vector preimage. -/
theorem scalar_hist_transport (G H : Finset Edge) (p : Edge→ℤ) (k : ℕ)
    (f : Vec (Fin k)→ℤ)
    (hf : Set.InjOn f (((words G k).image (wordProj p) ∪
      (words H k).image (wordProj p) : Finset (Vec (Fin k))):Set (Vec (Fin k))))
    (h : ∀ z,hist G p z=hist H p z) (z : ℤ) :
    hist (words G k) (f∘wordProj p) z =
      hist (words H k) (f∘wordProj p) z := by
  classical
  let U := (words G k).image (wordProj p) ∪ (words H k).image (wordProj p)
  by_cases hex : ∃ u∈U, f u=z
  · obtain ⟨u,hu,he⟩ := hex
    have hG : (words G k).filter (fun w=>(f∘wordProj p) w=z) =
        (words G k).filter (fun w=>wordProj p w=u) := by
      apply filter_congr
      intro w hw
      exact ⟨fun e=>hf (mem_union_left _ (mem_image_of_mem _ hw)) hu (e.trans he.symm),
        fun e=>by change f (wordProj p w)=z; rw [e,he]⟩
    have hH : (words H k).filter (fun w=>(f∘wordProj p) w=z) =
        (words H k).filter (fun w=>wordProj p w=u) := by
      apply filter_congr
      intro w hw
      exact ⟨fun e=>hf (mem_union_right _ (mem_image_of_mem _ hw)) hu (e.trans he.symm),
        fun e=>by change f (wordProj p w)=z; rw [e,he]⟩
    unfold hist
    rw [hG,hH]
    change hist (words G k) (wordProj p) u=hist (words H k) (wordProj p) u
    rw [word_hist_eq_prod,word_hist_eq_prod]
    exact Finset.prod_congr rfl (fun i _=>h (u i))
  · have hg : (words G k).filter (fun w=>(f∘wordProj p) w=z)=∅ := by
      apply filter_eq_empty_iff.mpr
      intro w hw he
      exact hex ⟨_,mem_union_left _ (mem_image_of_mem _ hw),he⟩
    have hh : (words H k).filter (fun w=>(f∘wordProj p) w=z)=∅ := by
      apply filter_eq_empty_iff.mpr
      intro w hw he
      exact hex ⟨_,mem_union_right _ (mem_image_of_mem _ hw),he⟩
    unfold hist
    rw [hg,hh]

#print axioms base_projections
#print axioms hist_eq_of_multiset_eq
#print axioms base_histograms
#print axioms unordered_bin_shadow
#print axioms base_difference_counts
#print axioms image_hist_eq
#print axioms word_hist_eq_prod
#print axioms word_count
#print axioms scalar_hist_transport
end MarginalShadow

namespace MarginalShadow

def graphPool (G : Finset Edge) (k : ℕ) : Finset (Vec (Fin k)) :=
  ((words G k).image (wordProj fstProj) ∪ (words G k).image (wordProj sndProj)) ∪
    ((words G k).image (wordProj sumProj) ∪ (words G k).image (wordProj diffProj))

def codeWord {k : ℕ} (f : Vec (Fin k)→ℤ) (w : Fin k→Edge) : Edge :=
  (f (wordProj fstProj w),f (wordProj sndProj w))

def codeGraph (G : Finset Edge) (k : ℕ) (f : Vec (Fin k)→ℤ) : Finset Edge :=
  (words G k).image (codeWord f)

theorem codeWord_inj (G : Finset Edge) (k : ℕ) (f : Vec (Fin k)→ℤ)
    (hf : Set.InjOn f (graphPool G k:Set (Vec (Fin k)))) :
    Set.InjOn (codeWord f) (words G k:Set (Fin k→Edge)) := by
  intro w hw v hv he
  have hx := hf
    (mem_union_left _ (mem_union_left _ (mem_image_of_mem (wordProj fstProj) hw)))
    (mem_union_left _ (mem_union_left _ (mem_image_of_mem (wordProj fstProj) hv)))
    (congrArg Prod.fst he)
  have hy := hf
    (mem_union_left _ (mem_union_right _ (mem_image_of_mem (wordProj sndProj) hw)))
    (mem_union_left _ (mem_union_right _ (mem_image_of_mem (wordProj sndProj) hv)))
    (congrArg Prod.snd he)
  funext i
  exact Prod.ext (congrFun hx i) (congrFun hy i)

theorem codeGraph_card (G : Finset Edge) (k : ℕ) (f : Vec (Fin k)→ℤ)
    (hf : Set.InjOn f (graphPool G k:Set (Vec (Fin k)))) :
    (codeGraph G k f).card = G.card^k := by
  unfold codeGraph
  rw [card_image_of_injOn (codeWord_inj G k f hf)]
  exact Fintype.card_piFinset_const G k

theorem code_proj_hist (G : Finset Edge) (k : ℕ) (f : Vec (Fin k)→ℤ) (p : Edge→ℤ)
    (hf : Set.InjOn f (graphPool G k:Set (Vec (Fin k))))
    (hc : ∀ w : Fin k→Edge, p (codeWord f w)=f (wordProj p w)) (z : ℤ) :
    hist (codeGraph G k f) p z=hist (words G k) (f∘wordProj p) z := by
  unfold codeGraph
  rw [image_hist_eq _ _ _ (codeWord_inj G k f hf)]
  congr 1
  funext w
  exact hc w

theorem code_diff_card (G : Finset Edge) (k : ℕ) (f : Vec (Fin k)→ℤ)
    (hi : Set.InjOn f (graphPool G k:Set (Vec (Fin k))))
    (hsub : ∀ x y, f (x-y)=f x-f y) :
    ((codeGraph G k f).image diffProj).card=(G.image diffProj).card^k := by
  have he : (codeGraph G k f).image diffProj =
      ((words G k).image (wordProj diffProj)).image f := by
    unfold codeGraph
    rw [image_image,image_image]
    congr 1
    funext w
    exact (hsub (wordProj fstProj w) (wordProj sndProj w)).symm
  rw [he,card_image_of_injOn]
  · exact word_count G diffProj k
  · exact hi.mono (fun _ h=>mem_union_right _ (mem_union_right _ h))

/-- A single common integer encoding (not a different coordinate system for
each graph) preserves every projection fiber. Difference-cardinality ratio
is exponentially separated: 3^k versus 4^k. -/
theorem tensor_same_shadow (k : ℕ) :
    ∃ G H : Finset Edge,
      G.card=4^k ∧ H.card=4^k ∧
      (∀ z,hist G fstProj z=hist H fstProj z) ∧
      (∀ z,hist G sndProj z=hist H sndProj z) ∧
      (∀ z,hist G sumProj z=hist H sumProj z) ∧
      (G.image diffProj).card=3^k ∧ (H.image diffProj).card=4^k := by
  classical
  obtain ⟨f,hf,hi⟩ := encode_integer (graphPool graphG k ∪ graphPool graphH k)
  have hG := hi.mono (show graphPool graphG k ⊆ _ from subset_union_left)
  have hH := hi.mono (show graphPool graphH k ⊆ _ from subset_union_right)
  have h0 : f 0=0 := by
    have he := hf 0 0
    rw [add_zero] at he
    omega
  have hn (x : Vec (Fin k)) : f (-x) = -f x := by
    have he := hf (-x) x
    rw [neg_add_cancel,h0] at he
    omega
  have hsub (x y : Vec (Fin k)) : f (x-y)=f x-f y := by
    simp only [sub_eq_add_neg,hf,hn]
  refine ⟨codeGraph graphG k f,codeGraph graphH k f,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [codeGraph_card _ _ _ hG,base_difference_counts.1]
  · rw [codeGraph_card _ _ _ hH,base_difference_counts.2.1]
  · intro z
    rw [code_proj_hist _ _ _ _ hG (fun _=>rfl),code_proj_hist _ _ _ _ hH (fun _=>rfl)]
    apply scalar_hist_transport graphG graphH fstProj k f _ base_histograms.1
    exact hi.mono (fun u hu=>by
      rcases mem_union.mp hu with h | h
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ h))
      · exact mem_union_right _ (mem_union_left _ (mem_union_left _ h)))
  · intro z
    rw [code_proj_hist _ _ _ _ hG (fun _=>rfl),code_proj_hist _ _ _ _ hH (fun _=>rfl)]
    apply scalar_hist_transport graphG graphH sndProj k f _ base_histograms.2.1
    exact hi.mono (fun u hu=>by
      rcases mem_union.mp hu with h | h
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ h))
      · exact mem_union_right _ (mem_union_left _ (mem_union_right _ h)))
  · intro z
    have hc (w : Fin k→Edge) : sumProj (codeWord f w)=f (wordProj sumProj w) :=
      (hf (wordProj fstProj w) (wordProj sndProj w)).symm
    rw [code_proj_hist _ _ _ _ hG hc,code_proj_hist _ _ _ _ hH hc]
    apply scalar_hist_transport graphG graphH sumProj k f _ base_histograms.2.2
    exact hi.mono (fun u hu=>by
      rcases mem_union.mp hu with h | h
      · exact mem_union_left _ (mem_union_right _ (mem_union_left _ h))
      · exact mem_union_right _ (mem_union_right _ (mem_union_left _ h)))
  · rw [code_diff_card _ _ _ hG hsub,base_difference_counts.2.2.1]
  · rw [code_diff_card _ _ _ hH hsub,base_difference_counts.2.2.2]

#print axioms codeWord_inj
#print axioms codeGraph_card
#print axioms code_proj_hist
#print axioms code_diff_card
#print axioms tensor_same_shadow
end MarginalShadow

namespace MarginalShadow

/-- A symmetric endpoint-weight function cannot distinguish the two graphs
in any sum bin, no matter how that symmetric weight was chosen. -/
theorem weighted_bin_eq {M : Type*} [AddCommMonoid M]
    (w : ℤ→ℤ→M) (hw : ∀ x y,w x y=w y x) (z : ℤ) :
    ∑ e∈graphG.filter (fun e=>sumProj e=z), w e.1 e.2 =
      ∑ e∈graphH.filter (fun e=>sumProj e=z), w e.1 e.2 := by
  classical
  let q (p : ℤ×ℤ×ℤ) := if p.1=z then w p.2.1 p.2.2 else 0
  have h := congrArg (fun s : Multiset (ℤ×ℤ×ℤ) => (s.map q).sum) unordered_bin_shadow
  rw [Multiset.map_map,Multiset.map_map,← Finset.sum_eq_multiset_sum,← Finset.sum_eq_multiset_sum] at h
  have he (p : Edge) : q (sumProj p,min p.1 p.2,max p.1 p.2) =
      if sumProj p=z then w p.1 p.2 else 0 := by
    by_cases hn : p.1≤p.2
    · simp [q,min_eq_left hn,max_eq_right hn]
    · have hn' := le_of_not_ge hn
      simp [q,min_eq_right hn',max_eq_left hn',hw p.2 p.1]
  rw [sum_filter,sum_filter]
  simpa only [Function.comp_apply,he] using h

/-- The omitted second moment is precisely sufficient to repair
difference-injectivity, for any finite projection. -/
theorem second_moment_eq_card_iff {V W : Type*} [DecidableEq W]
    (G : Finset V) (p : V→W) :
    (∑ z∈G.image p, (hist G p z)^2)=G.card ↔ Set.InjOn p (G:Set V) := by
  classical
  have hs : ∑ z∈G.image p, hist G p z=G.card := by
    unfold hist
    rw [sum_card_fiberwise_eq_card_filter,filter_eq_self.mpr]
    exact fun a ha=>mem_image_of_mem p ha
  have hpos (z : W) (hz : z∈G.image p) : 0<hist G p z := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    exact card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩
  have hle (z : W) (hz : z∈G.image p) : hist G p z ≤ (hist G p z)^2 := by
    have h := hpos z hz
    calc
      hist G p z = hist G p z * 1 := (mul_one _).symm
      _ ≤ hist G p z * hist G p z := Nat.mul_le_mul_left _ h
      _ = _ := (pow_two _).symm
  constructor
  · intro he
    have h : ∑ z∈G.image p,hist G p z = ∑ z∈G.image p,(hist G p z)^2 := hs.trans he.symm
    have hfix := (sum_eq_sum_iff_of_le hle).mp h
    intro a ha b hb hab
    have hz : p a∈G.image p := mem_image_of_mem p ha
    have he' := hfix (p a) hz
    have hp := hpos (p a) hz
    have hone : hist G p (p a)≤1 := by nlinarith
    exact Finset.card_le_one.mp hone a (mem_filter.mpr ⟨ha,rfl⟩)
      b (mem_filter.mpr ⟨hb,hab.symm⟩)
  · intro hi
    rw [← hs]
    apply sum_congr rfl
    intro z hz
    have hone : hist G p z≤1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      exact hi (mem_filter.mp ha).1 (mem_filter.mp hb).1
        ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
    have hp := hpos z hz
    have he : hist G p z=1 := by omega
    rw [he]
    norm_num

/-- At k=0 both sides are the singleton empty-word graph; for every positive
k one side is difference-injective and the other is not. -/
theorem tensor_opposite_injectivity {k : ℕ} (hk : 0<k) :
    ∃ G H : Finset Edge, G.card=4^k ∧ H.card=4^k ∧
      (∀ z,hist G fstProj z=hist H fstProj z) ∧
      (∀ z,hist G sndProj z=hist H sndProj z) ∧
      (∀ z,hist G sumProj z=hist H sumProj z) ∧
      (G.image diffProj).card=3^k ∧ (H.image diffProj).card=4^k ∧
      ¬Set.InjOn diffProj (G:Set Edge) ∧ Set.InjOn diffProj (H:Set Edge) := by
  obtain ⟨G,H,hG,hH,hx,hy,hs,hdG,hdH⟩ := tensor_same_shadow k
  refine ⟨G,H,hG,hH,hx,hy,hs,hdG,hdH,?_,?_⟩
  · intro hi
    have he := card_image_of_injOn hi
    rw [hdG,hG] at he
    exact (pow_lt_pow_left₀ (by decide : (3:ℕ)<4) (by positivity) hk.ne').ne he
  · exact card_image_iff.mp (hdH.trans hH.symm)

#print axioms weighted_bin_eq
#print axioms second_moment_eq_card_iff
#print axioms tensor_opposite_injectivity
end MarginalShadow

namespace MarginalShadow
/-- Dropping injectivity makes the square tariff false: the 3×3 graph has
sum-bin square count 19 and the exact rational-power comparison 19^25>3^66
certifies the uniform-mass expression 19·3^(-66/25)>1. -/
theorem dropped_diagonal_control :
    let F := ({0,1,2}:Finset ℤ).product {0,1,2}
    F.card=9 ∧ (F.image diffProj).card=5 ∧
      (∑ z∈F.image sumProj,(hist F sumProj z)^2)=19 ∧
      (3:ℕ)^66 < 19^25 := by decide

#print axioms dropped_diagonal_control
end MarginalShadow
