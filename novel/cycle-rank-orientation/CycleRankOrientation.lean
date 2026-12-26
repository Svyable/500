import PairedGapOrientation
import Mathlib.Logic.Relation

/-! A leaf-stripped actual integer edge support with a single directed-cycle
certificate. No general graph cycle-rank API or automatic decomposition is
asserted here; the structural certificate is an explicit premise. -/
open Finset MarginalShadow PairedGapOrientation
namespace CycleRankOrientation

def contribution (x : Edge→ℚ) (v : ℤ) (e : Edge) : ℚ :=
  (if e.1=v then x e else 0)+(if e.2=v then 1-x e else 0)

def integral (q : ℚ) : Prop := ∃ z : ℤ,q=z
def bounded (S : Finset Edge) (x : Edge→ℚ) : Prop := ∀ e∈S,0≤x e ∧ x e≤1

def degreeIntegral (S : Finset Edge) (x : Edge→ℚ) : Prop :=
  ∀ v,integral (outInc S x v)

theorem integral_add {a b : ℚ} : integral a → integral b → integral (a+b) := by
  rintro ⟨m,rfl⟩ ⟨n,rfl⟩
  exact ⟨m+n,by push_cast; ring⟩

theorem integral_sub {a b : ℚ} : integral a → integral b → integral (a-b) := by
  rintro ⟨m,rfl⟩ ⟨n,rfl⟩
  exact ⟨m-n,by push_cast; ring⟩

theorem integral_iff_binary {q : ℚ} (h0 : 0≤q) (h1 : q≤1) :
    integral q ↔ q=0∨q=1 := by
  constructor
  · rintro ⟨z,rfl⟩
    have hz0 : 0≤z := by exact_mod_cast h0
    have hz1 : z≤1 := by exact_mod_cast h1
    have hz : z=0∨z=1 := by omega
    rcases hz with rfl|rfl <;> simp
  · rintro (rfl|rfl)
    · exact ⟨0,by norm_num⟩
    · exact ⟨1,by norm_num⟩

theorem contribution_integral (x : Edge→ℚ) (v : ℤ) (e : Edge)
    (h : integral (x e)) : integral (contribution x v e) := by
  have hz : integral 0 := ⟨0,by norm_num⟩
  have h1 : integral 1 := ⟨1,by norm_num⟩
  unfold contribution
  apply integral_add
  · split
    · exact h
    · exact hz
  · split
    · exact integral_sub h1 h
    · exact hz

theorem out_insert (S : Finset Edge) (e : Edge) (he : e∉S) (x : Edge→ℚ) (v : ℤ) :
    outInc (insert e S) x v=contribution x v e+outInc S x v := by
  unfold outInc contribution
  rw [sum_insert he]

theorem out_zero_of_isolated (S : Finset Edge) (v : ℤ)
    (h : ∀ e∈S,e.1≠v ∧ e.2≠v) (x : Edge→ℚ) : outInc S x v=0 := by
  unfold outInc
  apply sum_eq_zero
  intro e he
  simp [(h e he).1,(h e he).2]

/-- An explicit leaf-elimination certificate on the actual canonical
integer edge support. A forest peels to empty; a unicyclic graph peels
to its simple cycle. We only assert results for supplied certificates. -/
inductive PeelsTo (C : Finset Edge) : Finset Edge → Prop
  | base : PeelsTo C C
  | attach {S : Finset Edge} (h : PeelsTo C S) (e : Edge) (v : ℤ)
      (hne : e∉S) (hv : e.1=v∨e.2=v)
      (hi : ∀ d∈S,d.1≠v∧d.2≠v) : PeelsTo C (insert e S)

theorem peel_subset {C S : Finset Edge} (h : PeelsTo C S) : C⊆S := by
  induction h with
  | base => exact Subset.rfl
  | attach _ e v hne hv hi ih => exact ih.trans (subset_insert _ _)

/-- At a leaf the incident variable is integral, and deleting that edge
leaves integer degree contributions. -/
theorem leaf_integral (S : Finset Edge) (e : Edge) (v : ℤ) (he : e∉S)
    (ho : e.1<e.2) (hv : e.1=v∨e.2=v) (hi : ∀ d∈S,d.1≠v∧d.2≠v)
    (x : Edge→ℚ) (hd : degreeIntegral (insert e S) x) :
    integral (x e) ∧ degreeIntegral S x := by
  have h := hd v
  rw [out_insert S e he x v,out_zero_of_isolated S v hi x,add_zero] at h
  have hxe : integral (x e) := by
    rcases hv with h1|h2
    · have h2 : e.2≠v := by omega
      simpa [contribution,h1,h2] using h
    · have h1 : e.1≠v := by omega
      have hh : integral (1-x e) := by simpa [contribution,h1,h2] using h
      have hhh := integral_sub (show integral 1 from ⟨1,by norm_num⟩) hh
      convert hhh using 1; ring
  refine ⟨hxe,fun w=>?_⟩
  have hh := hd w
  rw [out_insert S e he x w] at hh
  have h' := integral_sub hh (contribution_integral x w e hxe)
  convert h' using 1; ring

theorem peel_integral {C S : Finset Edge} (hp : PeelsTo C S) (ho : ordered S)
    (x : Edge→ℚ) (hd : degreeIntegral S x) :
    degreeIntegral C x ∧ ∀ e∈S,e∉C→integral (x e) := by
  induction hp with
  | base => exact ⟨hd,fun e he hn=>(hn he).elim⟩
  | @attach S hp e v hne hv hi ih =>
    have hh := leaf_integral S e v hne (ho e (mem_insert_self _ _)) hv hi x hd
    have hs := ih (fun d hd=>ho d (mem_insert_of_mem hd)) hh.2
    refine ⟨hs.1,?_⟩
    intro d hd hC
    rcases mem_insert.mp hd with rfl | hd
    · exact hh.1
    · exact hs.2 d hd hC

/-- Two degree-equal solutions necessarily coincide on every peeled edge;
their remaining core degree vectors coincide as well. -/
theorem peel_degree_equal {C S : Finset Edge} (hp : PeelsTo C S) (ho : ordered S)
    (x y : Edge→ℚ) (hd : ∀ v,outInc S x v=outInc S y v) :
    (∀ v,outInc C x v=outInc C y v) ∧ ∀ e∈S,e∉C→x e=y e := by
  induction hp with
  | base => exact ⟨hd,fun e he hn=>(hn he).elim⟩
  | @attach S hp e v hne hv hi ih =>
    have hh := hd v
    rw [out_insert S e hne x v,out_insert S e hne y v,
      out_zero_of_isolated S v hi x,out_zero_of_isolated S v hi y,add_zero,add_zero] at hh
    have heq : x e=y e := by
      have ho' := ho e (mem_insert_self _ _)
      rcases hv with h1|h2
      · have h2 : e.2≠v := by omega
        simpa [contribution,h1,h2] using hh
      · have h1 : e.1≠v := by omega
        simpa [contribution,h1,h2] using hh
    have hs (w : ℤ) : outInc S x w=outInc S y w := by
      have h := hd w
      rw [out_insert S e hne x w,out_insert S e hne y w] at h
      have h' : contribution x w e=contribution y w e := by simp [contribution,heq]
      rw [h'] at h
      linarith
    obtain ⟨hc,he⟩ := ih (fun d hd=>ho d (mem_insert_of_mem hd)) hs
    refine ⟨hc,?_⟩
    intro d hd hC
    rcases mem_insert.mp hd with rfl|hd
    · exact heq
    · exact he d hd hC

/-- Conversely, changing only the core without changing its degrees
leaves all original degree equations unchanged. -/
theorem peel_lift_degrees {C S : Finset Edge} (hp : PeelsTo C S)
    (x y : Edge→ℚ) (hc : ∀ v,outInc C x v=outInc C y v)
    (he : ∀ e∈S,e∉C→x e=y e) : ∀ v,outInc S x v=outInc S y v := by
  induction hp with
  | base => exact hc
  | @attach S hp e v hne hv hi ih =>
    have heC : e∉C := fun h=>hne (peel_subset hp h)
    have heq := he e (mem_insert_self _ _) heC
    have hs := ih (fun d hd hC=>he d (mem_insert_of_mem hd) hC)
    intro w
    rw [out_insert S e hne x w,out_insert S e hne y w,hs w]
    simp [contribution,heq]

theorem in_conservation (S : Finset Edge) (x : Edge→ℚ) (v : ℤ) :
    inInc S x v+outInc S x v=
      ∑ e∈S,((if e.1=v then (1:ℚ) else 0)+(if e.2=v then 1 else 0)) := by
  unfold outInc inInc
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  by_cases h1 : e.1=v <;> by_cases h2 : e.2=v <;> simp [h1,h2]

theorem in_eq_of_out_eq (S : Finset Edge) (x y : Edge→ℚ)
    (h : ∀ v,outInc S x v=outInc S y v) :
    ∀ v,inInc S x v=inInc S y v := by
  intro v
  have hx := in_conservation S x v
  have hy := in_conservation S y v
  rw [h v] at hx
  linarith

#print axioms integral_add
#print axioms integral_sub
#print axioms integral_iff_binary
#print axioms contribution_integral
#print axioms out_insert
#print axioms out_zero_of_isolated
#print axioms peel_subset
#print axioms leaf_integral
#print axioms peel_integral
#print axioms peel_degree_equal
#print axioms peel_lift_degrees
#print axioms in_conservation
#print axioms in_eq_of_out_eq
end CycleRankOrientation

namespace CycleRankOrientation

def tail (σ : Edge→Bool) (e : Edge) : ℤ := (signedEdge σ e).1
def tip (σ : Edge→Bool) (e : Edge) : ℤ := (signedEdge σ e).2

def along (σ : Edge→Bool) (x : Edge→ℚ) (e : Edge) : ℚ :=
  if σ e then x e else 1-x e

def follows (C : Finset Edge) (σ : Edge→Bool) (e f : Edge) : Prop :=
  e∈C ∧ f∈C ∧ tip σ e=tail σ f

/-- Actual finite directed-cycle core, expressed by unique incoming and
outgoing edges at every incident vertex and connectivity of their successors.
This is an explicit certificate, not a promise of automatic decomposition. -/
structure CycleCore (C : Finset Edge) (σ : Edge→Bool) : Prop where
  local_pair : ∀ v, (∃ e∈C, tail σ e=v∨tip σ e=v) →
    ∃ e∈C,∃ f∈C,tip σ e=v ∧ tail σ f=v ∧
      (∀ d∈C,tip σ d=v→d=e) ∧ (∀ d∈C,tail σ d=v→d=f)
  connected : ∀ e∈C,∀ f∈C,Relation.ReflTransGen (follows C σ) e f

theorem along_bounded (C : Finset Edge) (σ : Edge→Bool) (x : Edge→ℚ)
    (hb : bounded C x) : bounded C (along σ x) := by
  intro e he
  have hx := hb e he
  cases h : σ e <;> simp [along,h] <;> constructor <;> linarith

theorem contribution_along (σ : Edge→Bool) (x : Edge→ℚ) (v : ℤ) (e : Edge) :
    contribution x v e =
      (if tail σ e=v then along σ x e else 0)+(if tip σ e=v then 1-along σ x e else 0) := by
  cases h : σ e <;> simp [contribution,tail,tip,signedEdge,along,h]; ring

theorem out_along (C : Finset Edge) (σ : Edge→Bool) (x : Edge→ℚ) (v : ℤ) :
    outInc C x v= (∑ e∈C,if tail σ e=v then along σ x e else 0)+
      ∑ e∈C,if tip σ e=v then 1-along σ x e else 0 := by
  rw [← sum_add_distrib]
  unfold outInc
  exact sum_congr rfl (fun e _=>contribution_along σ x v e)

theorem out_on_pair {C : Finset Edge} {σ : Edge→Bool} (x : Edge→ℚ) (v : ℤ)
    (e f : Edge) (he : e∈C) (hf : f∈C) (heq : tip σ e=v) (hfq : tail σ f=v)
    (huniqE : ∀ d∈C,tip σ d=v→d=e) (huniqF : ∀ d∈C,tail σ d=v→d=f) :
    outInc C x v=along σ x f+1-along σ x e := by
  rw [out_along C σ x v]
  have h1 : (∑ d∈C,if tail σ d=v then along σ x d else 0)=along σ x f := by
    rw [sum_eq_single f]
    · rw [ite_eq_left hfq]
    · intro d hd hne
      exact ite_eq_right (fun h=>hne (huniqF d hd h))
    · exact fun hn=>(hn hf).elim
  have h2 : (∑ d∈C,if tip σ d=v then 1-along σ x d else 0)=1-along σ x e := by
    rw [sum_eq_single e]
    · rw [ite_eq_left heq]
    · intro d hd hne
      exact ite_eq_right (fun h=>hne (huniqE d hd h))
    · exact fun hn=>(hn he).elim
  rw [h1,h2]
  ring

theorem core_local_row {C : Finset Edge} {σ : Edge→Bool} (hc : CycleCore C σ)
    (x : Edge→ℚ) {e f : Edge} (h : follows C σ e f) :
    outInc C x (tip σ e)=along σ x f+1-along σ x e := by
  obtain ⟨a,ha,b,hb,haq,hbq,hua,hub⟩ := hc.local_pair (tip σ e) ⟨e,h.1,Or.inr rfl⟩
  have ea := hua e h.1 rfl
  have fb := hub f h.2.1 h.2.2.symm
  subst a
  subst b
  exact out_on_pair x _ e f h.1 h.2.1 rfl h.2.2.symm hua hub

/-- A row with a fractional preceding bit and a bounded following bit
has integral degree only at degree one, and the two bits agree. -/
theorem fractional_row {a b : ℚ} (ha : 0<a∧a<1) (hb : 0≤b∧b≤1)
    (hi : integral (b+1-a)) : b=a := by
  obtain ⟨z,hz⟩ := hi
  have hl : (0:ℚ)<z := by linarith [ha.2,hb.1]
  have hu : (z:ℚ)<2 := by linarith [ha.1,hb.2]
  have hl' : 0<z := by exact_mod_cast hl
  have hu' : z<2 := by exact_mod_cast hu
  have he : z=1 := by omega
  rw [he] at hz
  norm_num at hz
  linarith

/-- Once one cycle bit is fractional, every bit equals the same parameter. -/
theorem core_parameter {C : Finset Edge} {σ : Edge→Bool} (hc : CycleCore C σ)
    (x : Edge→ℚ) (hb : bounded C x) (hd : degreeIntegral C x)
    {e : Edge} (he : e∈C) (he' : 0<along σ x e∧along σ x e<1) :
    ∀ f∈C,along σ x f=along σ x e := by
  intro f hf
  have hpath := hc.connected e he f hf
  induction hpath with
  | refl => rfl
  | @tail a b hpath hab ih =>
    have ha : 0<along σ x a∧along σ x a<1 := by rwa [ih hab.1]
    have hb' := along_bounded C σ x hb b hab.2.1
    have h := hd (tip σ a)
    rw [core_local_row hc x hab] at h
    exact (fractional_row ha hb' h).trans (ih hab.1)

/-- The common cycle parameter gives degree one at every touched vertex. -/
theorem core_degree_one {C : Finset Edge} {σ : Edge→Bool} (hc : CycleCore C σ)
    (x : Edge→ℚ) {t : ℚ} (ht : ∀ e∈C,along σ x e=t) (v : ℤ)
    (hv : ∃ e∈C,tail σ e=v∨tip σ e=v) :
    outInc C x v=1 := by
  obtain ⟨e,he,f,hf,heq,hfq,huE,huF⟩ := hc.local_pair v hv
  rw [out_on_pair x v e f he hf heq hfq huE huF,ht f hf,ht e he]
  ring

/-- Any solution with the same degree vector as a constant-parameter cycle
also has a constant parameter, including its integral endpoints. -/
theorem core_all_parameters {C : Finset Edge} {σ : Edge→Bool} (hc : CycleCore C σ)
    (x y : Edge→ℚ) {t : ℚ} (ht : ∀ e∈C,along σ x e=t)
    (hd : ∀ v,outInc C x v=outInc C y v)
    (e : Edge) (he : e∈C) : ∀ f∈C,along σ y f=along σ y e := by
  intro f hf
  have hpath := hc.connected e he f hf
  induction hpath with
  | refl => rfl
  | @tail a b hpath hab ih =>
    have he' := core_degree_one hc x ht (tip σ a) ⟨a,hab.1,Or.inr rfl⟩
    rw [hd,core_local_row hc y hab] at he'
    linarith [ih hab.1]

theorem core_degrees_preserved {C : Finset Edge} {σ : Edge→Bool} (hc : CycleCore C σ)
    (x y : Edge→ℚ) {t u : ℚ} (ht : ∀ e∈C,along σ x e=t)
    (hu : ∀ e∈C,along σ y e=u) : ∀ v,outInc C x v=outInc C y v := by
  intro v
  by_cases h : ∃ e∈C,tail σ e=v∨tip σ e=v
  · rw [core_degree_one hc x ht v h,core_degree_one hc y hu v h]
  · rw [out_along C σ x v,out_along C σ y v]
    have h1 (e : Edge) (he : e∈C) : tail σ e≠v := fun hh=>h ⟨e,he,Or.inl hh⟩
    have h2 (e : Edge) (he : e∈C) : tip σ e≠v := fun hh=>h ⟨e,he,Or.inr hh⟩
    have hz (z : Edge→ℚ) :
        (∑ e∈C,if tail σ e=v then along σ z e else 0)=0 :=
      sum_eq_zero (fun e he=>ite_eq_right (h1 e he))
    have hz' (z : Edge→ℚ) :
        (∑ e∈C,if tip σ e=v then 1-along σ z e else 0)=0 :=
      sum_eq_zero (fun e he=>ite_eq_right (h2 e he))
    rw [hz x,hz' x,hz y,hz' y]

#print axioms along_bounded
#print axioms contribution_along
#print axioms out_along
#print axioms out_on_pair
#print axioms core_local_row
#print axioms fractional_row
#print axioms core_parameter
#print axioms core_degree_one
#print axioms core_all_parameters
#print axioms core_degrees_preserved
end CycleRankOrientation

namespace CycleRankOrientation

def PairLaw (S : Finset Edge) (x : Edge→ℚ) : Prop :=
  ∀ e∈S,∀ d∈S,e≠d→gap e=gap d→x e+x d=1

def SameGap (C : Finset Edge) (σ : Edge→Bool) : Prop :=
  ∃ e∈C,∃ d∈C,e≠d ∧ gap e=gap d ∧ σ e=σ d

def Actual (S : Finset Edge) (r s : ℤ→ℕ) : Prop :=
  ∃ G : Finset Edge,Orients S G ∧
    (∀ v,hist G fstProj v=r v ∧ hist G sndProj v=s v) ∧
    Set.InjOn diffProj (G:Set Edge)

/-- Forest case: no fractional degree-feasible orientation exists,
irrespective of the gap conditions. -/
theorem forest_actual {S : Finset Edge} (hp : PeelsTo ∅ S) (ho : ordered S)
    (r s : ℤ→ℕ) (x : Edge→ℚ) (hb : bounded S x)
    (hd : ∀ v,outInc S x v=r v ∧ inInc S x v=s v)
    (hg : PairLaw S x) : Actual S r s := by
  have hi : degreeIntegral S x := fun v=>⟨r v,by simpa using (hd v).1⟩
  have he := (peel_integral hp ho x hi).2
  apply (binary_feasible_iff S ho r s).mpr
  exact ⟨x,fun e he'=> (integral_iff_binary (hb e he').1 (hb e he').2).mp
    (he e he' (by simp)),hd,hg⟩

theorem along_eq_iff_same (σ : Edge→Bool) (x : Edge→ℚ) (e d : Edge)
    (h : σ e=σ d) (heq : along σ x e=along σ x d) : x e=x d := by
  cases h' : σ e <;> have hd : σ d=σ e := h.symm <;>
    simp [along,h',hd] at heq <;> linarith

/-- Rounding a fractional cycle to one endpoint modifies only its core;
if all paired core gaps have opposite reference signs, the rounded endpoint
is an actual integral solution. If any same-reference pair exists, the
cycle's only feasible parameter is 1/2, and no integral solution exists. -/
theorem unicyclic_feasible_iff {C S : Finset Edge} {σ : Edge→Bool}
    (hp : PeelsTo C S) (hc : CycleCore C σ) (ho : ordered S)
    (r s : ℤ→ℕ) (x : Edge→ℚ) (hb : bounded S x)
    (hd : ∀ v,outInc S x v=r v ∧ inInc S x v=s v)
    (hg : PairLaw S x) (hfrac : ∃ e∈S,¬(x e=0∨x e=1)) :
    Actual S r s ↔ ¬SameGap C σ := by
  classical
  have hsub := peel_subset hp
  have hi : degreeIntegral S x := fun v=>⟨r v,by simpa using (hd v).1⟩
  obtain ⟨hci,houtside⟩ := peel_integral hp ho x hi
  have hboundC : bounded C x := fun e he=>hb e (hsub he)
  obtain ⟨e,he,hne⟩ := hfrac
  have heC : e∈C := by
    by_contra hn
    exact hne ((integral_iff_binary (hb e he).1 (hb e he).2).mp (houtside e he hn))
  have hxe : 0<x e∧x e<1 := by
    have h := hb e he
    push Not at hne
    exact ⟨lt_of_le_of_ne h.1 (Ne.symm hne.1),lt_of_le_of_ne h.2 hne.2⟩
  let t := along σ x e
  have ht : 0<t∧t<1 := by
    dsimp [t]
    cases h : σ e <;> simp [along,h] <;> constructor <;> linarith [hxe.1,hxe.2]
  have hall : ∀ d∈C,along σ x d=t := core_parameter hc x hboundC hci heC ht
  have hinside (d : Edge) (hdC : d∈C) : 0<x d∧x d<1 := by
    have hh := hall d hdC
    cases h : σ d <;> simp [along,h] at hh <;> constructor <;> linarith [ht.1,ht.2]
  have houtside' (d : Edge) (hdS : d∈S) (hdC : d∉C) : x d=0∨x d=1 :=
    (integral_iff_binary (hb d hdS).1 (hb d hdS).2).mp (houtside d hdS hdC)
  have hnCross (a b : Edge) (ha : a∈C) (hbS : b∈S) (hbC : b∉C) (hgap : gap a=gap b) : False := by
    have hne : a≠b := fun h=>hbC (h ▸ ha)
    have heq := hg a (hsub ha) b hbS hne hgap
    have hh := hinside a ha
    rcases houtside' b hbS hbC with h|h <;> linarith
  constructor
  · intro hy hsame
    obtain ⟨a,ha,b,hbC,hne,hgap,hsign⟩ := hsame
    obtain ⟨y,hy,hyd,hyg⟩ := (binary_feasible_iff S ho r s).mp hy
    have hdegree : ∀ v,outInc S x v=outInc S y v := fun v=>(hd v).1.trans (hyd v).1.symm
    have hcore := (peel_degree_equal hp ho x y hdegree).1
    have haly := core_all_parameters hc x y hall hcore e heC
    have hsameY := along_eq_iff_same σ y a b hsign ((haly a ha).trans (haly b hbC).symm)
    have hpair := hyg a (hsub ha) b (hsub hbC) hne hgap
    rcases hy a (hsub ha) with h|h <;> linarith
  · intro hsame
    let y (a : Edge) : ℚ := if a∈C then (if σ a then 0 else 1) else x a
    have hyCore (a : Edge) (ha : a∈C) : along σ y a=0 := by
      cases h : σ a <;> simp [along,y,ha,h]
    have hyOutside (a : Edge) (ha : a∉C) : y a=x a := ite_eq_right ha
    have hyBinary (a : Edge) (ha : a∈S) : y a=0∨y a=1 := by
      by_cases h : a∈C
      · cases h' : σ a <;> simp [y,h,h']
      · rw [hyOutside a h]
        exact houtside' a ha h
    have hcore : ∀ v,outInc C x v=outInc C y v := core_degrees_preserved hc x y hall hyCore
    have hdeg := peel_lift_degrees hp x y hcore (fun a _ ha=>(hyOutside a ha).symm)
    refine (binary_feasible_iff S ho r s).mpr ⟨y,hyBinary,?_,?_⟩
    · intro v
      exact ⟨(hdeg v).symm.trans (hd v).1,
        (in_eq_of_out_eq S x y hdeg v).symm.trans (hd v).2⟩
    · intro a ha b hbS hne hgap
      by_cases haC : a∈C <;> by_cases hbC : b∈C
      · have hs : σ a≠σ b := fun h=>hsame ⟨a,haC,b,hbC,hne,hgap,h⟩
        cases h1 : σ a <;> cases h2 : σ b <;> simp [y,haC,hbC,h1,h2] at hs ⊢
      · exact (hnCross a b haC hbS hbC hgap).elim
      · exact (hnCross b a hbC ha haC hgap.symm).elim
      · rw [hyOutside a haC,hyOutside b hbC]
        exact hg a ha b hbS hne hgap

/-- If a same-reference-sign paired gap occurs in a fractional core, then
the common parameter is precisely one half. -/
theorem core_half_forced {C : Finset Edge} {σ : Edge→Bool} (x : Edge→ℚ)
    (hg : PairLaw C x) {t : ℚ} (ht : ∀ e∈C,along σ x e=t) (h : SameGap C σ) :
    t=1/2 := by
  obtain ⟨a,ha,b,hb,hne,hgap,hsign⟩ := h
  have hpair := hg a ha b hb hne hgap
  have haa := ht a ha
  have hbb := ht b hb
  cases h' : σ a <;> have hb' : σ b=σ a := hsign.symm <;>
    simp [along,h',hb'] at haa hbb <;> linarith

#print axioms forest_actual
#print axioms along_eq_iff_same
#print axioms unicyclic_feasible_iff
#print axioms core_half_forced
end CycleRankOrientation

namespace CycleRankOrientation

def triangleRef (e : Edge) : Bool := decide (e≠(0,2))

/-- The actual canonical support from #560 carries the directed-cycle
certificate used above, not a toy unrelated incidence matrix. -/
theorem triangle_core : CycleCore triangle triangleRef := by
  constructor
  · intro v hv
    obtain ⟨e,he,hv⟩ := hv
    have hv' : v=0∨v=1∨v=2 := by
      simp [triangle] at he
      rcases he with rfl|rfl|rfl <;>
        norm_num [tail,tip,signedEdge,triangleRef] at hv <;> omega
    rcases hv' with rfl|rfl|rfl
    · refine ⟨(0,2),by decide,(0,1),by decide,by decide,by decide,?_,?_⟩
      · intro d hd hh
        simp [triangle] at hd
        rcases hd with rfl|rfl|rfl <;> norm_num [tip,signedEdge,triangleRef] at hh <;> rfl
      · intro d hd hh
        simp [triangle] at hd
        rcases hd with rfl|rfl|rfl <;> norm_num [tail,signedEdge,triangleRef] at hh <;> rfl
    · refine ⟨(0,1),by decide,(1,2),by decide,by decide,by decide,?_,?_⟩
      · intro d hd hh
        simp [triangle] at hd
        rcases hd with rfl|rfl|rfl <;> norm_num [tip,signedEdge,triangleRef] at hh <;> rfl
      · intro d hd hh
        simp [triangle] at hd
        rcases hd with rfl|rfl|rfl <;> norm_num [tail,signedEdge,triangleRef] at hh <;> rfl
    · refine ⟨(1,2),by decide,(0,2),by decide,by decide,by decide,?_,?_⟩
      · intro d hd hh
        simp [triangle] at hd
        rcases hd with rfl|rfl|rfl <;> norm_num [tip,signedEdge,triangleRef] at hh <;> rfl
      · intro d hd hh
        simp [triangle] at hd
        rcases hd with rfl|rfl|rfl <;> norm_num [tail,signedEdge,triangleRef] at hh <;> rfl
  · intro e he f hf
    have h1 : follows triangle triangleRef (0,1) (1,2) := by unfold follows; decide
    have h2 : follows triangle triangleRef (1,2) (0,2) := by unfold follows; decide
    have h3 : follows triangle triangleRef (0,2) (0,1) := by unfold follows; decide
    simp [triangle] at he hf
    rcases he with rfl|rfl|rfl <;> rcases hf with rfl|rfl|rfl <;>
      first
      | exact Relation.ReflTransGen.refl
      | exact Relation.ReflTransGen.single h1
      | exact Relation.ReflTransGen.single h2
      | exact Relation.ReflTransGen.single h3
      | exact (Relation.ReflTransGen.single h1).tail h2
      | exact (Relation.ReflTransGen.single h2).tail h3
      | exact (Relation.ReflTransGen.single h3).tail h1

theorem triangle_same_gap : SameGap triangle triangleRef :=
  ⟨(0,1),by decide,(1,2),by decide,by decide,by decide,by decide⟩

/-- Specialize the general criterion back to the exact triangle data. -/
theorem triangle_via_cycle_criterion : ¬Actual triangle target target := by
  obtain ⟨x,hb,hd,hg⟩ := triangle_fractional
  have hp := triangle_parity hd hg
  have hfrac : ∃ e∈triangle,¬(x e=0∨x e=1) := by
    refine ⟨(0,1),by decide,?_⟩
    rintro (h|h) <;> rw [h] at hp <;> norm_num at hp
  intro ha
  exact ((unicyclic_feasible_iff PeelsTo.base triangle_core triangle_ordered target target
    x hb hd hg hfrac).mp ha) triangle_same_gap

#print axioms triangle_core
#print axioms triangle_same_gap
#print axioms triangle_via_cycle_criterion
end CycleRankOrientation

namespace CycleRankOrientation

def attachedTriangle : Finset Edge := insert (2,5) triangle
def attachedX (e : Edge) : ℚ := if e=(2,5) then 1 else 1/2
def attachedOut (v : ℤ) : ℕ := target v+(if v=2 then 1 else 0)
def attachedIn (v : ℤ) : ℕ := target v+(if v=5 then 1 else 0)

/-- A genuine tree attachment to the obstructed cycle: the extra leaf edge
is fixed by its marginal and has a new gap. The parity obstruction survives. -/
theorem attached_peel : PeelsTo triangle attachedTriangle := by
  refine PeelsTo.attach PeelsTo.base (2,5) 5 (by decide) (Or.inr rfl) ?_
  intro d hd
  simp [triangle] at hd
  rcases hd with rfl|rfl|rfl <;> decide

theorem attached_ordered : ordered attachedTriangle := by
  intro e he
  rcases mem_insert.mp he with rfl|he
  · decide
  · exact triangle_ordered e he

theorem attached_half_feasible :
    bounded attachedTriangle attachedX ∧
      (∀ v,outInc attachedTriangle attachedX v=attachedOut v ∧
        inInc attachedTriangle attachedX v=attachedIn v) ∧
      PairLaw attachedTriangle attachedX := by
  refine ⟨?_,?_,?_⟩
  · intro e _
    by_cases he : e=(2,5) <;> norm_num [attachedX,he]
  · intro v
    by_cases h0 : v=0 <;> by_cases h1 : v=1 <;> by_cases h2 : v=2 <;>
      by_cases h5 : v=5 <;>
      norm_num [outInc,inInc,attachedTriangle,triangle,target,attachedX,
        attachedOut,attachedIn,eq_comm, *]
  · intro e he d hd hne hg
    simp [attachedTriangle,triangle] at he hd
    rcases he with rfl|rfl|rfl|rfl <;> rcases hd with rfl|rfl|rfl|rfl <;>
      norm_num [attachedX,gap] at *

theorem attached_triangle_no_integer : ¬Actual attachedTriangle attachedOut attachedIn := by
  intro h
  obtain ⟨hb,hd,hg⟩ := attached_half_feasible
  have hfrac : ∃ e∈attachedTriangle,¬(attachedX e=0∨attachedX e=1) :=
    ⟨(0,1),by decide,by decide⟩
  exact ((unicyclic_feasible_iff attached_peel triangle_core attached_ordered
    attachedOut attachedIn attachedX hb hd hg hfrac).mp h) triangle_same_gap

#print axioms attached_peel
#print axioms attached_ordered
#print axioms attached_half_feasible
#print axioms attached_triangle_no_integer
end CycleRankOrientation
