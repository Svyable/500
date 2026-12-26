import NativeCycleExtraction

/-! Componentwise one-cycle elimination, with exact signed compatibility
between the surviving fractional cores. Classical signed balance is the
mechanism (Harary–Kabell, 1981, DOI 10.1017/S0013091500006398).
The result concerns the actual canonical integer orientation problem:
cross-component equal-gap pairs are not discarded by splitting degrees. -/

open Finset MarginalShadow PairedGapOrientation CycleRankOrientation
open NativeForestOrientation NativeCycleExtraction
namespace ComponentSignedOrientation

/-- A component's entire fractional support is either empty or one
directed cycle with a constant fractional along-bit. -/
structure ActiveCore (S : Finset Edge) (x : Edge→ℚ) (C : Finset Edge)
    (σ : Edge→Bool) : Prop where
  subset : C⊆S
  inside : ∀ e∈C,0<x e∧x e<1
  outside : ∀ e∈S,e∉C→x e=0∨x e=1
  shape : C=∅ ∨ (PeelsTo C S ∧ CycleCore C σ ∧
    ∃ t : ℚ,∀ e∈C,along σ x e=t)

def OneDeletion (S : Finset Edge) : Prop :=
  (supportGraph S).IsAcyclic ∨
    ∃ pivot∈S,(supportGraph (S.erase pivot)).IsAcyclic

theorem active_core_exists (S : Finset Edge) (ho : ordered S)
    (hstruct : OneDeletion S) (x : Edge→ℚ) (hb : bounded S x)
    (hd : degreeIntegral S x) :
    ∃ C,∃ σ,ActiveCore S x C σ := by
  classical
  by_cases hbin : ∀ e∈S,x e=0∨x e=1
  · exact ⟨∅,fun _=>false,empty_subset _,by simp,fun e he _=>hbin e he,Or.inl rfl⟩
  · push Not at hbin
    obtain ⟨a,ha,hna0,hna1⟩ := hbin
    have hna : ¬(x a=0∨x a=1) := fun h=>h.elim hna0 hna1
    have hdec : PeelsTo ∅ S ∨ ∃ C⊆S,∃ σ,CycleCore C σ∧PeelsTo C S := by
      rcases hstruct with hA|⟨p,hp,hT⟩
      · exact Or.inl (acyclic_peels_empty S ho hA)
      · rcases native_pivot_dichotomy S ho hp hT with h|⟨C,hC,_,σ,hc,hpeel⟩
        · exact Or.inl h
        · exact Or.inr ⟨C,hC,σ,hc,hpeel⟩
    rcases hdec with hF|⟨C,hC,σ,hc,hpeel⟩
    · exact (hna ((integral_iff_binary (hb a ha).1 (hb a ha).2).mp
        ((peel_integral hF ho x hd).2 a ha (by simp)))).elim
    · obtain ⟨hci,houtside⟩ := peel_integral hpeel ho x hd
      have hout (e : Edge) (he : e∈S) (hn : e∉C) : x e=0∨x e=1 :=
        (integral_iff_binary (hb e he).1 (hb e he).2).mp (houtside e he hn)
      have haC : a∈C := by
        by_contra hn
        exact hna (hout a ha hn)
      have hax : 0<x a∧x a<1 := by
        have hh := hb a ha
        exact ⟨lt_of_le_of_ne hh.1 hna0.symm,lt_of_le_of_ne hh.2 hna1⟩
      let t := along σ x a
      have ht : 0<t∧t<1 := by
        dsimp [t]
        cases h : σ a <;> simp [along,h] <;> constructor <;> linarith [hax.1,hax.2]
      have hall : ∀ e∈C,along σ x e=t :=
        core_parameter hc x (fun e he=>hb e (hC he)) hci haC ht
      refine ⟨C,σ,hC,?_,hout,Or.inr ⟨hpeel,hc,t,hall⟩⟩
      intro e he
      have hh := hall e he
      cases h : σ e <;> simp [along,h] at hh <;> constructor <;> linarith [ht.1,ht.2]

/-- A Boolean chooses the endpoint of the along-bit, not the actual
low-to-high variable. Equal reference gives the usual choice. -/
def choiceValue (b σ : Bool) : ℚ := if b=σ then 1 else 0

theorem choice_binary (b σ : Bool) : choiceValue b σ=0∨choiceValue b σ=1 := by
  cases b <;> cases σ <;> decide

theorem choice_pair_iff (b c σ τ : Bool) :
    choiceValue b σ+choiceValue c τ=1 ↔ (b≠c ↔ σ=τ) := by
  cases b <;> cases c <;> cases σ <;> cases τ <;> norm_num [choiceValue]

theorem choice_along (b : Bool) (σ : Edge→Bool) (e : Edge) :
    along σ (fun d=>choiceValue b (σ d)) e=(if b then 1 else 0) := by
  cases b <;> cases h : σ e <;> norm_num [along,choiceValue,h]

theorem along_choice (b : Bool) (σ : Edge→Bool) (y : Edge→ℚ) (e : Edge)
    (h : along σ y e=(if b then 1 else 0)) : y e=choiceValue b (σ e) := by
  cases b <;> cases hs : σ e <;> norm_num [along,choiceValue,hs] at h ⊢ <;> linarith

theorem active_round_degrees {S C : Finset Edge} {x y : Edge→ℚ} {σ : Edge→Bool}
    (hc : ActiveCore S x C σ) {t : ℚ} (hy : ∀ e∈C,along σ y e=t)
    (hout : ∀ e∈S,e∉C→y e=x e) :
    ∀ v,outInc S x v=outInc S y v := by
  rcases hc.shape with he|⟨hp,hcycle,τ,hx⟩
  · intro v
    unfold outInc
    apply sum_congr rfl
    intro e he'
    rw [hout e he' (by simp [he])]
  · exact peel_lift_degrees hp x y (core_degrees_preserved hcycle x y hx hy)
      (fun e he hn=>(hout e he hn).symm)

/-- Every other binary degree-equal solution has a single endpoint bit
on the active core, even if its original fractional parameter is not half. -/
theorem active_binary_bit {S C : Finset Edge} {x y : Edge→ℚ} {σ : Edge→Bool}
    (ho : ordered S) (hc : ActiveCore S x C σ)
    (hbin : ∀ e∈S,y e=0∨y e=1)
    (hdeg : ∀ v,outInc S x v=outInc S y v) :
    ∃ b : Bool,∀ e∈C,y e=choiceValue b (σ e) := by
  classical
  by_cases hem : C=∅
  · exact ⟨false,by simp [hem]⟩
  · obtain ⟨hp,hcycle,t,hx⟩ := hc.shape.resolve_left hem
    obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr hem
    have hd := (peel_degree_equal hp ho x y hdeg).1
    have hall := core_all_parameters hcycle x y hx hd a ha
    have hbinA : along σ y a=0∨along σ y a=1 := by
      rcases hbin a (hc.subset ha) with h|h <;>
        cases hs : σ a <;> norm_num [along,h,hs]
    rcases hbinA with h|h
    · exact ⟨false,fun e he=>along_choice false σ y e (by rw [hall e he,h]; rfl)⟩
    · exact ⟨true,fun e he=>along_choice true σ y e (by rw [hall e he,h]; rfl)⟩

/-- Vertex labels encode the disjoint partition: every actual edge must
have both endpoints carrying the same component label. -/
def component {I : Type*} [DecidableEq I] (S : Finset Edge) (tag : ℤ→I) (i : I) :
    Finset Edge := S.filter fun e=>tag e.1=i

theorem component_subset {I : Type*} [DecidableEq I] (S : Finset Edge)
    (tag : ℤ→I) (i : I) : component S tag i⊆S := filter_subset _ _

theorem component_out {I : Type*} [DecidableEq I] (S : Finset Edge) (tag : ℤ→I)
    (ht : ∀ e∈S,tag e.1=tag e.2) (x : Edge→ℚ) (i : I) (v : ℤ) :
    outInc (component S tag i) x v=if tag v=i then outInc S x v else 0 := by
  classical
  unfold component outInc
  rw [sum_filter]
  by_cases h : tag v=i
  · rw [ite_eq_left h]
    apply sum_congr rfl
    intro e he
    by_cases he' : tag e.1=i
    · rw [ite_eq_left he']
    · have h1 : e.1≠v := fun hh=>he' (hh.symm ▸ h)
      have h2 : e.2≠v := fun hh=>he' ((ht e he).trans (hh.symm ▸ h))
      simp [he',h1,h2]
  · rw [ite_eq_right h]
    apply sum_eq_zero
    intro e he
    by_cases he' : tag e.1=i
    · have h1 : e.1≠v := fun hh=>h (hh ▸ he')
      have h2 : e.2≠v := fun hh=>h (hh ▸ ((ht e he).symm.trans he'))
      simp [he',h1,h2]
    · simp [he']

/-- One signed relation per paired actual gap on fractional cores;
parallel and self-relations are kept, not simplified away. -/
def SignedConsistent {I : Type*} (S : Finset Edge) (tag : ℤ→I)
    (C : I→Finset Edge) (σ : I→Edge→Bool) (b : I→Bool) : Prop :=
  ∀ e∈S,∀ f∈S,e≠f → gap e=gap f→e∈C (tag e.1)→f∈C (tag f.1)→
    (b (tag e.1)≠b (tag f.1) ↔ σ (tag e.1) e=σ (tag f.1) f)

/-- Actual integer graph feasibility is equivalent to simultaneous
signed consistency on all active cores. No restriction on the number
of components or the between-component pairing graph. -/
theorem signed_core_iff {I : Type*} [DecidableEq I] (S : Finset Edge)
    (tag : ℤ→I) (ht : ∀ e∈S,tag e.1=tag e.2) (ho : ordered S)
    (r s : ℤ→ℕ) (x : Edge→ℚ)
    (hd : ∀ v,outInc S x v=r v∧inInc S x v=s v) (hg : PairLaw S x)
    (C : I→Finset Edge) (σ : I→Edge→Bool)
    (hc : ∀ i,ActiveCore (component S tag i) x (C i) (σ i)) :
    Actual S r s ↔ ∃ b,SignedConsistent S tag C σ b := by
  classical
  have hmem (e : Edge) (he : e∈S) : e∈component S tag (tag e.1) :=
    mem_filter.mpr ⟨he,rfl⟩
  have hown (i : I) (e : Edge) (he : e∈component S tag i) : tag e.1=i :=
    (mem_filter.mp he).2
  have ho' (i : I) : ordered (component S tag i) :=
    fun e he=>ho e (component_subset S tag i he)
  constructor
  · intro h
    obtain ⟨y,hy,hyd,hyg⟩ := (binary_feasible_iff S ho r s).mp h
    have hdeg (v : ℤ) : outInc S x v=outInc S y v :=
      (hd v).1.trans (hyd v).1.symm
    have hex (i : I) : ∃ b : Bool,∀ e∈C i,y e=choiceValue b (σ i e) := by
      apply active_binary_bit (ho' i) (hc i)
        (fun e he=>hy e (component_subset S tag i he))
      intro v
      rw [component_out S tag ht x i v,component_out S tag ht y i v,hdeg v]
    choose b hb using hex
    refine ⟨b,?_⟩
    intro e he f hf hne hgap heC hfC
    apply (choice_pair_iff _ _ _ _).mp
    rw [← hb (tag e.1) e heC,← hb (tag f.1) f hfC]
    exact hyg e he f hf hne hgap
  · rintro ⟨b,hb⟩
    let y (e : Edge) : ℚ :=
      if e∈C (tag e.1) then choiceValue (b (tag e.1)) (σ (tag e.1) e) else x e
    have hy : ∀ e∈S,y e=0∨y e=1 := by
      intro e he
      by_cases hh : e∈C (tag e.1)
      · simpa [y,hh] using choice_binary (b (tag e.1)) (σ (tag e.1) e)
      · simpa [y,hh] using (hc (tag e.1)).outside e (hmem e he) hh
    have hlocal (i : I) : ∀ v,outInc (component S tag i) x v=outInc (component S tag i) y v := by
      apply active_round_degrees (hc i) (t:=if b i then 1 else 0)
      · intro e he
        have htag := hown i e ((hc i).subset he)
        have hye : y e=choiceValue (b i) (σ i e) := by simp [y,htag,he]
        have hh := choice_along (b i) (σ i) e
        simpa only [along,hye] using hh
      · intro e he hne
        simp [y,hown i e he,hne]
    have hdeg (v : ℤ) : outInc S x v=outInc S y v := by
      have hh := hlocal (tag v) v
      simpa [component_out S tag ht] using hh
    refine (binary_feasible_iff S ho r s).mpr ⟨y,hy,?_,?_⟩
    · intro v
      exact ⟨(hdeg v).symm.trans (hd v).1,
        (in_eq_of_out_eq S x y hdeg v).symm.trans (hd v).2⟩
    · intro e he f hf hne hgap
      have hp := hg e he f hf hne hgap
      by_cases heC : e∈C (tag e.1) <;> by_cases hfC : f∈C (tag f.1)
      · simpa [y,heC,hfC] using
          (choice_pair_iff _ _ _ _).mpr (hb e he f hf hne hgap heC hfC)
      · have hh := (hc (tag e.1)).inside e heC
        rcases (hc (tag f.1)).outside f (hmem f hf) hfC with heq|heq <;> linarith
      · have hh := (hc (tag f.1)).inside f hfC
        rcases (hc (tag e.1)).outside e (hmem e he) heC with heq|heq <;> linarith
      · simpa [y,heC,hfC] using hp

/-- Derive all active cores directly from an actual native disjoint
one-edge-to-forest partition. The signed consistency problem is exact. -/
theorem native_signed_core_iff {I : Type*} [DecidableEq I] (S : Finset Edge)
    (tag : ℤ→I) (ht : ∀ e∈S,tag e.1=tag e.2) (ho : ordered S)
    (hstruct : ∀ i,OneDeletion (component S tag i))
    (r s : ℤ→ℕ) (x : Edge→ℚ) (hb : bounded S x)
    (hd : ∀ v,outInc S x v=r v∧inInc S x v=s v) (hg : PairLaw S x) :
    ∃ C : I→Finset Edge,∃ σ : I→Edge→Bool,
      (∀ i,ActiveCore (component S tag i) x (C i) (σ i)) ∧
      (Actual S r s ↔ ∃ b,SignedConsistent S tag C σ b) := by
  classical
  have hex (i : I) : ∃ C,∃ σ,ActiveCore (component S tag i) x C σ := by
    apply active_core_exists _ (fun e he=>ho e (component_subset S tag i he))
      (hstruct i) x (fun e he=>hb e (component_subset S tag i he))
    intro v
    rw [component_out S tag ht x i v]
    split
    · exact ⟨r v,by simpa using (hd v).1⟩
    · exact ⟨0,by norm_num⟩
  choose C σ hc using hex
  exact ⟨C,σ,hc,signed_core_iff S tag ht ho r s x hd hg C σ hc⟩

/-- Two actual vertex-disjoint triangles with distinct internal gaps,
but two cross-component pairs impose opposite signed relations. -/
def A : Finset Edge := {(0,1),(1,4),(0,4)}
def B : Finset Edge := {(10,11),(11,13),(10,13)}
def twoTriangles : Finset Edge := {(0,1),(1,4),(0,4),(10,11),(11,13),(10,13)}
def twoTag (v : ℤ) : Bool := decide (v<5)
def oneAt (S : Finset Edge) (v : ℤ) : ℕ := if v∈vertices S then 1 else 0
def half (_ : Edge) : ℚ := 1/2

theorem two_ordered : ordered twoTriangles := by
  intro e he
  simp [twoTriangles] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem two_partition : ∀ e∈twoTriangles,twoTag e.1=twoTag e.2 := by
  intro e he
  simp [twoTriangles] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem two_components :
    component twoTriangles twoTag true=A ∧ component twoTriangles twoTag false=B := by decide

theorem two_half_feasible :
    bounded twoTriangles half ∧
      (∀ v,outInc twoTriangles half v=oneAt twoTriangles v ∧
        inInc twoTriangles half v=oneAt twoTriangles v) ∧ PairLaw twoTriangles half := by
  refine ⟨by intro e _; norm_num [half],?_,by intro e _ f _ _ _; norm_num [half]⟩
  intro v
  by_cases hv : v∈vertices twoTriangles
  · have hh : v=0∨v=1∨v=4∨v=10∨v=11∨v=13 := by
      simp [vertices,twoTriangles] at hv
      tauto
    rcases hh with rfl|rfl|rfl|rfl|rfl|rfl <;>
      norm_num [outInc,inInc,twoTriangles,oneAt,vertices,half]
  · have h0 : v≠0 := fun h=>hv (h.symm ▸ (by decide : 0∈vertices twoTriangles))
    have h1 : v≠1 := fun h=>hv (h.symm ▸ (by decide : 1∈vertices twoTriangles))
    have h4 : v≠4 := fun h=>hv (h.symm ▸ (by decide : 4∈vertices twoTriangles))
    have h10 : v≠10 := fun h=>hv (h.symm ▸ (by decide : 10∈vertices twoTriangles))
    have h11 : v≠11 := fun h=>hv (h.symm ▸ (by decide : 11∈vertices twoTriangles))
    have h13 : v≠13 := fun h=>hv (h.symm ▸ (by decide : 13∈vertices twoTriangles))
    have hz : oneAt twoTriangles v=0 := by simp [oneAt,hv]
    rw [hz]
    norm_num [outInc,inInc,twoTriangles,half,eq_comm,h0,h1,h4,h10,h11,h13]

/-- Each component separately has a degree-one, distinct-difference
integral orientation. The cross-gap pair constraints are the only wall. -/
theorem individual_actual :
    Actual A (oneAt A) (oneAt A) ∧ Actual B (oneAt B) (oneAt B) := by
  have hoA : ordered A := by
    intro e he
    simp [A] at he
    rcases he with rfl|rfl|rfl <;> decide
  have hoB : ordered B := by
    intro e he
    simp [B] at he
    rcases he with rfl|rfl|rfl <;> decide
  constructor
  · apply (binary_feasible_iff A hoA _ _).mpr
    let y (e : Edge) : ℚ := if e=(0,4) then 0 else 1
    refine ⟨y,?_,?_,?_⟩
    · intro e _
      by_cases h : e=(0,4) <;> simp [y,h]
    · intro v
      by_cases h0 : v=0 <;> by_cases h1 : v=1 <;> by_cases h4 : v=4 <;>
        norm_num [outInc,inInc,A,oneAt,vertices,y,eq_comm, *]
    · intro e he f hf hn hg
      simp [A] at he hf
      rcases he with rfl|rfl|rfl <;> rcases hf with rfl|rfl|rfl <;>
        first | exact (hn rfl).elim | norm_num [gap] at hg
  · apply (binary_feasible_iff B hoB _ _).mpr
    let y (e : Edge) : ℚ := if e=(10,13) then 0 else 1
    refine ⟨y,?_,?_,?_⟩
    · intro e _
      by_cases h : e=(10,13) <;> simp [y,h]
    · intro v
      by_cases h10 : v=10 <;> by_cases h11 : v=11 <;> by_cases h13 : v=13 <;>
        norm_num [outInc,inInc,B,oneAt,vertices,y,eq_comm, *]
    · intro e he f hf hn hg
      simp [B] at he hf
      rcases he with rfl|rfl|rfl <;> rcases hf with rfl|rfl|rfl <;>
        first | exact (hn rfl).elim | norm_num [gap] at hg

theorem two_joint_impossible :
    ¬Actual twoTriangles (oneAt twoTriangles) (oneAt twoTriangles) := by
  intro h
  obtain ⟨y,hy,hd,hg⟩ := (binary_feasible_iff twoTriangles two_ordered _ _).mp h
  have h1 := (hd 1).1
  have h11 := (hd 11).1
  have h10 := (hd 10).1
  norm_num [outInc,twoTriangles,oneAt,vertices] at h1 h11 h10
  have p1 := hg (0,1) (by decide) (10,11) (by decide) (by decide) (by decide)
  have p3 := hg (1,4) (by decide) (10,13) (by decide) (by decide) (by decide)
  have hh : y (0,1)=1/2 := by linarith
  rcases hy (0,1) (by decide) with h0|h0 <;> linarith

/-- Re-label each actual path after pivot deletion as unit-gap edges.
This is a native acyclicity proof of the concrete partition, not a
supplied directed-core witness. -/
theorem two_native_structure (i : Bool) : OneDeletion (component twoTriangles twoTag i) := by
  cases i
  · rw [two_components.2]
    right
    refine ⟨(10,13),by decide,?_⟩
    let U : Finset Edge := {(10,11),(11,12)}
    have hU : (supportGraph U).IsAcyclic := by
      apply unit_support_acyclic
      intro e he
      simp [U] at he
      rcases he with rfl|rfl <;> decide
    let f : ℤ≃ℤ := Equiv.swap 13 12
    have hm (e : Edge) (he : e∈B.erase (10,13)) : (f e.1,f e.2)∈U := by
      have hn := (mem_erase.mp he).1
      have he' := (mem_erase.mp he).2
      simp [B] at he'
      rcases he' with rfl|rfl|rfl <;> first | exact (hn rfl).elim | decide
    let F : supportGraph (B.erase (10,13))→g supportGraph U :=
      ⟨f,fun h=>by
        rw [adj_iff] at h ⊢
        exact ⟨fun he=>h.1 (f.injective he),h.2.imp (fun h'=>hm _ h') (fun h'=>hm _ h')⟩⟩
    exact hU.comap F f.injective
  · rw [two_components.1]
    right
    refine ⟨(0,4),by decide,?_⟩
    let U : Finset Edge := {(0,1),(1,2)}
    have hU : (supportGraph U).IsAcyclic := by
      apply unit_support_acyclic
      intro e he
      simp [U] at he
      rcases he with rfl|rfl <;> decide
    let f : ℤ≃ℤ := Equiv.swap 4 2
    have hm (e : Edge) (he : e∈A.erase (0,4)) : (f e.1,f e.2)∈U := by
      have hn := (mem_erase.mp he).1
      have he' := (mem_erase.mp he).2
      simp [A] at he'
      rcases he' with rfl|rfl|rfl <;> first | exact (hn rfl).elim | decide
    let F : supportGraph (A.erase (0,4))→g supportGraph U :=
      ⟨f,fun h=>by
        rw [adj_iff] at h ⊢
        exact ⟨fun he=>h.1 (f.injective he),h.2.imp (fun h'=>hm _ h') (fun h'=>hm _ h')⟩⟩
    exact hU.comap F f.injective

theorem two_native_conflict :
    ∃ C : Bool→Finset Edge,∃ σ : Bool→Edge→Bool,
      (∀ i,ActiveCore (component twoTriangles twoTag i) half (C i) (σ i)) ∧
      ¬∃ b,SignedConsistent twoTriangles twoTag C σ b := by
  obtain ⟨hb,hd,hg⟩ := two_half_feasible
  obtain ⟨C,σ,hc,heq⟩ := native_signed_core_iff twoTriangles twoTag
    two_partition two_ordered two_native_structure _ _ half hb hd hg
  exact ⟨C,σ,hc,fun h=>two_joint_impossible (heq.mpr h)⟩

#print axioms two_ordered
#print axioms two_partition
#print axioms two_components
#print axioms two_half_feasible
#print axioms individual_actual
#print axioms two_joint_impossible
#print axioms two_native_structure
#print axioms two_native_conflict
#print axioms active_core_exists
#print axioms choice_binary
#print axioms choice_pair_iff
#print axioms choice_along
#print axioms along_choice
#print axioms active_round_degrees
#print axioms active_binary_bit
#print axioms component_subset
#print axioms component_out
#print axioms signed_core_iff
#print axioms native_signed_core_iff
end ComponentSignedOrientation
