import CycleRepair

/-! # Greedy Sidon insertion repair with arbitrary cycle openings

A residual with no leaf admits a predecessor permutation. Pulling a cover
back along it rotates every paid edge by one step. Hence *any* shared
label can be paid first. A trace uses only one child at every mixed step.
-/

set_option autoImplicit false
set_option warningAsError true

namespace SidonInsertionRepair
open SidonPairLocation

/-- The inverse image of the certificates hit by a single label is covered
by a single label. This uses head and tail uniqueness separately. -/
theorem rotation_label {A : List Nat} {x : Nat}
    (hA : IsSidon A) (hx : x ∉ A) (L : List Triple)
    (hv : ∀ p ∈ L, Valid A x p) (f : Triple → Triple)
    (hf : ∀ p ∈ L, f p ∈ L ∧ f p ≠ p)
    (hi : ∀ p ∈ L, ∀ q ∈ L, f p = f q → p = q)
    (heq : ∀ p ∈ L, ∀ q ∈ L, Forward p q ↔ f q = p) (u : Nat) :
    ∃ w, ∀ s ∈ L, Hits u (f s) → Hits w s := by
  classical
  have valid (p : Triple) (hp : p ∈ L) := hv (f p) (hf p hp).1
  by_cases h : ∃ p ∈ L, (f p).head = u
  · obtain ⟨p,hp,hu⟩ := h
    refine ⟨p.head,?_⟩
    intro s hs hh
    rcases hh with hhead | htail
    · have e := hi s hs p hp (head_unique hA (valid s hs) (valid p hp)
        (hhead.trans hu.symm))
      exact Or.inl (congrArg Triple.head e)
    · have hfor : Forward (f p) (f s) := by
        unfold Forward
        rw [hu]
        exact htail
      have e := (heq (f p) (hf p hp).1 (f s) (hf s hs).1).mp hfor
      have e' := hi (f s) (hf s hs).1 p hp e
      exact Or.inr ((heq p hp s hs).mpr e')
  · have tail (s : Triple) (hs : s ∈ L) (hh : Hits u (f s)) :
        (f s).lo = u ∨ (f s).hi = u :=
      Or.resolve_left hh (fun he => h ⟨s,hs,he⟩)
    by_cases h' : ∃ p ∈ L, Hits u (f p)
    · obtain ⟨p,hp,hu⟩ := h'
      refine ⟨p.head,?_⟩
      intro s hs hh
      have e := hi s hs p hp (tail_unique hA hx (valid s hs) (valid p hp)
        (tail s hs hh) (tail p hp hu))
      exact Or.inl (congrArg Triple.head e)
    · exact ⟨0,fun s hs hh => (h' ⟨s,hs,hh⟩).elim⟩

private theorem forward_open {A : List Nat} {x : Nat}
    (hA : IsSidon A) (hx : x ∉ A) (L : List Triple)
    (hv : ∀ p ∈ L, Valid A x p) (hn : L.Nodup)
    (hcore : ¬ ∃ p ∈ L, Leaf L p)
    {p q : Triple} (hp : p ∈ L) (hq : q ∈ L) (hpq : Forward p q)
    {v : Nat} (hvp : Hits v p) (hvq : Hits v q) (k : Nat) :
    Budget L (k+1) → Budget (avoid v L) k := by
  classical
  rintro ⟨D,hD,hcover⟩
  obtain ⟨u,hu,hup⟩ := hcover p hp
  have hlen := List.length_erase_of_mem hu
  rcases hup with hhead | htail
  · refine ⟨D.erase u,by omega,?_⟩
    intro s hs
    obtain ⟨hsL,hno⟩ := (mem_avoid v L s).mp hs
    obtain ⟨w,hw,hws⟩ := hcover s hsL
    have hne : w ≠ u := by
      intro e
      have hh : Hits u s := e ▸ hws
      rcases hh with hh | hh
      · have he := head_unique hA (hv s hsL) (hv p hp) (hh.trans hhead.symm)
        exact hno (he.symm ▸ hvp)
      · have hq' : q.lo = u ∨ q.hi = u := by
          rw [← hhead]
          exact hpq
        have he := tail_unique hA hx (hv s hsL) (hv q hq) hh hq'
        exact hno (he.symm ▸ hvq)
    exact ⟨w,(List.mem_erase_of_ne hne).mpr hw,hws⟩
  · obtain ⟨f,hf,hi,_,heq⟩ := core_predecessor hA hx L hv hn hcore
    have pull := rotation_label hA hx L hv f hf hi heq
    let g : Nat → Nat := fun w => Classical.choose (pull w)
    refine ⟨(D.erase u).map g,by rw [List.length_map]; omega,?_⟩
    intro s hs
    obtain ⟨hsL,hno⟩ := (mem_avoid v L s).mp hs
    have hfs := (hf s hsL).1
    obtain ⟨w,hw,hws⟩ := hcover (f s) hfs
    have hne : w ≠ u := by
      intro e
      have hh : Hits u (f s) := e ▸ hws
      rcases hh with hh | hh
      · have hfor : Forward (f s) p := by
          unfold Forward
          rw [hh]
          exact htail
        have he := hi p hp s hsL ((heq (f s) hfs p hp).mp hfor)
        exact hno (he ▸ hvp)
      · have he := tail_unique hA hx (hv (f s) hfs) (hv p hp) hh htail
        have he' := hi s hsL q hq (he.trans ((heq p hp q hq).mp hpq).symm)
        exact hno (he'.symm ▸ hvq)
    exact ⟨g w,List.mem_map.mpr ⟨w,(List.mem_erase_of_ne hne).mpr hw,rfl⟩,
      Classical.choose_spec (pull w) s hsL hws⟩

/-- Every shared label gives an exact one-child recursion in a leafless
residual, with no need to choose or even enumerate a component. -/
theorem any_core_edge_iff {A : List Nat} {x : Nat}
    (hA : IsSidon A) (hx : x ∉ A) (L : List Triple)
    (hv : ∀ p ∈ L, Valid A x p) (hn : L.Nodup)
    (hcore : ¬ ∃ p ∈ L, Leaf L p)
    {p q : Triple} (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q)
    {v : Nat} (hvp : Hits v p) (hvq : Hits v q) (k : Nat) :
    Budget L (k+1) ↔ Budget (avoid v L) k := by
  constructor
  · have hadj : Adjacent p q := ⟨hne,v,hvp,hvq⟩
    rcases ((adjacent_iff_forward hA hx (hv p hp) (hv q hq)).mp hadj).2 with h | h
    · exact forward_open hA hx L hv hn hcore hp hq h hvp hvq k
    · exact forward_open hA hx L hv hn hcore hq hp h hvq hvp k
  · rintro ⟨D,hD,hcov⟩
    refine ⟨v::D,by simp only [List.length_cons]; omega,?_⟩
    intro s hs
    by_cases hh : Hits v s
    · exact ⟨v,List.mem_cons_self,hh⟩
    · obtain ⟨w,hw,hws⟩ := hcov s ((mem_avoid v L s).mpr ⟨hs,hh⟩)
      exact ⟨w,List.mem_cons_of_mem _ hw,hws⟩

def GreedyChoice (L : List Triple) (v : Nat) : Prop :=
  (∃ p ∈ L, Hits v p ∧ ∀ q ∈ L, Adjacent p q → Hits v q) ∨
  ((¬ ∃ p ∈ L, Leaf L p) ∧
    ∃ p ∈ L, ∃ q ∈ L, p ≠ q ∧ Hits v p ∧ Hits v q)

inductive GreedyTrace : List Triple → List Nat → Prop
  | done : GreedyTrace [] []
  | step {L : List Triple} {D : List Nat} {v : Nat} :
      GreedyChoice L v → GreedyTrace (avoid v L) D → GreedyTrace L (v::D)

theorem greedy_trace_exists {A : List Nat} {x : Nat}
    (hA : IsSidon A) (hx : x ∉ A) (L : List Triple)
    (hv : ∀ p ∈ L, Valid A x p) (hn : L.Nodup) :
    ∃ D, GreedyTrace L D := by
  classical
  by_cases he : L = []
  · subst L
    exact ⟨[],.done⟩
  have chooseStep : ∃ v, GreedyChoice L v ∧ (avoid v L).length < L.length := by
    by_cases hl : ∃ p ∈ L, Leaf L p
    · obtain ⟨p,hp,hp'⟩ := hl
      obtain ⟨v,hh,hmax⟩ := leaf_label hp'
      exact ⟨v,Or.inl ⟨p,hp,hh,hmax⟩,avoid_length_lt hp hh⟩
    · obtain ⟨p,hp⟩ := List.exists_mem_of_length_pos (List.length_pos_iff.mpr he)
      obtain ⟨f,hf,_,_,heq⟩ := core_predecessor hA hx L hv hn hl
      obtain ⟨hfp,hne⟩ := hf p hp
      have hh : Hits (f p).head p := Or.inr ((heq (f p) hfp p hp).mpr rfl)
      exact ⟨(f p).head,Or.inr ⟨hl,f p,hfp,p,hp,hne,Or.inl rfl,hh⟩,avoid_length_lt hp hh⟩
  obtain ⟨v,hv',hlt⟩ := chooseStep
  obtain ⟨D,tr⟩ := greedy_trace_exists hA hx (avoid v L)
    (fun s hs => hv s ((mem_avoid v L s).mp hs).1) (List.Pairwise.filter _ hn)
  exact ⟨v::D,.step hv' tr⟩
termination_by L.length

/-- Every legal sequence, with arbitrary tie-breaking, is optimal. -/
theorem greedy_trace_exact {A : List Nat} {x : Nat}
    (hA : IsSidon A) (hx : x ∉ A) {L : List Triple} {D : List Nat}
    (tr : GreedyTrace L D) (hv : ∀ p ∈ L, Valid A x p) (hn : L.Nodup) :
    Covers D L ∧ ∀ k, Budget L k ↔ D.length ≤ k := by
  induction tr with
  | done =>
    refine ⟨by simp [Covers],?_⟩
    intro k
    exact ⟨fun _ => Nat.zero_le _,fun _ => ⟨[],Nat.zero_le _,by simp [Covers]⟩⟩
  | @step L D v hs _ ih =>
    obtain ⟨hc,hcost⟩ := ih (fun s h => hv s ((mem_avoid v L s).mp h).1)
      (List.Pairwise.filter _ hn)
    have step : (∃ p, p ∈ L) ∧ ∀ k, Budget L (k+1) ↔ Budget (avoid v L) k := by
      rcases hs with ⟨p,hp,hh,hmax⟩ | ⟨hcore,p,hp,q,hq,hne,hvp,hvq⟩
      · exact ⟨⟨p,hp⟩,leaf_step_budget_iff hp hh hmax⟩
      · exact ⟨⟨p,hp⟩,any_core_edge_iff hA hx L hv hn hcore hp hq hne hvp hvq⟩
    constructor
    · intro p hp
      by_cases hh : Hits v p
      · exact ⟨v,List.mem_cons_self,hh⟩
      · obtain ⟨u,hu,hup⟩ := hc p ((mem_avoid v L p).mpr ⟨hp,hh⟩)
        exact ⟨u,List.mem_cons_of_mem _ hu,hup⟩
    · intro k
      cases k with
      | zero =>
        constructor
        · rintro ⟨E,hlen,hcover⟩
          have hnil : E = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst E
          obtain ⟨p,hp⟩ := step.1
          obtain ⟨u,hu,_⟩ := hcover p hp
          simp at hu
        · simp
      | succ k =>
        rw [step.2 k,hcost k,List.length_cons]
        omega

/-- One trace suffices for an actual insertion without midpoint. -/
theorem greedy_no_midpoint {A D : List Nat} {x : Nat}
    (hA : IsSidon A) (hx : x ∉ A) (hmid : ∀ b ∈ A, ∀ c ∈ A, x+x ≠ b+c)
    (tr : GreedyTrace (collisions A x) D) :
    IsSidon (x :: remaining A D) ∧
      ∀ E : List Nat, IsSidon (x :: remaining A E) → D.length ≤ E.length := by
  obtain ⟨hc,hcost⟩ := greedy_trace_exact hA hx tr
    (fun p hp => (mem_collisions A x p).mp hp) (collisions_nodup A x)
  refine ⟨(insertion_iff_covers hA hx).mpr ⟨hc,fun b hb c hc' he =>
    (hmid b hb c hc' he).elim⟩,?_⟩
  intro E hE
  exact (hcost E.length).mp ⟨E,Nat.le_refl _,((insertion_iff_covers hA hx).mp hE).1⟩

/-- A midpoint requires at most two traces, one for each endpoint.
Within either trace there is no branching. -/
theorem greedy_midpoint {A D E : List Nat} {x b c : Nat}
    (hA : IsSidon A) (hx : x ∉ A) (hb : b ∈ A) (hc : c ∈ A)
    (he : x+x = b+c) (tb : GreedyTrace (avoid b (collisions A x)) D)
    (tc : GreedyTrace (avoid c (collisions A x)) E) (k : Nat) :
    (∃ F : List Nat, F.length ≤ k ∧ IsSidon (x :: remaining A F)) ↔
      min D.length E.length + 1 ≤ k := by
  have hn (v : Nat) : (avoid v (collisions A x)).Nodup :=
    List.Pairwise.filter _ (collisions_nodup A x)
  have hv (v : Nat) (p : Triple) (hp : p ∈ avoid v (collisions A x)) : Valid A x p :=
    (mem_collisions A x p).mp ((mem_avoid v _ p).mp hp).1
  have hD := (greedy_trace_exact hA hx tb (hv b) (hn b)).2
  have hE := (greedy_trace_exact hA hx tc (hv c) (hn c)).2
  cases k with
  | zero =>
    constructor
    · rintro ⟨F,hF,hR⟩
      have hnil : F = [] := List.eq_nil_of_length_eq_zero (by omega)
      have h := ((insertion_iff_covers hA hx).mp hR).2 b hb c hc he
      rw [hnil] at h
      simp at h
    · intro h
      omega
  | succ k =>
    rw [midpoint_budget_iff hA hx hb hc he (k+1)]
    constructor
    · rintro ⟨v,hv',j,hj,hjlen⟩
      have hbudget : Budget (avoid v (collisions A x)) k :=
        (cover_budget_iff hA hx _ (hn v) (hv v) k).mpr ⟨j,hj,by omega⟩
      rcases hv' with h | h
      · subst v
        have hh := (hD k).mp hbudget
        omega
      · subst v
        have hh := (hE k).mp hbudget
        omega
    · intro hk
      have hor : D.length ≤ k ∨ E.length ≤ k := by omega
      rcases hor with hh | hh
      · obtain ⟨j,hj,hjlen⟩ := (cover_budget_iff hA hx _ (hn b) (hv b) k).mp ((hD k).mpr hh)
        exact ⟨b,Or.inl rfl,j,hj,by omega⟩
      · obtain ⟨j,hj,hjlen⟩ := (cover_budget_iff hA hx _ (hn c) (hv c) k).mp ((hE k).mpr hh)
        exact ⟨c,Or.inr rfl,j,hj,by omega⟩

#print axioms rotation_label
#print axioms any_core_edge_iff
#print axioms greedy_trace_exists
#print axioms greedy_trace_exact
#print axioms greedy_no_midpoint
#print axioms greedy_midpoint

end SidonInsertionRepair
