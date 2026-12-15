import MatchingRepair

/-!
# Exterior Sidon insertion: exact leaf elimination

An exterior candidate orders collision certificates by distance of their
heads from the candidate. Each certificate has at most one neighbor of
greater rank. Every nonempty induced subgraph therefore has a leaf or
isolated vertex. A shared label at a leaf gives an exact budget recurrence.
-/

namespace SidonInsertionRepair

open SidonPairLocation

def Exterior (A : List Nat) (x : Nat) : Prop :=
  (∀ a ∈ A, x < a) ∨ (∀ a ∈ A, a < x)

def Adjacent (p q : Triple) : Prop :=
  p ≠ q ∧ ∃ v, Hits v p ∧ Hits v q

def Forward (p q : Triple) : Prop :=
  q.lo = p.head ∨ q.hi = p.head

def rank (x : Nat) (p : Triple) : Nat :=
  (p.head - x) + (x - p.head)

/-- Shared labels of distinct certificates must be a head-tail overlap. -/
theorem adjacent_iff_forward {A : List Nat} {x : Nat}
    (hA : IsSidon A) (hx : x ∉ A) {p q : Triple}
    (hp : Valid A x p) (hq : Valid A x q) :
    Adjacent p q ↔ p ≠ q ∧ (Forward p q ∨ Forward q p) := by
  constructor
  · rintro ⟨hne, v, h₁, h₂⟩
    refine ⟨hne, ?_⟩
    rcases h₁ with h₁ | h₁ | h₁ <;> rcases h₂ with h₂ | h₂ | h₂
    · exact (hne (head_unique hA hp hq (h₁.trans h₂.symm))).elim
    · exact Or.inl (Or.inl (h₂.trans h₁.symm))
    · exact Or.inl (Or.inr (h₂.trans h₁.symm))
    · exact Or.inr (Or.inl (h₁.trans h₂.symm))
    · exact (hne (tail_unique hA hx hp hq (Or.inl h₁) (Or.inl h₂))).elim
    · exact (hne (tail_unique hA hx hp hq (Or.inl h₁) (Or.inr h₂))).elim
    · exact Or.inr (Or.inr (h₁.trans h₂.symm))
    · exact (hne (tail_unique hA hx hp hq (Or.inr h₁) (Or.inl h₂))).elim
    · exact (hne (tail_unique hA hx hp hq (Or.inr h₁) (Or.inr h₂))).elim
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, p.head, Or.inl rfl, Or.inr h⟩
    · exact ⟨hne, q.head, Or.inr h, Or.inl rfl⟩

/-- The outgoing head-tail neighbor is unique even for interior candidates. -/
theorem forward_unique {A : List Nat} {x : Nat}
    (hA : IsSidon A) (hx : x ∉ A) {p q r : Triple}
    (hq : Valid A x q) (hr : Valid A x r)
    (hpq : Forward p q) (hpr : Forward p r) : q = r :=
  tail_unique hA hx hq hr hpq hpr

/-- Exterior arithmetic makes each head-tail step strictly increase rank. -/
theorem forward_rank {A : List Nat} {x : Nat} (hside : Exterior A x)
    {p q : Triple} (hp : Valid A x p) (hq : Valid A x q)
    (hf : Forward p q) : rank x p < rank x q := by
  have hsum := hq.2.2.2.2
  rcases hside with hside | hside
  · have ha := hside p.head hp.1
    have hb := hside q.head hq.1
    have hc := hside q.lo hq.2.1
    have hd := hside q.hi hq.2.2.1
    unfold rank
    rcases hf with hf | hf <;> omega
  · have ha := hside p.head hp.1
    have hb := hside q.head hq.1
    have hc := hside q.lo hq.2.1
    have hd := hside q.hi hq.2.2.1
    unfold rank
    rcases hf with hf | hf <;> omega

/-- At most one neighbor is of greater or equal rank. -/
theorem higher_neighbor_unique {A : List Nat} {x : Nat}
    (hA : IsSidon A) (hx : x ∉ A) (hside : Exterior A x)
    {p q r : Triple} (hp : Valid A x p) (hq : Valid A x q) (hr : Valid A x r)
    (hpq : Adjacent p q) (hpr : Adjacent p r)
    (hleq : rank x p ≤ rank x q) (hler : rank x p ≤ rank x r) : q = r := by
  have hqf : Forward p q := by
    rcases ((adjacent_iff_forward hA hx hp hq).mp hpq).2 with hf | hf
    · exact hf
    · have h := forward_rank hside hq hp hf
      omega
  have hrf : Forward p r := by
    rcases ((adjacent_iff_forward hA hx hp hr).mp hpr).2 with hf | hf
    · exact hf
    · have h := forward_rank hside hr hp hf
      omega
  exact forward_unique hA hx hq hr hqf hrf

private theorem exists_min_rank {α : Type} (f : α → Nat) (L : List α)
    (hn : L ≠ []) : ∃ p ∈ L, ∀ q ∈ L, f p ≤ f q := by
  induction L with
  | nil => exact (hn rfl).elim
  | cons p L ih =>
    by_cases h : L = []
    · subst L
      exact ⟨p, List.mem_cons_self, by simp⟩
    · obtain ⟨q, hq, hmin⟩ := ih h
      by_cases hpq : f p ≤ f q
      · refine ⟨p, List.mem_cons_self, ?_⟩
        intro r hr
        rcases List.mem_cons.mp hr with he | he
        · rw [he]
          exact Nat.le_refl _
        · exact Nat.le_trans hpq (hmin r he)
      · refine ⟨q, List.mem_cons_of_mem _ hq, ?_⟩
        intro r hr
        rcases List.mem_cons.mp hr with he | he
        · rw [he]
          omega
        · exact hmin r he

def Leaf (L : List Triple) (p : Triple) : Prop :=
  ∀ q ∈ L, ∀ r ∈ L, Adjacent p q → Adjacent p r → q = r

/-- Every nonempty induced subgraph has a vertex of degree at most one.
This is the finite forest characterization, proved for every sublist of
valid certificates (indeed any finite list of valid certificates). -/
theorem exterior_forest {A : List Nat} {x : Nat}
    (hA : IsSidon A) (hx : x ∉ A) (hside : Exterior A x)
    (L : List Triple) (hvalid : ∀ p ∈ L, Valid A x p) (hn : L ≠ []) :
    ∃ p ∈ L, Leaf L p := by
  obtain ⟨p, hp, hmin⟩ := exists_min_rank (rank x) L hn
  refine ⟨p, hp, ?_⟩
  intro q hq r hr hpq hpr
  exact higher_neighbor_unique hA hx hside (hvalid p hp) (hvalid q hq)
    (hvalid r hr) hpq hpr (hmin q hq) (hmin r hr)

theorem hits_mem {A : List Nat} {x v : Nat} {p : Triple}
    (hp : Valid A x p) (hh : Hits v p) : v ∈ A := by
  rcases hh with hh | hh | hh
  · exact hh ▸ hp.1
  · exact hh ▸ hp.2.1
  · exact hh ▸ hp.2.2.1

/-- A leaf has a label hitting it and every one of its neighbors. -/
theorem leaf_label {L : List Triple} {p : Triple} (hleaf : Leaf L p) :
    ∃ v, Hits v p ∧ ∀ q ∈ L, Adjacent p q → Hits v q := by
  classical
  by_cases h : ∃ q ∈ L, Adjacent p q
  · obtain ⟨q, hq, hn, v, hvp, hvq⟩ := h
    refine ⟨v, hvp, ?_⟩
    intro r hr hpr
    have he := hleaf r hr q hq hpr ⟨hn, v, hvp, hvq⟩
    exact he.symm ▸ hvq
  · exact ⟨p.head, Or.inl rfl, fun q hq hpq => (h ⟨q,hq,hpq⟩).elim⟩

def Budget (L : List Triple) (k : Nat) : Prop :=
  ∃ D : List Nat, D.length ≤ k ∧ Covers D L

/-- Exact exchange at a leaf: paying for its shared label costs one and
loses no repair options on the residual collision list. -/
theorem leaf_step_budget_iff {L : List Triple} {p : Triple} {v : Nat}
    (hp : p ∈ L) (hh : Hits v p)
    (hmax : ∀ q ∈ L, Adjacent p q → Hits v q) (k : Nat) :
    Budget L (k+1) ↔ Budget (avoid v L) k := by
  constructor
  · rintro ⟨D, hD, hcover⟩
    obtain ⟨w, hw, hwp⟩ := hcover p hp
    have hlen := List.length_erase_of_mem hw
    have hpos : 0 < D.length := List.length_pos_iff_exists_mem.mpr ⟨w,hw⟩
    refine ⟨D.erase w, by omega, ?_⟩
    intro q hq
    obtain ⟨hqL, hno⟩ := (mem_avoid v L q).mp hq
    obtain ⟨u, hu, huq⟩ := hcover q hqL
    have hne : u ≠ w := by
      intro he
      have hqw : Hits w q := he ▸ huq
      have hpq : p ≠ q := fun eq => hno (eq ▸ hh)
      exact hno (hmax q hqL ⟨hpq,w,hwp,hqw⟩)
    exact ⟨u, (List.mem_erase_of_ne hne).mpr hu, huq⟩
  · rintro ⟨D, hD, hcover⟩
    refine ⟨v :: D, by simp only [List.length_cons]; omega, ?_⟩
    intro q hq
    by_cases h : Hits v q
    · exact ⟨v,List.mem_cons_self,h⟩
    · obtain ⟨u,hu,huq⟩ := hcover q ((mem_avoid v L q).mpr ⟨hq,h⟩)
      exact ⟨u,List.mem_cons_of_mem _ hu,huq⟩

theorem avoid_length_lt {L : List Triple} {p : Triple} {v : Nat}
    (hp : p ∈ L) (hh : Hits v p) : (avoid v L).length < L.length := by
  let P : Triple → Bool := fun c => decide (Hits v c)
  have hperm : ((L.filter P) ++ avoid v L).Perm L := List.filter_append_perm P L
  have hlen := hperm.length_eq
  simp only [List.length_append] at hlen
  have hpos : 0 < (L.filter P).length := by
    apply List.length_pos_iff_exists_mem.mpr
    exact ⟨p, List.mem_filter.mpr ⟨hp, by simpa [P] using hh⟩⟩
  omega

/-- Every exterior residual state admits an exact greedy step and the
state strictly decreases. This applies repeatedly, not just initially. -/
theorem exterior_leaf_step {A : List Nat} {x : Nat}
    (hA : IsSidon A) (hx : x ∉ A) (hside : Exterior A x)
    (L : List Triple) (hvalid : ∀ p ∈ L, Valid A x p) (hn : L ≠ []) :
    ∃ p ∈ L, ∃ v ∈ A, Hits v p ∧ Leaf L p ∧
      (avoid v L).length < L.length ∧
      (∀ q ∈ avoid v L, Valid A x q) ∧
      (∀ k, Budget L (k+1) ↔ Budget (avoid v L) k) := by
  obtain ⟨p,hp,hleaf⟩ := exterior_forest hA hx hside L hvalid hn
  obtain ⟨v,hh,hmax⟩ := leaf_label hleaf
  exact ⟨p,hp,v,hits_mem (hvalid p hp) hh,hh,hleaf,
    avoid_length_lt hp hh,
    fun q hq => hvalid q ((mem_avoid v L q).mp hq).1,
    leaf_step_budget_iff hp hh hmax⟩

theorem exterior_no_midpoint {A : List Nat} {x : Nat}
    (hside : Exterior A x) : ∀ b ∈ A, ∀ c ∈ A, x+x ≠ b+c := by
  intro b hb c hc he
  rcases hside with hside | hside
  · have h₁ := hside b hb
    have h₂ := hside c hc
    omega
  · have h₁ := hside b hb
    have h₂ := hside c hc
    omega

/-- For exterior candidates the initial leaf recurrence is exactly the
full insertion budget. Its residual is again a forest state. -/
theorem exterior_insertion_step {A : List Nat} {x : Nat}
    (hA : IsSidon A) (hx : x ∉ A) (hside : Exterior A x)
    (hn : collisions A x ≠ []) :
    ∃ p ∈ collisions A x, ∃ v ∈ A, Hits v p ∧
      Leaf (collisions A x) p ∧
      (avoid v (collisions A x)).length < (collisions A x).length ∧
      (∀ k, (∃ D : List Nat, D.length ≤ k+1 ∧ IsSidon (x :: remaining A D)) ↔
        Budget (avoid v (collisions A x)) k) := by
  obtain ⟨p,hp,v,hv,hh,hleaf,hlt,_,hstep⟩ :=
    exterior_leaf_step hA hx hside (collisions A x)
      (fun p hp => (mem_collisions A x p).mp hp) hn
  refine ⟨p,hp,v,hv,hh,hleaf,hlt,?_⟩
  intro k
  rw [← hstep k]
  constructor
  · rintro ⟨D,hd,hD⟩
    exact ⟨D,hd,((insertion_iff_covers hA hx).mp hD).1⟩
  · rintro ⟨D,hd,hD⟩
    exact ⟨D,hd,(insertion_iff_covers hA hx).mpr
      ⟨hD,fun b hb c hc he => (exterior_no_midpoint hside b hb c hc he).elim⟩⟩

/-- Interior falsifier: a genuine triangle of mixed certificates, even
with no midpoint. This is not a forest and has no leaf in the triangle. -/
theorem interior_triangle :
    IsSidon [0,2,3,7] ∧ 4 ∉ ([0,2,3,7] : List Nat) ∧
    (∀ b ∈ ([0,2,3,7] : List Nat), ∀ c ∈ ([0,2,3,7] : List Nat), 4+4 ≠ b+c) ∧
    let p : Triple := ⟨0,2,2⟩
    let q : Triple := ⟨2,3,3⟩
    let r : Triple := ⟨3,0,7⟩
    p ∈ collisions [0,2,3,7] 4 ∧ q ∈ collisions [0,2,3,7] 4 ∧
    r ∈ collisions [0,2,3,7] 4 ∧ Adjacent p q ∧ Adjacent q r ∧ Adjacent r p := by
  refine ⟨(checkSidon_iff.mp (show checkSidon [0,2,3,7] = true from by decide)).2,
    by decide, ?_, ?_⟩
  · intro b hb c hc
    simp at hb hc
    rcases hb with h | h | h | h <;> rcases hc with j | j | j | j <;> omega
  · exact ⟨by decide,by decide,by decide,
      ⟨by decide,2,Or.inr (Or.inl rfl),Or.inl rfl⟩,
      ⟨by decide,3,Or.inr (Or.inl rfl),Or.inl rfl⟩,
      ⟨by decide,0,Or.inr (Or.inl rfl),Or.inl rfl⟩⟩

#print axioms adjacent_iff_forward
#print axioms forward_unique
#print axioms forward_rank
#print axioms higher_neighbor_unique
#print axioms exterior_forest
#print axioms leaf_step_budget_iff
#print axioms exterior_leaf_step
#print axioms exterior_insertion_step
#print axioms interior_triangle

end SidonInsertionRepair
