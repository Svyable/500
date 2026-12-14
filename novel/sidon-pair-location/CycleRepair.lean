import BalancedCore

/-! # Exact cycle elimination in Sidon collision cores

A nonempty leafless residual has a bijective predecessor map. Extract a
closed orbit by finite exhaustion. Each orbit is isolated, and its exact
label-cover cost is half its length rounded up. Together with the existing
leaf exchange this gives an exact decreasing reduction on every residual.
-/

set_option autoImplicit false
set_option warningAsError true

namespace SidonInsertionRepair
open SidonPairLocation

private theorem map_nodup_inj {α β : Type} (L : List α) (f : α → β)
    (hn : L.Nodup) (hi : ∀ p ∈ L, ∀ q ∈ L, f p = f q → p = q) :
    (L.map f).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons p L ih =>
    rw [List.nodup_cons] at hn
    apply List.nodup_cons.mpr
    constructor
    · intro hp
      obtain ⟨q,hq,he⟩ := List.mem_map.mp hp
      have h := hi q (List.mem_cons_of_mem _ hq) p List.mem_cons_self he
      exact hn.1 (h ▸ hq)
    · exact ih hn.2 (fun q hq r hr => hi q (List.mem_cons_of_mem _ hq)
        r (List.mem_cons_of_mem _ hr))

private theorem finite_inj_onto {α : Type} [DecidableEq α] (L : List α) (f : α → α)
    (hn : L.Nodup) (hm : ∀ p ∈ L, f p ∈ L)
    (hi : ∀ p ∈ L, ∀ q ∈ L, f p = f q → p = q) :
    ∀ p ∈ L, ∃ q ∈ L, f q = p := by
  have hnd := map_nodup_inj L f hn hi
  intro p hp
  apply Classical.byContradiction
  intro hno
  have hsub : L.map f ⊆ L.erase p := by
    intro q hq
    obtain ⟨r,hr,he⟩ := List.mem_map.mp hq
    have hne : q ≠ p := fun h => hno ⟨r,hr,he.trans h⟩
    exact (List.mem_erase_of_ne hne).mpr (he ▸ hm r hr)
  have hle := hnd.length_le_of_subset hsub
  rw [List.length_map, List.length_erase_of_mem hp] at hle
  have hpos := List.length_pos_of_mem hp
  omega

/-- On a leafless residual, the entire directed graph is represented by
one fixed-point-free permutation, not merely by a selection of edges. -/
theorem core_predecessor {A : List Nat} {x : Nat}
    (hA : IsSidon A) (hx : x ∉ A) (L : List Triple)
    (hv : ∀ p ∈ L, Valid A x p) (hnd : L.Nodup)
    (hn : ¬ ∃ p ∈ L, Leaf L p) :
    ∃ f : Triple → Triple,
      (∀ p ∈ L, f p ∈ L ∧ f p ≠ p) ∧
      (∀ p ∈ L, ∀ q ∈ L, f p = f q → p = q) ∧
      (∀ p ∈ L, ∃ q ∈ L, f q = p) ∧
      (∀ p ∈ L, ∀ q ∈ L, Forward p q ↔ f q = p) := by
  classical
  have hin := nonleaf_has_predecessor hA hx L hv hn
  let f : Triple → Triple := fun p =>
    if hp : p ∈ L then Classical.choose (hin p hp) else p
  have hf (p : Triple) (hp : p ∈ L) :
      f p ∈ L ∧ f p ≠ p ∧ Forward (f p) p := by
    have hh := Classical.choose_spec (hin p hp)
    simpa [f,hp] using hh
  have hi : ∀ p ∈ L, ∀ q ∈ L, f p = f q → p = q := by
    intro p hp q hq he
    have hqf := (hf q hq).2.2
    rw [← he] at hqf
    exact forward_unique hA hx (hv p hp) (hv q hq) (hf p hp).2.2 hqf
  have ho := finite_inj_onto L f hnd (fun p hp => (hf p hp).1) hi
  refine ⟨f,fun p hp => ⟨(hf p hp).1,(hf p hp).2.1⟩,hi,ho,?_⟩
  intro p hp q hq
  constructor
  · intro hpq
    obtain ⟨r,hr,he⟩ := ho p hp
    have hfr := (hf r hr).2.2
    rw [he] at hfr
    have hrq := forward_unique hA hx (hv r hr) (hv q hq) hfr hpq
    exact hrq ▸ he
  · intro he
    have h := (hf q hq).2.2
    rw [he] at h
    exact h

/-- Reverse orbit list: its next element maps to its first one.
The last element is the fixed starting vertex. -/
def BackPath (f : Triple → Triple) (s c : Triple) : List Triple → Prop
  | [] => c = s
  | q :: R => f q = c ∧ BackPath f s q R

private theorem path_start_mem (f : Triple → Triple) (s c : Triple)
    (R : List Triple) (h : BackPath f s c R) : s ∈ c :: R := by
  induction R generalizing c with
  | nil =>
    have he : c = s := h
    subst c
    exact List.mem_cons_self
  | cons q R ih =>
    exact List.mem_cons_of_mem _ (ih q h.2)

private theorem path_preimage (f : Triple → Triple) (s c : Triple)
    (R : List Triple) (h : BackPath f s c R)
    (v : Triple) (hv : v ∈ c :: R) (hne : v ≠ s) :
    ∃ q ∈ R, f q = v := by
  induction R generalizing c with
  | nil =>
    have he : c = s := h
    have hv' : v = c := by simpa using hv
    exact False.elim (hne (hv'.trans he))
  | cons q R ih =>
    rcases List.mem_cons.mp hv with he | ht
    · exact ⟨q,List.mem_cons_self,h.1.trans he.symm⟩
    · obtain ⟨u,hu,he⟩ := ih q h.2 ht
      exact ⟨u,List.mem_cons_of_mem _ hu,he⟩

private theorem path_tail_image (f : Triple → Triple) (s c : Triple)
    (R : List Triple) (h : BackPath f s c R) :
    ∀ v ∈ R, f v ∈ c :: R := by
  induction R generalizing c with
  | nil => intro v hv; simp at hv
  | cons q R ih =>
    intro v hv
    rcases List.mem_cons.mp hv with he | ht
    · rw [he,h.1]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih q h.2 v ht)

private theorem path_close (L : List Triple) (f : Triple → Triple)
    (hi : ∀ p ∈ L, ∀ q ∈ L, f p = f q → p = q)
    (s c : Triple) (R : List Triple) (h : BackPath f s c R)
    (hn : (c::R).Nodup) (hsub : (c::R) ⊆ L)
    (hm : f c ∈ c::R) : f c = s := by
  apply Classical.byContradiction
  intro hne
  obtain ⟨q,hq,he⟩ := path_preimage f s c R h (f c) hm hne
  have hqc := hi q (hsub (List.mem_cons_of_mem _ hq)) c
    (hsub List.mem_cons_self) he
  exact (List.nodup_cons.mp hn).1 (hqc ▸ hq)

private theorem grow_cycle (L : List Triple) (f : Triple → Triple)
    (hf : ∀ p ∈ L, f p ∈ L)
    (hi : ∀ p ∈ L, ∀ q ∈ L, f p = f q → p = q)
    (s : Triple) (fuel : Nat) (c : Triple) (R : List Triple)
    (hpath : BackPath f s c R) (hn : (c::R).Nodup)
    (hsub : (c::R) ⊆ L) (hbound : L.length ≤ (c::R).length+fuel) :
    ∃ t Q, BackPath f s t Q ∧ f t = s ∧ (t::Q).Nodup ∧ (t::Q) ⊆ L := by
  induction fuel generalizing c R with
  | zero =>
    by_cases hm : f c ∈ c::R
    · exact ⟨c,R,hpath,path_close L f hi s c R hpath hn hsub hm,hn,hsub⟩
    · have hnew : (f c::c::R).Nodup := List.nodup_cons.mpr ⟨hm,hn⟩
      have hs : (f c::c::R) ⊆ L := by
        intro p hp
        rcases List.mem_cons.mp hp with he | ht
        · exact he.symm ▸ (hf c (hsub List.mem_cons_self))
        · exact hsub ht
      have hb := hnew.length_le_of_subset hs
      simp only [List.length_cons] at hb hbound
      omega
  | succ fuel ih =>
    by_cases hm : f c ∈ c::R
    · exact ⟨c,R,hpath,path_close L f hi s c R hpath hn hsub hm,hn,hsub⟩
    · have hnew : (f c::c::R).Nodup := List.nodup_cons.mpr ⟨hm,hn⟩
      have hs : (f c::c::R) ⊆ L := by
        intro p hp
        rcases List.mem_cons.mp hp with he | ht
        · exact he.symm ▸ (hf c (hsub List.mem_cons_self))
        · exact hsub ht
      exact ih (f c) (c::R) ⟨rfl,hpath⟩ hnew hs (by
        simp only [List.length_cons] at hbound ⊢
        omega)

private theorem closed_image (f : Triple → Triple) (s c : Triple)
    (R : List Triple) (h : BackPath f s c R) (hc : f c = s) :
    ∀ p ∈ c::R, f p ∈ c::R := by
  intro p hp
  rcases List.mem_cons.mp hp with he | ht
  · rw [he,hc]
    exact path_start_mem f s c R h
  · exact path_tail_image f s c R h p ht

private theorem closed_preimage (f : Triple → Triple) (s c : Triple)
    (R : List Triple) (h : BackPath f s c R) (hc : f c = s) :
    ∀ p ∈ c::R, ∃ q ∈ c::R, f q = p := by
  intro p hp
  by_cases he : p = s
  · exact ⟨c,List.mem_cons_self,hc.trans he.symm⟩
  · obtain ⟨q,hq,hf⟩ := path_preimage f s c R h p hp he
    exact ⟨q,List.mem_cons_of_mem _ hq,hf⟩

/-- Closed orbit is isolated in the actual residual collision graph. -/
theorem orbit_isolated {A : List Nat} {x : Nat}
    (hA : IsSidon A) (hx : x ∉ A) (L : List Triple)
    (hv : ∀ p ∈ L, Valid A x p) (f : Triple → Triple)
    (hi : ∀ p ∈ L, ∀ q ∈ L, f p = f q → p = q)
    (heq : ∀ p ∈ L, ∀ q ∈ L, Forward p q ↔ f q = p)
    (s c : Triple) (R : List Triple) (h : BackPath f s c R)
    (hc : f c = s) (hsub : (c::R) ⊆ L) :
    ∀ p ∈ c::R, ∀ q ∈ L, Adjacent p q → q ∈ c::R := by
  intro p hp q hq ha
  rcases ((adjacent_iff_forward hA hx (hv p (hsub hp)) (hv q hq)).mp ha).2 with hpq | hqp
  · have he := (heq p (hsub hp) q hq).mp hpq
    obtain ⟨u,hu,heu⟩ := closed_preimage f s c R h hc p hp
    have huq := hi u (hsub hu) q hq (heu.trans he.symm)
    exact huq ▸ hu
  · have he := (heq q hq p (hsub hp)).mp hqp
    exact he ▸ closed_image f s c R h hc p hp

private theorem min_three (C : List Triple) (hne : C ≠ [])
    (hn : ¬ ∃ p ∈ C, Leaf C p) : 3 ≤ C.length := by
  cases C with
  | nil => exact False.elim (hne rfl)
  | cons p R =>
    cases R with
    | nil =>
      exfalso
      apply hn
      refine ⟨p,List.mem_cons_self,?_⟩
      intro q hq r hr hpq hpr
      have he : q = p := by simpa using hq
      exact False.elim (hpq.1 he.symm)
    | cons q R =>
      cases R with
      | nil =>
        exfalso
        apply hn
        refine ⟨p,List.mem_cons_self,?_⟩
        intro u hu v hv hpu hpv
        have hu' : u = p ∨ u = q := by simpa using hu
        have hv' : v = p ∨ v = q := by simpa using hv
        exact (hu'.resolve_left (fun h => hpu.1 h.symm)).trans
          (hv'.resolve_left (fun h => hpv.1 h.symm)).symm
      | cons r R => simp only [List.length_cons]; omega

/-- Exact upper cover cost for a consecutive orbit list: pair adjacent
vertices, using their common head label; pay one for a leftover vertex. -/
private theorem path_cover (L : List Triple) (f : Triple → Triple)
    (heq : ∀ p ∈ L, ∀ q ∈ L, Forward p q ↔ f q = p)
    (s c : Triple) (R : List Triple) (h : BackPath f s c R)
    (hsub : (c::R) ⊆ L) :
    ∃ D : List Nat, D.length = ((c::R).length+1)/2 ∧ Covers D (c::R) := by
  cases R with
  | nil =>
    refine ⟨[c.head],by simp,?_⟩
    intro p hp
    have he : p = c := by simpa using hp
    exact ⟨c.head,List.mem_cons_self,Or.inl (congrArg Triple.head he)⟩
  | cons q Q =>
    have hforward : Forward c q := (heq c (hsub List.mem_cons_self) q
      (hsub (List.mem_cons_of_mem _ List.mem_cons_self))).mpr h.1
    have hpair : Hits c.head q := Or.inr hforward
    cases Q with
    | nil =>
      refine ⟨[c.head],by simp,?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with he | ht
      · exact ⟨c.head,List.mem_cons_self,Or.inl (congrArg Triple.head he)⟩
      · have he : p = q := by simpa using ht
        exact ⟨c.head,List.mem_cons_self,he.symm ▸ hpair⟩
    | cons r T =>
      have ht : (r::T) ⊆ L := fun _ hp => hsub
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))
      obtain ⟨D,hD,hcover⟩ := path_cover L f heq s r T h.2.2 ht
      refine ⟨c.head::D,?_,?_⟩
      · simp only [List.length_cons] at hD ⊢
        omega
      · intro p hp
        rcases List.mem_cons.mp hp with he | hp
        · exact ⟨c.head,List.mem_cons_self,Or.inl (congrArg Triple.head he)⟩
        · rcases List.mem_cons.mp hp with he | hp
          · exact ⟨c.head,List.mem_cons_self,he.symm ▸ hpair⟩
          · obtain ⟨v,hv,hh⟩ := hcover p hp
            exact ⟨v,List.mem_cons_of_mem _ hv,hh⟩
termination_by R.length

/-- Splitting an isolated group with a sharp cover separates the
budget exactly. This uses actual old-label covers, not a graph oracle. -/
theorem isolated_budget_split {A : List Nat} {x : Nat}
    (hA : IsSidon A) (hx : x ∉ A) (L C R : List Triple)
    (hperm : (C++R).Perm L) (hnC : C.Nodup)
    (hvC : ∀ p ∈ C, Valid A x p)
    (hsep : ∀ p ∈ C, ∀ q ∈ R, ∀ v, Hits v p → ¬ Hits v q)
    (hupper : ∃ D : List Nat, D.length = (C.length+1)/2 ∧ Covers D C)
    (k : Nat) :
    Budget L k ↔ (C.length+1)/2 ≤ k ∧ Budget R (k-(C.length+1)/2) := by
  constructor
  · rintro ⟨D,hD,hcover⟩
    let P : Nat → Bool := fun v => C.any (fun p => decide (Hits v p))
    let D₁ := D.filter P
    let D₂ := D.filter (fun v => !P v)
    have hlen := (List.filter_append_perm P D).length_eq
    simp only [List.length_append] at hlen
    change D₁.length+D₂.length = D.length at hlen
    have hc : Covers D₁ C := by
      intro p hp
      obtain ⟨v,hv,hh⟩ := hcover p (hperm.mem_iff.mp (List.mem_append_left _ hp))
      have hP : P v = true := List.any_eq_true.mpr ⟨p,hp,by simpa using hh⟩
      exact ⟨v,List.mem_filter.mpr ⟨hv,hP⟩,hh⟩
    have hr : Covers D₂ R := by
      intro q hq
      obtain ⟨v,hv,hh⟩ := hcover q (hperm.mem_iff.mp (List.mem_append_right _ hq))
      have hP : P v = false := by
        apply List.any_eq_false.mpr
        intro p hp
        have hno : ¬ Hits v p := fun h => hsep p hp q hq v h hh
        simpa using hno
      exact ⟨v,List.mem_filter.mpr ⟨hv,by simp [hP]⟩,hh⟩
    have hb := cover_bound hA hx D₁ C hnC hvC (by
      intro p hp
      obtain ⟨v,hv,hh⟩ := hc p hp
      rcases hh with he | he | he
      · exact Or.inl (he.symm ▸ hv)
      · exact Or.inr (Or.inl (he.symm ▸ hv))
      · exact Or.inr (Or.inr (he.symm ▸ hv)))
    have hcost : (C.length+1)/2 ≤ D₁.length := by omega
    exact ⟨by omega, D₂, by omega,hr⟩
  · rintro ⟨hk,D₂,hD₂,hr⟩
    obtain ⟨D₁,hD₁,hc⟩ := hupper
    refine ⟨D₁++D₂,by simp only [List.length_append]; omega,?_⟩
    intro p hp
    rcases List.mem_append.mp (hperm.mem_iff.mpr hp) with h | h
    · obtain ⟨v,hv,hh⟩ := hc p h
      exact ⟨v,List.mem_append_left _ hv,hh⟩
    · obtain ⟨v,hv,hh⟩ := hr p h
      exact ⟨v,List.mem_append_right _ hv,hh⟩

/-- Main cycle theorem: extract an actual isolated orbit of at least
three distinct vertices, with sharp cost ceil(length/2). -/
theorem leafless_cycle_step {A : List Nat} {x : Nat}
    (hA : IsSidon A) (hx : x ∉ A) (L : List Triple)
    (hv : ∀ p ∈ L, Valid A x p) (hnd : L.Nodup) (hne : L ≠ [])
    (hn : ¬ ∃ p ∈ L, Leaf L p) :
    ∃ C R : List Triple, (C++R).Perm L ∧ C.Nodup ∧ R.Nodup ∧
      3 ≤ C.length ∧ R.length < L.length ∧
      (∀ p ∈ C, ∀ q ∈ R, ∀ v, Hits v p → ¬ Hits v q) ∧
      (∀ k, Budget L k ↔ (C.length+1)/2 ≤ k ∧ Budget R (k-(C.length+1)/2)) := by
  classical
  obtain ⟨f,hf,hi,_,heq⟩ := core_predecessor hA hx L hv hnd hn
  obtain ⟨s,hs⟩ := List.exists_mem_of_length_pos (List.length_pos_iff.mpr hne)
  obtain ⟨c,Q,hpath,hc,hC,hsub⟩ := grow_cycle L f (fun p hp => (hf p hp).1)
    hi s L.length s [] rfl (by simp) (by
      intro p hp
      have h : p = s := by simpa using hp
      rw [h]
      exact hs)
    (by simp only [List.length_cons,List.length_nil]; omega)
  let C := c::Q
  let R := L.filter (fun p => !decide (p ∈ C))
  have hRmem : ∀ p, p ∈ R ↔ p ∈ L ∧ p ∉ C := by intro p; simp [R]
  have hR : R.Nodup := List.Pairwise.filter _ hnd
  have hclosed := orbit_isolated hA hx L hv f hi heq s c Q hpath hc hsub
  have hsep : ∀ p ∈ C, ∀ q ∈ R, ∀ v, Hits v p → ¬ Hits v q := by
    intro p hp q hq v h₁ h₂
    obtain ⟨hqL,hqC⟩ := (hRmem q).mp hq
    have hne' : p ≠ q := fun he => hqC (he ▸ hp)
    exact hqC (hclosed p hp q hqL ⟨hne',v,h₁,h₂⟩)
  have hperm : (C++R).Perm L := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_append.mpr ⟨hC,hR,?_⟩) hnd).mpr
    · intro p
      rw [List.mem_append,hRmem]
      constructor
      · rintro (hp | hp)
        · exact hsub hp
        · exact hp.1
      · intro hp
        by_cases h : p ∈ C
        · exact Or.inl h
        · exact Or.inr ⟨hp,h⟩
    · intro p hp q hq he
      exact ((hRmem q).mp hq).2 (he ▸ hp)
  have hnonleaf : ¬ ∃ p ∈ C, Leaf C p := by
    rintro ⟨p,hp,hl⟩
    apply hn
    refine ⟨p,hsub hp,?_⟩
    intro q hq r hr hpq hpr
    exact hl q (hclosed p hp q hq hpq) r (hclosed p hp r hr hpr) hpq hpr
  have hthree := min_three C (by simp [C]) hnonleaf
  have hlen := hperm.length_eq
  simp only [List.length_append] at hlen
  have hupper := path_cover L f heq s c Q hpath hsub
  exact ⟨C,R,hperm,hC,hR,hthree,by omega,hsep,
    isolated_budget_split hA hx L C R hperm hC
      (fun p hp => hv p (hsub hp)) hsep hupper⟩

private theorem no_empty_budget (L : List Triple) (hne : L ≠ []) :
    ¬ Budget L 0 := by
  rintro ⟨D,hd,hcov⟩
  have he : D = [] := List.eq_nil_of_length_eq_zero (by omega)
  obtain ⟨p,hp⟩ := List.exists_mem_of_length_pos (List.length_pos_iff.mpr hne)
  obtain ⟨v,hv,_⟩ := hcov p hp
  rw [he] at hv
  simp at hv

/-- Every nonempty mixed-collision state has an exact strictly decreasing
reduction: one leaf payment, or one whole cycle at its parity cost.
No exterior or subset-mean hypothesis remains. -/
theorem arbitrary_exact_reduction {A : List Nat} {x : Nat}
    (hA : IsSidon A) (hx : x ∉ A) (L : List Triple)
    (hv : ∀ p ∈ L, Valid A x p) (hnd : L.Nodup) (hne : L ≠ []) :
    ∃ cost : Nat, ∃ R : List Triple, 0 < cost ∧ R.length < L.length ∧
      R.Nodup ∧ (∀ p ∈ R, Valid A x p) ∧
      (∀ k, Budget L k ↔ cost ≤ k ∧ Budget R (k-cost)) := by
  classical
  by_cases hl : ∃ p ∈ L, Leaf L p
  · obtain ⟨p,hp,hl⟩ := hl
    obtain ⟨v,hh,hmax⟩ := leaf_label hl
    refine ⟨1,avoid v L,by decide,avoid_length_lt hp hh,
      List.Pairwise.filter _ hnd,fun q hq => hv q ((mem_avoid v L q).mp hq).1,?_⟩
    intro k
    cases k with
    | zero =>
      constructor
      · intro h
        exact False.elim (no_empty_budget L hne h)
      · intro h
        omega
    | succ k =>
      have he := leaf_step_budget_iff hp hh hmax k
      constructor
      · intro h
        exact ⟨by omega,by simpa using he.mp h⟩
      · intro h
        apply he.mpr
        simpa using h.2
  · obtain ⟨C,R,hperm,_,hR,hnC,hlt,_,hb⟩ :=
      leafless_cycle_step hA hx L hv hnd hne hl
    refine ⟨(C.length+1)/2,R,by omega,hlt,hR,?_,hb⟩
    intro p hp
    exact hv p (hperm.mem_iff.mp (List.mem_append_right _ hp))

/-- Exact scalar budget returned by a finite sequence of the certified
leaf/cycle reductions. The recursion terminates by residual length. -/
theorem exact_repair_cost {A : List Nat} {x : Nat}
    (hA : IsSidon A) (hx : x ∉ A) (L : List Triple)
    (hv : ∀ p ∈ L, Valid A x p) (hnd : L.Nodup) :
    ∃ cost : Nat, ∀ k, Budget L k ↔ cost ≤ k := by
  by_cases hn : L = []
  · subst L
    exact ⟨0,fun k => ⟨fun _ => Nat.zero_le k,fun _ => ⟨[],by simp,by simp [Covers]⟩⟩⟩
  · obtain ⟨c,R,hc,hlt,hR,hvR,he⟩ :=
      arbitrary_exact_reduction hA hx L hv hnd hn
    obtain ⟨d,hd⟩ := exact_repair_cost hA hx R hvR hR
    refine ⟨c+d,?_⟩
    intro k
    rw [he k,hd (k-c)]
    omega
termination_by L.length

#print axioms core_predecessor
#print axioms orbit_isolated
#print axioms isolated_budget_split
#print axioms leafless_cycle_step
#print axioms arbitrary_exact_reduction
#print axioms exact_repair_cost

end SidonInsertionRepair
