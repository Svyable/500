import ExteriorRepair

/-! # Balanced-label obstruction for interior Sidon insertion

The exterior assumption can be replaced by an arithmetic obstruction.
If a nonempty residual collision graph has no leaf, each vertex has
an incoming head-tail edge from another vertex. Uniqueness of the
outgoing edge makes this predecessor map a permutation. The unused
tail of each chosen edge is a distinct old label, and summing the
collision equations makes their mean the insertion candidate.
-/

set_option autoImplicit false
set_option warningAsError true

namespace SidonInsertionRepair
open SidonPairLocation

private theorem map_nodup_on {α β : Type} (f : α → β) (L : List α)
    (hn : L.Nodup)
    (hi : ∀ p ∈ L, ∀ q ∈ L, f p = f q → p = q) :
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

private theorem mapped_perm {α : Type} [DecidableEq α] (L : List α)
    (hn : L.Nodup) (f : α → α)
    (hm : ∀ p ∈ L, f p ∈ L)
    (hi : ∀ p ∈ L, ∀ q ∈ L, f p = f q → p = q) :
    (L.map f).Perm L := by
  have hnd := map_nodup_on f L hn hi
  apply (List.perm_ext_iff_of_nodup hnd hn).mpr
  intro p
  constructor
  · intro hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact hm q hq
  · intro hp
    apply Classical.byContradiction
    intro hno
    have hsub : L.map f ⊆ L.erase p := by
      intro q hq
      have hne : q ≠ p := fun he => hno (he ▸ hq)
      obtain ⟨r,hr,he⟩ := List.mem_map.mp hq
      exact (List.mem_erase_of_ne hne).mpr (he ▸ hm r hr)
    have hle := hnd.length_le_of_subset hsub
    rw [List.length_map, List.length_erase_of_mem hp] at hle
    have hpos := List.length_pos_of_mem hp
    omega

private theorem perm_sum {α : Type} (f : α → Nat) {L R : List α}
    (hp : L.Perm R) : (L.map f).sum = (R.map f).sum := by
  induction hp with
  | nil => rfl
  | cons p h ih => simp only [List.map_cons, List.sum_cons, ih]
  | swap p q L => simp only [List.map_cons, List.sum_cons]; omega
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The supplementary tail of q after matching p's head to a tail. -/
def supplement (p q : Triple) : Nat :=
  if q.lo = p.head then q.hi else q.lo

theorem supplement_spec {A : List Nat} {x : Nat} {p q : Triple}
    (hq : Valid A x q) (hf : Forward p q) :
    supplement p q ∈ A ∧
      (q.lo = supplement p q ∨ q.hi = supplement p q) ∧
      x+q.head = p.head+supplement p q := by
  have he := hq.2.2.2.2
  by_cases h : q.lo = p.head
  · refine ⟨?_, ?_, ?_⟩
    · simpa [supplement,h] using hq.2.2.1
    · simp [supplement,h]
    · simp only [supplement, ite_eq_left h]
      omega
  · have hh := hf.resolve_left h
    refine ⟨?_, ?_, ?_⟩
    · simpa [supplement,h] using hq.2.1
    · simp [supplement,h]
    · simp only [supplement, ite_eq_right h]
      omega

private theorem sum_balance (x : Nat) (L : List Triple)
    (f : Triple → Triple) (s : Triple → Nat)
    (he : ∀ p ∈ L, x+p.head = (f p).head+s p) :
    x*L.length+(L.map Triple.head).sum =
      (L.map (fun p => (f p).head)).sum+(L.map s).sum := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have h := he p List.mem_cons_self
    have ht := ih (fun q hq => he q (List.mem_cons_of_mem _ hq))
    simp only [List.length_cons, Nat.mul_succ, List.map_cons, List.sum_cons]
    omega

/-- If every vertex has two distinct adjacent vertices, every vertex
has an incoming head-tail edge from a distinct vertex. -/
theorem nonleaf_has_predecessor {A : List Nat} {x : Nat}
    (hA : IsSidon A) (hx : x ∉ A) (L : List Triple)
    (hv : ∀ p ∈ L, Valid A x p)
    (hn : ¬ ∃ p ∈ L, Leaf L p) :
    ∀ p ∈ L, ∃ q ∈ L, q ≠ p ∧ Forward q p := by
  classical
  intro p hp
  apply Classical.byContradiction
  intro hno
  apply hn
  refine ⟨p,hp,?_⟩
  intro q hq r hr hpq hpr
  have hqf : Forward p q := by
    rcases ((adjacent_iff_forward hA hx (hv p hp) (hv q hq)).mp hpq).2 with h | h
    · exact h
    · exact False.elim (hno ⟨q,hq,hpq.1.symm,h⟩)
  have hrf : Forward p r := by
    rcases ((adjacent_iff_forward hA hx (hv p hp) (hv r hr)).mp hpr).2 with h | h
    · exact h
    · exact False.elim (hno ⟨r,hr,hpr.1.symm,h⟩)
  exact forward_unique hA hx (hv q hq) (hv r hr) hqf hrf

/-- Main new obstruction. Every nonempty leafless residual has a
duplicate-free list of old labels, of exactly its vertex count,
whose mean is x. Each label is a tail of one of the residual vertices.
The predecessor permutation and all cancellation are derived. -/
theorem nonleaf_balanced_labels {A : List Nat} {x : Nat}
    (hA : IsSidon A) (hx : x ∉ A) (L : List Triple)
    (hv : ∀ p ∈ L, Valid A x p) (hnd : L.Nodup) (hne : L ≠ [])
    (hn : ¬ ∃ p ∈ L, Leaf L p) :
    ∃ B : List Nat, B.Nodup ∧ B ≠ [] ∧ B.length = L.length ∧
      (∀ b ∈ B, b ∈ A) ∧ B.sum = x*B.length := by
  classical
  have hin := nonleaf_has_predecessor hA hx L hv hn
  let pred : Triple → Triple := fun p =>
    if hp : p ∈ L then Classical.choose (hin p hp) else p
  have hp (p : Triple) (hm : p ∈ L) :
      pred p ∈ L ∧ pred p ≠ p ∧ Forward (pred p) p := by
    have hs := Classical.choose_spec (hin p hm)
    simpa [pred,hm] using hs
  have hinj : ∀ p ∈ L, ∀ q ∈ L, pred p = pred q → p = q := by
    intro p hm q hq he
    have hpf := (hp p hm).2.2
    have hqf := (hp q hq).2.2
    rw [← he] at hqf
    exact forward_unique hA hx (hv p hm) (hv q hq) hpf hqf
  have hperm := mapped_perm L hnd pred (fun p hm => (hp p hm).1) hinj
  let s := fun p => supplement (pred p) p
  have hspec (p : Triple) (hm : p ∈ L) :
      s p ∈ A ∧ (p.lo = s p ∨ p.hi = s p) ∧
        x+p.head = (pred p).head+s p :=
    supplement_spec (hv p hm) (hp p hm).2.2
  have hsinj : ∀ p ∈ L, ∀ q ∈ L, s p = s q → p = q := by
    intro p hm q hq he
    have hpt := (hspec p hm).2.1
    have hqt := (hspec q hq).2.1
    rw [← he] at hqt
    exact tail_unique hA hx (hv p hm) (hv q hq) hpt hqt
  let B := L.map s
  have hlen : B.length = L.length := List.length_map s
  have hBne : B ≠ [] := by
    intro he
    have hzero : L.length = 0 := by
      rw [← hlen, he]
      rfl
    exact hne (List.eq_nil_of_length_eq_zero hzero)
  refine ⟨B,map_nodup_on s L hnd hsinj,hBne,hlen,?_,?_⟩
  · intro b hb
    obtain ⟨p,hm,he⟩ := List.mem_map.mp hb
    exact he ▸ (hspec p hm).1
  · have hb := sum_balance x L pred s (fun p hm => (hspec p hm).2.2)
    have hsum := perm_sum Triple.head hperm
    rw [List.map_map] at hsum
    change (L.map (fun p => (pred p).head)).sum =
      (L.map Triple.head).sum at hsum
    change B.sum = x*B.length
    rw [hlen]
    change x*L.length+(L.map Triple.head).sum =
      (L.map (fun p => (pred p).head)).sum+B.sum at hb
    omega

/-- Arithmetic condition, weaker than being exterior. -/
def NoSubsetMean (A : List Nat) (x : Nat) : Prop :=
  ∀ B : List Nat, B.Nodup → B ≠ [] →
    (∀ b ∈ B, b ∈ A) → B.sum ≠ x*B.length

theorem no_subset_mean_forest {A : List Nat} {x : Nat}
    (hA : IsSidon A) (hx : x ∉ A) (hm : NoSubsetMean A x)
    (L : List Triple) (hv : ∀ p ∈ L, Valid A x p)
    (hnd : L.Nodup) (hne : L ≠ []) :
    ∃ p ∈ L, Leaf L p := by
  classical
  apply Classical.byContradiction
  intro hn
  obtain ⟨B,hBn,hBne,_,hsub,he⟩ :=
    nonleaf_balanced_labels hA hx L hv hnd hne hn
  exact hm B hBn hBne hsub he

theorem no_subset_mean_no_midpoint {A : List Nat} {x : Nat}
    (hx : x ∉ A) (hm : NoSubsetMean A x) :
    ∀ b ∈ A, ∀ c ∈ A, x+x ≠ b+c := by
  intro b hb c hc he
  have hbc : b ≠ c := by
    intro h
    have hh : x = b := by omega
    exact hx (hh.symm ▸ hb)
  have hnd : ([b,c] : List Nat).Nodup := by simp [hbc]
  apply hm [b,c] hnd (by simp) (by
    intro a ha
    simp at ha
    rcases ha with h | h
    · exact h ▸ hb
    · exact h ▸ hc)
  simp
  omega

/-- Exact leaf recurrence for ALL residuals satisfying the arithmetic
condition, even when the candidate is strictly inside the old range. -/
theorem no_subset_mean_leaf_step {A : List Nat} {x : Nat}
    (hA : IsSidon A) (hx : x ∉ A) (hm : NoSubsetMean A x)
    (L : List Triple) (hv : ∀ p ∈ L, Valid A x p)
    (hnd : L.Nodup) (hne : L ≠ []) :
    ∃ p ∈ L, ∃ v ∈ A, Hits v p ∧ Leaf L p ∧
      (avoid v L).length < L.length ∧ (avoid v L).Nodup ∧
      (∀ q ∈ avoid v L, Valid A x q) ∧
      (∀ k, Budget L (k+1) ↔ Budget (avoid v L) k) := by
  obtain ⟨p,hp,hleaf⟩ := no_subset_mean_forest hA hx hm L hv hnd hne
  obtain ⟨v,hh,hmax⟩ := leaf_label hleaf
  exact ⟨p,hp,v,hits_mem (hv p hp) hh,hh,hleaf,
    avoid_length_lt hp hh,List.Pairwise.filter _ hnd,
    fun q hq => hv q ((mem_avoid v L q).mp hq).1,
    leaf_step_budget_iff hp hh hmax⟩

theorem no_subset_mean_insertion_step {A : List Nat} {x : Nat}
    (hA : IsSidon A) (hx : x ∉ A) (hm : NoSubsetMean A x)
    (hne : collisions A x ≠ []) :
    ∃ p ∈ collisions A x, ∃ v ∈ A, Hits v p ∧ Leaf (collisions A x) p ∧
      (avoid v (collisions A x)).length < (collisions A x).length ∧
      (∀ k, (∃ D : List Nat, D.length ≤ k+1 ∧ IsSidon (x :: remaining A D)) ↔
        Budget (avoid v (collisions A x)) k) := by
  obtain ⟨p,hp,v,hv,hh,hl,ht,_,_,hs⟩ :=
    no_subset_mean_leaf_step hA hx hm (collisions A x)
      (fun p hp => (mem_collisions A x p).mp hp) (collisions_nodup A x) hne
  refine ⟨p,hp,v,hv,hh,hl,ht,?_⟩
  intro k
  rw [← hs k]
  constructor
  · rintro ⟨D,hd,hD⟩
    exact ⟨D,hd,((insertion_iff_covers hA hx).mp hD).1⟩
  · rintro ⟨D,hd,hD⟩
    exact ⟨D,hd,(insertion_iff_covers hA hx).mpr
      ⟨hD,fun b hb c hc he => (no_subset_mean_no_midpoint hx hm b hb c hc he).elim⟩⟩

private theorem sum_le_const (L : List Nat) (m : Nat)
    (h : ∀ a ∈ L, a ≤ m) : L.sum ≤ m*L.length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha := h a List.mem_cons_self
    have ht := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp only [List.sum_cons,List.length_cons,Nat.mul_succ]
    omega

private theorem sum_one_high (L : List Nat) (m H : Nat) (hnd : L.Nodup)
    (hH : H ∈ L) (h : ∀ a ∈ L, a = H ∨ a ≤ m) :
    L.sum ≤ H+m*(L.length-1) := by
  induction L with
  | nil => simp at hH
  | cons a L ih =>
    rw [List.nodup_cons] at hnd
    by_cases ha : a = H
    · subst a
      have hh : ∀ b ∈ L, b ≤ m := by
        intro b hb
        exact (h b (List.mem_cons_of_mem _ hb)).resolve_left
          (fun he => hnd.1 (he ▸ hb))
      have ht := sum_le_const L m hh
      simp only [List.sum_cons,List.length_cons,Nat.add_sub_cancel]
      omega
    · have hHL : H ∈ L := (List.mem_cons.mp hH).resolve_left (Ne.symm ha)
      have ha' := (h a List.mem_cons_self).resolve_left ha
      have ht := ih hnd.2 hHL (fun b hb => h b (List.mem_cons_of_mem _ hb))
      have hpos := List.length_pos_of_mem hHL
      have hm : m*L.length = m*(L.length-1)+m := by
        calc
          m*L.length = m*((L.length-1)+1) := congrArg (fun z => m*z) (by omega)
          _ = m*(L.length-1)+m := Nat.mul_succ _ _
      simp only [List.sum_cons,List.length_cons,Nat.add_sub_cancel]
      omega

/-- A strictly interior near-maximum band is automatically free of
subset means: if H is the only possible high label and all others
are <= m, then (H+m)/2 < x < H suffices. -/
theorem near_top_no_mean (A : List Nat) (m H x : Nat)
    (hA : ∀ a ∈ A, a = H ∨ a ≤ m)
    (hxH : x < H) (hgap : H+m < x+x) :
    NoSubsetMean A x := by
  intro B hnd hne hsub he
  have hmx : m < x := by omega
  have hall : ∀ a ∈ B, a = H ∨ a ≤ m := fun a ha => hA a (hsub a ha)
  have hpos : 0 < B.length := List.length_pos_iff.mpr hne
  by_cases hH : H ∈ B
  · by_cases hlen : B.length = 1
    · cases B with
      | nil => simp at hH
      | cons b B =>
        have hz : B = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
        subst B
        have hb : b = H := (show H = b by simpa using hH).symm
        subst b
        simp at he
        omega
    · have hsum := sum_one_high B m H hnd hH hall
      let t := B.length-2
      have ht : B.length = t+2 := by dsimp [t]; omega
      have hu : B.length-1 = t+1 := by omega
      have hm := Nat.mul_le_mul_right t (Nat.le_of_lt hmx)
      rw [ht, Nat.mul_add] at he
      rw [hu, Nat.mul_succ] at hsum
      have h2 : x*2 = x+x := by omega
      omega
  · have hh : ∀ a ∈ B, a ≤ m := fun a ha =>
      (hall a ha).resolve_left (fun h => hH (h ▸ ha))
    have hs := sum_le_const B m hh
    have hmul := Nat.mul_lt_mul_of_pos_right hmx hpos
    omega

/-- A strictly interior example with TWO mixed certificates; the
old exterior hypothesis fails but the arithmetic criterion holds. -/
theorem interior_band_fixture :
    NoSubsetMean [0,1,3,7] 6 ∧
      ¬ Exterior [0,1,3,7] 6 ∧ (collisions [0,1,3,7] 6).length = 2 := by
  refine ⟨near_top_no_mean [0,1,3,7] 3 7 6 ?_ (by decide) (by decide), ?_, by decide⟩
  · intro a ha
    simp at ha
    rcases ha with h | h | h | h <;> omega
  · intro h
    rcases h with h | h
    · have h0 := h 0 (by decide)
      omega
    · have h7 := h 7 (by decide)
      omega

#print axioms supplement_spec
#print axioms nonleaf_has_predecessor
#print axioms nonleaf_balanced_labels
#print axioms no_subset_mean_forest
#print axioms no_subset_mean_no_midpoint
#print axioms no_subset_mean_leaf_step
#print axioms no_subset_mean_insertion_step
#print axioms near_top_no_mean
#print axioms interior_band_fixture

end SidonInsertionRepair
