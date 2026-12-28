module

public import TokenCover

@[expose] public section

/-!
# Exact physical cyclic rotation in one connected component

The parent package proves that every base walk lifts to a legal labelled walk.
Here we establish the converse, identify the donor's cyclic shift rather than
merely a fixed-point-free permutation, and restrict edge generators to the
component of the starting configuration. All proofs are independent derivations;
the mathematical motivation is the same pinned token-rotation definition cited
in the parent package.
-/

namespace TripleMonodromy

section Component
variable {V K : Type*} (G : SimpleGraph V) [Group K]

/-- Restrict to labels on edges whose starting vertex is reachable from the root. -/
def reachedEdgeLabels (L : ∀ {u v : V}, G.Adj u v → K) (root : V) : Set K :=
  {g | ∃ (u v : V) (h : G.Adj u v), G.Reachable root u ∧ L h = g}

theorem transport_mem_reachedClosure (L : ∀ {u v : V}, G.Adj u v → K)
    (root : V) {u v : V} (p : G.Walk u v) (hu : G.Reachable root u) :
    transport G L p ∈ Subgroup.closure (reachedEdgeLabels G L root) := by
  induction p with
  | nil => exact Subgroup.one_mem _
  | @cons u v w h p ih =>
    have hv : G.Reachable root v := by
      obtain ⟨t⟩ := hu
      exact ⟨t.append h.toWalk⟩
    exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨_, _, h, hu, rfl⟩) (ih hv)

/-- Choose reference walks only in the root's component. Arbitrary weights elsewhere
are immaterial because those edges do not enter the generator set. -/
noncomputable def reachedWeight (L : ∀ {u v : V}, G.Adj u v → K)
    (root : V) (T : ∀ v, G.Reachable root v → G.Walk root v) (v : V) : K := by
  classical
  exact if h : G.Reachable root v then transport G L (T v h) else 1

theorem reachedWeight_eq (L : ∀ {u v : V}, G.Adj u v → K)
    (root : V) (T : ∀ v, G.Reachable root v → G.Walk root v)
    {v : V} (hv : G.Reachable root v) :
    reachedWeight G L root T v = transport G L (T v hv) := by
  simp [reachedWeight, hv]

/-- Exact loop subgroup for an arbitrary, possibly disconnected graph. -/
theorem loopSubgroup_eq_reachedClosure (L : ∀ {u v : V}, G.Adj u v → K)
    (hL : ∀ {u v : V} (h : G.Adj u v), L h.symm = (L h)⁻¹)
    (root : V) (T : ∀ v, G.Reachable root v → G.Walk root v)
    (hroot : ∀ hr, T root hr = .nil) :
    loopSubgroup G L hL root =
      Subgroup.closure (reachedEdgeLabels G
        (gauge G L (reachedWeight G L root T)) root) := by
  apply le_antisymm
  · rintro g ⟨p, rfl⟩
    have hr : G.Reachable root root := ⟨.nil⟩
    have hh := transport_mem_reachedClosure G (gauge G L
      (reachedWeight G L root T)) root p hr
    have hw : reachedWeight G L root T root = 1 := by
      rw [reachedWeight_eq G L root T hr, hroot]
      rfl
    simpa [transport_gauge, hw] using hh
  · apply (Subgroup.closure_le _).mpr
    rintro g ⟨u, v, h, hu, rfl⟩
    have hv : G.Reachable root v := ⟨(T u hu).append h.toWalk⟩
    refine ⟨((T u hu).append h.toWalk).append (T v hv).reverse, ?_⟩
    simp [gauge, reachedWeight_eq G L root T hu, reachedWeight_eq G L root T hv,
      transport_append, transport_reverse G L hL, SimpleGraph.Adj.toWalk, transport]

end Component

section Physical
variable {V : Type*} (H : SimpleGraph V)

/-- A labelled path projects to a native base walk with exactly its transported
final sheet. This is the converse of `walk_lifts`. -/
theorem move_chain_projects {a : Config H} (g : S3) {u : Fin 3 → V}
    (h : Relation.ReflTransGen (Move H) (canonical H a ∘ (g⁻¹ : S3)) u) :
    ∃ (b : Config H) (p : (configGraph H).Walk a b),
      u = canonical H b ∘ ((g * transport (configGraph H) (edgeLabel H) p)⁻¹ : S3) := by
  induction h with
  | refl =>
    exact ⟨a, .nil, by simp [transport]⟩
  | @tail t u _ hm ih =>
    obtain ⟨b, p, hp⟩ := ih
    let q := g * transport (configGraph H) (edgeLabel H) p
    let c : Config H := ⟨Set.range u, u, hm.1, rfl⟩
    have ht : Legal H t := by
      rw [hp]
      exact legal_reindex H (canonical_legal H b) _
    have htb : Set.range t = b.1 := by
      rw [hp, range_reindex, canonical_range]
    have he : (configGraph H).Adj b c := ⟨t, u, ht, hm, htb, rfl⟩
    have hstep : Move H t (canonical H c ∘ ((q * edgeLabel H he)⁻¹ : S3)) := by
      rw [hp]
      exact arbitrary_sheet_step H he q
    have hs : u = canonical H c ∘ ((q * edgeLabel H he)⁻¹ : S3) :=
      move_unique_of_range H ht hm hstep (by rw [range_reindex, canonical_range])
    refine ⟨c, p.append he.toWalk, ?_⟩
    simpa [q, transport_append, SimpleGraph.Adj.toWalk, transport, mul_assoc] using hs

/-- A physical rotation returns to the same three vertices with all tokens moved. -/
def PhysicalRotationAt (a : Config H) : Prop :=
  ∃ u : Fin 3 → V, Relation.ReflTransGen (Move H) (canonical H a) u ∧
    Set.range u = a.1 ∧ ∀ i, u i ≠ canonical H a i

theorem physical_rotation_iff_loop (a : Config H) :
    PhysicalRotationAt H a ↔
      ∃ p : (configGraph H).Walk a a, Rotation (transport (configGraph H) (edgeLabel H) p) := by
  constructor
  · rintro ⟨u, h, hr, hmove⟩
    have hh : Relation.ReflTransGen (Move H) (canonical H a ∘ ((1 : S3)⁻¹ : S3)) u := by
      simpa using h
    obtain ⟨b, p, hp⟩ := move_chain_projects H 1 hh
    have hba : b = a := by
      apply Subtype.ext
      rw [← hr, hp, range_reindex, canonical_range]
    subst b
    refine ⟨p, ?_⟩
    intro i hi
    apply hmove i
    rw [hp]
    have he : (transport (configGraph H) (edgeLabel H) p)⁻¹ i = i := by
      have h' := congrArg (fun j : Fin 3 =>
        ((transport (configGraph H) (edgeLabel H) p)⁻¹ : S3) j) hi
      simpa using h'.symm
    simpa only [one_mul, Function.comp_apply] using congrArg (canonical H a) he
  · rintro ⟨p, hp⟩
    exact rotating_walk_moves_all H p hp

theorem move_chain_reindex {t u : Fin 3 → V}
    (h : Relation.ReflTransGen (Move H) t u) (p : S3) :
    Relation.ReflTransGen (Move H) (t ∘ p) (u ∘ p) := by
  induction h with
  | refl => exact .refl
  | tail h hm ih => exact ih.tail (move_reindex H hm p)

/-- The orientation used by the cyclic reindex (i ↦ i+1). -/
def cycleShift : S3 := Equiv.swap 0 1 * Equiv.swap 1 2

theorem cycleShift_apply : ∀ i : Fin 3, cycleShift i = i + 1 := by
  unfold cycleShift
  decide

theorem cycleShift_ne : ∀ i : Fin 3, cycleShift i ≠ i := by
  unfold cycleShift
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem rotation_direction : ∀ p : S3, Rotation p → p = cycleShift ∨ p⁻¹ = cycleShift := by
  unfold Rotation cycleShift
  decide

/-- The physical cyclic rotation, with the prescribed orientation in the EH statement. -/
def Rotates (t : Fin 3 → V) : Prop :=
  Relation.ReflTransGen (Move H) t (fun i => t (i + 1))

/-- Exact starting unordered configuration, with an arbitrary legal labelling. -/
def RotatesAt (a : Config H) : Prop :=
  ∃ t : Fin 3 → V, Legal H t ∧ Set.range t = a.1 ∧ Rotates H t

/-- Both rotation orientations are equivalent because every physical edge reverses. -/
theorem loop_gives_cyclic_rotation {a : Config H} (p : (configGraph H).Walk a a)
    (hr : Rotation (transport (configGraph H) (edgeLabel H) p)) :
    Rotates H (canonical H a) := by
  rcases rotation_direction _ hr with hp | hp
  · have he := transport_reverse (configGraph H) (edgeLabel H) (edgeLabel_reverse H) p
    have hm := walk_lifts H p.reverse 1
    rw [he] at hm
    simpa [Rotates, Function.comp_def, hp, cycleShift_apply] using hm
  · simpa [Rotates, Function.comp_def, hp, cycleShift_apply] using walk_lifts H p 1

theorem rotatesAt_iff_loop (a : Config H) :
    RotatesAt H a ↔
      ∃ p : (configGraph H).Walk a a, Rotation (transport (configGraph H) (edgeLabel H) p) := by
  constructor
  · rintro ⟨t, ht, hta, hr⟩
    obtain ⟨p, hp, _⟩ := unique_reindex (canonical_legal H a).1 ht.1
      ((canonical_range H a).trans hta.symm)
    have hcyc : Relation.ReflTransGen (Move H) t (t ∘ cycleShift) := by
      simpa [Rotates, Function.comp_def, cycleShift_apply] using hr
    have hcanon : t ∘ (p⁻¹ : S3) = canonical H a := by
      rw [hp]
      funext i
      simp [Function.comp_def]
    have hm := move_chain_reindex H hcyc p⁻¹
    rw [hcanon] at hm
    apply (physical_rotation_iff_loop H a).mp
    refine ⟨(t ∘ cycleShift) ∘ (p⁻¹ : S3), hm, ?_, ?_⟩
    · rw [range_reindex, range_reindex, hta]
    · intro i hi
      have he := congrFun hcanon i
      apply cycleShift_ne (p⁻¹ i)
      exact ht.1 (hi.trans he.symm)
  · rintro ⟨p, hp⟩
    exact ⟨canonical H a, canonical_legal H a, canonical_range H a,
      loop_gives_cyclic_rotation H p hp⟩

/-- Exact physical rotation iff either one adjusted edge rotates or two different
adjusted edges swap, in the chosen root component (not the whole graph). -/
theorem rotatesAt_iff_reached_edge_certificate (a : Config H)
    (T : ∀ v, (configGraph H).Reachable a v → (configGraph H).Walk a v)
    (hroot : ∀ hr, T a hr = .nil) :
    RotatesAt H a ↔
      let E := reachedEdgeLabels (configGraph H) (gauge (configGraph H) (edgeLabel H)
        (reachedWeight (configGraph H) (edgeLabel H) a T)) a
      (∃ p ∈ E, Rotation p) ∨ (∃ p ∈ E, ∃ q ∈ E, Swap p ∧ Swap q ∧ p ≠ q) := by
  dsimp only
  rw [rotatesAt_iff_loop, ← closure_contains_rotation_iff,
    ← loopSubgroup_eq_reachedClosure (configGraph H) (edgeLabel H)
      (edgeLabel_reverse H) a T hroot]
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨transport (configGraph H) (edgeLabel H) p, ⟨p, rfl⟩, hp⟩
  · rintro ⟨p, ⟨w, rfl⟩, hp⟩
    exact ⟨w, hp⟩

/-- No need to choose a global root: the original existential physical statement
is equivalent to one rotating loop based at some legal occupied triple. -/
theorem exists_rotates_iff_exists_loop :
    (∃ t : Fin 3 → V, Legal H t ∧ Rotates H t) ↔
      ∃ (a : Config H) (p : (configGraph H).Walk a a),
        Rotation (transport (configGraph H) (edgeLabel H) p) := by
  constructor
  · rintro ⟨t, ht, hr⟩
    let a : Config H := ⟨Set.range t, t, ht, rfl⟩
    obtain ⟨p, hp⟩ := (rotatesAt_iff_loop H a).mp ⟨t, ht, rfl, hr⟩
    exact ⟨a, p, hp⟩
  · rintro ⟨a, p, hp⟩
    exact ⟨canonical H a, canonical_legal H a, loop_gives_cyclic_rotation H p hp⟩

end Physical
end TripleMonodromy
