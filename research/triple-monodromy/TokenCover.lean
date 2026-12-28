module

public import TripleMonodromy

@[expose] public section

/-!
# The six sheets over an unordered independent triple

The unordered carrier consists exactly of ranges of legal labelled triples. A legal
range-changing slide lifts uniquely from each chosen labelling of its source.
This is the extra condition ordinary graph braid spaces do not encode: every new
placement is pairwise nonadjacent.
-/

namespace TripleMonodromy
section TokenCover

variable {V : Type*} (H : SimpleGraph V)

/-- Physical independent-token legality, in the same predicate convention used by the
companion graph-family witness. -/
def Legal (t : Fin 3 → V) : Prop :=
  Function.Injective t ∧ ∀ i j, i ≠ j → ¬ H.Adj (t i) (t j)

/-- Move exactly one token and preserve legality. -/
def Move (t u : Fin 3 → V) : Prop :=
  Legal H u ∧ ∃ i, H.Adj (t i) (u i) ∧ ∀ j, j ≠ i → u j = t j

theorem legal_reindex {t : Fin 3 → V} (ht : Legal H t) (p : S3) :
    Legal H (t ∘ p) := by
  refine ⟨ht.1.comp p.injective, ?_⟩
  intro i j hij
  exact ht.2 (p i) (p j) (fun he => hij (p.injective he))

theorem move_reindex {t u : Fin 3 → V} (hm : Move H t u) (p : S3) :
    Move H (t ∘ p) (u ∘ p) := by
  obtain ⟨hu, i, ha, hf⟩ := hm
  refine ⟨legal_reindex H hu p, p.symm i, ?_, ?_⟩
  · simpa using ha
  · intro j hj
    exact hf (p j) (fun he => hj (p.injective (by simpa using he)))

theorem move_reverse {t u : Fin 3 → V} (ht : Legal H t) (hm : Move H t u) :
    Move H u t := by
  obtain ⟨_, i, ha, hf⟩ := hm
  exact ⟨ht, i, ha.symm, fun j hj => (hf j hj).symm⟩

/-- Relabelling the same occupied range is exactly a permutation of tokens. -/
theorem unique_reindex {t u : Fin 3 → V} (ht : Function.Injective t)
    (hu : Function.Injective u) (hr : Set.range t = Set.range u) :
    ∃! p : S3, u = t ∘ p := by
  classical
  have hx : ∀ i, ∃ j, t j = u i := by
    intro i
    have hi : u i ∈ Set.range t := by rw [hr]; exact Set.mem_range_self i
    exact hi
  choose f hf using hx
  have hinj : Function.Injective f := by
    intro i j hij
    apply hu
    rw [← hf i, ← hf j, hij]
  have hsurj : Function.Surjective f := by
    intro j
    have hj : t j ∈ Set.range u := by rw [← hr]; exact Set.mem_range_self j
    obtain ⟨i, hi⟩ := hj
    exact ⟨i, ht ((hf i).trans hi)⟩
  let p : S3 := Equiv.ofBijective f ⟨hinj, hsurj⟩
  have hp : u = t ∘ p := by
    funext i
    exact (hf i).symm
  refine ⟨p, hp, ?_⟩
  intro q hq
  apply Equiv.ext
  intro i
  apply ht
  exact (congrFun hq i).symm.trans (congrFun hp i)

theorem range_reindex (t : Fin 3 → V) (p : S3) :
    Set.range (t ∘ p) = Set.range t := by
  ext v
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨p i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨p.symm i, by simp⟩

/-- The old vertex of the moving token is absent from the target range. -/
theorem old_vertex_not_target {t u : Fin 3 → V} (ht : Legal H t)
    {i : Fin 3} (ha : H.Adj (t i) (u i))
    (hf : ∀ j, j ≠ i → u j = t j) :
    t i ∉ Set.range u := by
  rintro ⟨j, hj⟩
  by_cases h : j = i
  · subst j
    exact H.ne_of_adj ha hj.symm
  · exact h (ht.1 ((hf j h).symm.trans hj))

/-- The new vertex is absent from the source range. -/
theorem new_vertex_not_source {t u : Fin 3 → V} (hu : Legal H u)
    {i : Fin 3} (ha : H.Adj (t i) (u i))
    (hf : ∀ j, j ≠ i → u j = t j) :
    u i ∉ Set.range t :=
  old_vertex_not_target H hu ha.symm (fun j hj => (hf j hj).symm)

/-- Knowing the source labelling and the next occupied triple specifies the slide uniquely. -/
theorem move_unique_of_range {t u v : Fin 3 → V} (ht : Legal H t)
    (hu : Move H t u) (hv : Move H t v) (hr : Set.range u = Set.range v) : u = v := by
  obtain ⟨hlu, i, hai, hfi⟩ := hu
  obtain ⟨_, j, _, hfj⟩ := hv
  have hij : i = j := by
    by_contra h
    apply old_vertex_not_target H ht hai hfi
    rw [hr]
    exact ⟨i, hfj i h⟩
  subst j
  have hi : u i = v i := by
    have hui : u i ∈ Set.range v := by rw [← hr]; exact Set.mem_range_self i
    obtain ⟨k, hk⟩ := hui
    by_cases he : k = i
    · simpa [he] using hk.symm
    · exact (new_vertex_not_source H hlu hai hfi ⟨k, (hfj k he).symm.trans hk⟩).elim
  funext k
  by_cases hk : k = i
  · simpa [hk] using hi
  · rw [hfi k hk, hfj k hk]

/-- Unordered configurations, with exactly three independent occupied vertices. -/
def Config := {s : Set V // ∃ t : Fin 3 → V, Legal H t ∧ Set.range t = s}

/-- Adjacent unordered triples differ by a legal token slide. -/
def ConfigAdj (a b : Config H) : Prop :=
  ∃ t u : Fin 3 → V, Legal H t ∧ Move H t u ∧ Set.range t = a.1 ∧ Set.range u = b.1

/-- The actual unordered independent-triple graph. -/
def configGraph : SimpleGraph (Config H) where
  Adj := ConfigAdj H
  symm := ⟨by
    intro a b
    rintro ⟨t, u, ht, hm, ha, hb⟩
    exact ⟨u, t, hm.1, move_reverse H ht hm, hb, ha⟩⟩
  loopless := ⟨by
    intro a
    rintro ⟨t, u, ht, ⟨_, i, ha, hf⟩, hs, he⟩
    apply old_vertex_not_target H ht ha hf
    rw [he, ← hs]
    exact Set.mem_range_self i⟩

/-- Every source labelling lifts the unordered edge in exactly one way. -/
theorem unique_slide_lift {a b : Config H} (h : (configGraph H).Adj a b)
    {t : Fin 3 → V} (ht : Legal H t) (ha : Set.range t = a.1) :
    ∃! u : Fin 3 → V, Move H t u ∧ Set.range u = b.1 := by
  obtain ⟨s, v, hs, hm, hsa, hvb⟩ := h
  obtain ⟨p, hp, _⟩ := unique_reindex hs.1 ht.1 (hsa.trans ha.symm)
  let u := v ∘ p
  have hu : Move H t u := by rw [hp]; exact move_reindex H hm p
  have hub : Set.range u = b.1 := (range_reindex v p).trans hvb
  refine ⟨u, ⟨hu, hub⟩, ?_⟩
  intro w hw
  exact move_unique_of_range H ht hw.1 hu (hw.2.trans hub.symm)

/-- A fixed reference labelling at each unordered configuration. -/
noncomputable def canonical (a : Config H) : Fin 3 → V := Classical.choose a.2

theorem canonical_legal (a : Config H) : Legal H (canonical H a) :=
  (Classical.choose_spec a.2).1

theorem canonical_range (a : Config H) : Set.range (canonical H a) = a.1 :=
  (Classical.choose_spec a.2).2

/-- The label fiber over a configuration is exactly the six permutations. -/
noncomputable def fiberEquiv (a : Config H) :
    S3 ≃ {t : Fin 3 → V // Legal H t ∧ Set.range t = a.1} :=
  Equiv.ofBijective (fun p =>
    ⟨canonical H a ∘ p, legal_reindex H (canonical_legal H a) p,
      (range_reindex _ p).trans (canonical_range H a)⟩) (by
    constructor
    · intro p q hpq
      apply Equiv.ext
      intro i
      exact (canonical_legal H a).1 (congrFun (congrArg Subtype.val hpq) i)
    · rintro ⟨t, ht, hr⟩
      obtain ⟨p, hp, _⟩ := unique_reindex (canonical_legal H a).1 ht.1
        ((canonical_range H a).trans hr.symm)
      exact ⟨p, Subtype.ext hp.symm⟩)

theorem six_sheets (a : Config H) :
    Nat.card {t : Fin 3 → V // Legal H t ∧ Set.range t = a.1} = 6 := by
  rw [← Nat.card_congr (fiberEquiv H a), Nat.card_perm]
  norm_num [Nat.factorial]

/-- Canonical lift of an unordered edge from its fixed reference labelling. -/
noncomputable def chosenLift {a b : Config H} (h : (configGraph H).Adj a b) : Fin 3 → V :=
  Classical.choose (unique_slide_lift H h (canonical_legal H a) (canonical_range H a)).exists

theorem chosenLift_spec {a b : Config H} (h : (configGraph H).Adj a b) :
    Move H (canonical H a) (chosenLift H h) ∧ Set.range (chosenLift H h) = b.1 :=
  Classical.choose_spec
    (unique_slide_lift H h (canonical_legal H a) (canonical_range H a)).exists

/-- Inverse sheet permutation, so physical right-action transport is in traversal order. -/
noncomputable def edgeLabel {a b : Config H} (h : (configGraph H).Adj a b) : S3 :=
  (Classical.choose (unique_reindex (canonical_legal H b).1 (chosenLift_spec H h).1.1.1
    ((canonical_range H b).trans (chosenLift_spec H h).2.symm)).exists)⁻¹

theorem chosenLift_eq {a b : Config H} (h : (configGraph H).Adj a b) :
    chosenLift H h = canonical H b ∘ ((edgeLabel H h)⁻¹ : S3) := by
  unfold edgeLabel
  rw [inv_inv]
  exact Classical.choose_spec (unique_reindex (canonical_legal H b).1
    (chosenLift_spec H h).1.1.1
    ((canonical_range H b).trans (chosenLift_spec H h).2.symm)).exists

theorem edgeLabel_moves {a b : Config H} (h : (configGraph H).Adj a b) :
    Move H (canonical H a) (canonical H b ∘ ((edgeLabel H h)⁻¹ : S3)) := by
  rw [← chosenLift_eq H h]
  exact (chosenLift_spec H h).1

theorem edgeLabel_reverse {a b : Config H} (h : (configGraph H).Adj a b) :
    edgeLabel H h.symm = (edgeLabel H h)⁻¹ := by
  have hm := move_reindex H
    (move_reverse H (canonical_legal H a) (edgeLabel_moves H h)) (edgeLabel H h)
  have hr : Move H (canonical H b) (canonical H a ∘ edgeLabel H h) := by
    simpa [Function.comp_def] using hm
  have he : canonical H a ∘ ((edgeLabel H h.symm)⁻¹ : S3) =
      canonical H a ∘ edgeLabel H h :=
    move_unique_of_range H (canonical_legal H b) (edgeLabel_moves H h.symm) hr
      ((range_reindex _ _).trans (range_reindex _ _).symm)
  have hp : (edgeLabel H h.symm)⁻¹ = edgeLabel H h := by
    apply Equiv.ext
    intro i
    exact (canonical_legal H a).1 (congrFun he i)
  calc
    edgeLabel H h.symm = ((edgeLabel H h.symm)⁻¹)⁻¹ := by simp
    _ = (edgeLabel H h)⁻¹ := by rw [hp]

theorem arbitrary_sheet_step {a b : Config H} (h : (configGraph H).Adj a b) (g : S3) :
    Move H (canonical H a ∘ (g⁻¹ : S3)) (canonical H b ∘ ((g * edgeLabel H h)⁻¹ : S3)) := by
  simpa [Function.comp_def, mul_inv_rev, Equiv.Perm.mul_apply] using
    move_reindex H (edgeLabel_moves H h) g⁻¹

/-- The actual labelled legal walk that lifts a base walk from any initial sheet. -/
theorem walk_lifts {a b : Config H} (p : (configGraph H).Walk a b) (g : S3) :
    Relation.ReflTransGen (Move H) (canonical H a ∘ (g⁻¹ : S3))
      (canonical H b ∘ ((g * transport (configGraph H) (edgeLabel H) p)⁻¹ : S3)) := by
  induction p generalizing g with
  | nil => simpa [transport] using (Relation.ReflTransGen.refl :
      Relation.ReflTransGen (Move H) _ _)
  | cons h p ih =>
    have hrest := ih (g * edgeLabel H h)
    have hstep := Relation.ReflTransGen.single (arbitrary_sheet_step H h g)
    simpa [transport, mul_assoc] using hstep.trans hrest

/-- At a fixed starting configuration a rotating loop moves all three physical tokens. -/
theorem rotating_walk_moves_all {a : Config H} (p : (configGraph H).Walk a a)
    (hr : Rotation (transport (configGraph H) (edgeLabel H) p)) :
    ∃ u : Fin 3 → V, Relation.ReflTransGen (Move H) (canonical H a) u ∧
      Set.range u = a.1 ∧ ∀ i, u i ≠ canonical H a i := by
  let g := transport (configGraph H) (edgeLabel H) p
  refine ⟨canonical H a ∘ (g⁻¹ : S3), ?_, (range_reindex _ _).trans (canonical_range H a), ?_⟩
  · simpa [g] using walk_lifts H p 1
  · intro i hi
    have he : g⁻¹ i = i := (canonical_legal H a).1 hi
    have hfix : g i = i := by
      have he' := congrArg g he
      simpa using he'.symm
    exact hr i hfix

end TokenCover
end TripleMonodromy
