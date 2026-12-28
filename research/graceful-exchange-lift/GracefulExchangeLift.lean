module

public import Mathlib

/-!
# Graceful edge reconfiguration with exact reflection lifting

The lower-endpoint code is the mathematical version of the exchange search in
Atlas #477, PR #376 (exchange.cpp).  The graph is a native SimpleGraph; each
field has one prescribed distinct length.  Reflection quotient walks are
lifted by the same projection/lift discipline as the triple-token cover in
Atlas PR #633, now for an involution rather than the six-sheet cover.

No assertion of universal reconfiguration or the Graceful Tree Conjecture.
-/

@[expose] public section

namespace ReflectionLift

variable {α : Type*} (s : α → α) (hs : Function.Involutive s)

/-- Two representatives differ at most by a reflection. -/
def orbitSetoid : Setoid α where
  r a b := a = b ∨ a = s b
  iseqv := ⟨fun _ => Or.inl rfl, by
    rintro a b (h | h)
    · exact Or.inl h.symm
    · exact Or.inr (by rw [h, hs])
    , by
    rintro a b c (h | h) (k | k)
    · exact Or.inl (h.trans k)
    · exact Or.inr (h.trans k)
    · exact Or.inr (h.trans (congrArg s k))
    · exact Or.inl (by rw [h, k, hs])⟩

abbrev Orbit := Quotient (orbitSetoid s hs)

def project (a : α) : Orbit s hs := Quotient.mk _ a

theorem project_eq_iff {a b : α} :
    project s hs a = project s hs b ↔ a = b ∨ a = s b := by
  constructor
  · exact Quotient.exact
  · intro h
    exact @Quotient.sound α (orbitSetoid s hs) a b h

@[simp] theorem project_reflect (a : α) :
    project s hs (s a) = project s hs a :=
  (project_eq_iff s hs).mpr (Or.inr rfl)

/-- Quotient move witnessed by an actual oriented move. -/
def OrbitMove (R : α → α → Prop) (a b : Orbit s hs) : Prop :=
  ∃ u v, project s hs u = a ∧ project s hs v = b ∧ R u v

/-- Physical moves may include actual reflection. -/
def PhysicalMove (R : α → α → Prop) (a b : α) : Prop := R a b ∨ b = s a

theorem path_projects (R : α → α → Prop) {a b : α}
    (h : Relation.ReflTransGen (PhysicalMove s R) a b) :
    Relation.ReflTransGen (OrbitMove s hs R) (project s hs a) (project s hs b) := by
  induction h with
  | refl => exact .refl
  | @tail u v _ hm ih =>
    rcases hm with hm | hm
    · exact ih.tail ⟨u, v, rfl, rfl, hm⟩
    · simpa only [hm, project_reflect] using ih

/-- Each quotient path lifts to an oriented path from the given source;
its endpoint agrees with the prescribed quotient endpoint. No reflection
steps are used in this lift. -/
theorem path_lifts (R : α → α → Prop)
    (equivariance : ∀ {a b}, R a b → R (s a) (s b))
    (a : α) {b : Orbit s hs}
    (h : Relation.ReflTransGen (OrbitMove s hs R) (project s hs a) b) :
    ∃ z, Relation.ReflTransGen R a z ∧ project s hs z = b := by
  induction h with
  | refl => exact ⟨a, .refl, rfl⟩
  | @tail u v _ hm ih =>
    obtain ⟨z, hz, hzu⟩ := ih
    obtain ⟨x, y, hx, hy, hr⟩ := hm
    rcases (project_eq_iff s hs).mp (hzu.trans hx.symm) with he | he
    · exact ⟨y, hz.tail (he.symm ▸ hr), hy⟩
    · refine ⟨s y, hz.tail (he.symm ▸ equivariance hr), ?_⟩
      simpa only [project_reflect] using hy

/-- A quotient witness is exactly a physical path between the given endpoints
when reflection is legal. In reverse, one final reflection suffices. -/
theorem exact_endpoint_iff (R : α → α → Prop)
    (equivariance : ∀ {a b}, R a b → R (s a) (s b)) (a b : α) :
    Relation.ReflTransGen (PhysicalMove s R) a b ↔
      Relation.ReflTransGen (OrbitMove s hs R) (project s hs a) (project s hs b) := by
  constructor
  · exact path_projects s hs R
  · intro h
    obtain ⟨z, hz, he⟩ := path_lifts s hs R equivariance a h
    have hp : Relation.ReflTransGen (PhysicalMove s R) a z :=
      Relation.ReflTransGen.mono (r := R) (p := PhysicalMove s R) (fun _ _ hr => Or.inl hr) a z hz
    rcases (project_eq_iff s hs).mp he with rfl | he
    · exact hp
    · exact hp.tail (Or.inr (by rw [he, hs]))

end ReflectionLift

namespace GracefulExchange

/-- One field for each edge weight 1,...,m. Its value is the lower endpoint. -/
abbrev Code (m : ℕ) := (d : Fin m) → Fin (m - d.val)

def lo {m : ℕ} (a : Code m) (d : Fin m) : Fin (m + 1) :=
  ⟨(a d).val, by have h := (a d).isLt; omega⟩

def hi {m : ℕ} (a : Code m) (d : Fin m) : Fin (m + 1) :=
  ⟨(a d).val + d.val + 1, by have h := (a d).isLt; omega⟩

theorem lo_lt_hi {m : ℕ} (a : Code m) (d : Fin m) :
    (lo a d).val < (hi a d).val := by
  change (a d).val < (a d).val + d.val + 1
  omega

theorem edge_weight {m : ℕ} (a : Code m) (d : Fin m) :
    (hi a d).val - (lo a d).val = d.val + 1 := by
  change (a d).val + d.val + 1 - (a d).val = d.val + 1
  omega

/-- Each code determines exactly the undirected edges of its length fields. -/
def graph {m : ℕ} (a : Code m) : SimpleGraph (Fin (m + 1)) where
  Adj u v := ∃ d, (u = lo a d ∧ v = hi a d) ∨ (u = hi a d ∧ v = lo a d)
  symm := ⟨by
    rintro u v ⟨d, h | h⟩
    · exact ⟨d, Or.inr ⟨h.2, h.1⟩⟩
    · exact ⟨d, Or.inl ⟨h.2, h.1⟩⟩⟩
  loopless := ⟨by
    rintro u ⟨d, h | h⟩
    · have he := congrArg Fin.val (h.1.symm.trans h.2)
      have hh := lo_lt_hi a d
      omega
    · have he := congrArg Fin.val (h.2.symm.trans h.1)
      have hh := lo_lt_hi a d
      omega⟩

/-- The field's unordered edge belongs to the native edge set. -/
def edgeAt {m : ℕ} (a : Code m) (d : Fin m) : (graph a).edgeSet :=
  ⟨Sym2.mk (lo a d) (hi a d), ⟨d, Or.inl ⟨rfl, rfl⟩⟩⟩

theorem edgeAt_injective {m : ℕ} (a : Code m) : Function.Injective (edgeAt a) := by
  intro d e h
  have he := congrArg Subtype.val h
  change Sym2.mk (lo a d) (hi a d) = Sym2.mk (lo a e) (hi a e) at he
  rcases Sym2.eq_iff.mp he with hh | hh
  · apply Fin.ext
    have h₁ := congrArg Fin.val hh.1
    have h₂ := congrArg Fin.val hh.2
    have hd := edge_weight a d
    have hn := edge_weight a e
    omega
  · have h₁ := congrArg Fin.val hh.1
    have h₂ := congrArg Fin.val hh.2
    have hd := lo_lt_hi a d
    have hn := lo_lt_hi a e
    omega

theorem edgeAt_surjective {m : ℕ} (a : Code m) : Function.Surjective (edgeAt a) := by
  rintro ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | hf u v =>
    change (graph a).Adj u v at he
    obtain ⟨d, hh | hh⟩ := he
    · exact ⟨d, Subtype.ext (Sym2.eq_iff.mpr (Or.inl ⟨hh.1.symm, hh.2.symm⟩))⟩
    · exact ⟨d, Subtype.ext (Sym2.eq_iff.mpr (Or.inr ⟨hh.2.symm, hh.1.symm⟩))⟩

/-- The native graph has exactly m edges, one for each distinct length. -/
theorem edge_card {m : ℕ} (a : Code m) : Nat.card (graph a).edgeSet = m := by
  let e := Equiv.ofBijective (edgeAt a) ⟨edgeAt_injective a, edgeAt_surjective a⟩
  have h := Nat.card_congr e
  simpa using h.symm

/-- For a length code, connectivity already implies native tree legality. -/
theorem tree_iff_connected {m : ℕ} (a : Code m) :
    (graph a).IsTree ↔ (graph a).Connected := by
  rw [SimpleGraph.isTree_iff_connected_and_card, edge_card]
  simp

/-- Complement all vertex labels. In field d this is m−(d+1)−lo. -/
def mirror {m : ℕ} (a : Code m) : Code m := fun d => (a d).rev

theorem mirror_involutive (m : ℕ) : Function.Involutive (@mirror m) := by
  intro a
  funext d
  exact Fin.rev_rev _

theorem lo_mirror {m : ℕ} (a : Code m) (d : Fin m) :
    lo (mirror a) d = (hi a d).rev := by
  apply Fin.ext
  have h := (a d).isLt
  simp only [lo, hi, mirror, Fin.val_rev]
  omega

theorem hi_mirror {m : ℕ} (a : Code m) (d : Fin m) :
    hi (mirror a) d = (lo a d).rev := by
  apply Fin.ext
  have h := (a d).isLt
  simp only [lo, hi, mirror, Fin.val_rev]
  omega

/-- The label complement is an actual graph isomorphism. -/
def mirrorIso {m : ℕ} (a : Code m) : graph a ≃g graph (mirror a) where
  toEquiv := Fin.revPerm
  map_rel_iff' := by
    intro u v
    change (graph (mirror a)).Adj u.rev v.rev ↔ (graph a).Adj u v
    constructor
    · rintro ⟨d, h | h⟩
      · rw [lo_mirror, hi_mirror] at h
        exact ⟨d, Or.inr ⟨Fin.rev_injective h.1, Fin.rev_injective h.2⟩⟩
      · rw [hi_mirror, lo_mirror] at h
        exact ⟨d, Or.inl ⟨Fin.rev_injective h.1, Fin.rev_injective h.2⟩⟩
    · rintro ⟨d, h | h⟩
      · exact ⟨d, Or.inr ⟨(congrArg Fin.rev h.1).trans (hi_mirror a d).symm,
          (congrArg Fin.rev h.2).trans (lo_mirror a d).symm⟩⟩
      · exact ⟨d, Or.inl ⟨(congrArg Fin.rev h.1).trans (lo_mirror a d).symm,
          (congrArg Fin.rev h.2).trans (hi_mirror a d).symm⟩⟩

abbrev LegalCode (m : ℕ) := {a : Code m // (graph a).IsTree}

def mirrorLegal {m : ℕ} (a : LegalCode m) : LegalCode m :=
  ⟨mirror a.1, (mirrorIso a.1).isTree_iff.mp a.2⟩

theorem mirrorLegal_involutive (m : ℕ) : Function.Involutive (@mirrorLegal m) := by
  intro a
  exact Subtype.ext (mirror_involutive m a.1)

/-- Exactly one length field changes; the other edges and all labels stay fixed. -/
def FieldChange {m : ℕ} (a b : Code m) : Prop :=
  ∃ d, a d ≠ b d ∧ ∀ e, e ≠ d → a e = b e

/-- A local exchange must retain a tree, not just distinct lengths. -/
def Exchange {m : ℕ} (a b : LegalCode m) : Prop := FieldChange a.1 b.1

theorem exchange_reflect {m : ℕ} {a b : LegalCode m} (h : Exchange a b) :
    Exchange (mirrorLegal a) (mirrorLegal b) := by
  obtain ⟨d, hd, he⟩ := h
  refine ⟨d, ?_, ?_⟩
  · intro hh
    exact hd (Fin.rev_injective hh)
  · intro e hne
    exact congrArg Fin.rev (he e hne)

/-- Exact labelled endpoint certificate for a reflection-quotiented exchange path. -/
theorem exact_exchange_endpoint_iff {m : ℕ} (a b : LegalCode m) :
    Relation.ReflTransGen (ReflectionLift.PhysicalMove mirrorLegal Exchange) a b ↔
      Relation.ReflTransGen
        (ReflectionLift.OrbitMove mirrorLegal (mirrorLegal_involutive m) Exchange)
        (ReflectionLift.project mirrorLegal (mirrorLegal_involutive m) a)
        (ReflectionLift.project mirrorLegal (mirrorLegal_involutive m) b) :=
  ReflectionLift.exact_endpoint_iff mirrorLegal (mirrorLegal_involutive m)
    Exchange (fun h => exchange_reflect h) a b

/-- The star has lower endpoint zero for each edge length. -/
def star (m : ℕ) : Code m := fun d => ⟨0, by have h := d.isLt; omega⟩

theorem star_tree (m : ℕ) : (graph (star m)).IsTree := by
  rw [tree_iff_connected, SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun v => ?_⟩
  by_cases hv : v = 0
  · subst v
    exact ⟨.nil⟩
  · have hp : 0 < v.val := by
      by_contra! hn
      apply hv
      apply Fin.ext
      change v.val = 0
      omega
    let d : Fin m := ⟨v.val - 1, by have := v.isLt; omega⟩
    have hh : (graph (star m)).Adj 0 v := by
      refine ⟨d, Or.inl ⟨rfl, ?_⟩⟩
      apply Fin.ext
      change v.val = 0 + (v.val - 1) + 1
      omega
    exact ⟨hh.toWalk⟩

/-- Changing the length-one spoke 0–1 to 2–3 leaves vertex 1 isolated. -/
def badCode : Code 3 := fun d => ⟨if d.val = 0 then 2 else 0, by
  fin_cases d <;> decide⟩

theorem badCode_fieldChange : FieldChange (star 3) badCode := by
  refine ⟨0, by decide, ?_⟩
  intro d hd
  fin_cases d
  · exact (hd rfl).elim
  · decide
  · decide

theorem badCode_not_tree : ¬ (graph badCode).IsTree := by
  intro h
  have isolated (w : Fin 4) : ¬ (graph badCode).Adj 1 w := by
    rintro ⟨d, hd | hd⟩
    · have he := hd.1
      fin_cases d <;> norm_num [lo, badCode] at he
    · have he := hd.1
      fin_cases d <;> contradiction
  obtain ⟨p⟩ := h.connected (1 : Fin 4) 0
  cases p with
  | cons h _ => exact isolated _ h

/-- One growth step first appends the unique maximum-length spoke. At most one
old length field may then change (none if the option is absent). -/
def OneOldChange {m : ℕ} (a : Code m) (b : Code (m + 1)) : Prop :=
  ∃ changed : Option (Fin m), ∀ d : Fin m, some d ≠ changed →
    (b d.castSucc).val = (a d).val

theorem two_old_touches_obstruct {m : ℕ} {a : Code m} {b : Code (m + 1)}
    (d e : Fin m) (hne : d ≠ e)
    (hd : (hi b d.castSucc).val = m + 1)
    (he : (hi b e.castSucc).val = m + 1) : ¬ OneOldChange a b := by
  rintro ⟨changed, h⟩
  have force (i : Fin m) (hi' : (hi b i.castSucc).val = m + 1) :
      some i = changed := by
    by_contra hn
    have hb := h i hn
    have ha := (a i).isLt
    change (b i.castSucc).val + i.val + 1 = m + 1 at hi'
    omega
  apply hne
  exact Option.some.inj ((force d hd).trans (force e he).symm)

/-- The 5-edge double star of the prior written #477 obstruction.
Edges: 0–1, 3–5, 2–5, 0–4, 0–5. -/
def doubleStar : Code 5 := fun d => ⟨if d.val = 1 then 3 else if d.val = 2 then 2 else 0, by
  fin_cases d <;> decide⟩

theorem doubleStar_tree : (graph doubleStar).IsTree := by
  rw [tree_iff_connected, SimpleGraph.connected_iff_exists_forall_reachable]
  have h01 : (graph doubleStar).Adj 0 1 := ⟨0, Or.inl ⟨rfl, rfl⟩⟩
  have h53 : (graph doubleStar).Adj 5 3 := ⟨1, Or.inr ⟨rfl, rfl⟩⟩
  have h52 : (graph doubleStar).Adj 5 2 := ⟨2, Or.inr ⟨rfl, rfl⟩⟩
  have h04 : (graph doubleStar).Adj 0 4 := ⟨3, Or.inl ⟨rfl, rfl⟩⟩
  have h05 : (graph doubleStar).Adj 0 5 := ⟨4, Or.inl ⟨rfl, rfl⟩⟩
  refine ⟨0, fun v => ?_⟩
  fin_cases v
  · exact ⟨.nil⟩
  · exact ⟨h01.toWalk⟩
  · exact ⟨h05.toWalk.append h52.toWalk⟩
  · exact ⟨h05.toWalk.append h53.toWalk⟩
  · exact ⟨h04.toWalk⟩
  · exact ⟨h05.toWalk⟩

/-- No predecessor in either orientation can produce this very labelled
double star with one old exchange. The underlying unlabelled shape may grow
using another labelling, so this is not a shape-level obstruction. -/
theorem doubleStar_no_predecessor :
    ∀ a : Code 4, ¬ (OneOldChange a doubleStar ∨ OneOldChange a (mirror doubleStar)) := by
  intro a
  rintro (h | h)
  · exact two_old_touches_obstruct (1 : Fin 4) 2 (by decide) (by decide) (by decide) h
  · exact two_old_touches_obstruct (0 : Fin 4) 3 (by decide) (by decide) (by decide) h

end GracefulExchange

#print axioms ReflectionLift.path_projects
#print axioms ReflectionLift.path_lifts
#print axioms ReflectionLift.exact_endpoint_iff
#print axioms GracefulExchange.edge_weight
#print axioms GracefulExchange.edge_card
#print axioms GracefulExchange.tree_iff_connected
#print axioms GracefulExchange.mirrorLegal_involutive
#print axioms GracefulExchange.exchange_reflect
#print axioms GracefulExchange.exact_exchange_endpoint_iff
#print axioms GracefulExchange.star_tree
#print axioms GracefulExchange.badCode_fieldChange
#print axioms GracefulExchange.badCode_not_tree
#print axioms GracefulExchange.two_old_touches_obstruct
#print axioms GracefulExchange.doubleStar_tree
#print axioms GracefulExchange.doubleStar_no_predecessor
