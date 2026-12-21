/- Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE. -/
import MixedGraph

namespace SmallCutTwins

variable (p : Array Nat) (cut : Fin 32 → Bool)

/-- The spanning graph retaining a child edge exactly when its mask is false. -/
def keptGraph : SimpleGraph (Fin 32) :=
  SimpleGraph.fromRel (fun u v => u = parent32 p v ∧ cut v = false)

/-- The deleted parent edges as an actual undirected edge set. -/
def cutEdges : Set (Sym2 (Fin 32)) :=
  (SimpleGraph.fromRel (fun u v => u = parent32 p v ∧ cut v = true)).edgeSet

theorem parent_orient_unique (hroot : parent32 p 0 = 0)
    (hparent : ∀ v : Fin 32, v ≠ 0 → (parent32 p v).val < v.val)
    {u v : Fin 32} (hne : u ≠ v) (hu : u = parent32 p v) (hv : v = parent32 p u) :
    False := by
  have u0 : u ≠ 0 := by
    intro h
    subst u
    rw [hroot] at hv
    exact hne hv.symm
  have v0 : v ≠ 0 := by
    intro h
    subst v
    rw [hroot] at hu
    exact hne hu
  have h₁ := hparent u u0
  have h₂ := hparent v v0
  rw [← hv] at h₁
  rw [← hu] at h₂
  exact (Nat.lt_asymm h₁ h₂)

/-- The computable mask graph is exactly ordinary undirected edge deletion. -/
theorem keptGraph_deleteEdges (hroot : parent32 p 0 = 0)
    (hparent : ∀ v : Fin 32, v ≠ 0 → (parent32 p v).val < v.val) :
    keptGraph p cut = (parentGraph p).deleteEdges (cutEdges p cut) := by
  ext u v
  rw [SimpleGraph.deleteEdges_adj]
  unfold cutEdges
  rw [SimpleGraph.mem_edgeSet]
  change (u ≠ v ∧ ((u = parent32 p v ∧ cut v = false) ∨
      (v = parent32 p u ∧ cut u = false))) ↔
    (u ≠ v ∧ (u = parent32 p v ∨ v = parent32 p u)) ∧
    ¬ (u ≠ v ∧ ((u = parent32 p v ∧ cut v = true) ∨
      (v = parent32 p u ∧ cut u = true)))
  by_cases hne : u ≠ v
  · have hcontra : ¬(u = parent32 p v ∧ v = parent32 p u) :=
      fun ⟨hu, hv⟩ => parent_orient_unique p hroot hparent hne hu hv
    cases hu : cut u <;> cases hv : cut v <;> simp [hne, hu, hv] <;> tauto
  · simp [hne]

def componentRepFuel : Nat → Fin 32 → Fin 32
  | 0, v => v
  | n + 1, v =>
    if v = 0 ∨ cut v = true then v else componentRepFuel n (parent32 p v)

def componentRep (v : Fin 32) : Fin 32 := componentRepFuel p cut 32 v

private theorem componentRepFuel_stable
    (hparent : ∀ v : Fin 32, v ≠ 0 → (parent32 p v).val < v.val)
    (n : Nat) (v : Fin 32) (h : v.val < n) :
    componentRepFuel p cut (n + 1) v = componentRepFuel p cut n v := by
  induction n generalizing v with
  | zero => omega
  | succ n ih =>
    by_cases hc : v = 0 ∨ cut v = true
    · simp [componentRepFuel, hc]
    · have h0 : v ≠ 0 := fun e => hc (Or.inl e)
      have hp := hparent v h0
      simp only [componentRepFuel, if_neg hc]
      exact ih _ (by omega)

private theorem componentRep_up
    (hparent : ∀ v : Fin 32, v ≠ 0 → (parent32 p v).val < v.val)
    (v : Fin 32) (h0 : v ≠ 0) (hc : cut v = false) :
    componentRep p cut v = componentRep p cut (parent32 p v) := by
  have hp := hparent v h0
  have hv := v.isLt
  have h : ¬(v = 0 ∨ cut v = true) := by simp [h0, hc]
  change (if v = 0 ∨ cut v = true then v else componentRepFuel p cut 31 (parent32 p v))
      = componentRepFuel p cut 32 (parent32 p v)
  rw [if_neg h]
  exact (componentRepFuel_stable p cut hparent 31 _ (by omega)).symm

private theorem componentRep_adj (hroot : parent32 p 0 = 0)
    (hparent : ∀ v : Fin 32, v ≠ 0 → (parent32 p v).val < v.val)
    {u v : Fin 32} (ha : (keptGraph p cut).Adj u v) :
    componentRep p cut u = componentRep p cut v := by
  obtain ⟨hne, h | h⟩ := ha
  · have h0 : v ≠ 0 := by
      intro e
      subst v
      exact hne (h.1.trans hroot)
    rw [h.1]
    exact (componentRep_up p cut hparent v h0 h.2).symm
  · have h0 : u ≠ 0 := by
      intro e
      subst u
      exact hne (h.1.trans hroot).symm
    rw [h.1]
    exact componentRep_up p cut hparent u h0 h.2

private theorem reaches_componentRep
    (hparent : ∀ v : Fin 32, v ≠ 0 → (parent32 p v).val < v.val)
    (v : Fin 32) : (keptGraph p cut).Reachable v (componentRep p cut v) := by
  have go (k : Nat) : ∀ v : Fin 32, v.val = k →
      (keptGraph p cut).Reachable v (componentRep p cut v) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro v hv
      by_cases hc : v = 0 ∨ cut v = true
      · have hr : componentRep p cut v = v := by
          change (if v = 0 ∨ cut v = true then v
            else componentRepFuel p cut 31 (parent32 p v)) = v
          rw [if_pos hc]
        rw [hr]
        exact SimpleGraph.Reachable.rfl
      · have h0 : v ≠ 0 := fun e => hc (Or.inl e)
        have hcut : cut v = false := by
          cases h : cut v
          · rfl
          · exact False.elim (hc (Or.inr h))
        have hp := hparent v h0
        have ha : (keptGraph p cut).Adj v (parent32 p v) :=
          ⟨fun e => (Nat.ne_of_lt hp) (congrArg Fin.val e.symm), Or.inr ⟨rfl, hcut⟩⟩
        rw [componentRep_up p cut hparent v h0 hcut]
        exact ha.reachable.trans (ih _ (hv ▸ hp) _ rfl)
  exact go v.val v rfl

/-- Walking up uncut parent edges gives exactly the components of the
ordinary graph after undirected edge deletion. -/
theorem deleted_reachable_iff_componentRep (hroot : parent32 p 0 = 0)
    (hparent : ∀ v : Fin 32, v ≠ 0 → (parent32 p v).val < v.val)
    (u v : Fin 32) :
    ((parentGraph p).deleteEdges (cutEdges p cut)).Reachable u v ↔
      componentRep p cut u = componentRep p cut v := by
  rw [← keptGraph_deleteEdges p cut hroot hparent]
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => rfl
    | cons ha _ ih => exact (componentRep_adj p cut hroot hparent ha).trans ih
  · intro e
    have hu := reaches_componentRep p cut hparent u
    have hv := reaches_componentRep p cut hparent v
    rw [e] at hu
    exact hu.trans hv.symm

#print axioms keptGraph_deleteEdges
#print axioms deleted_reachable_iff_componentRep

end SmallCutTwins
