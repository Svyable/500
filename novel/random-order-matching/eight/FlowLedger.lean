import QuotientBridge

open MatchingBridge

/-- A compressed ledger row: every distinct revealed mask points to a child
state at the next depth. No entry is charged more than once for the same reveal. -/
structure FlowRow where
  mass : Nat
  exits : List (Nat × Nat)

/-- A local, executable flow check. Child lookups are checked before summing. -/
def FlowRow.Valid (next : List Nat) (r : FlowRow) : Prop :=
  (r.exits.map Prod.fst).Nodup ∧
  (∀ e ∈ r.exits, e.2 < next.length) ∧
  (r.exits.map (fun e => next[e.2]?.getD 0)).sum = r.mass

instance (next : List Nat) (r : FlowRow) : Decidable (r.Valid next) := by
  unfold FlowRow.Valid
  infer_instance

/-- The ledger is verified bottom-up in natural layers. Its terminal masses are
provided by a separate graph input witness, not inferred from claimed scores. -/
def FlowOK : List (List FlowRow) → List Nat → Prop
  | [], _ => True
  | cur :: rest, terminal =>
    let next := match rest with
      | [] => terminal
      | layer :: _ => layer.map FlowRow.mass
    (∀ r ∈ cur, r.Valid next) ∧ FlowOK rest terminal

def checkFlow : List (List FlowRow) → List Nat → Bool
  | [], _ => true
  | cur :: rest, terminal =>
    let next := match rest with
      | [] => terminal
      | layer :: _ => layer.map FlowRow.mass
    (decide (∀ r ∈ cur, r.Valid next)) && checkFlow rest terminal

theorem checkFlow_sound {layers terminal} (h : checkFlow layers terminal = true) :
    FlowOK layers terminal := by
  induction layers with
  | nil => trivial
  | cons cur rest ih =>
    simp only [checkFlow, Bool.and_eq_true] at h
    exact ⟨of_decide_eq_true h.1, ih h.2⟩

#print axioms checkFlow_sound

namespace MatchingBridge

def terminalRows : List (Nat × List Nat) :=
  [(1569,[128,192,160,80,104,148,254,255]), (1280,[128,192,160,80,200,52,254,255]), (640,[128,192,160,80,168,84,254,255]), (144,[128,192,160,80,200,12,254,255]), (144,[128,192,160,80,196,40,254,255])]
def terminalLabels : List (List Nat) :=
  [[128,64,32,16,8,4,2,1], [128,64,32,16,8,4,2,1], [128,64,32,16,8,4,2,1], [128,64,32,16,8,4,2,1], [128,64,32,16,4,8,2,1]]

/-- A checked embedded prior world for each leaf: the proof uses the original
world's graph weights and its own (sum-of-bits) offline relabeling definition. -/
theorem terminals_from_actual_graphs :
    ∀ j : Fin 5,
      let g := MatchingSpec.instances[j.val]?.getD (0, [])
      let t := terminalRows[j.val]?.getD (0, [])
      let labels := terminalLabels[j.val]?.getD []
      g.1 = t.1 ∧ labels.Perm [1,2,4,8,16,32,64,128] ∧
      (g.2.map (MatchingSpec.rename labels)).Perm t.2 := by decide

#print axioms terminals_from_actual_graphs
end MatchingBridge
