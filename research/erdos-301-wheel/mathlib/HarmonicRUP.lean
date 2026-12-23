/-
Copyright 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean

namespace Erdos301.RUP

/-- Literal code 2v is positive, 2v+1 negative. A clause is a
bitmask of literal codes. All search and LRAT transport is untrusted. -/
def litEval (s : Nat → Bool) (l : Nat) : Bool :=
  if l % 2 = 0 then s (l/2) else !(s (l/2))

def flip (l : Nat) : Nat := 2*(l/2)+(1-l%2)

theorem litEval_flip (s : Nat → Bool) (l : Nat) :
    litEval s (flip l) = !(litEval s l) := by
  have hq : flip l / 2 = l/2 := by unfold flip; omega
  have hp : flip l % 2 = 1-l%2 := by unfold flip; omega
  unfold litEval
  rw [hq,hp]
  by_cases h : l%2=0
  · simp [h]
  · have hh : l%2=1 := by omega
    simp [hh]

def addLit (F l : Nat) : Nat := F ||| (2^l)

def mask : List Nat → Nat
  | [] => 0
  | l::ls => addLit (mask ls) l

theorem testBit_addLit (F l i : Nat) :
    (addLit F l).testBit i = (F.testBit i || decide (l=i)) := by
  simp [addLit,Nat.testBit_or,Nat.testBit_two_pow]

theorem mask_mem (ls : List Nat) (l : Nat) :
    (mask ls).testBit l = true ↔ l ∈ ls := by
  induction ls with
  | nil => simp [mask]
  | cons a ls ih =>
    simp only [mask,testBit_addLit,Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]
    constructor
    · intro h; exact h.elim Or.inr (fun h => Or.inl h.symm)
    · intro h; exact h.elim (fun h => Or.inr h.symm) Or.inl

def ClauseSat (s : Nat → Bool) (c : Nat) : Prop :=
  ∃ l, c.testBit l = true ∧ litEval s l = true

def DatabaseSat (s : Nat → Bool) (db : Array Nat) : Prop :=
  ∀ i (hi : i < db.size), ClauseSat s db[i]

def MaskFalse (s : Nat → Bool) (F : Nat) : Prop :=
  ∀ l, F.testBit l = true → litEval s l = false

theorem addLit_false {s : Nat → Bool} {F l : Nat}
    (hF : MaskFalse s F) (hl : litEval s l = false) :
    MaskFalse s (addLit F l) := by
  intro i hi
  rw [testBit_addLit] at hi
  simp only [Bool.or_eq_true,decide_eq_true_eq] at hi
  rcases hi with h | rfl
  · exact hF _ h
  · exact hl

def live (c F : Nat) : Nat := c ^^^ (c &&& F)

theorem live_bit (c F l : Nat) :
    (live c F).testBit l = (c.testBit l && !(F.testBit l)) := by
  simp only [live,Nat.testBit_xor,Nat.testBit_and]
  cases c.testBit l <;> cases F.testBit l <;> rfl

theorem live_witness {s : Nat → Bool} {c F : Nat}
    (hc : ClauseSat s c) (hF : MaskFalse s F) :
    ∃ l, (live c F).testBit l = true ∧ litEval s l = true := by
  obtain ⟨l,hl,he⟩ := hc
  have hF' : F.testBit l = false := by
    cases h : F.testBit l
    · rfl
    · have hh := he.symm.trans (hF l h)
      cases hh
  exact ⟨l,by simp [live_bit,hl,hF'],he⟩

/-- RUP checker using a single bitmask for false literals. Hint indices
are zero-based; unit propagation uses only existing checked clauses. -/
def rup (db : Array Nat) (F : Nat) : List Nat → Bool
  | [] => false
  | i::is =>
    if hi : i < db.size then
      let c := live db[i] F
      if c = 0 then true
      else let x := c.log2
           if c = 2^x then rup db (addLit F (flip x)) is else false
    else false

theorem rup_sound {db : Array Nat} {s : Nat → Bool}
    (hDB : DatabaseSat s db) {F : Nat} (hF : MaskFalse s F)
    (hints : List Nat) (h : rup db F hints = true) : False := by
  induction hints generalizing F with
  | nil => simp [rup] at h
  | cons i is ih =>
    unfold rup at h
    split at h
    · rename_i hi
      obtain ⟨l,hl,he⟩ := live_witness (hDB i hi) hF
      dsimp only at h
      split at h
      · rename_i hz
        rw [hz] at hl
        simp at hl
      · split at h
        · rename_i heq
          rw [heq,Nat.testBit_two_pow] at hl
          have hEq := of_decide_eq_true hl
          have hf : litEval s (flip (live db[i] F).log2) = false := by
            rw [litEval_flip,hEq,he]; rfl
          exact ih (addLit_false hF hf) h
        · simp at h
    · simp at h

theorem rup_entails {db : Array Nat} {s : Nat → Bool} {c : Nat} {hints : List Nat}
    (hDB : DatabaseSat s db) (h : rup db c hints = true) : ClauseSat s c := by
  apply Classical.byContradiction; intro hn
  have hF : MaskFalse s c := by
    intro l hl
    cases he : litEval s l
    · rfl
    · exact (hn ⟨l,hl,he⟩).elim
  exact rup_sound hDB hF hints h

theorem push_sat {s : Nat → Bool} {db : Array Nat} {c : Nat}
    (hDB : DatabaseSat s db) (hc : ClauseSat s c) : DatabaseSat s (db.push c) := by
  intro i hi
  by_cases h : i < db.size
  · simpa [Array.getElem_push_lt h] using hDB i h
  · have he : i = db.size := by simp at hi; omega
    subst i
    simpa using hc

structure Step where
  clause : Nat
  hints : List Nat
deriving Repr

/-- Run a chunk of RUP additions. The returned formula is explicitly
available for the next chunk, enabling bounded kernel replay. -/
def execute (db : Array Nat) : List Step → Option (Array Nat)
  | [] => some db
  | a::as =>
      if rup db a.clause a.hints then execute (db.push a.clause) as else none

theorem execute_sound {s : Nat → Bool} {db db' : Array Nat} {steps : List Step}
    (hDB : DatabaseSat s db) (h : execute db steps = some db') :
    DatabaseSat s db' := by
  induction steps generalizing db with
  | nil =>
    simp [execute] at h
    rwa [← h]
  | cons a as ih =>
    simp only [execute] at h
    split at h
    · exact ih (push_sat hDB (rup_entails hDB (by assumption))) h
    · simp at h

theorem empty_unsat {s : Nat → Bool} {db : Array Nat}
    (hDB : DatabaseSat s db) (i : Nat) (hi : i < db.size) (h : db[i] = 0) : False := by
  obtain ⟨l,hl,_⟩ := hDB i hi
  rw [h] at hl
  simp at hl


/-- Replay an explicit propagation trace; the unit index is untrusted.
Each step is checked in isolation, so no huge global reduction is needed. -/
theorem propagate {s : Nat → Bool} {F c l : Nat}
    (hF : MaskFalse s F) (hc : ClauseSat s c)
    (h : live c F = 2^l) : MaskFalse s (addLit F (flip l)) := by
  obtain ⟨j,hj,he⟩ := live_witness hc hF
  rw [h,Nat.testBit_two_pow] at hj
  have hEq := of_decide_eq_true hj
  apply addLit_false hF
  rw [litEval_flip,hEq,he]; rfl

theorem contradiction {s : Nat → Bool} {F c : Nat}
    (hF : MaskFalse s F) (hc : ClauseSat s c) (h : live c F = 0) : False := by
  obtain ⟨j,hj,_⟩ := live_witness hc hF
  rw [h] at hj
  simp at hj

theorem entails {s : Nat → Bool} {c : Nat}
    (h : MaskFalse s c → False) : ClauseSat s c := by
  apply Classical.byContradiction
  intro hn
  apply h
  intro l hl
  cases he : litEval s l
  · rfl
  · exact (hn ⟨l,hl,he⟩).elim

#print axioms propagate

/-- Clause as a literal disjunction, avoiding large bit operations in replay. -/
def Clause (s : Nat → Bool) : List Nat → Prop
  | [] => False
  | l::ls => litEval s l = true ∨ Clause s ls

theorem clause_iff_mask (s : Nat → Bool) (L : List Nat) :
    Clause s L ↔ ClauseSat s (mask L) := by
  induction L with
  | nil => simp [Clause,ClauseSat,mask]
  | cons a L ih =>
    constructor
    · intro h
      rcases h with h | h
      · exact ⟨a,(mask_mem _ _).mpr (by simp),h⟩
      · obtain ⟨l,hl,he⟩ := ih.mp h
        exact ⟨l,(mask_mem _ _).mpr (List.mem_cons_of_mem _ ((mask_mem _ _).mp hl)),he⟩
    · rintro ⟨l,hl,he⟩
      have hh := (mask_mem _ _).mp hl
      rcases List.mem_cons.mp hh with h | h
      · subst l; exact Or.inl he
      · exact Or.inr (ih.mpr ⟨l,(mask_mem _ _).mpr h,he⟩)

theorem false_of_not_true {b : Bool} (h : b = true → False) : b = false := by
  cases b <;> simp_all

theorem false_of_flip_true {s : Nat → Bool} {l : Nat}
    (h : litEval s l = true) : litEval s (flip l) = false := by
  rw [litEval_flip,h]; rfl

theorem impossible {b : Bool} (hf : b = false) (ht : b = true) : False := by
  rw [hf] at ht; cases ht


inductive AllFalse (s : Nat → Bool) : List Nat → Prop
  | nil : AllFalse s []
  | cons {l ls} : litEval s l = false → AllFalse s ls → AllFalse s (l::ls)

theorem clause_conflict {s : Nat → Bool} {L : List Nat}
    (h : Clause s L) (hf : AllFalse s L) : False := by
  induction hf with
  | nil => exact h
  | cons h1 h2 ih =>
    exact h.elim (impossible h1) ih

theorem clause_unit {s : Nat → Bool} {pre post : List Nat} {l : Nat}
    (h : Clause s (pre ++ l::post)) (hp : AllFalse s pre)
    (hq : AllFalse s post) : litEval s l = true := by
  induction hp with
  | nil => exact h.elim id (fun h' => (clause_conflict h' hq).elim)
  | cons hf _ ih => exact h.elim (fun h' => (impossible hf h').elim) ih

#print axioms execute_sound
#print axioms rup_sound
end Erdos301.RUP
