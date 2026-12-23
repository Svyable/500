/-
Copyright 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HarmonicCNF
import RawLRATMacro

open Erdos301.RUP
open Sat
namespace Erdos301.Cert

def toLiteral (l : ℕ) : Literal :=
  if l%2=0 then Literal.pos (l/2-1) else Literal.neg (l/2-1)

def val (s : ℕ→Bool) : Valuation := fun i => s (i+1)=true

theorem lit_correct {s : ℕ→Bool} (l : ℕ) (hl : 2≤l)
    (h : (val s).neg (toLiteral l)) : litEval s l=false := by
  unfold toLiteral val litEval Valuation.neg at *
  have hidx : l/2-1+1=l/2 := by omega
  by_cases hh : l%2=0
  · simp [hh,hidx] at h ⊢
    exact h
  · simp [hh,hidx] at h ⊢
    exact h

theorem clause_correct {s : ℕ→Bool} (L : List ℕ)
    (hl : ∀ l∈L, 2≤l) (hc : Erdos301.RUP.Clause s L) :
    (val s).satisfies (L.map toLiteral) := by
  induction L with
  | nil => exact hc
  | cons a ls ih =>
    intro hn
    rcases hc with h | h
    · exact (impossible (lit_correct a (hl a (by simp)) hn) h).elim
    · exact ih (fun l hm => hl l (by simp [hm])) h

theorem formula_correct {s : ℕ→Bool} {L : List (List ℕ)}
    (hl : ∀ c∈L, ∀ l∈c, 2≤l)
    (h : DatabaseSat s (L.toArray.map mask)) :
    (val s).satisfies_fmla (L.map (List.map toLiteral)) := by
  refine ⟨?_⟩
  intro c hc
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
  apply clause_correct _ (hl a ha)
  apply (clause_iff_mask _ _).mpr
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp ha
  have hi' : i < (L.toArray.map mask).size := by simpa using hi
  have hh := h i hi'
  change ClauseSat s ((L.toArray.map mask)[i]'hi') at hh
  rw [Array.getElem_map,List.getElem_toArray,he] at hh
  exact hh

theorem mathlib_unsat {s : ℕ→Bool} {L : List (List ℕ)}
    (hl : ∀ c∈L, ∀ l∈c, 2≤l)
    (hproof : Fmla.proof (L.map (List.map toLiteral)) [])
    (h : DatabaseSat s (L.toArray.map mask)) : False :=
  hproof (val s) (formula_correct hl h)

#print axioms mathlib_unsat
end Erdos301.Cert
