/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Exact finite simultaneous domain capacity checker. This does not assume
Hall sufficiency, graph realizability, or any arbitrary pruning rule.
A row charges each present label once. -/
module
public import Lean
@[expose] public section
namespace C9StaticCapacity
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def uses (ss : List (List Nat)) (u : Nat) : Nat :=
  (ss.filter (fun s=>s.contains u)).length

theorem uses_cons (s : List Nat) (ss : List (List Nat)) (u : Nat) :
    uses (s::ss) u=(if u∈s then 1 else 0)+uses ss u := by
  unfold uses
  rw [List.filter_cons]
  by_cases hm : u∈s <;> simp [hm,Nat.add_comm]

def consume (rem : List Nat) (s : List Nat) : List Nat :=
  (List.range rem.length).map (fun u=>rem.getD u 0-(if s.contains u then 1 else 0))

def fits (rem : List Nat) (s : List Nat) : Bool :=
  s.all (fun u=>decide (0<rem.getD u 0))

def canSelect : List (List (List Nat))→List Nat→Bool
  | [],_ => true
  | D::ds,rem => D.any (fun s=>fits rem s && canSelect ds (consume rem s))

theorem consume_length (rem s : List Nat) : (consume rem s).length=rem.length := by
  simp [consume]

theorem getD_at {A : Type} (xs : List A) (u : Nat) (d : A) (hu : u<xs.length) :
    xs.getD u d=xs.get ⟨u,hu⟩ := by
  simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hu]

theorem consume_at (rem s : List Nat) (u : Nat) (hu : u<rem.length) :
    (consume rem s).getD u 0=rem.getD u 0-(if s.contains u then 1 else 0) := by
  unfold consume
  rw [getD_at _ _ _ (by simpa using hu)]
  simp

/-- Every supplied simultaneous row selection satisfying each declared
domain and every label capacity is accepted by the exact recursive checker.
We only need this direction to certify impossibility. -/
theorem canSelect_of_selection (ds : List (List (List Nat))) (rem : List Nat)
    (rows : List (List Nat))
    (hlen : rows.length=ds.length)
    (hsel : ∀ i<rows.length,rows.getD i []∈ds.getD i [])
    (hbound : ∀ s∈rows,∀ u∈s,u<rem.length)
    (hcap : ∀ u<rem.length,uses rows u≤rem.getD u 0) :
    canSelect ds rem=true := by
  induction ds generalizing rem rows with
  | nil => rfl
  | cons D ds ih =>
    cases rows with
    | nil => simp at hlen
    | cons s ss =>
      have hmem : s∈D := hsel 0 (by simp)
      have hfit : fits rem s=true := by
        apply List.all_eq_true.mpr
        intro u hu
        have hb := hbound s (by simp) u hu
        have hc := hcap u hb
        rw [uses_cons,ite_eq_left hu] at hc
        have hp : 0<rem.getD u 0 := by omega
        exact decide_eq_true hp
      have htlen : ss.length=ds.length := by simpa using hlen
      have htSel : ∀ i<ss.length,ss.getD i []∈ds.getD i [] := by
        intro i hi
        have hh := hsel (i+1) (by simpa using Nat.succ_lt_succ hi)
        simpa using hh
      have htBound : ∀ r∈ss,∀ u∈r,u<(consume rem s).length := by
        intro r hr u hu
        rw [consume_length]
        exact hbound r (List.mem_cons_of_mem _ hr) u hu
      have htCap : ∀ u<(consume rem s).length,
          uses ss u≤(consume rem s).getD u 0 := by
        intro u hu
        have hb : u<rem.length := by simpa [consume_length] using hu
        rw [consume_at _ _ _ hb]
        have hc := hcap u hb
        rw [uses_cons] at hc
        by_cases hm : u∈s
        · simp [hm] at hc ⊢
          omega
        · simp [hm] at hc ⊢
          exact hc
      have ht := ih (consume rem s) ss htlen htSel htBound htCap
      exact List.any_eq_true.mpr ⟨s,hmem,by simp [hfit,ht]⟩

theorem control_overloaded : canSelect [[[0]],[[0]]] [1]=false := by decide +kernel
theorem control_exact_fit : canSelect [[[0]],[[0]]] [2]=true := by decide +kernel
theorem control_alternative : canSelect [[[0],[1]],[[0]]] [1,1]=true := by decide +kernel
theorem control_empty : canSelect [[]] [4]=false := by decide +kernel

#print axioms uses_cons
#print axioms getD_at
#print axioms consume_length
#print axioms consume_at
#print axioms canSelect_of_selection
#print axioms control_overloaded
#print axioms control_exact_fit
#print axioms control_alternative
#print axioms control_empty
end C9StaticCapacity
