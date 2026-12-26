/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Kernel checker for proof-producing finite outer search. It uses the
actual graph rules, never an untrusted SAT verdict. The external
certificate generator may be arbitrary; each certificate is checked.
-/
import OuterSearchControl
namespace Erdos934Subcubic.OuterSearch
open Finset SimpleGraph
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
variable {V : Type*} [Fintype V] [DecidableEq V]

universe u
mutual
inductive Cert (V : Type u) where
  | far (u v x y : V)
  | degree (u : V)
  | farDel (u v x y : V) (c : Cert V)
  | girth2 (u a v : V) (c : Cert V)
  | girth3 (u a b v : V) (c : Cert V)
  | girth4 (u a b c v : V) (rest : Cert V)
  | branch (u : V) (f : Forest V)
inductive Forest (V : Type u) where
  | nil
  | cons (N : Finset V) (c : Cert V) (rest : Forest V)
end

def Forest.choices : Forest V→Finset (Finset V)
  | .nil=>∅
  | .cons N _ rest=>insert N rest.choices

mutual
def checkCert (S : State V) : Cert V→Bool
  | .far u v x y=>decide ((u,v)∈S.known ∧ (x,y)∈S.known ∧
      x∉reach S.possible {u,v} 3 ∧ y∉reach S.possible {u,v} 3)
  | .degree u=>decide ((possibleNbr S u).card<3)
  | .farDel u v x y c=>decide ((x,y)∈S.known ∧
      u∉reach S.possible {x,y} 3 ∧ v∉reach S.possible {x,y} 3) &&
      checkCert (erasePair S u v) c
  | .girth2 u a v c=>decide ((knownGraph S).Adj u a ∧ (knownGraph S).Adj a v ∧
      [u,a,v].Nodup) && checkCert (erasePair S u v) c
  | .girth3 u a b v c=>decide ((knownGraph S).Adj u a ∧ (knownGraph S).Adj a b ∧
      (knownGraph S).Adj b v ∧ [u,a,b,v].Nodup) && checkCert (erasePair S u v) c
  | .girth4 u a b c v rest=>decide ((knownGraph S).Adj u a ∧ (knownGraph S).Adj a b ∧
      (knownGraph S).Adj b c ∧ (knownGraph S).Adj c v ∧ [u,a,b,c,v].Nodup) &&
      checkCert (erasePair S u v) rest
  | .branch u f=>decide (f.choices=(pendingNbr S u).powersetCard (3-(knownNbr S u).card)) &&
      checkForest S u f
def checkForest (S : State V) (u : V) : Forest V→Bool
  | .nil=>true
  | .cons N c rest=>checkCert (branchState S u N) c && checkForest S u rest
end

mutual
theorem checkCert_sound (S : State V) (c : Cert V) (hc : checkCert S c=true) :
    NoCompletion S := by
  cases c with
  | far u v x y =>
    change decide ((u,v)∈S.known ∧ (x,y)∈S.known ∧
      x∉reach S.possible {u,v} 3 ∧ y∉reach S.possible {u,v} 3)=true at hc
    obtain ⟨h1,h2,h3,h4⟩ := of_decide_eq_true hc
    exact far_prune h1 h2 h3 h4
  | degree u =>
    exact degree_prune (of_decide_eq_true hc)
  | farDel u v x y c =>
    change (decide ((x,y)∈S.known ∧ u∉reach S.possible {x,y} 3 ∧
      v∉reach S.possible {x,y} 3) && checkCert (erasePair S u v) c)=true at hc
    obtain ⟨hh,ht⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨h1,h2,h3⟩ := of_decide_eq_true hh
    exact far_delete h1 h2 h3 (checkCert_sound _ c ht)
  | girth2 u a v c =>
    change (decide ((knownGraph S).Adj u a ∧ (knownGraph S).Adj a v ∧ [u,a,v].Nodup) &&
      checkCert (erasePair S u v) c)=true at hc
    obtain ⟨hh,ht⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨h1,h2,hn⟩ := of_decide_eq_true hh
    let p := Walk.cons h1 (Walk.cons h2 Walk.nil)
    have hp : p.IsPath := by simpa [p,Walk.isPath_def] using hn
    exact girth_delete p hp (by change 2≤2; decide) (by change 2≤4; decide) (checkCert_sound _ c ht)
  | girth3 u a b v c =>
    change (decide ((knownGraph S).Adj u a ∧ (knownGraph S).Adj a b ∧
      (knownGraph S).Adj b v ∧ [u,a,b,v].Nodup) &&
      checkCert (erasePair S u v) c)=true at hc
    obtain ⟨hh,ht⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨h1,h2,h3,hn⟩ := of_decide_eq_true hh
    let p := Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil))
    have hp : p.IsPath := by simpa [p,Walk.isPath_def] using hn
    exact girth_delete p hp (by change 2≤3; decide) (by change 3≤4; decide) (checkCert_sound _ c ht)
  | girth4 u a b c v rest =>
    change (decide ((knownGraph S).Adj u a ∧ (knownGraph S).Adj a b ∧
      (knownGraph S).Adj b c ∧ (knownGraph S).Adj c v ∧ [u,a,b,c,v].Nodup) &&
      checkCert (erasePair S u v) rest)=true at hc
    obtain ⟨hh,ht⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨h1,h2,h3,h4,hn⟩ := of_decide_eq_true hh
    let p := Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.cons h4 Walk.nil)))
    have hp : p.IsPath := by simpa [p,Walk.isPath_def] using hn
    exact girth_delete p hp (by change 2≤4; decide) (by change 4≤4; decide) (checkCert_sound _ rest ht)
  | branch u f =>
    change (decide (f.choices=(pendingNbr S u).powersetCard (3-(knownNbr S u).card)) &&
      checkForest S u f)=true at hc
    obtain ⟨he,hf⟩ := Bool.and_eq_true_iff.mp hc
    have he' := of_decide_eq_true he
    apply branch_complete u
    intro N hN
    exact checkForest_sound S u f hf N (he'.symm ▸ hN)
theorem checkForest_sound (S : State V) (u : V) (f : Forest V) (hf : checkForest S u f=true)
    (N : Finset V) (hN : N∈f.choices) : NoCompletion (branchState S u N) := by
  cases f with
  | nil => simp [Forest.choices] at hN
  | cons M c f =>
    change (checkCert (branchState S u M) c && checkForest S u f)=true at hf
    obtain ⟨hc,hf⟩ := Bool.and_eq_true_iff.mp hf
    change N∈insert M f.choices at hN
    rcases mem_insert.mp hN with rfl|hN
    · exact checkCert_sound _ c hc
    · exact checkForest_sound S u f hf N hN
end

/-- Replay of the actual six-spoke frame through the certificate language. -/
def firstRealCert : Cert (Fin 32) :=
  .girth4 16 13 15 11 18 (.girth4 17 14 15 11 18 (.far 5 6 11 18))

theorem firstRealCert_sound : NoCompletion realOuter48 := by
  apply checkCert_sound realOuter48 firstRealCert
  decide +kernel

#print axioms firstRealCert_sound
#print axioms checkCert_sound
#print axioms checkForest_sound
end Erdos934Subcubic.OuterSearch
