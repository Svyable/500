/-
Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
-/
module
public import C9Loss4Semantics
@[expose] public section

namespace C9Loss4

/-- Exact numeric PP preparation from its three independent obligations. -/
theorem preparePP_accepted (d : Data) (pp : List Edge) (g : Graph)
    (hdeg : ∀ u<10,d.q.getD u 0+(neighbours pp u).length≤3)
    (hcost : ppCost d pp≤6)
    (hsafe : safeEdges d.g (pp.map (fun e=>(16+e.1,16+e.2)))=some g)
    (hcov : ∀ e∈pp,ppCover d pp e=true) :
    preparePP true d pp=some ⟨(List.range 10).map (fun u=>3-d.q.getD u 0-(neighbours pp u).length),
      pp,g,(List.range 10).map (fun u=>reach g (bit (16+u)) 3)⟩ := by
  have hd : (List.range 10).all (fun u=>decide (d.q.getD u 0+(neighbours pp u).length≤3))=true := by
    apply List.all_eq_true.mpr
    intro u hu
    exact decide_eq_true (hdeg u (List.mem_range.mp hu))
  have ha : pp.all (ppCover d pp)=true := List.all_eq_true.mpr hcov
  simp [preparePP,hd,hcost,hsafe,ha]

theorem crossPairSafe_accepted (p : PPData) (s : List Nat)
    (h : ∀ e∈unorderedPairs s,(p.near3.getD e.1 0).testBit (16+e.2)=false) :
    crossPairSafe p s=true := by
  apply List.all_eq_true.mpr
  intro e he
  simp [h e he]

theorem crossDomain_accepted (d : Data) (p : PPData) (s : List Nat) (k : Nat)
    (hsub : s.Sublist ((List.range 10).filter (fun u=>decide (0<p.rem.getD u 0))))
    (hlen : s.length=k) (hpair : crossPairSafe p s=true) (hcover : crossCover d p s=true) :
    s∈crossDomain true d p k := by
  have hs := subsets_complete hsub
  rw [hlen] at hs
  unfold crossDomain
  apply List.mem_filter.mpr
  exact ⟨hs,by simp [hpair,hcover]⟩

theorem canonicalBB_degree (path : Bool) (b : Nat) (hb : b<6) :
    (neighbours (bbEdges path) b).length≤2 := by
  cases path
  · exact (by decide +kernel : ∀ b : Fin 6,(neighbours (bbEdges false) b.val).length≤2) ⟨b,hb⟩
  · exact (by decide +kernel : ∀ b : Fin 6,(neighbours (bbEdges true) b.val).length≤2) ⟨b,hb⟩

theorem domains_getD_exact (d : Data) (p : PPData) (path : Bool) (b : Nat) (hb : b<6) :
    (domains true d p path).getD b []=
      crossDomain true d p (3-(neighbours (bbEdges path) b).length) := by
  unfold domains
  rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hb]
  have h := canonicalBB_degree path b hb
  let k := (neighbours (bbEdges path) b).length
  change k≤2 at h
  change (match k with | 0 => crossDomain true d p 3 | 1 => crossDomain true d p 2 |
    _ => crossDomain true d p 1)=crossDomain true d p (3-k)
  have hc : k=0 ∨ k=1 ∨ k=2 := by omega
  rcases hc with h0|h1|h2
  · simp [h0]
  · simp [h1]
  · simp [h2]

theorem allowed_of_domain (d : Data) (p : PPData) (path : Bool) (b u : Nat) {s : List Nat}
    (hs : s∈(domains true d p path).getD b []) (hu : u∈s) :
    ((domains true d p path).getD b []).any (fun s=>s.contains u)=true := by
  apply any_of_mem_true _ hs
  simpa using hu

end C9Loss4

#print axioms C9Loss4.preparePP_accepted
#print axioms C9Loss4.crossPairSafe_accepted
#print axioms C9Loss4.crossDomain_accepted
#print axioms C9Loss4.canonicalBB_degree
#print axioms C9Loss4.domains_getD_exact
#print axioms C9Loss4.allowed_of_domain
