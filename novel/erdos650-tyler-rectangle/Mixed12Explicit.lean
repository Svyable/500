import Mixed12PatternReplay

namespace Tyler650.Mixed12

/-! Explicit witness ledgers avoid kernel recomputing the pruned candidate
list once per pair and once per triple. Coverage, not the outside search,
is what makes these lists certificates. -/
def candCover (P : Pattern) (C : List Cand) : Bool :=
  allCand.all fun c => C.contains c || bad (oneLedger P c)
def pairCover (P : Pattern) (C : List Cand) (K : List (Cand×Cand)) : Bool :=
  (pairs C).all fun p => decide (cCell p.1=cCell p.2) ||
    K.contains p || bad (twoLedger P p.1 p.2)
def tripleCover (P : Pattern) (C : List Cand) (K : List (Cand×Cand)) : Bool :=
  K.all fun p => C.all fun c =>
    if cCell c=cCell p.1 ∨ cCell c=cCell p.2 then true
    else bad (threeLedger P p.1 p.2 c)

theorem cand_cover_use {P : Pattern} {C : List Cand} {c : Cand}
    (h : candCover P C=true) (hc : c∈candidates P) : c∈C := by
  have hc' := List.mem_filter.mp hc
  have hd := List.all_eq_true.mp h c hc'.1
  have hn : bad (oneLedger P c)=false := by simpa using hc'.2
  simpa [hn] using hd

theorem pair_cover_use {P : Pattern} {C : List Cand} {K : List (Cand×Cand)} {p : Cand×Cand}
    (hc : candCover P C=true) (h : pairCover P C K=true) (hp : p∈compatible P) : p∈K := by
  have hp' := List.mem_filter.mp hp
  obtain ⟨a,ha,hp'1⟩ := List.mem_flatMap.mp hp'.1
  obtain ⟨b,hb,he⟩ := List.mem_map.mp hp'1
  subst p
  have haC := cand_cover_use hc ha
  have hbC := cand_cover_use hc hb
  have hpC : (a,b)∈pairs C := List.mem_flatMap.mpr ⟨a,haC,List.mem_map.mpr ⟨b,hbC,rfl⟩⟩
  have hn : cCell a≠cCell b ∧ bad (twoLedger P a b)=false := by simpa using hp'.2
  have hd := List.all_eq_true.mp h (a,b) hpC
  simp [hn.1,hn.2] at hd
  exact hd

theorem tripleBad_of_explicit {P : Pattern} {C : List Cand} {K : List (Cand×Cand)}
    (hc : candCover P C=true) (hp : pairCover P C K=true)
    (ht : tripleCover P C K=true) : tripleBad P=true := by
  apply List.all_eq_true.mpr
  intro p hp'
  apply List.all_eq_true.mpr
  intro c hc'
  exact List.all_eq_true.mp (List.all_eq_true.mp ht p (pair_cover_use hc hp hp')) c
    (cand_cover_use hc hc')


def candAt (a : Cell) : List Cand :=
  (List.finRange 7).flatMap fun i =>
    ((List.finRange 7).filter fun j => decide (i≠j)).map fun j => (a,i,j)
def candCoverAt (P : Pattern) (C : List Cand) (a : Cell) : Bool :=
  (candAt a).all fun c => C.contains c || bad (oneLedger P c)
theorem candCover_of_at {P : Pattern} {C : List Cand}
    (h : ∀ a : Cell, candCoverAt P C a=true) : candCover P C=true := by
  apply List.all_eq_true.mpr
  intro c hc
  obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp hc
  exact List.all_eq_true.mp (h a) c ha

#print axioms candCover_of_at
#print axioms tripleBad_of_explicit
end Tyler650.Mixed12
