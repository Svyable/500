import Mixed12LinearReplay

namespace Tyler650.Mixed12
abbrev Cell := Fin 16
def cells : List Cell := List.finRange 16
def row (a : Cell) : ℕ := a.val / 4
def col (a : Cell) : ℕ := a.val % 4
def cross (a b : Cell) : Cell := ⟨4*row a+col b, by
  have ha := a.isLt
  have hb := b.isLt
  unfold row col
  omega⟩
def lv (a : Cell) : V := fun i => if i.val < 3 ∧ i.val < row a then 1 else 0
def rv (a : Cell) : V := fun i =>
  if (3 ≤ i.val ∧ i.val < 6 ∧ i.val - 3 < col a) ∨ i.val = 6 then 1 else 0
def dv (a : Cell) : V := vs (rv a) (lv a)
def sv (a : Cell) : V := va (lv a) (rv a)
def leftMax : V := lv 12
def rightMin : V := rv 0

structure Pattern where
  holes : List Cell
  groups : List (List Cell)
  deriving DecidableEq

def occupied (P : Pattern) : List Cell := cells.filter fun a => !P.holes.contains a
def same (P : Pattern) (a b : Cell) : Bool :=
  decide (a=b) || P.groups.any (fun G => G.contains a && G.contains b)
def sumSame (P : Pattern) (a b : Cell) : Bool := same P (cross a b) (cross b a)
def sumReps (P : Pattern) : List Cell :=
  (occupied P).filter fun a => (occupied P).all (fun b =>
    !(decide (b<a) && sumSame P a b))

def pairs (L : List α) : List (α×α) :=
  L.flatMap fun a => L.map fun b => (a,b)
def cellPairs : List (Cell×Cell) := (pairs cells).filter fun p => decide (p.1<p.2)
def groupEq (G : List Cell) : List V :=
  match G with
  | [] => []
  | a::A => A.map fun b => vs (dv b) (dv a)
def baseEq (P : Pattern) : List V := P.groups.flatMap groupEq
def baseNZ (P : Pattern) : List V :=
  (cellPairs.filter (fun p => !(same P p.1 p.2))).map (fun p => vs (dv p.1) (dv p.2))
def bases (P : Pattern) : List V := (sumReps P).map sv
def gapPos : List V := (indices.filter fun i => decide (i.val<6)).map unit
def bandPos (M : List V) : List V :=
  M.flatMap fun m => [vs m (vm 2 leftMax),vs (vm 2 rightMin) m]
def basic (P : Pattern) : Ledger :=
  ⟨baseEq P,gapPos ++ bandPos (bases P),baseNZ P⟩


def fastBad (P : Pattern) : Bool :=
  let B := basis (baseEq P)
  (baseNZ P).any fun v => decide (reduce B v=vz)

theorem fastBad_sound {P : Pattern} {g : G} (h : Sat (basic P) g) : fastBad P=true → False := by
  intro hb
  obtain ⟨v,hv,hz⟩ := List.any_eq_true.mp hb
  have hB := basis_sound h.1
  obtain ⟨t,ht,hte⟩ := reduce_eval (v:=v) hB
  have hz' : reduce (basis (baseEq P)) v=vz := of_decide_eq_true hz
  change ev (reduce (basis (baseEq P)) v) g=t*ev v g at hte
  rw [hz',ev_zero] at hte
  exact h.2.2 v hv ((mul_eq_zero.mp hte.symm).resolve_left ht.ne')

def extendible (P : Pattern) : Bool :=
  P.holes.any fun a => !( (occupied P).any (same P a)) &&
    (occupied P).any (sumSame P a)

def centers (P : Pattern) : List V :=
  if (sumReps P).length=6 then bases P++[unit 7] else bases P
def centerAt (P : Pattern) (i : Fin 7) : V := (centers P)[i.val]?.getD vz
def centerNZ (P : Pattern) : List V :=
  ((pairs (List.finRange 7)).filter fun p => decide (p.1<p.2)).map fun p =>
    vs (centerAt P p.1) (centerAt P p.2)
def fullBase (P : Pattern) : Ledger :=
  ⟨baseEq P,gapPos++bandPos (centers P),baseNZ P++centerNZ P⟩

abbrev Cand := Cell × Fin 7 × Fin 7
def cCell (c : Cand) : Cell := c.1
def cLow (c : Cand) : Fin 7 := c.2.1
def cHigh (c : Cand) : Fin 7 := c.2.2
def cGap (c : Cand) : V := dv (cCell c)
def cEqs (P : Pattern) (c : Cand) : List V :=
  let a := cCell c
  [vs (vm 3 (centerAt P (cLow c))) (va (vm 4 (lv a)) (vm 2 (rv a))),
   vs (vm 3 (centerAt P (cHigh c))) (va (vm 2 (lv a)) (vm 4 (rv a)))]
def cNZ (P : Pattern) (c : Cand) : List V :=
  (occupied P).map fun a => vs (vm 2 (cGap c)) (vm 3 (dv a))

def join (A B : Ledger) : Ledger := ⟨A.eqs++B.eqs,A.pos++B.pos,A.nz++B.nz⟩
def candOnly (P : Pattern) (c : Cand) : Ledger := ⟨cEqs P c,[],cNZ P c⟩
def oneLedger (P : Pattern) (c : Cand) : Ledger := join (fullBase P) (candOnly P c)
def pairOnly (a b : Cand) : Ledger := ⟨[],[],[vs (cGap a) (cGap b)]⟩
def twoLedger (P : Pattern) (a b : Cand) : Ledger :=
  join (join (oneLedger P a) (candOnly P b)) (pairOnly a b)
def threeLedger (P : Pattern) (a b c : Cand) : Ledger :=
  join (join (join (twoLedger P a b) (candOnly P c)) (pairOnly a c)) (pairOnly b c)

def allCand : List Cand :=
  cells.flatMap fun a => (List.finRange 7).flatMap fun i =>
    ((List.finRange 7).filter fun j => decide (i≠j)).map fun j => (a,i,j)
def candidates (P : Pattern) : List Cand :=
  allCand.filter fun c => !bad (oneLedger P c)
def compatible (P : Pattern) : List (Cand×Cand) :=
  ((pairs (candidates P)).filter fun p => decide (cCell p.1≠cCell p.2) &&
    !bad (twoLedger P p.1 p.2))
def tripleBad (P : Pattern) : Bool :=
  (compatible P).all fun p => (candidates P).all fun c =>
    if cCell c=cCell p.1 ∨ cCell c=cCell p.2 then true
    else bad (threeLedger P p.1 p.2 c)

theorem join_sat {A B : Ledger} {g : G} (ha : Sat A g) (hb : Sat B g) : Sat (join A B) g := by
  refine ⟨?_,?_,?_⟩
  · intro v hv; rcases List.mem_append.mp hv with h|h
    · exact ha.1 _ h
    · exact hb.1 _ h
  · intro v hv; rcases List.mem_append.mp hv with h|h
    · exact ha.2.1 _ h
    · exact hb.2.1 _ h
  · intro v hv; rcases List.mem_append.mp hv with h|h
    · exact ha.2.2 _ h
    · exact hb.2.2 _ h

theorem pair_sat {a b : Cand} {g : G} (h : ev (cGap a) g ≠ ev (cGap b) g) :
    Sat (pairOnly a b) g := by
  refine ⟨by simp [pairOnly],by simp [pairOnly],?_⟩
  intro v hv
  change v∈[vs (cGap a) (cGap b)] at hv
  rw [List.mem_singleton.mp hv,ev_sub]
  exact sub_ne_zero.mpr h

theorem allCand_mem (c : Cand) (h : cLow c≠cHigh c) : c∈allCand := by
  obtain ⟨a,i,j⟩ := c
  exact List.mem_flatMap.mpr ⟨a,by simp [cells],List.mem_flatMap.mpr
    ⟨i,by simp,List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨by simp,by simpa [cLow,cHigh] using h⟩,rfl⟩⟩⟩

theorem candidate_mem {P : Pattern} {c : Cand} {g : G}
    (hbase : Sat (fullBase P) g) (hc : Sat (candOnly P c) g) (hne : cLow c≠cHigh c) :
    c∈candidates P := by
  refine List.mem_filter.mpr ⟨allCand_mem c hne,?_⟩
  have hsat := join_sat hbase hc
  cases h : bad (oneLedger P c)
  · simp
  · exact False.elim (bad_sound hsat h)

theorem pair_mem {P : Pattern} {a b : Cand} {g : G}
    (hbase : Sat (fullBase P) g) (ha : Sat (candOnly P a) g) (hb : Sat (candOnly P b) g)
    (ha' : cLow a≠cHigh a) (hb' : cLow b≠cHigh b)
    (hd : ev (cGap a) g ≠ ev (cGap b) g) :
    (a,b)∈compatible P := by
  have hcell : cCell a≠cCell b := by
    intro h; apply hd; unfold cGap; rw [h]
  refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr
    ⟨a,candidate_mem hbase ha ha',List.mem_map.mpr ⟨b,candidate_mem hbase hb hb',rfl⟩⟩,?_⟩
  have hsat := join_sat (join_sat (join_sat hbase ha) hb) (pair_sat hd)
  cases h : bad (twoLedger P a b)
  · simp [hcell]
  · exact False.elim (bad_sound hsat h)

/-- The table check is a certificate, not an assumption about phase or origin.
Three distinct double rows contradict the real linear data on any checked pattern. -/
theorem no_three_double {P : Pattern} {a b c : Cand} {g : G}
    (hT : tripleBad P=true) (hbase : Sat (fullBase P) g)
    (ha : Sat (candOnly P a) g) (hb : Sat (candOnly P b) g) (hc : Sat (candOnly P c) g)
    (ha' : cLow a≠cHigh a) (hb' : cLow b≠cHigh b) (hc' : cLow c≠cHigh c)
    (hab : ev (cGap a) g≠ev (cGap b) g) (hac : ev (cGap a) g≠ev (cGap c) g)
    (hbc : ev (cGap b) g≠ev (cGap c) g) : False := by
  have hp := pair_mem hbase ha hb ha' hb' hab
  have hcc := candidate_mem hbase hc hc'
  have hca : cCell c≠cCell a := by
    intro h; apply hac; unfold cGap; rw [h]
  have hcb : cCell c≠cCell b := by
    intro h; apply hbc; unfold cGap; rw [h]
  unfold tripleBad at hT
  have hx := List.all_eq_true.mp (List.all_eq_true.mp hT (a,b) hp) c hcc
  simp only [hca,hcb,or_self,if_false] at hx
  have hsat := join_sat (join_sat (join_sat (join_sat (join_sat (join_sat
    hbase ha) hb) (pair_sat hab)) hc) (pair_sat hac)) (pair_sat hbc)
  exact bad_sound hsat hx

#print axioms fastBad_sound
#print axioms join_sat
#print axioms pair_mem
#print axioms no_three_double
end Tyler650.Mixed12
