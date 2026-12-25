import Mixed12PatternReplay

namespace Tyler650.Mixed12
open Finset

def goodGroup (P : Pattern) (G : List Cell) : List (Cell×Cell) :=
  (pairs G).filter fun p => decide (p.1<p.2) &&
    (occupied P).contains (cross p.1 p.2) && (occupied P).contains (cross p.2 p.1)
def goodPairs (P : Pattern) : List (Cell×Cell) := P.groups.flatMap (goodGroup P)

theorem cross_recover (a b : Cell) : cross (cross a b) (cross b a)=a := by
  have h : ∀ a b : Cell, cross (cross a b) (cross b a)=a := by decide +kernel
  exact h a b

theorem cross_ne {a b : Cell} (h : a≠b) : cross a b≠cross b a := by
  intro he
  apply h
  calc
    a = cross (cross a b) (cross b a) := (cross_recover a b).symm
    _ = cross (cross b a) (cross a b) := congrArg₂ cross he he.symm
    _ = b := cross_recover b a

theorem nonrep_smaller {P : Pattern} {a : Cell}
    (ha : a∈occupied P) (hn : a∉sumReps P) :
    ∃ b∈occupied P, b<a ∧ sumSame P a b=true := by
  by_contra! h
  apply hn
  refine List.mem_filter.mpr ⟨ha,List.all_eq_true.mpr ?_⟩
  intro b hb
  by_cases hl : b<a
  · have h' := h b hb hl
    cases he : sumSame P a b
    · simp [hl]
    · exact False.elim (h' he)
  · simp [hl]

theorem same_group {P : Pattern} {a b : Cell}
    (hne : a≠b) (h : same P a b=true) :
    ∃ G∈P.groups, a∈G ∧ b∈G := by
  unfold same at h
  simp only [hne,decide_false] at h
  obtain ⟨G,hG,hb⟩ := List.any_eq_true.mp h
  exact ⟨G,hG,by simpa using hb⟩

def sortedCross (a b : Cell) : Cell×Cell :=
  if cross a b<cross b a then (cross a b,cross b a) else (cross b a,cross a b)

theorem sortedCross_good {P : Pattern} {a b : Cell}
    (ha : a∈occupied P) (hb : b∈occupied P) (hlt : b<a)
    (he : sumSame P a b=true) : sortedCross a b∈goodPairs P := by
  have hn := cross_ne (ne_of_gt hlt)
  obtain ⟨G,hG,h1,h2⟩ := same_group hn he
  apply List.mem_flatMap.mpr
  refine ⟨G,hG,?_⟩
  unfold goodGroup sortedCross
  split
  · rename_i hlt'
    refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr
      ⟨_,h1,List.mem_map.mpr ⟨_,h2,rfl⟩⟩,?_⟩
    simp [hlt',cross_recover,ha,hb]
  · rename_i hnlt
    have hlt' : cross b a<cross a b := lt_of_le_of_ne (le_of_not_gt hnlt) hn.symm
    refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr
      ⟨_,h2,List.mem_map.mpr ⟨_,h1,rfl⟩⟩,?_⟩
    simp [hlt',cross_recover,ha,hb]

theorem sortedCross_larger {a b : Cell} (hlt : b<a) :
    max (cross (sortedCross a b).1 (sortedCross a b).2)
        (cross (sortedCross a b).2 (sortedCross a b).1)=a := by
  unfold sortedCross
  split <;> simp [cross_recover, max_eq_left hlt.le,max_eq_right hlt.le]

/-- Every non-representative single has its own crossed collision edge.
This lower bound is what permits the cheap combinatorial prefilter before
any coefficient checking. -/
theorem goodPairs_ge_five {P : Pattern}
    (h12 : (occupied P).toFinset.card=12) (h7 : (sumReps P).toFinset.card≤7) :
    5≤(goodPairs P).length := by
  classical
  let E := (occupied P).toFinset
  let Q := (sumReps P).toFinset
  let F := E\Q
  let G := (goodPairs P).toFinset
  have hQ : Q⊆E := by
    intro a ha
    exact List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp ha)).1
  have hF : 5≤F.card := by
    have hc := card_sdiff_add_card_eq_card hQ
    change F.card+Q.card=E.card at hc
    change E.card=12 at h12
    change Q.card≤7 at h7
    omega
  have chooseB (a : Cell) (ha : a∈F) :
      ∃ b∈occupied P, b<a ∧ sumSame P a b=true := by
    have h := mem_sdiff.mp ha
    exact nonrep_smaller (List.mem_toFinset.mp h.1) (fun hh => h.2 (List.mem_toFinset.mpr hh))
  let f : Cell→Cell×Cell := fun a => if ha : a∈F then sortedCross a (Classical.choose (chooseB a ha)) else (0,0)
  have hmem : ∀ a∈F, f a∈G := by
    intro a ha
    have h := Classical.choose_spec (chooseB a ha)
    have h' := mem_sdiff.mp ha
    rw [show f a=sortedCross a (Classical.choose (chooseB a ha)) by simp [f,ha]]
    exact List.mem_toFinset.mpr (sortedCross_good (List.mem_toFinset.mp h'.1) h.1 h.2.1 h.2.2)
  have hrec (a : Cell) (ha : a∈F) : max (cross (f a).1 (f a).2) (cross (f a).2 (f a).1)=a := by
    have h := Classical.choose_spec (chooseB a ha)
    rw [show f a=sortedCross a (Classical.choose (chooseB a ha)) by simp [f,ha]]
    exact sortedCross_larger h.2.1
  have hcard : F.card≤G.card := by
    apply card_le_card_of_injOn f
    · intro a ha
      exact mem_coe.mpr (hmem a (mem_coe.mp ha))
    · intro a ha b hb hh
      rw [←hrec a (mem_coe.mp ha),←hrec b (mem_coe.mp hb),hh]
  have hc : G.card≤(goodPairs P).length := List.toFinset_card_le (goodPairs P)
  omega

abbrev Holes := Fin 4 → Cell
abbrev GroupCode := Fin 4 → Fin 4
abbrev Partners := Fin 4 → Option Cell
def ranks : List (Fin 4) := List.finRange 4
def holesOf (h : Holes) : List Cell := [h 0,h 1,h 2,h 3]
def groupHoles (h : Holes) (q : GroupCode) (i : Fin 4) : List Cell :=
  (ranks.filter fun j => decide (q j=i)).map h

def makePattern (h : Holes) (q : GroupCode) (p : Partners) : Pattern :=
  ⟨holesOf h,((ranks.filter fun i => decide (q i=i)).map fun i =>
      groupHoles h q i ++ (p i).toList)⟩

def comparable (a b : Cell) : Bool :=
  decide (a=b ∨ (row a < row b ∧ col a < col b) ∨ (row b < row a ∧ col b < col a))
def groupOK (h : Holes) (q : GroupCode) : Bool :=
  ranks.all fun i => (groupHoles h q i).all fun a => (groupHoles h q i).all (comparable a)
def choices (h : Holes) (q : GroupCode) (i : Fin 4) : List (Option Cell) :=
  if q i=i then none :: ((cells.filter fun c => !(holesOf h).contains c &&
     (groupHoles h q i).all (comparable c)).map some)
  else [none]

def codes : List GroupCode :=
  [![0,0,0,0],![0,0,0,3],![0,0,2,0],![0,0,2,2],![0,0,2,3],
   ![0,1,0,0],![0,1,0,1],![0,1,0,3],![0,1,1,0],![0,1,1,1],
   ![0,1,1,3],![0,1,2,0],![0,1,2,1],![0,1,2,2]]

theorem code_mem (q : GroupCode) (h : ∀ i, q i ≤ i ∧ q (q i)=q i) (hn : q≠id) : q∈codes := by
  have H : ∀ q : GroupCode, (∀ i, q i ≤ i ∧ q (q i)=q i) → q≠id → q∈codes := by decide +kernel
  exact H q h hn

def partners (h : Holes) (q : GroupCode) : List Partners :=
  (choices h q 0).flatMap fun a => (choices h q 1).flatMap fun b =>
  (choices h q 2).flatMap fun c => (choices h q 3).map fun d => ![a,b,c,d]

def partnerOK (p : Partners) : Bool :=
  ranks.all fun i => ranks.all fun j => decide (i=j ∨ p i=none ∨ p i≠p j)
def plans (h : Holes) : List Pattern :=
  (codes.filter fun q => groupOK h q).flatMap fun q =>
    ((partners h q).filter partnerOK).map (makePattern h q)
def later (a : Cell) : List Cell := cells.filter fun b => decide (a<b)
def holeChoices (a : Cell) : List Holes :=
  (later a).flatMap fun b => (later b).flatMap fun c => (later c).map fun d => ![a,b,c,d]
def nominal (a : Cell) : List Pattern :=
  (holeChoices a).flatMap fun h => (plans h).filter fun P =>
    decide (5≤(goodPairs P).length) && decide ((sumReps P).length≤7) &&
       !(extendible P) && !(fastBad P)

theorem partners_mem (h : Holes) (q : GroupCode) (p : Partners)
    (hp : ∀ i, p i∈choices h q i) : p∈partners h q := by
  unfold partners
  refine List.mem_flatMap.mpr ⟨p 0,hp 0,List.mem_flatMap.mpr
    ⟨p 1,hp 1,List.mem_flatMap.mpr ⟨p 2,hp 2,List.mem_map.mpr ⟨p 3,hp 3,?_⟩⟩⟩⟩
  funext i
  fin_cases i <;> rfl

theorem plans_mem (h : Holes) (q : GroupCode) (p : Partners)
    (hq : ∀ i, q i ≤ i ∧ q (q i)=q i) (hqn : q≠id) (hg : groupOK h q=true)
    (hp : ∀ i, p i∈choices h q i) (hok : partnerOK p=true) :
    makePattern h q p∈plans h := by
  exact List.mem_flatMap.mpr ⟨q,List.mem_filter.mpr ⟨code_mem q hq hqn,hg⟩,
    List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨partners_mem h q p hp,hok⟩,rfl⟩⟩

theorem holeChoices_mem (h : Holes) (hh : StrictMono h) : h∈holeChoices (h 0) := by
  have h01 := hh (show (0:Fin 4)<1 by decide)
  have h12 := hh (show (1:Fin 4)<2 by decide)
  have h23 := hh (show (2:Fin 4)<3 by decide)
  refine List.mem_flatMap.mpr ⟨h 1,by simp [later,cells,h01],List.mem_flatMap.mpr
    ⟨h 2,by simp [later,cells,h12],List.mem_map.mpr ⟨h 3,by simp [later,cells,h23],?_⟩⟩⟩
  funext i
  fin_cases i <;> rfl


theorem goodGroup_small (P : Pattern) (a : Cell) (b : Option Cell) :
    (goodGroup P ([a]++b.toList)).length≤1 := by
  let L := [a]++b.toList
  have he : goodGroup P L =
      ((pairs L).filter (fun p => decide (p.1<p.2))).filter
        (fun p => (occupied P).contains (cross p.1 p.2) && (occupied P).contains (cross p.2 p.1)) := by
    simp [goodGroup,List.filter_filter,Bool.and_assoc,Bool.and_left_comm,Bool.and_comm]
  rw [show [a]++b.toList=L from rfl,he]
  apply le_trans (List.length_filter_le _ _)
  cases b with
  | none => simp [L,pairs]
  | some b =>
    rcases lt_trichotomy a b with h|h|h
    · have hn : ¬b<a := not_lt_of_ge h.le
      simp [L,pairs,List.filter_cons,h,hn]
    · subst b
      simp [L,pairs]
    · have hn : ¬a<b := not_lt_of_ge h.le
      simp [L,pairs,List.filter_cons,h,hn]

theorem goodCount_nonid (h : Holes) (q : GroupCode) (p : Partners)
    (h5 : 5≤(goodPairs (makePattern h q p)).length) : q≠id := by
  intro he
  subst q
  have h0 := goodGroup_small (makePattern h id p) (h 0) (p 0)
  have h1 := goodGroup_small (makePattern h id p) (h 1) (p 1)
  have h2 := goodGroup_small (makePattern h id p) (h 2) (p 2)
  have h3 := goodGroup_small (makePattern h id p) (h 3) (p 3)
  have hg : (makePattern h id p).groups =
      [[h 0]++(p 0).toList,[h 1]++(p 1).toList,[h 2]++(p 2).toList,[h 3]++(p 3).toList] := by rfl
  simp only [goodPairs,hg,List.flatMap_cons,List.flatMap_nil,List.length_append,List.length_nil] at h5
  omega

theorem nominal_mem (h : Holes) (q : GroupCode) (p : Partners)
    (hh : StrictMono h) (hq : ∀ i, q i ≤ i ∧ q (q i)=q i) (hg : groupOK h q=true)
    (hp : ∀ i, p i∈choices h q i) (hok : partnerOK p=true)
    (h5 : 5≤(goodPairs (makePattern h q p)).length)
    (h7 : (sumReps (makePattern h q p)).length≤7)
    (he : extendible (makePattern h q p)=false)
    (hn : fastBad (makePattern h q p)=false) :
    makePattern h q p∈nominal (h 0) := by
  refine List.mem_flatMap.mpr ⟨h,holeChoices_mem h hh,List.mem_filter.mpr
    ⟨plans_mem h q p hq (goodCount_nonid h q p h5) hg hp hok,?_⟩⟩
  simp [h5,h7,he,hn]

#print axioms goodPairs_ge_five
#print axioms code_mem
#print axioms nominal_mem
end Tyler650.Mixed12
