import TwentyThreeMaskCoreAdj

namespace Erdos600
namespace TwentyThreeMarker
open Seventeen TwentyThree TwentyThreeMasks TwentyThreeCycle TwentyThreeRelabel
open TwentyThreeRoster TwentyThreeMaskTransport

def representative (k : Fin 4) (j : Fin 6) : Nat :=
  if k.val=1 ∧ 4≤j.val then 4 else 0

def markerPerms : List (List (List Nat)) :=
  [[[0,1,2,3,4,5],[1,0,5,4,3,2],[2,1,0,5,4,3],[3,2,1,0,5,4],[2,3,4,5,0,1],[1,2,3,4,5,0]],[[0,1,2,3,4,5],[1,0,3,2,4,5],[2,1,0,3,4,5],[1,2,3,0,4,5],[0,1,2,3,4,5],[0,1,2,3,5,4]],[[0,1,2,3,4,5],[1,0,2,3,4,5],[1,2,0,3,4,5],[3,4,5,0,1,2],[3,4,5,1,0,2],[3,4,5,1,2,0]],[[0,1,2,3,4,5],[1,0,2,3,4,5],[2,3,0,1,4,5],[2,3,1,0,4,5],[2,3,4,5,0,1],[2,3,4,5,1,0]]]

def markerPerm (k : Fin 4) (j : Fin 6) : List Nat :=
  ((markerPerms[k.val]?).getD [])[j.val]?.getD []

/-- The table pays precisely the canonical core automorphisms and
the two distinct special-column orbits of the 4+2 cycle type. -/
theorem marker_table : ∀ (k : Fin 4) (j : Fin 6),
    (markerPerm k j).mergeSort (fun a b=>decide (a≤b))=List.range 6 ∧
    (((canonical[k.val]?).getD []).map (fun m=>permuteMask m (markerPerm k j))).mergeSort
      (fun a b=>decide (a≤b))=
      ((canonical[k.val]?).getD []).mergeSort (fun a b=>decide (a≤b)) ∧
    permuteMask (2^j.val) (markerPerm k j)=2^representative k j := by decide

open Classical
noncomputable section
variable {V : Type} {G : V→V→Prop} {L : List V}

/-- An actual single marked column can always be moved to the chosen
representative, without changing any actual incidence or the canonical
matrix. This is a relabeling, not an extra degree hypothesis. -/
theorem normalize_marker (f : Roster G L) (g : V→Bool)
    (one : (f.S.map g).countP id=1) :
    ∃ (f' : Roster G L) (j : Fin 6),
      f'.v=f.v ∧ f'.k=f.k ∧ f'.R=f.R ∧ f'.T=f.T ∧
      f'.X.Perm f.X ∧ f'.S.Perm f.S ∧
      encodeBits (f'.S.map g)=2^representative f.k j := by
  obtain ⟨j,hj⟩ := singleMarker f.S f.ns g one
  let p := markerPerm f.k j
  have hp := marker_table f.k j
  have pp : List.Perm p (List.range 6) := by
    have h := List.mergeSort_perm p (fun a b=>decide (a≤b))
    have pe : p.mergeSort (fun a b=>decide (a≤b))=List.range 6 := hp.1
    rw [pe] at h
    exact h.symm
  obtain ⟨S',ps,hm⟩ := actual_columns_general f.S f.ns p pp
  have rp : List.Perm (((canonical[f.k.val]?).getD []).map (fun m=>permuteMask m p))
      ((canonical[f.k.val]?).getD []) := by
    let A := ((canonical[f.k.val]?).getD []).map (fun m=>permuteMask m p)
    let B := (canonical[f.k.val]?).getD []
    have a := List.mergeSort_perm A (fun a b=>decide (a≤b))
    have b := List.mergeSort_perm B (fun a b=>decide (a≤b))
    have eq : A.mergeSort (fun a b=>decide (a≤b))=B.mergeSort (fun a b=>decide (a≤b)) :=
      (marker_table f.k j).2.1
    rw [eq] at a
    exact a.symm.trans b
  have eq : f.X.map (missingMask G S')=
      ((canonical[f.k.val]?).getD []).map (fun m=>permuteMask m p) := by
    rw [←f.canonical_rows,List.map_map]
    apply congrArg (fun h=>f.X.map h)
    funext x
    exact hm (fun w=>decide (¬G x w))
  rw [←eq] at rp
  obtain ⟨X',px,hx⟩ := perm_map_lift (missingMask G S') rp f.X rfl
  let f' : Roster G L := {f with
      X:=X', S:=S', x_perm:=f.x_perm.trans px, s_perm:=ps.trans f.s_perm,
      nx:=by simpa [f.nx] using px.length_eq.symm,
      ns:=by simpa [f.ns] using ps.length_eq,
      canonical_rows:=hx}
  refine ⟨f',j,rfl,rfl,rfl,rfl,px.symm,ps,?_⟩
  change encodeBits (S'.map g)=_
  rw [hm,hj]
  exact (marker_table f.k j).2.2

theorem one_bit : ∀ i j : Fin 6, bit (2^i.val) j.val=if i=j then 1 else 0 := by decide

theorem marker_at (f : Roster G L) (g : V→Bool) (i : Fin 6)
    (h : encodeBits (f.S.map g)=2^i.val) (j : Fin 6) :
    g (f.S.get ⟨j.val,by rw [f.ns];exact j.isLt⟩)=decide (i=j) := by
  have b := encodeBits_getD (f.S.map g) j.val
  rw [h,one_bit i j] at b
  have q : (f.S.map g)[j.val]?.getD false=g (f.S.get ⟨j.val,by rw [f.ns];exact j.isLt⟩) := by
    simp [List.getElem?_map,List.getElem?_eq_getElem,f.ns,j.isLt]
  rw [q] at b
  have c : (if i=j then 1 else 0)=boolNum (decide (i=j)) := by
    by_cases e : i=j <;> simp [boolNum,e]
  rw [c] at b
  exact boolNum_inj _ _ b.symm

#print axioms one_bit
#print axioms marker_at
#print axioms marker_table
#print axioms normalize_marker
end
end Erdos600.TwentyThreeMarker
