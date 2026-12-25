import TwentyThreeMaskLedger

namespace Erdos600
namespace TwentyThreeMaskTransport
open Classical Seventeen TwentyThree TwentyThreeMasks TwentyThreeCycle TwentyThreeFinite
open TwentyThreeRoster
noncomputable section
variable {V : Type} {G : V→V→Prop} {L : List V}

/-- The four canonical within-neighborhood adjacency matrices, row masks
ordered X then S. The finite relation is checked below, not presumed. -/
def coreNeighbors : List (List Nat) :=
  [[3840,3648,3264,2496,960,1920,30,60,57,51,39,15],[3840,3648,3264,3456,960,960,54,60,57,51,15,15],[3840,3648,3712,2496,960,1472,58,60,57,23,39,15],[3840,3840,3264,3264,960,960,60,60,51,51,15,15]]

/-- Numeric core entries are derived from the missing row patterns. -/
theorem core_neighbor_table : ∀ k : Fin 4, ∀ i j : Fin 12,
    bit ((((coreNeighbors[k.val]?).getD [])[i.val]?).getD 0) j.val =
      (if i.val<6 ∧ j.val<6 then 0
      else if i.val≥6 ∧ j.val≥6 then 0
      else if i.val<6 then 1-bit ((((canonical[k.val]?).getD [])[i.val]?).getD 0) (j.val-6)
      else 1-bit ((((canonical[k.val]?).getD [])[j.val]?).getD 0) (i.val-6)) := by decide

private theorem degree_zero_absent {A : List V} {x y : V}
    (h : deg G A x=0) (hy : y∈A) : ¬G x y := by
  intro e
  have no := List.countP_eq_zero.mp
    (show A.countP (fun z=>decide (G x z))=0 from h)
  simpa [e] using no y hy

/-- Each side of the actual normalized core is independent. -/
theorem actual_core_independence (f : Roster G L) (len : L.length=23) (nd : L.Nodup)
    (sym : ∀ {x y},G x y→G y x) (old : ∀ x y,G x y→Book G 4 x y) :
    (∀ x∈f.X, ∀ y∈f.X, ¬G x y) ∧
    (∀ x∈f.S, ∀ y∈f.S, ¬G x y) := by
  have h := high_six_neighborhood (G := G) len nd sym old f.high_saturation f.v
    f.center_degree f.center_six
  constructor
  · intro x hx y hy
    exact degree_zero_absent
      (h.2.2.1 x (f.x_perm.mem_iff.mpr hx)).1 (f.x_perm.mem_iff.mpr hy)
  · intro x hx y hy
    exact degree_zero_absent
      (h.2.2.2 x (f.s_perm.mem_iff.mp hx)).2 (f.s_perm.mem_iff.mp hy)

def coreVertex (f : Roster G L) (i : Fin 12) : V :=
  f.N.get ⟨i.val,by rw [f.n_len];exact i.isLt⟩

theorem coreVertex_x (f : Roster G L) (i : Fin 12) (hi : i.val<6) :
    coreVertex f i=f.X.get ⟨i.val,by rw [f.nx];exact hi⟩ := by
  unfold coreVertex Roster.N
  simp [List.getElem_append_left,f.nx,hi]

theorem coreVertex_s (f : Roster G L) (i : Fin 12) (hi : 6≤i.val) :
    coreVertex f i=f.S.get ⟨i.val-6,by rw [f.ns];have := i.isLt;omega⟩ := by
  unfold coreVertex Roster.N
  simp [List.getElem_append_right,f.nx,hi]

/-- The actual cross incidence is exactly the canonical row bit. -/
theorem canonical_cross_bit (f : Roster G L) (i j : Fin 6) :
    bit ((((canonical[f.k.val]?).getD [])[i.val]?).getD 0) j.val =
      boolNum (decide (¬G (f.X.get ⟨i.val,by rw [f.nx];exact i.isLt⟩)
        (f.S.get ⟨j.val,by rw [f.ns];exact j.isLt⟩))) := by
  have h := congrArg (fun l : List Nat=>l[i.val]?.getD 0) f.canonical_rows
  simp [List.getElem?_map,List.getElem?_eq_getElem,f.nx,i.isLt] at h
  rw [←h]
  have a := missing_bit G f.S (f.X.get ⟨i.val,by rw [f.nx];exact i.isLt⟩)
    f.ns j.val j.isLt
  simpa [boolNum] using a

/-- Genuine normalized core adjacency equals the finite twelve-bit table. -/
theorem core_adj_bit (f : Roster G L) (len : L.length=23) (nd : L.Nodup)
    (sym : ∀ {x y},G x y→G y x) (old : ∀ x y,G x y→Book G 4 x y)
    (i j : Fin 12) :
    bit ((((coreNeighbors[f.k.val]?).getD [])[i.val]?).getD 0) j.val =
      boolNum (decide (G (coreVertex f i) (coreVertex f j))) := by
  have ind := actual_core_independence f len nd sym old
  have table := core_neighbor_table f.k i j
  by_cases hi : i.val<6
  · by_cases hj : j.val<6
    · rw [table,if_pos ⟨hi,hj⟩,coreVertex_x f i hi,coreVertex_x f j hj]
      have h := ind.1 _ (List.get_mem _) _ (List.get_mem _)
      simp [boolNum,h]
    have hj' : 6≤j.val := by omega
    have hi' : ¬6≤i.val := by omega
    rw [table,if_neg (fun h=>hj h.2),if_neg (fun h=>hi' h.1),if_pos hi,
      coreVertex_x f i hi,coreVertex_s f j hj']
    have q := canonical_cross_bit f ⟨i.val,hi⟩ ⟨j.val-6,by have := j.isLt;omega⟩
    rw [q]
    by_cases e : G (f.X.get ⟨i.val,by rw [f.nx];exact hi⟩)
        (f.S.get ⟨j.val-6,by rw [f.ns];have := j.isLt;omega⟩) <;> simp [boolNum,e]
  have hi' : 6≤i.val := by omega
  by_cases hj : j.val<6
  · have hj' : ¬6≤j.val := by omega
    rw [table,if_neg (fun h=>hi h.1),if_neg (fun h=>hj' h.2),if_neg hi,
      coreVertex_s f i hi',coreVertex_x f j hj]
    have q := canonical_cross_bit f ⟨j.val,hj⟩ ⟨i.val-6,by have := i.isLt;omega⟩
    rw [q]
    by_cases e : G (f.X.get ⟨j.val,by rw [f.nx];exact hj⟩)
        (f.S.get ⟨i.val-6,by rw [f.ns];have := i.isLt;omega⟩)
    · simp [boolNum,e,sym e]
    · have ne : ¬G (f.S.get ⟨i.val-6,by rw [f.ns];have := i.isLt;omega⟩)
          (f.X.get ⟨j.val,by rw [f.nx];exact hj⟩) := fun p=>e (sym p)
      simp [boolNum,e,ne]
  have hj' : 6≤j.val := by omega
  rw [table,if_neg (fun h=>hi h.1),if_pos ⟨hi',hj'⟩,
    coreVertex_s f i hi',coreVertex_s f j hj']
  have h := ind.2 _ (List.get_mem _) _ (List.get_mem _)
  simp [boolNum,h]

#print axioms core_neighbor_table
#print axioms actual_core_independence
#print axioms canonical_cross_bit
#print axioms core_adj_bit

end
end Erdos600.TwentyThreeMaskTransport
