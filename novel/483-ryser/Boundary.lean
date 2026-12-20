import Overlap

namespace Ryser.Exchange

/-- Sharpness test only. Off the two prescribed orders every entry is 7.
    This array is deliberately outside the Latin hypothesis. -/
def seed9 (i : Fin 9) := (#v[1,2,0,4,5,6,3,7,8] : Vector (Fin 9) 9).get i
def sparse9 : Square 9 := fun i j =>
  if i = j then i else if j = seed9 i then
    (#v[7,3,5,0,1,2,4,7,8] : Vector (Fin 9) 9).get i else 7

private abbrev Row := Vector (Fin 9) 9
private def pool : List Row := [
  #v[1,2,0,4,5,6,3,7,8],
  #v[2,1,0,4,5,6,3,7,8],
  #v[0,2,1,4,5,6,3,7,8],
  #v[4,2,0,1,5,6,3,7,8],
  #v[5,2,0,4,1,6,3,7,8],
  #v[6,2,0,4,5,1,3,7,8],
  #v[3,2,0,4,5,6,1,7,8],
  #v[7,2,0,4,5,6,3,1,8],
  #v[8,2,0,4,5,6,3,7,1],
  #v[1,7,0,4,5,6,3,2,8],
  #v[1,2,7,4,5,6,3,0,8],
  #v[1,2,0,7,5,6,3,4,8],
  #v[1,2,0,4,7,6,3,5,8],
  #v[1,2,0,4,5,3,6,7,8],
  #v[1,2,0,4,5,7,3,6,8],
  #v[1,2,0,4,5,6,7,3,8],
  #v[1,2,0,4,5,6,3,8,7],
  #v[5,1,0,4,2,6,3,7,8],
  #v[7,1,0,4,5,6,3,2,8],
  #v[2,7,0,4,5,6,3,1,8],
  #v[2,1,0,4,7,6,3,5,8],
  #v[7,2,1,4,5,6,3,0,8],
  #v[0,2,4,1,5,6,3,7,8],
  #v[0,2,7,4,5,6,3,1,8],
  #v[0,2,1,7,5,6,3,4,8],
  #v[7,2,0,1,5,6,3,4,8],
  #v[4,2,0,7,5,6,3,1,8],
  #v[7,2,0,4,1,6,3,5,8],
  #v[5,2,0,4,7,6,3,1,8],
  #v[3,2,0,4,5,1,6,7,8],
  #v[7,2,0,4,5,1,3,6,8],
  #v[6,2,0,4,5,7,3,1,8],
  #v[7,2,0,4,5,6,1,3,8],
  #v[3,2,0,4,5,6,7,1,8],
  #v[8,2,0,4,5,6,3,1,7],
  #v[7,2,0,4,5,3,6,1,8],
  #v[7,2,0,4,5,6,3,8,1],
  #v[1,2,0,4,5,7,6,3,8],
  #v[7,1,0,4,2,6,3,5,8],
  #v[5,1,0,4,7,6,3,2,8],
  #v[0,2,7,1,5,6,3,4,8],
  #v[0,2,4,7,5,6,3,1,8],
  #v[7,2,0,4,5,1,6,3,8],
  #v[3,2,0,4,5,7,6,1,8]]

private def sealedRow (v : Row) : Bool :=
  let rows := List.finRange 9
  (holes sparse9 v.get).length != 0 && rows.all fun i => rows.all fun j =>
    let r := swap v.get i j
    decide (2 < (holes sparse9 r).length) || pool.any fun w => rows.all fun k => r k == w.get k

private theorem row0 : sealedRow #v[1,2,0,4,5,6,3,7,8] = true := by decide +kernel
private theorem row1 : sealedRow #v[2,1,0,4,5,6,3,7,8] = true := by decide +kernel
private theorem row2 : sealedRow #v[0,2,1,4,5,6,3,7,8] = true := by decide +kernel
private theorem row3 : sealedRow #v[4,2,0,1,5,6,3,7,8] = true := by decide +kernel
private theorem row4 : sealedRow #v[5,2,0,4,1,6,3,7,8] = true := by decide +kernel
private theorem row5 : sealedRow #v[6,2,0,4,5,1,3,7,8] = true := by decide +kernel
private theorem row6 : sealedRow #v[3,2,0,4,5,6,1,7,8] = true := by decide +kernel
private theorem row7 : sealedRow #v[7,2,0,4,5,6,3,1,8] = true := by decide +kernel
private theorem row8 : sealedRow #v[8,2,0,4,5,6,3,7,1] = true := by decide +kernel
private theorem row9 : sealedRow #v[1,7,0,4,5,6,3,2,8] = true := by decide +kernel
private theorem row10 : sealedRow #v[1,2,7,4,5,6,3,0,8] = true := by decide +kernel
private theorem row11 : sealedRow #v[1,2,0,7,5,6,3,4,8] = true := by decide +kernel
private theorem row12 : sealedRow #v[1,2,0,4,7,6,3,5,8] = true := by decide +kernel
private theorem row13 : sealedRow #v[1,2,0,4,5,3,6,7,8] = true := by decide +kernel
private theorem row14 : sealedRow #v[1,2,0,4,5,7,3,6,8] = true := by decide +kernel
private theorem row15 : sealedRow #v[1,2,0,4,5,6,7,3,8] = true := by decide +kernel
private theorem row16 : sealedRow #v[1,2,0,4,5,6,3,8,7] = true := by decide +kernel
private theorem row17 : sealedRow #v[5,1,0,4,2,6,3,7,8] = true := by decide +kernel
private theorem row18 : sealedRow #v[7,1,0,4,5,6,3,2,8] = true := by decide +kernel
private theorem row19 : sealedRow #v[2,7,0,4,5,6,3,1,8] = true := by decide +kernel
private theorem row20 : sealedRow #v[2,1,0,4,7,6,3,5,8] = true := by decide +kernel
private theorem row21 : sealedRow #v[7,2,1,4,5,6,3,0,8] = true := by decide +kernel
private theorem row22 : sealedRow #v[0,2,4,1,5,6,3,7,8] = true := by decide +kernel
private theorem row23 : sealedRow #v[0,2,7,4,5,6,3,1,8] = true := by decide +kernel
private theorem row24 : sealedRow #v[0,2,1,7,5,6,3,4,8] = true := by decide +kernel
private theorem row25 : sealedRow #v[7,2,0,1,5,6,3,4,8] = true := by decide +kernel
private theorem row26 : sealedRow #v[4,2,0,7,5,6,3,1,8] = true := by decide +kernel
private theorem row27 : sealedRow #v[7,2,0,4,1,6,3,5,8] = true := by decide +kernel
private theorem row28 : sealedRow #v[5,2,0,4,7,6,3,1,8] = true := by decide +kernel
private theorem row29 : sealedRow #v[3,2,0,4,5,1,6,7,8] = true := by decide +kernel
private theorem row30 : sealedRow #v[7,2,0,4,5,1,3,6,8] = true := by decide +kernel
private theorem row31 : sealedRow #v[6,2,0,4,5,7,3,1,8] = true := by decide +kernel
private theorem row32 : sealedRow #v[7,2,0,4,5,6,1,3,8] = true := by decide +kernel
private theorem row33 : sealedRow #v[3,2,0,4,5,6,7,1,8] = true := by decide +kernel
private theorem row34 : sealedRow #v[8,2,0,4,5,6,3,1,7] = true := by decide +kernel
private theorem row35 : sealedRow #v[7,2,0,4,5,3,6,1,8] = true := by decide +kernel
private theorem row36 : sealedRow #v[7,2,0,4,5,6,3,8,1] = true := by decide +kernel
private theorem row37 : sealedRow #v[1,2,0,4,5,7,6,3,8] = true := by decide +kernel
private theorem row38 : sealedRow #v[7,1,0,4,2,6,3,5,8] = true := by decide +kernel
private theorem row39 : sealedRow #v[5,1,0,4,7,6,3,2,8] = true := by decide +kernel
private theorem row40 : sealedRow #v[0,2,7,1,5,6,3,4,8] = true := by decide +kernel
private theorem row41 : sealedRow #v[0,2,4,7,5,6,3,1,8] = true := by decide +kernel
private theorem row42 : sealedRow #v[7,2,0,4,5,1,6,3,8] = true := by decide +kernel
private theorem row43 : sealedRow #v[3,2,0,4,5,7,6,1,8] = true := by decide +kernel

private theorem checked : ∀ v ∈ pool, sealedRow v = true := by
  simp only [pool,List.forall_mem_cons]
  exact ⟨row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11,row12,row13,row14,row15,row16,row17,row18,row19,row20,row21,row22,row23,row24,row25,row26,row27,row28,row29,row30,row31,row32,row33,row34,row35,row36,row37,row38,row39,row40,row41,row42,row43,by simp⟩

private theorem closed_pool (v : Row) (hv : v ∈ pool) :
    (holes sparse9 v.get).length ≠ 0 ∧ ∀ i j : Fin 9,
      (holes sparse9 (swap v.get i j)).length ≤ 2 →
        ∃ w ∈ pool, ∀ k, swap v.get i j k = w.get k := by
  have h := checked v hv
  simp [sealedRow,List.all_eq_true,List.any_eq_true] at h
  refine ⟨by simpa using h.1,?_⟩
  intro i j cap
  exact (h.2 i j).resolve_left (Nat.not_lt_of_le cap)

private theorem no_exit {q : Order 9} {m : Nat} (h : Repair sparse9 q m)
    (inside : ∃ v ∈ pool, q = v.get) : False := by
  induction h with
  | done tr =>
    obtain ⟨v,hv,rfl⟩ := inside
    exact (closed_pool v hv).1 (clear tr)
  | step _ _ i j _ tail ih =>
    obtain ⟨v,hv,rfl⟩ := inside
    have cap : (holes sparse9 (swap v.get i j)).length ≤ 2 := by
      cases tail with
      | done tr => rw [clear tr]; decide
      | step _ c _ _ _ _ => exact c
    obtain ⟨w,hw,e⟩ := (closed_pool v hv).2 i j cap
    exact ih ⟨w,hw,funext e⟩

theorem sparse_failure : ¬ Latin sparse9 ∧ Valid seed9 ∧ Transversal sparse9 (cols id) ∧
    (holes sparse9 seed9).length = 1 ∧ (diff seed9 id).length = 7 ∧
    ∀ m, ¬ Repair sparse9 seed9 m := by
  refine ⟨by unfold Latin; decide +kernel,by unfold Valid; decide +kernel,
    by unfold Transversal; decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro m h
  exact no_exit h ⟨#v[1,2,0,4,5,6,3,7,8],List.mem_cons_self,rfl⟩
end Ryser.Exchange

namespace Ryser.Exchange
/-- Minimality for arrays with a supplied transversal, without Latin laws. -/
theorem through_seven {n : Nat} {L : Square n} {p t : Order n}
    (small : n ≤ 7) (v : Valid p) (tr : Transversal L (cols t))
    (one : (holes L p).length = 1) : Repair L p 6 := by
  by_cases near : (diff p t).length ≤ 6
  · exact Repair.extend (radius_six v tr one near) (by decide)
  have upper : (diff p t).length ≤ n :=
    Nat.le_trans (List.length_filter_le _ _) (by simp)
  have perm := Ryser.full (xs := diff p t) (ys := List.finRange n)
    ((List.nodup_finRange _).filter _) (fun _ _ => List.mem_finRange _) (by simp; omega)
  obtain ⟨x,y,xy,eq⟩ : ∃ x y, x ≠ y ∧ sym L p x = sym L p y := by
    apply Classical.byContradiction
    intro no
    have nd : (diag L p).Nodup := by
      apply List.Pairwise.map _ _ (List.nodup_finRange n)
      exact fun i k ne e => no ⟨i,k,ne,e⟩
    have pm := Ryser.full nd (ys := List.finRange n)
      (fun _ _ => List.mem_finRange _) (by simp [diag])
    have zero := clear (diag_perm.mpr ⟨v,pm⟩)
    omega
  exact internal_seven v tr one (by omega) (perm.symm.subset (List.mem_finRange x))
    (perm.symm.subset (List.mem_finRange y)) xy eq
end Ryser.Exchange
