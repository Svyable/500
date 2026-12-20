import Five

namespace Ryser.Exchange

/-- One covered row guarantees an overlap with every possible start. -/
def Covered (A : Square 7) (i : Fin 7) :=
  ∀ j : Fin 7, ∃ t : Order 7, t i = j ∧ Transversal A (cols t)

theorem overlap_repair {A : Square 7} {i} {t : Order 7} (h : Transversal A (cols t))
    {p : Order 7} (e : t i = p i) (v : Valid p) (one : (holes A p).length = 1) : Repair A p 5 := by
  apply radius_six v h one
  have nd : (i :: diff p t).Nodup := by
    rw [List.nodup_cons]
    exact ⟨by simp [in_diff,e], (List.nodup_finRange _).filter _⟩
  have bound := nd.length_le_of_subset (l₂ := List.finRange 7) (fun _ _ => List.mem_finRange _)
  simp at bound
  omega

theorem covered_repair {A : Square 7} {i} (cover : Covered A i)
    {p : Order 7} (v : Valid p) (one : (holes A p).length = 1) : Repair A p 5 := by
  obtain ⟨t,e,h⟩ := cover (p i)
  exact overlap_repair h e v one

private def hardTable (j i : Fin 7) : Fin 7 :=
  let table : Vector (Vector (Fin 7) 7) 7 := #v[
    #v[4,3,5,6,0,2,1], #v[6,0,4,3,1,5,2], #v[0,4,6,3,2,1,5],
    #v[4,0,6,5,3,2,1], #v[6,3,0,1,4,5,2], #v[4,0,6,3,5,1,2],
    #v[0,4,3,2,6,1,5]]
  (table.get j).get i

private def sevenTable (j i : Fin 7) : Fin 7 :=
  let table : Vector (Vector (Fin 7) 7) 7 := #v[
    #v[0,3,2,6,1,4,5], #v[1,0,5,4,2,3,6], #v[2,0,1,5,6,3,4],
    #v[3,4,1,5,2,6,0], #v[4,1,3,6,2,5,0], #v[5,2,0,6,1,4,3],
    #v[6,0,1,5,3,2,4]]
  (table.get j).get i

theorem hard_cover : Covered hard 4 := by
  have h : ∀ j, hardTable j 4 = j ∧ Transversal hard (cols (hardTable j)) := by
    unfold Transversal
    decide +kernel
  exact fun j => ⟨_,h j⟩

theorem seven_cover : Covered seven 0 := by
  have h : ∀ j, sevenTable j 0 = j ∧ Transversal seven (cols (sevenTable j)) := by
    unfold Transversal
    decide +kernel
  exact fun j => ⟨_,h j⟩

theorem hard_repair {p : Order 7} (v : Valid p) (one : (holes hard p).length = 1) :
    Repair hard p 5 := covered_repair hard_cover v one

theorem seven_repair {p : Order 7} (v : Valid p) (one : (holes seven p).length = 1) :
    Repair seven p 5 := covered_repair seven_cover v one

end Ryser.Exchange
