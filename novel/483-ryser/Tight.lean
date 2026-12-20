import Shared
namespace Ryser.Exchange

def before7 (i : Fin 7) := (#v[0,1,5,6,3,4,2] : Vector (Fin 7) 7).get i
def after7 (i : Fin 7) := (#v[1,6,5,0,3,4,2] : Vector (Fin 7) 7).get i

private theorem two_left {n : Nat} {L : Square n} {p t : Order n}
    (path : Route L t p 1) : (diff p t).length ≤ 2 := by
  cases path with
  | stop => rw [List.eq_nil_iff_forall_not_mem.mpr (show ∀ i, i ∉ diff p p by simp [in_diff])]; simp
  | @step p _ _ _ i j ne tail =>
    cases tail with
    | stop =>
      have nd : (diff p (swap p i j)).Nodup := (List.nodup_finRange _).filter _
      apply nd.length_le_of_subset (l₂ := [i,j])
      intro z dz
      by_cases zi : z = i
      · simp [zi]
      by_cases zj : z = j
      · simp [zj]
      exact False.elim (in_diff.mp dz (by simp [swap,zi,zj]))

private theorem splitRoute {n m : Nat} {L : Square n} {p t : Order n}
    (path : Route L t p (m+1)) :
    (holes L p).length ≤ 2 ∧ (p = t ∨ ∃ i j, i ≠ j ∧ Route L t (swap p i j) m) := by
  cases path with
  | stop _ cap => exact ⟨cap,.inl rfl⟩
  | step _ cap i j ne tail => exact ⟨cap,.inr ⟨i,j,ne,tail⟩⟩

private theorem blocked7 : ∀ i j : Fin 7, i ≠ j →
    (holes hard (swap before7 i j)).length ≤ 2 →
    4 ≤ (diff (swap before7 i j) after7).length ∧
    ∀ k l : Fin 7, 3 ≤ (diff (swap (swap before7 i j) k l) after7).length := by
  decide +kernel

theorem tight_rotation :
    Latin hard ∧ Valid before7 ∧ Valid after7 ∧ Cycle3 before7 after7 0 1 3 ∧
    holes hard before7 = [5] ∧ holes hard after7 = [5] ∧
    (diff before7 after7).length = 3 ∧
    (∀ i j, i ≠ j → (holes hard (swap before7 i j)).length ≤ 2 →
      4 ≤ (diff (swap before7 i j) after7).length) ∧
    Route hard after7 before7 4 ∧ ¬ Route hard after7 before7 3 := by
  have lat : Latin hard := by unfold Latin; decide +kernel
  have v : Valid before7 := by unfold Valid; decide +kernel
  have vt : Valid after7 := by unfold Valid; decide +kernel
  have cyc : Cycle3 before7 after7 0 1 3 := by constructor <;> decide +kernel
  refine ⟨lat,v,vt,cyc,by decide +kernel,by decide +kernel,by decide +kernel,
    fun i j ne ok => (blocked7 i j ne ok).1,rotation lat v vt cyc (by decide +kernel)
      (by decide +kernel) (by decide),?_⟩
  intro path
  rcases (splitRoute path).2 with eq | ⟨i,j,ne,tail⟩
  · exact (show before7 0 ≠ after7 0 by decide +kernel) (congrFun eq 0)
  obtain ⟨cap,next⟩ := splitRoute tail
  obtain ⟨lb,more⟩ := blocked7 i j ne cap
  rcases next with eq | ⟨k,l,_,last⟩
  · rw [eq] at lb
    exact (show ¬ 4 ≤ (diff after7 after7).length by decide +kernel) lb
  have := more k l
  have := two_left last
  omega
end Ryser.Exchange
