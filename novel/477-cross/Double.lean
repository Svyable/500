import DoubleTarget
import PivotProof
namespace Cross
open Clock Pivot
theorem graft {q es x d h c} (g : History c q es) (le : x ≤ q)
    (d0 : d = x ∨ d = q-x) (half : h/2 = d) :
    ∃ m v, Graft q es x d h v ∧ History m (q+(h+1)) v := by
  by_cases a : h = 2*x ∨ h = 2*(q-x)+1
  · obtain ⟨r,t⟩ := Pivot.attach _ _ _ _ _ g le a
    exact ⟨_,_,⟨half,false,r,rfl⟩,t⟩
  · obtain ⟨r,t⟩ := Pivot.attach _ _ _ (q-x) h (History.reflect g) (by omega) (by omega)
    exact ⟨_,_,⟨half,true,r,rfl⟩,t⟩

theorem doubling : Double := by
  intro c q es r h b g a s
  have init : History c (q+1) ((0,q+1)::es) :=
    History.step g (List.Perm.refl _) (Nat.zero_le _) (Nat.le_refl _) rfl (List.Perm.refl _)
  have w := walkable init r
  have u := form (q+1) r (q+1) (Nat.le_refl _)
  obtain ⟨m,v,t,hv⟩ := graft (x := rank (q+1) r (q+1)) w (by split at u <;> omega)
    (by split at u <;> omega) a
  obtain ⟨j,out,f,ho⟩ := graft (x := q+1+r+1) hv (by omega) (by omega) s
  exact ⟨m,v,j,out,t,hv,f,ho,Pivot.spectrum _ _ _ ho⟩
end Cross
#print axioms Cross.doubling
