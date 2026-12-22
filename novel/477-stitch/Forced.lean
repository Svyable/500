import Collision
namespace Stitch
open List

private theorem interior {b s : Nat} (pos : 0<b) (l : 4*width b-1≤s) (r : s≤16*width b+1) :
    ∃ i j, (i,j) ∈ (flat b 9).edges ∧ width b≤i ∧ width b≤j ∧
      i<9*width b ∧ j<9*width b ∧ i+j=s := by
  have d : 3≤width b := by unfold width;omega
  by_cases h : s%2=0
  · have t : s/2 < size b 9 := by unfold size;omega
    exact ⟨_,_,diag t,by omega⟩
  have a : s/2-b<width b*9 := by unfold width at *;omega
  refine ⟨_,_,stride a,?_⟩
  unfold width at *
  omega

theorem forced : Forced := by
  intro b f pos g
  let d := width b
  let m := size b 9
  let c := f (2*m)
  have sz : m=d*10 := rfl
  have big : 3≤d := by unfold d width;omega
  have cap : c≤2*m := by
    have h := g.2.1.mem_iff.mp (mem_map.mpr ⟨2*m,mem_range.mpr (Nat.lt_succ_self _),rfl⟩)
    exact Nat.le_of_lt_succ (mem_range.mp h)
  apply Classical.byContradiction
  intro bad
  have none : edits m f=[] := length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos bad)
  have exclude : ¬(d ≤ c ∧ c+d ≤ m ∨ m+d ≤ c ∧ c+d ≤ 2*m) := by
    intro p
    have h : b≤(edits m f).length := far _ _ _ _ g p
    rw [none] at h
    exact Nat.not_le_of_lt pos h
  have lo (i) (l : i<m) : f i=liftRank c i := low l (by simp [none])
  have hi (i) (l : i<m) : f (m+i)=liftRank c (2*m-1-i) := high l (by simp [none])
  let w := gap (f (d*5)) c
  let s := if c<d ∨ 2*m<c+d then 2*m-1-w else 2*m-w
  have desc :
      (c<d ∧ w=d*5+1-c ∧ s=2*m-1-w) ∨
      (2*m<c+d ∧ w=c-d*5 ∧ s=2*m-1-w) ∨
      (m<c+d ∧ c<m+d ∧ w=c-d*5 ∧ s=2*m-w) := by
    unfold s w gap
    rw [lo _ (by omega)]
    unfold liftRank
    (repeat' split) <;> omega
  obtain ⟨i,j,e,a,t,r,u,eq⟩ := interior (b:=b) (s:=s) pos
    (by change 4*d-1≤s;omega) (by change s≤16*d+1;omega)
  change d≤i at a
  change d≤j at t
  change i<9*d at r
  change j<9*d at u
  have hit : weight f (i,m+j)=w := by
    change gap (f i) (f (m+j))=w
    rw [lo _ (by omega),hi _ (by omega)]
    unfold gap liftRank
    (repeat' split) <;> omega
  have nd := nodup_cons.mp (g.2.2.symm.nodup (nodup_range' _))
  apply nd.1
  have mem := old (x:=d*5) e
  rcases mem_cons.mp mem with h|h
  · have v : m+j=2*m := (Prod.mk.inj h).2
    omega
  exact mem_map.mpr ⟨_,h,hit⟩
end Stitch
