import Rows
namespace Stitch
open List

private theorem unique {es : Edges} {f : Nat → Nat} (nd : (es.map (weight f)).Nodup)
    {x y} (p : x ∈ es) (r : y ∈ es) (eq : weight f x=weight f y) : x=y := by
  induction es with
  | nil => simp at p
  | cons e l ih =>
    obtain ⟨ne,d⟩ := nodup_cons.mp nd
    rcases mem_cons.mp p with rfl|px <;> rcases mem_cons.mp r with rfl|r
    · rfl
    · exact False.elim (ne (mem_map.mpr ⟨_,r,eq.symm⟩))
    · exact False.elim (ne (mem_map.mpr ⟨_,px,eq⟩))
    · exact ih d px r

theorem old {b q i j x} (p : (i,j) ∈ (flat b q).edges) :
    (i,size b q+j) ∈ added b q x := by
  have z : 0<size b q := Nat.mul_pos (by unfold width;omega) (by omega)
  apply mem_cons_of_mem
  exact mem_map.mpr ⟨_,p,by dsimp [flat];rw [Nat.sub_add_cancel z]⟩

theorem low {m f i} (v : i<m) (h : i ∉ edits m f) :
    f i = liftRank (f (2*m)) i := by
  apply Classical.byContradiction
  intro bad
  exact h (mem_filter.mpr ⟨mem_range.mpr (by omega),by simp [v,bad]⟩)

theorem high {m f i} (v : i<m) (h : m+i ∉ edits m f) :
    f (m+i) = liftRank (f (2*m)) (2*m-1-i) := by
  apply Classical.byContradiction
  intro bad
  exact h (mem_filter.mpr ⟨mem_range.mpr (by omega),by simp [bad,show ¬m+i<m by omega]⟩)

private theorem charge {b q x f} (g : Grace (2*size b q) (added b q x) f)
    (i j : Nat) (a : i<width b*q) (r : j<size b q)
    (cond :
      let m := size b q
      let c := f (2*m)
      let d := width b
      (j=i+b ∧ i<c ∧ c≤j ∧ c≤m) ∨
      (j=i+b+1 ∧ m≤c ∧ 2*m≤i+d+c ∧ j+c<2*m)) :
    let m := size b q
    let s := edits m f
    i ∈ s ∨ m+(i+width b) ∈ s ∨ j ∈ s ∨ m+j ∈ s := by
  let m := size b q
  have z : m=width b*q+width b := Nat.mul_succ _ _
  apply Classical.byContradiction
  intro no
  have p := low (m:=m) (f:=f) (i:=i) (by omega) (fun l => no (.inl l))
  have t := high (m:=m) (f:=f) (i:=i+width b) (by omega) (fun l => no (.inr (.inl l)))
  have u := low (f:=f) r (fun l => no (.inr (.inr (.inl l))))
  have v := high (f:=f) r (fun l => no (.inr (.inr (.inr l))))
  have nd := g.2.2.symm.nodup (nodup_range' _)
  have bad := unique nd (old (stride a)) (old (diag r)) (by
    change gap (f i) (f (m+(i+width b))) = gap (f j) (f (m+j))
    rw [p,t,u,v]
    dsimp only [m,width,liftRank,gap] at *
    (repeat' split) <;> omega)
  simp only [Prod.mk.injEq] at bad
  unfold width at bad;omega

private theorem count {b m a z : Nat} {s : List Nat}
    (sep : b≤z ∧ z≤b+1)
    (hits : ∀ t, t<b → a+t+width b < m ∧ (a+t ∈ s ∨ m+(a+t+width b) ∈ s ∨
      a+t+z ∈ s ∨ m+(a+t+z) ∈ s)) : b ≤ s.length := by
  let P := fun t u => u=a+t ∨ u=m+(a+t+width b) ∨ u=a+t+z ∨ u=m+(a+t+z)
  have witness (t : Nat) : ∃ u, t<b → u ∈ s ∧ P t u := by
    by_cases h : t<b
    · rcases (hits t h).2 with p|p|p|p
      · exact ⟨_,fun _ => ⟨p,.inl rfl⟩⟩
      · exact ⟨_,fun _ => ⟨p,.inr (.inl rfl)⟩⟩
      · exact ⟨_,fun _ => ⟨p,.inr (.inr (.inl rfl))⟩⟩
      · exact ⟨_,fun _ => ⟨p,.inr (.inr (.inr rfl))⟩⟩
    exact ⟨0,fun v => False.elim (h v)⟩
  let pick := fun t => Classical.choose (witness t)
  have ok (t) (h : t<b) : pick t ∈ s ∧ P t (pick t) := Classical.choose_spec (witness t) h
  have d : ((range b).map pick).Nodup := by
    apply pairwise_map.mpr
    apply Pairwise.imp_of_mem _ nodup_range
    intro i j l r ne eq
    have x := mem_range.mp l
    have y := mem_range.mp r
    have p := (ok i x).2
    have q := (ok j y).2
    have u := (hits i x).1
    have v := (hits j y).1
    unfold P width at p q
    unfold width at u v
    omega
  have sub : (range b).map pick ⊆ s := by
    intro j l
    obtain ⟨t,h,rfl⟩ := mem_map.mp l
    exact (ok t (mem_range.mp h)).1
  simpa using d.length_le_of_subset sub

theorem far : Far := by
  intro b q x f g m c d cond
  have z : m=d*q+d := Nat.mul_succ _ _
  unfold d width at z
  rcases cond with l|l
  · apply count (m:=m) (a:=c-b) (z:=b) (by omega)
    intro t h
    unfold d width at l
    have a : c-b+t<width b*q := by unfold width;omega
    refine ⟨by unfold width;omega,charge g _ _ a (by change c-b+t+b<m;omega) ?_⟩
    exact .inl (by change c-b+t+b=c-b+t+b ∧ c-b+t<c ∧ c≤c-b+t+b ∧ c≤m;omega)
  · apply count (m:=m) (a:=2*m-c-d) (z:=b+1) (by omega)
    intro t h
    have a : 2*m-c-d+t<width b*q := by unfold d width at *;omega
    have r : 2*m-c-d+t+(b+1)<m := by unfold d width at *;omega
    refine ⟨by unfold d width at *;omega,charge g _ _ a r ?_⟩
    right
    change _ ∧ m≤c ∧ 2*m≤2*m-c-d+t+width b+c ∧ 2*m-c-d+t+(b+1)+c<2*m
    unfold d width at *;omega
end Stitch
