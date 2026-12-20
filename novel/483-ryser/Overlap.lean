import Persistence
import Bridge

namespace Ryser.Exchange
variable {n : Nat} {L : Square n} {p q t : Order n} {i j k x y z : Fin n}

def Redundant (L : Square n) (p : Order n) (x y : Fin n) :=
  ∀ a, a ∈ diag L p → ∃ r, r ≠ x ∧ r ≠ y ∧ sym L p r = a

private theorem safe (fr : Redundant L p x y) (cap : (holes L p).length ≤ 2) :
    (holes L (swap p x y)).length ≤ 2 := by
  apply Nat.le_trans _ cap
  apply (hdnd L _).length_le_of_subset
  intro a h
  apply mem_holes.mpr
  intro old
  obtain ⟨r,rx,ry,eq⟩ := fr a old
  apply mem_holes.mp h
  rw [← eq]
  simpa [sym,swap,rx,ry] using present L (swap p x y) r

private theorem Redundant.rev (fr : Redundant L p x y) : Redundant L p y x := by
  intro a ha
  obtain ⟨r,rx,ry,e⟩ := fr a ha
  exact ⟨r,ry,rx,e⟩

private theorem Redundant.copy (fr : Redundant L p x y) :
    ∃ r, r ≠ x ∧ sym L p x = sym L p r := by
  obtain ⟨r,rx,_,e⟩ := fr _ (present L p x)
  exact ⟨r,rx,e.symm⟩

private theorem owner (vp : Valid p) (vt : Valid t) (d : x ∈ diff p t) :
    ∃ a, a ∈ diff p t ∧ t a = p x ∧ a ≠ x := by
  obtain ⟨a,_,e⟩ := List.mem_map.mp (vt.symm.subset (List.mem_finRange (p x)))
  have ax : a ≠ x := by rintro rfl; exact in_diff.mp d e.symm
  -- The current order is needed to rule out a repeated column.
  exact ⟨a,in_diff.mpr (fun h => ax (inj vp (h.trans e))),e,ax⟩

/-- At six disagreements a movable row with two free partners
    forces the target to exchange the partners with each other. -/
theorem forced_cross (vp : Valid p) (tr : Transversal L (cols t))
    (two : (holes L p).length = 2) (near : (diff p t).length ≤ 6)
    (block : Blocked L p t) (dx : x ∈ diff p t) (dy : y ∈ diff p t)
    (dz : z ∈ diff p t) (xy : x ≠ y) (zx : z ≠ x) (zy : z ≠ y)
    (fx : Redundant L p z x) (fy : Redundant L p z y) : t x = p y := by
  obtain ⟨s,u,hs⟩ : ∃ s u, holes L p = [s,u] := by
    revert two
    generalize holes L p = l
    match l with
    | [a,b] => exact fun _ => ⟨a,b,rfl⟩
    | [] | [_] | _::_::_::_ => simp
  have su : s ≠ u := by have h := hdnd L p; simpa [hs] using h
  obtain ⟨a,b,f⟩ := chooseFix vp tr (s := s) (by simp [hs])
  obtain ⟨c,d,g⟩ := chooseFix vp tr (s := u) (by simp [hs])
  have ac : a ≠ c := by rintro rfl; exact su (f.label.symm.trans g.label)
  have avoid {r w m v} (h : Fix L p t m r w) (free : ∃ l, l ≠ v ∧ sym L p v = sym L p l) :
      r ≠ v ∧ t r ≠ p v := by
    obtain ⟨l,ne,e⟩ := free
    have guard := singleton_barrier h (by omega) (fun ok =>
      Nat.not_le_of_gt (less h.left h.right h.src) (block r w ok))
    exact ⟨fun eq => ne (guard v l (.inl eq.symm) e),
      fun eq => ne (guard v l (.inr (inj vp (eq.symm.trans h.src.symm))) e)⟩
  obtain ⟨ax,ax'⟩ := avoid f fx.rev.copy
  obtain ⟨ay,ay'⟩ := avoid f fy.rev.copy
  obtain ⟨az,az'⟩ := avoid f fx.copy
  obtain ⟨cx,cx'⟩ := avoid g fx.rev.copy
  obtain ⟨cy,cy'⟩ := avoid g fy.rev.copy
  obtain ⟨cz,cz'⟩ := avoid g fx.copy
  have vt := (diag_perm.mp tr).1
  obtain ⟨r,dr,er,rx⟩ := owner vp vt dx
  obtain ⟨w,dw,ew,wy⟩ := owner vp vt dy
  obtain ⟨v,dv,ev,vz⟩ := owner vp vt dz
  have reject {m l} (dm : m ∈ diff p t) (dl : l ∈ diff p t)
      (fr : Redundant L p m l) : t m ≠ p l :=
    fun eq => Nat.not_le_of_gt (less dm dl eq.symm) (block m l (safe fr (by omega)))
  have zr := reject dz dx fx
  have zw := reject dz dy fy
  have xv := reject dx dz fx.rev
  have px : p x ≠ p y := fun e => xy (inj vp e)
  have pz : p z ≠ p x := fun e => zx (inj vp e)
  have py : p z ≠ p y := fun e => zy (inj vp e)
  apply Classical.byContradiction
  intro no
  have nd : [a,c,z,x,r,w,v].Nodup := by
    clear avoid reject
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,List.nodup_nil]
    repeat' constructor
    all_goals grind
  have le : 7 ≤ (diff p t).length := nd.length_le_of_subset
    (by simp [List.cons_subset,f.left,g.left,dz,dx,dr,dw,dv])
  omega

private theorem both_fixed (dx : x ∈ diff p t) (dy : y ∈ diff p t)
    (xy : x ≠ y) (a : t x = p y) (b : t y = p x) :
    (diff (swap p x y) t).length + 2 ≤ (diff p t).length := by
  have nd : (x::y::diff (swap p x y) t).Nodup := by
    have h : (diff (swap p x y) t).Nodup := (List.nodup_finRange _).filter _
    simp [in_diff,swap,xy,Ne.symm xy,a,b,h]
  apply nd.length_le_of_subset
  intro r hr
  rcases List.mem_cons.mp hr with rfl | h
  · exact dx
  rcases List.mem_cons.mp h with rfl | hm
  · exact dy
  by_cases rx : r = x
  · rwa [rx]
  by_cases ry : r = y
  · rwa [ry]
  simpa [in_diff,swap,rx,ry] using hm

private theorem repeat_cap (one : (holes L p).length = 1) (eq : sym L p x = sym L p y) :
    (holes L (swap p x y)).length ≤ 2 := by
  have sub : holes L (swap p x y) ⊆ sym L p y :: holes L p := by
    intro a ha
    rw [List.mem_cons,mem_holes]
    by_cases h : a ∈ diag L p
    · left
      obtain ⟨r,_,e⟩ := List.mem_map.mp h
      change sym L p r = a at e
      by_cases rx : r = x
      · subst r; exact e.symm.trans eq
      by_cases ry : r = y
      · subst r; exact e.symm
      apply False.elim (mem_holes.mp ha _)
      rw [← e]
      simpa [sym,swap,rx,ry] using present L (swap p x y) r
    exact .inr h
  simpa [one] using (hdnd L _).length_le_of_subset sub

theorem partners {s : Fin n} (f : Fix L p t s i j)
    (one : holes L p = [s]) (two : (holes L (swap p i j)).length = 2)
    (xi : x ≠ i) (xj : x ≠ j) (yi : y ≠ i) (yj : y ≠ j) (xy : x ≠ y)
    (eq : sym L p x = sym L p y) : Redundant L (swap p i j) j x := by
  let r := swap p i j
  have sub : holes L r ⊆ [sym L p i,sym L p j] := by
    intro a h
    have := f.loss h
    simp [one] at this
    simpa using this
  have pm := Ryser.full (hdnd L r) sub two
  intro a ha
  by_cases m : a = s
  · exact ⟨i,f.ne,Ne.symm xi,by simp [sym,swap,f.src]; exact f.label.trans m.symm⟩
  have old : a ∈ diag L p := by
    apply Classical.byContradiction
    intro miss
    have h := mem_holes.mpr miss
    simp [one,m] at h
  obtain ⟨w,_,ew⟩ := List.mem_map.mp old
  change sym L p w = a at ew
  have miss := fun e : a ∈ holes L r => mem_holes.mp e ha
  have wi : w ≠ i := by rintro rfl; exact miss (pm.symm.subset (by simp [ew]))
  have wj : w ≠ j := by rintro rfl; exact miss (pm.symm.subset (by simp [ew]))
  by_cases wx : w = x
  · subst w
    exact ⟨y,yj,Ne.symm xy,by simpa [sym,swap,yi,yj] using eq.symm.trans ew⟩
  exact ⟨w,wj,wx,by simpa [sym,swap,wi,wj] using ew⟩

theorem internal_seven (v : Valid p) (tr : Transversal L (cols t))
    (one : (holes L p).length = 1) (near : (diff p t).length ≤ 7)
    (dx : x ∈ diff p t) (dy : y ∈ diff p t) (xy : x ≠ y)
    (eq : sym L p x = sym L p y) : Repair L p 6 := by
  obtain ⟨s,hs⟩ := List.length_eq_one_iff.mp one
  obtain ⟨a,b,f⟩ := chooseFix v tr (s := s) (by simp [hs])
  by_cases sp : Spare L p a b
  · exact spare_seven v tr one near f sp
  have hx : ¬(x = a ∨ x = b) := fun h => sp ⟨x,y,h,Ne.symm xy,eq⟩
  have hy : ¬(y = a ∨ y = b) := fun h => sp ⟨y,x,h,xy,eq.symm⟩
  rw [not_or] at hx hy
  let r := swap p a b
  have v' : Valid r := swap_valid v a b
  have cap : (holes L r).length ≤ 2 := f.first hs
  have dec : (diff r t).length < (diff p t).length := less f.left f.right f.src
  by_cases z : (holes L r).length = 0
  · exact .step v (by omega) a b f.ne (.done (all_hit v' z))
  by_cases block : Blocked L r t
  · obtain ⟨two,lb⟩ := minimum_distance v' tr cap z block
    have db : b ∈ diff r t := by
      apply in_diff.mpr
      intro e
      have h : t b = p a := by simpa [r,swap,f.ne.symm] using e.symm
      have le : (diff r t).length + 2 ≤ (diff p t).length :=
        both_fixed f.left f.right f.ne f.src.symm h
      omega
    have dx' : x ∈ diff r t := by simpa [in_diff,r,swap,hx] using dx
    have dy' : y ∈ diff r t := by simpa [in_diff,r,swap,hy] using dy
    have fx := partners f hs two hx.1 hx.2 hy.1 hy.2 xy eq
    have fy := partners f hs two hy.1 hy.2 hx.1 hx.2 (Ne.symm xy) eq.symm
    have tx := forced_cross v' tr two (by omega) block dx' dy' db xy (Ne.symm hx.2) (Ne.symm hy.2) fx fy
    have ty := forced_cross v' tr two (by omega) block dy' dx' db (Ne.symm xy) (Ne.symm hy.2) (Ne.symm hx.2) fy fx
    have le := both_fixed dx dy xy (by simpa [r,swap,hy] using tx) (by simpa [r,swap,hx] using ty)
    have h := repeat_cap one eq
    have bound : (diff (swap p x y) t).length ≤ 4 + 1 := by omega
    have tail := radius_five (swap_valid v x y) tr h (d := 4) bound (by decide)
    exact .step v (by omega) x y xy (Repair.extend (d := 4) (e := 5) tail (by decide))
  · apply Classical.byContradiction
    intro no
    apply block
    intro i j ok
    apply Nat.le_of_not_lt
    intro lt
    have ne : i ≠ j := by
      intro e; subst j
      have h : swap r i i = r := by funext w; by_cases wi : w = i <;> simp [swap,wi]
      rw [h] at lt
      omega
    exact no (.step v (by omega) a b f.ne (.step v' cap i j ne
      (radius_five (swap_valid v' i j) tr ok (by omega) (by decide))))
end Ryser.Exchange
