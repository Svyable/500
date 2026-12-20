import Neutral
namespace Ryser.Exchange
variable {n : Nat} {L : Square n} {p t : Order n}
abbrev sym (L : Square n) (p : Order n) (i : Fin n) := L i (p i)
def diff (p t : Order n) := (List.finRange n).filter fun i => p i != t i

theorem in_diff {i : Fin n} : i ∈ diff p t ↔ p i ≠ t i := by simp [diff]

/-- A finite repair with a swap budget and an absolute two-hole ceiling. -/
inductive Repair (L : Square n) : Order n → Nat → Prop
  | done {p k} (tr : Transversal L (cols p)) : Repair L p k
  | step {p k} (v : Valid p) (bound : (holes L p).length ≤ 2)
      (i j : Fin n) (ne : i ≠ j) (next : Repair L (swap p i j) k) :
      Repair L p (k+1)

private theorem hit {f : Order n} (v : Valid f) (s : Fin n) : ∃ i, f i = s := by
  obtain ⟨i, _, e⟩ := List.mem_map.mp (v.symm.subset (List.mem_finRange s))
  exact ⟨i,e⟩

private theorem present (L : Square n) (p : Order n) (i : Fin n) :
    sym L p i ∈ diag L p := List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩

private theorem hdnd (L : Square n) (p : Order n) : (holes L p).Nodup :=
  (List.nodup_finRange _).filter _

structure Fix (L : Square n) (p t : Order n) (s i j : Fin n) : Prop where
  miss : s ∈ holes L p
  src : p j = t i
  label : sym L t i = s
  ne : i ≠ j
  left : i ∈ diff p t
  right : j ∈ diff p t

private theorem chooseFix (v : Valid p) (tr : Transversal L (cols t)) {s}
    (m : s ∈ holes L p) : ∃ i j, Fix L p t s i j := by
  obtain ⟨vt,ht⟩ := diag_perm.mp tr
  obtain ⟨i,e⟩ := hit (f := sym L t) ht s
  obtain ⟨j,ej⟩ := hit v (t i)
  have a : p i ≠ t i := by
    intro eq
    apply mem_holes.mp m
    rw [← e]
    simpa [sym, eq] using present L p i
  have ne : i ≠ j := by rintro rfl; contradiction
  exact ⟨i,j,m,ej,e,ne,in_diff.mpr a,in_diff.mpr
    (fun eq => ne (inj vt (ej.symm.trans eq)))⟩

variable {s u i j k l : Fin n}

private theorem less (a : i ∈ diff p t) (b : j ∈ diff p t) (e : p j = t i) :
    (diff (swap p i j) t).length < (diff p t).length := by
  have nd : (i :: diff (swap p i j) t).Nodup := by
    rw [List.nodup_cons]
    exact ⟨by simp [in_diff, swap, e], (List.nodup_finRange _).filter _⟩
  have sub : i :: diff (swap p i j) t ⊆ diff p t := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · exact a
    by_cases xi : x = i
    · exact xi.symm ▸ a
    by_cases xj : x = j
    · exact xj.symm ▸ b
    simpa [in_diff, swap, xi, xj] using h
  exact nd.length_le_of_subset sub

private theorem extra {xs ys : List (Fin n)} (nd : xs.Nodup) (lt : ys.length < xs.length) :
    ∃ x, x ∈ xs ∧ x ∉ ys := by
  apply Classical.byContradiction
  intro h
  exact Nat.not_le_of_gt lt (nd.length_le_of_subset
    (fun x hx => Classical.byContradiction (fun e => h ⟨x,hx,e⟩)))

private theorem Fix.loss (f : Fix L p t s i j) {a}
    (m : a ∈ holes L (swap p i j)) :
    (a ∈ holes L p ∧ a ≠ s) ∨ a = sym L p i ∨ a = sym L p j := by
  have miss := mem_holes.mp m
  by_cases h : a ∈ diag L p
  · obtain ⟨r,_,e⟩ := List.mem_map.mp h
    by_cases ri : r = i
    · subst r; exact .inr (.inl e.symm)
    by_cases rj : r = j
    · subst r; exact .inr (.inr e.symm)
    exact False.elim (miss (List.mem_map.mpr ⟨r,List.mem_finRange r,by
      simpa [swap,ri,rj] using e⟩))
  · refine .inl ⟨mem_holes.mpr h, fun eq => miss ?_⟩
    rw [eq, ← f.label]
    simpa [sym,swap,f.src] using present L (swap p i j) i

private theorem Fix.first (f : Fix L p t s i j) (one : holes L p = [s]) :
    (holes L (swap p i j)).length ≤ 2 := by
  apply (hdnd L _).length_le_of_subset (l₂ := [sym L p i, sym L p j])
  intro a ha
  have := f.loss ha
  simp [one] at this
  simpa using this

/-- If installing a missing target symbol fails, both old symbols and
    the other hole are absent afterwards. -/
private theorem Fix.blocked (f : Fix L p t s i j)
    (pair : ∀ a, a ∈ holes L p ↔ a = s ∨ a = u)
    (bad : ¬ (holes L (swap p i j)).length ≤ 2) :
    u ∈ holes L (swap p i j) ∧ sym L p i ∈ holes L (swap p i j) ∧
    sym L p j ∈ holes L (swap p i j) ∧ sym L p i ≠ sym L p j := by
  let h := holes L (swap p i j)
  have sub : h ⊆ [u,sym L p i,sym L p j] := by
    intro a ha
    have := f.loss ha
    simp [pair] at this
    simp
    grind
  have nd := hdnd L (swap p i j)
  have len : h.length = 3 := by
    have le : h.length ≤ 3 := nd.length_le_of_subset sub
    change ¬ h.length ≤ 2 at bad
    omega
  have pm := Ryser.full nd sub len
  have uniq := pm.nodup nd
  constructor
  · exact pm.symm.subset (by simp)
  refine ⟨pm.symm.subset (by simp),pm.symm.subset (by simp),?_⟩
  simp at uniq
  exact uniq.2

private theorem residual (tr : Transversal L (cols t)) (a : Fin n)
    (miss : a ∈ holes L p) : a ∈ (diff p t).map (sym L t) := by
  obtain ⟨r,e⟩ := hit (f := sym L t) (diag_perm.mp tr).2 a
  refine List.mem_map.mpr ⟨r,in_diff.mpr (fun eq => mem_holes.mp miss ?_),e⟩
  rw [← e]
  simpa [sym,eq] using present L p r

private theorem lost (tr : Transversal L (cols t)) (di : i ∈ diff p t) (dj : j ∈ diff p t)
    {a} (ha : a ∈ holes L (swap p i j)) : a ∈ (diff p t).map (sym L t) := by
  obtain ⟨r,e⟩ := hit (f := sym L t) (diag_perm.mp tr).2 a
  refine List.mem_map.mpr ⟨r, in_diff.mpr (fun eq => mem_holes.mp ha ?_),e⟩
  have ri : r ≠ i := by rintro rfl; exact in_diff.mp di eq
  have rj : r ≠ j := by rintro rfl; exact in_diff.mp dj eq
  rw [← e]
  simpa [sym,swap,ri,rj,eq] using present L (swap p i j) r

private theorem safe_pair {x y : Fin n} (tr : Transversal L (cols t))
    (dx : x ∈ diff p t) (dy : y ∈ diff p t) (ne : x ≠ y)
    (outside : ∀ z, z = x ∨ z = y → sym L p z ∉ (diff p t).map (sym L t))
    (cap : (holes L p).length ≤ 2) (src : p y = t x) :
    ∃ a b, a ≠ b ∧ (holes L (swap p a b)).length ≤ 2 ∧
      (diff (swap p a b) t).length < (diff p t).length := by
  refine ⟨x,y,ne,?_,less dx dy src⟩
  apply Nat.le_trans _ cap
  apply (hdnd L _).length_le_of_subset
  intro a ha
  apply mem_holes.mpr
  intro old
  obtain ⟨z,_,e⟩ := List.mem_map.mp old
  have nz : ¬ (z = x ∨ z = y) := by
    intro hz
    apply outside z hz
    rw [show sym L p z = a from e]
    exact lost tr dx dy ha
  exact mem_holes.mp ha (List.mem_map.mpr ⟨z,List.mem_finRange z,by
    simpa [swap,show z ≠ x from fun h => nz (.inl h),show z ≠ y from fun h => nz (.inr h)] using e⟩)

/-- Two blocked installations require at least five distinct target
    symbols on the disagreement rows. -/
theorem detour (v : Valid p) (near : (diff p t).length ≤ 5) (tr : Transversal L (cols t)) (f : Fix L p t s i j)
    (g : Fix L p t u k l) (su : s ≠ u) (pair : ∀ a, a ∈ holes L p ↔ a = s ∨ a = u)
    (b : ¬ (holes L (swap p i j)).length ≤ 2)
    (c : ¬ (holes L (swap p k l)).length ≤ 2) :
    ∃ a b, a ≠ b ∧ (holes L (swap p a b)).length ≤ 2 ∧
      (diff (swap p a b) t).length < (diff p t).length := by
  obtain ⟨hu,hi,hj,ij⟩ := f.blocked pair b
  obtain ⟨_,hk,hl,kl⟩ := g.blocked (fun a => (pair a).trans or_comm) c
  have ik : i ≠ k := by rintro rfl; exact su (f.label.symm.trans g.label)
  have lj : l ≠ j := by
    rintro rfl
    exact ik (inj (diag_perm.mp tr).1 (f.src.symm.trans g.src))
  obtain ⟨r,ri,rj,hr⟩ : ∃ r, r ≠ i ∧ r ≠ j ∧ sym L p r ∈ holes L (swap p k l) := by
    by_cases kj : k = j
    · by_cases li : l = i
      · exfalso
        apply mem_holes.mp hu
        rw [← g.label]
        have src : p i = t j := by simpa [li,kj] using g.src
        simpa [sym,swap,f.ne.symm,src,kj] using present L (swap p i j) j
      exact ⟨l,li,lj,hl⟩
    exact ⟨k,Ne.symm ik,kj,hk⟩
  have survives : sym L p r ∈ diag L (swap p i j) := by
    simpa [sym,swap,ri,rj] using present L (swap p i j) r
  have sep (a : Fin n) (m : a ∈ holes L p) (x : Fin n) : a ≠ sym L p x :=
    fun e => mem_holes.mp m (e.symm ▸ present L p x)
  have sep' (a : Fin n) (m : a ∈ holes L (swap p i j)) : a ≠ sym L p r :=
    fun e => mem_holes.mp m (e.symm ▸ survives)
  have nd : [s,u,sym L p i,sym L p j,sym L p r].Nodup := by
    simp [su,sep s f.miss,sep u g.miss,ij,sep' _ hi,sep' _ hj]
  have sub : [s,u,sym L p i,sym L p j,sym L p r] ⊆ (diff p t).map (sym L t) := by
    simp [List.cons_subset, residual tr s f.miss, residual tr u g.miss,
      lost tr f.left f.right hi, lost tr f.left f.right hj, lost tr g.left g.right hr]
  have ge : 5 ≤ (diff p t).length := by simpa using nd.length_le_of_subset sub
  have pm := Ryser.full nd sub (by simp; omega)
  have cover (z : Fin n) (zi : z ≠ i) (zj : z ≠ j)
      (inside : sym L p z ∈ (diff p t).map (sym L t)) : sym L p z = sym L p r := by
    have stay : sym L p z ∈ diag L (swap p i j) := by
      simpa [sym,swap,zi,zj] using present L (swap p i j) z
    have h := pm.symm.subset inside
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with e|e|e|e|e
    · exact False.elim (sep s f.miss z e.symm)
    · exact False.elim (sep u g.miss z e.symm)
    · exact False.elim (mem_holes.mp hi (e ▸ stay))
    · exact False.elim (mem_holes.mp hj (e ▸ stay))
    · exact e
  have share : k = j ∨ l = i := by
    by_cases kj : k = j
    · exact .inl kj
    by_cases li : l = i
    · exact .inr li
    exact False.elim (kl ((cover k (Ne.symm ik) kj (lost tr g.left g.right hk)).trans
      (cover l li lj (lost tr g.left g.right hl)).symm))
  let w := if k = j then l else k
  have both (z : Fin n) (h : z ∉ [i,j,w]) : z ≠ i ∧ z ≠ j ∧ z ≠ k ∧ z ≠ l := by
    simp [w] at h
    split at h <;> grind
  have fresh (z : Fin n) (h : z ∉ [i,j,w]) : sym L p z ∉ (diff p t).map (sym L t) := by
    obtain ⟨zi,zj,zk,zl⟩ := both z h
    intro inside
    apply mem_holes.mp hr
    rw [← cover z zi zj inside]
    simpa [sym,swap,zk,zl] using present L (swap p k l) z
  have dnd : (diff p t).Nodup := (List.nodup_finRange _).filter _
  obtain ⟨x,dx,hx⟩ := extra (ys := [i,j,w]) dnd (by simp; omega)
  obtain ⟨y,dy,hy⟩ := extra (ys := [x,i,j,w]) dnd (by simp; omega)
  rw [List.mem_cons,not_or] at hy
  have xy := Ne.symm hy.1
  obtain ⟨xi,xj,xk,xl⟩ := both x hx
  obtain ⟨yi,yj,yk,yl⟩ := both y hy.2
  have cap : (holes L p).length ≤ 2 := (hdnd L p).length_le_of_subset
    (l₂ := [s,u]) (by intro a ha; simpa using (pair a).mp ha)
  by_cases yx : p y = t x
  · exact safe_pair tr dx dy xy (by rintro z (rfl|rfl); exact fresh _ hx; exact fresh _ hy.2) cap yx
  by_cases ex : p x = t y
  · exact safe_pair tr dy dx hy.1 (by rintro z (rfl|rfl); exact fresh _ hy.2; exact fresh _ hx) cap ex
  obtain ⟨a,ea⟩ := hit v (t x)
  obtain ⟨d,ed⟩ := hit v (t y)
  have vt := (diag_perm.mp tr).1
  have donor (z m : Fin n) (dz : z ∈ diff p t) (e : p m = t z) : m ∈ diff p t := by
    apply in_diff.mpr
    intro h
    have := inj vt (e.symm.trans h)
    subst m
    exact in_diff.mp dz e
  have distinct : [x,y,j,l,a,d].Nodup := by
    have ax : x ≠ a := by rintro rfl; exact in_diff.mp dx ea
    have ay : y ≠ a := by rintro rfl; contradiction
    have xd : x ≠ d := by rintro rfl; contradiction
    have yd : y ≠ d := by rintro rfl; exact in_diff.mp dy ed
    have ad : a ≠ d := by rintro rfl; exact xy (inj vt (ea.symm.trans ed))
    have ja : j ≠ a := by rintro rfl; exact xi (inj vt (ea.symm.trans f.src))
    have jd : j ≠ d := by rintro rfl; exact yi (inj vt (ed.symm.trans f.src))
    have la : l ≠ a := by rintro rfl; exact xk (inj vt (ea.symm.trans g.src))
    have ld : l ≠ d := by rintro rfl; exact yk (inj vt (ed.symm.trans g.src))
    simp [xy,xj,xl,ax,xd,yj,yl,ay,yd,Ne.symm lj,ja,jd,la,ld,ad]
  have six : 6 ≤ (diff p t).length := distinct.length_le_of_subset
    (by simp [List.cons_subset,dx,dy,f.right,g.right,donor x a dx ea,donor y d dy ed])
  omega

private theorem advance (v : Valid p) (tr : Transversal L (cols t))
    (cap : (holes L p).length ≤ 2) (nz : (holes L p).length ≠ 0)
    (near : (diff p t).length ≤ 5 ∨ (holes L p).length = 1) :
    ∃ i j, i ≠ j ∧ (holes L (swap p i j)).length ≤ 2 ∧
      (diff (swap p i j) t).length < (diff p t).length := by
  cases h : holes L p with
  | nil => simp [h] at nz
  | cons a tail =>
    obtain ⟨i,j,f⟩ := chooseFix v tr (s := a) (by simp [h])
    cases tail with
    | nil => exact ⟨i,j,f.ne,f.first h,less f.left f.right f.src⟩
    | cons b rest =>
      have nd := hdnd L p
      simp [h] at cap nd near
      subst rest
      obtain ⟨k,l,g⟩ := chooseFix v tr (s := b) (by simp [h])
      by_cases ok : (holes L (swap p i j)).length ≤ 2
      · exact ⟨i,j,f.ne,ok,less f.left f.right f.src⟩
      by_cases yes : (holes L (swap p k l)).length ≤ 2
      · exact ⟨k,l,g.ne,yes,less g.left g.right g.src⟩
      exact detour v near tr f g (by simpa using nd) (by simp [h]) ok yes

theorem radius_five (v : Valid p) (tr : Transversal L (cols t))
    (cap : (holes L p).length ≤ 2) {d : Nat} (bound : (diff p t).length ≤ d + 1)
    (small : d ≤ 4) : Repair L p d := by
  induction d generalizing p with
  | zero =>
    by_cases z : (holes L p).length = 0
    · exact .done (all_hit v z)
    obtain ⟨s,hs⟩ := List.exists_mem_of_ne_nil _ (show holes L p ≠ [] from
      fun e => z (by simp [e]))
    obtain ⟨i,j,f⟩ := chooseFix v tr hs
    have nd : [i,j].Nodup := by simp [f.ne]
    have ge : 2 ≤ (diff p t).length := nd.length_le_of_subset
      (by simp [List.cons_subset,f.left,f.right])
    omega
  | succ d ih =>
    by_cases z : (holes L p).length = 0
    · exact .done (all_hit v z)
    obtain ⟨i,j,ne,h,dec⟩ := advance v tr cap z (.inl (by omega))
    exact .step v cap i j ne (ih (swap_valid v i j) h (by omega) (by omega))

theorem radius_six (v : Valid p) (tr : Transversal L (cols t))
    (one : (holes L p).length = 1) (near : (diff p t).length ≤ 6) :
    Repair L p 5 := by
  obtain ⟨i,j,ne,h,dec⟩ := advance v tr (by omega) (by omega) (.inr one)
  exact .step v (by omega) i j ne (radius_five (swap_valid v i j) tr h (by omega) (by decide))

end Ryser.Exchange

namespace Ryser.Exchange
variable {n : Nat} {L : Square n} {p : Order n}

def follow (p : Order n) : List (Fin n × Fin n) → Order n
  | [] => p
  | (i,j) :: tail => follow (swap p i j) tail

/-- Extract an ordinary list of exchanges. Every prefix is a permutation
    with at most two holes, including the empty prefix and the endpoint. -/
theorem Repair.path {k : Nat} (h : Repair L p k) :
    ∃ moves : List (Fin n × Fin n), moves.length ≤ k ∧
      Transversal L (cols (follow p moves)) ∧
      ∀ a : Nat, Valid (follow p (moves.take a)) ∧
        (holes L (follow p (moves.take a))).length ≤ 2 := by
  induction h with
  | done tr =>
    refine ⟨[],by simp,tr,fun a => ?_⟩
    simp only [List.take_nil,follow,clear tr]
    exact ⟨(diag_perm.mp tr).1,by decide⟩
  | step v bound i j _ _ ih =>
    obtain ⟨moves,len,tr,pref⟩ := ih
    refine ⟨(i,j)::moves,by simp [len],tr,fun a => ?_⟩
    cases a with
    | zero => exact ⟨v,bound⟩
    | succ a => exact pref a

theorem sharp_five : Repair five id 3 ∧ ¬ Repair five id 2 := by
  constructor
  · refine .step five_trap.2.1 (by decide +kernel) 0 1 (by decide) ?_
    refine .step (swap_valid five_trap.2.1 _ _) (by decide +kernel) 0 2 (by decide) ?_
    refine .step (swap_valid (swap_valid five_trap.2.1 _ _) _ _) (by decide +kernel)
      0 4 (by decide) (.done escape.2.2)
  intro h
  obtain ⟨moves,len,tr,_⟩ := h.path
  have same (q : Order 5) : swap q 0 0 = q := by
    funext x
    by_cases hx : x = 0 <;> simp [swap,hx]
  match moves with
  | [] => exact two_insufficient 0 0 0 0 (by rw [same,same]; exact tr)
  | [(a,b)] => exact two_insufficient a b 0 0 (by rw [same]; exact tr)
  | [(a,b),(c,d)] => exact two_insufficient a b c d tr
  | _ :: _ :: _ :: _ => simp at len

end Ryser.Exchange
