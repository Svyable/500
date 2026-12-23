import Hex

namespace Hex
variable {V : Type}
def rev (D : V → V → Prop) := fun x y => D y x
def full (D : V → V → Prop) := fun x y => x = y ∨ D x y
def Arc (a b : V → V) := fun x y => a x = y ∨ b x = y
def Fork (D : V → V → Prop) (x t : V) :=
  ∃ y r, y ≠ r ∧ D x y ∧ D x r ∧ D y t ∧ D r t
def Active (D : V → V → Prop) (x : V) := ∃ t, Fork D x t

structure Two (D : V → V → Prop) : Prop where
  irr : ∀ x, ¬ D x x
  row : ∀ {x y z t}, D x y → D x z → D x t → y = z ∨ y = t ∨ z = t
  col : ∀ {x y z t}, D y x → D z x → D t x → y = z ∨ y = t ∨ z = t

variable {D : V → V → Prop} {x y r s : V}

theorem Two.flip (d : Two D) : Two (rev D) := ⟨d.irr, d.col, d.row⟩

theorem Two.ne (d : Two D) (h : D x y) : x ≠ y := by
  rintro rfl
  exact d.irr _ h

theorem Two.follow (d : Two D) (f : Fork D x s) (h : D x y) : D y s := by
  obtain ⟨i,j,n,u,v,w,z⟩ := f
  rcases d.row u v h with e | e | e
  · contradiction
  · exact e ▸ w
  · exact e ▸ z

theorem Two.other (_d : Two D) (f : Fork D x s) (h : D x y) :
    ∃ z, y ≠ z ∧ D x z ∧ D z s := by
  obtain ⟨i,j,n,u,v,w,z⟩ := f
  by_cases e : y = i
  · subst y; exact ⟨j,n,v,z⟩
  · exact ⟨i,e,u,w⟩

theorem Two.after (d : Two D) (h : Active D x) (e : D x y) (f : D x r) :
    ∃ s, D y s ∧ D r s := by
  obtain ⟨s,t⟩ := h
  exact ⟨s,d.follow t e,d.follow t f⟩

set_option maxHeartbeats 2400000

theorem rim (d : Two D) (hn : ¬ Cycle (full D))
    (p q x y z r s t u v : V)
    (px : D p x) (pq : D p q) (qy : D q y)
    (xr : D x r) (xy : D x y) (ys : D y s) (yz : D y z)
    (zt : D z t) (ru : D r u) (rs : D r s)
    (sv : D s v) (st : D s t) (uv : D u v)
    (nxq : x ≠ q) (nry : r ≠ y) (nsz : s ≠ z) (nus : u ≠ s) : False := by
  have I (i : V) : full D i i := .inl rfl
  have epx : full D p x := .inr px
  have npx := d.ne px
  have epq : full D p q := .inr pq
  have npq := d.ne pq
  have eqy : full D q y := .inr qy
  have nqy := d.ne qy
  have exr : full D x r := .inr xr
  have nxr := d.ne xr
  have exy : full D x y := .inr xy
  have nxy := d.ne xy
  have eys : full D y s := .inr ys
  have nys := d.ne ys
  have eyz : full D y z := .inr yz
  have nyz := d.ne yz
  have ezt : full D z t := .inr zt
  have nzt := d.ne zt
  have eru : full D r u := .inr ru
  have nru := d.ne ru
  have ers : full D r s := .inr rs
  have nrs := d.ne rs
  have esv : full D s v := .inr sv
  have nsv := d.ne sv
  have est : full D s t := .inr st
  have nst := d.ne st
  have euv : full D u v := .inr uv
  have nuv := d.ne uv
  have npy : p ≠ y := by
    intro he
    apply square hn (p := p) (q := x) (x := x) (y := y) <;> grind only
  have npr : p ≠ r := by
    intro he
    apply square hn (p := p) (q := x) (x := x) (y := r) <;> grind only
  have nqr : q ≠ r := by
    intro he
    apply square hn (p := p) (q := x) (x := x) (y := q) <;> grind only
  have nxz : x ≠ z := by
    intro he
    apply square hn (p := x) (q := y) (x := y) (y := z) <;> grind only
  have nxs : x ≠ s := by
    intro he
    apply square hn (p := x) (q := r) (x := r) (y := x) <;> grind only
  have nxu : x ≠ u := by
    intro he
    apply square hn (p := x) (q := r) (x := r) (y := u) <;> grind only
  have nzr : z ≠ r := by
    intro he
    apply square hn (p := x) (q := y) (x := y) (y := r) <;> grind only
  have nzu : z ≠ u := by
    intro he
    apply square hn (p := y) (q := r) (x := z) (y := s) <;> grind only
  have nvt : v ≠ t := by intro h; subst v; have := d.col st zt uv; grind only
  have nqz : q ≠ z := by
    intro he
    apply square hn (p := q) (q := y) (x := y) (y := q) <;> grind only
  have nqs : q ≠ s := by
    intro he
    apply square hn (p := q) (q := y) (x := y) (y := q) <;> grind only
  have nyt : y ≠ t := by
    intro he
    apply square hn (p := y) (q := z) (x := z) (y := y) <;> grind only
  have nyu : y ≠ u := by
    intro he
    apply square hn (p := y) (q := r) (x := s) (y := y) <;> grind only
  have nyv : y ≠ v := by
    intro he
    apply square hn (p := y) (q := s) (x := s) (y := y) <;> grind only
  have nzv : z ≠ v := by
    intro he
    apply square hn (p := y) (q := s) (x := z) (y := s) <;> grind only
  have nrt : r ≠ t := by
    intro he
    apply square hn (p := r) (q := s) (x := r) (y := s) <;> grind only
  have nrv : r ≠ v := by
    intro he
    apply square hn (p := r) (q := s) (x := r) (y := s) <;> grind only
  have ntu : t ≠ u := by
    intro he
    apply square hn (p := s) (q := u) (x := t) (y := v) <;> grind only
  have nps : p ≠ s := by
    intro he
    by_cases e : x = t
    · refine hn ⟨p,[x,r,u],[x,r,u,v], by simp, ?_, ?_, ?_⟩
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]; grind only
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]; grind only
      · simp only [links]; grind only
    · refine hn ⟨p,[z,y,x],[t,z,y,x], by simp, ?_, ?_, ?_⟩
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]; grind only
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]; grind only
      · simp only [links]; grind only
  have nxt : x ≠ t := by
    intro he
    refine hn ⟨p,[q,y,s],[q,y,s,x], by simp, ?_, ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]; grind only
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]; grind only
    · simp only [links]; grind only
  have nxv : x ≠ v := by
    intro he
    refine hn ⟨p,[q,y,s],[q,y,s,x], by simp, ?_, ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]; grind only
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]; grind only
    · simp only [links]; grind only
  have nqt : q ≠ t := by
    intro he
    refine hn ⟨p,[s,r,x],[q,s,r,x], by simp, ?_, ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]; grind only
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]; grind only
    · simp only [links]; grind only
  have nqv : q ≠ v := by
    intro he
    refine hn ⟨p,[s,y,x],[q,s,y,x], by simp, ?_, ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]; grind only
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]; grind only
    · simp only [links]; grind only
  have npz : p ≠ z := by intro e; subst p; have := d.row px pq zt; grind only
  have npu : p ≠ u := by intro e; subst p; have := d.row px pq uv; grind only
  have nqu : q ≠ u := by
    intro he
    refine hn ⟨p,[r,y,x],[q,s,y,x], by simp, ?_, ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]; grind only
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]; grind only
    · simp only [links]; grind only
  refine hn ⟨p,[q,y,z,s,u,r,x],[q,y,z,t,v,u,r,x], by simp, ?_, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]; grind only
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]; grind only
  · simp only [links]; grind only



theorem clash (d : Two D) (hn : ¬ Cycle (full D))
    (xr : D x r) (xy : D x y) (nry : r ≠ y)
    (hx : Active D x) (hr : Active D r) (hy : Active D y)
    (back : Active (rev D) y) : False := by
  obtain ⟨s,ys,rs⟩ := d.after hx xy xr
  obtain ⟨j,fj⟩ := hy
  obtain ⟨z,nsz,yz,zt⟩ := d.other fj ys
  obtain ⟨v,fv⟩ := hr
  obtain ⟨u,nsu,ru,uv⟩ := d.other fv rs
  obtain ⟨p,fp⟩ := back
  obtain ⟨q,nxq,qy,pq⟩ := d.flip.other fp (show rev D y x from xy)
  exact rim d hn p q x y z r s j u v (d.flip.follow fp xy) pq qy xr xy ys yz zt ru rs
    (d.follow fv rs) (d.follow fj ys) uv nxq nry nsz nsu.symm

theorem flipHit (hn : ¬ Hit (full D)) : ¬ Hit (full (rev D)) := by
  have e : full (rev D) = rev (full D) := by
    funext i j
    simp [full,rev,eq_comm]
  rw [e]
  rintro (h|h)
  · exact hn (.inr h)
  · exact hn (.inl h)

theorem backClash (d : Two D) (hn : ¬ Hit (full D))
    (xr : D x r) (xy : D x y) (nry : r ≠ y)
    (hx : Active D x) (hr : Active (rev D) r) (hy : Active (rev D) y)
    (back : Active D y) : False := by
  obtain ⟨t,yt,rt⟩ := d.after hx xy xr
  have ht : Active (rev D) t := ⟨x,r,y,nry,rt,yt,xr,xy⟩
  exact clash d.flip (fun h => flipHit hn (.inl h)) rt yt nry ht hr hy back

theorem Fork.flip (f : Fork D x s) : Fork (rev D) s x := by
  obtain ⟨a,b,n,h,i,j,k⟩ := f
  exact ⟨a,b,n,j,k,h,i⟩

theorem uniqueTip (d : Two D) (hn : ¬ Hit (full D)) {t : V}
    (f : Fork D x s) (g : Fork D x t) : s = t := by
  obtain ⟨a,b,n,h,i,j,k⟩ := f
  apply Classical.byContradiction
  intro e
  exact square (fun h => hn (.inl h)) n e (.inr j) (.inr k)
    (.inr (d.follow g i)) (.inr (d.follow g h))

open Classical in
noncomputable def flag (D : V → V → Prop) (x : V) : Nat := if Active D x then 1 else 0

variable {n : Nat}

open Classical in
theorem balance {R : Fin n → Fin n → Prop} (d : Two R) (hn : ¬ Hit (full R)) :
    mass (List.finRange n) (flag R) = mass (List.finRange n) (flag (rev R)) := by
  let live (T : Fin n → Fin n → Prop) := (List.finRange n).filter fun i => decide (Active T i)
  have mem (T : Fin n → Fin n → Prop) (i : Fin n) : i ∈ live T ↔ Active T i := by
    simp [live, List.mem_finRange]
  have nd (T : Fin n → Fin n → Prop) : (live T).Nodup :=
    (List.nodup_finRange n).filter _
  let f (i : Fin n) := if h : Active R i then Classical.choose h else i
  have hf {i : Fin n} (h : Active R i) : Fork R i (f i) := by
    simp only [f,dite_eq_left h]
    exact Classical.choose_spec h
  have inj : ((live R).map f).Nodup := by
    apply List.pairwise_map.mpr
    refine (nd R).imp_of_mem ?_
    intro i j hi hj ne eq
    apply ne
    have p := (hf ((mem _ _).mp hi)).flip
    rw [eq] at p
    exact uniqueTip d.flip (flipHit hn) p (hf ((mem _ _).mp hj)).flip
  have perm : ((live R).map f).Perm (live (rev R)) := by
    apply (List.perm_ext_iff_of_nodup inj (nd _)).mpr
    intro t
    rw [List.mem_map,mem]
    constructor
    · rintro ⟨i,h,rfl⟩
      exact ⟨i,(hf ((mem _ _).mp h)).flip⟩
    · rintro ⟨i,h⟩
      have p : Active R i := ⟨_,h.flip⟩
      exact ⟨i,(mem _ _).mpr p,uniqueTip d hn (hf p) h.flip⟩
  have cnt (T : Fin n → Fin n → Prop) (l : List (Fin n)) :
      mass l (flag T) = (l.filter fun i => decide (Active T i)).length := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      unfold mass at *
      by_cases e : Active T x <;> simp [flag,e] at * <;> omega
  rw [cnt,cnt]
  simpa only [List.length_map] using perm.length_eq

noncomputable def toll (D : V → V → Prop) (x y : V) : Nat :=
  (1 - flag D x) * ((1 - flag D y) + (1 - flag (rev D) y))

open Classical in
theorem localUnion (d : Two D) (hn : ¬ Hit (full D)) (xr : D x r) (xy : D x y)
    (nry : r ≠ y) :
    2 * flag D x + flag D r + flag D y + flag (rev D) r + flag (rev D) y +
      (toll D x r + toll D x y) ≤ 4 := by
  have h₁ := clash d (fun h => hn (.inl h)) xr xy nry
  have h₂ := clash d (fun h => hn (.inl h)) xy xr nry.symm
  have h₃ := backClash d hn xr xy nry
  have h₄ := backClash d hn xy xr nry.symm
  unfold toll flag
  by_cases e : Active D x <;> by_cases i : Active D r <;> by_cases j : Active D y <;>
    by_cases k : Active (rev D) r <;> by_cases l : Active (rev D) y <;>
    simp only [e,i,j,k,l,ite_true,ite_false] <;> first | decide | grind only

theorem degree {a b A B : V → V} (s : Separate a b) (ha : Inverses a A)
    (hb : Inverses b B) : Two (Arc a b) := by
  refine ⟨fun x => ?_, ?_, ?_⟩
  · exact fun h => h.elim (s.fa x) (s.fb x)
  · unfold Arc; grind only
  · have ia := s.ia
    have ib := s.ib
    intro x y z t h i j
    have f (u : V) (e : Arc a b u x) : u = A x ∨ u = B x := by
      rcases e with e | e
      · left; rw [← e, ha.left]
      · right; rw [← e, hb.left]
    have := f y h
    have := f z i
    have := f t j
    grind only

theorem massAdd (l : List V) (f g : V → Nat) :
    mass l (fun i => f i + g i) = mass l f + mass l g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [mass,List.map_cons,List.sum_cons] at *
    omega

theorem massBound (l : List V) (f : V → Nat) (k : Nat) (h : ∀ i, f i ≤ k) :
    mass l f ≤ k * l.length := by
  induction l with
  | nil => simp [mass]
  | cons x l ih =>
    simpa only [mass, List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ,
      Nat.add_comm k] using (Nat.add_le_add (h x) ih)

variable {a b A B : Fin n → Fin n}

noncomputable def penalty (a b : Fin n → Fin n) :=
  mass (List.finRange n) (fun x => toll (Arc a b) x (a x) + toll (Arc a b) x (b x))

theorem unionBound (s : Separate a b) (ha : Inverses a A) (hb : Inverses b B)
    (hn : ¬ Hit (Edge a b)) :
    6 * mass (List.finRange n) (flag (Arc a b)) + penalty a b ≤ 4 * n := by
  have d := degree s ha hb
  have p (i : Fin n) := localUnion d hn (x := i) (r := a i) (y := b i)
    (.inl rfl) (.inr rfl) (s.ab i)
  simp only [Nat.two_mul] at p
  have h := massBound (List.finRange n) _ 4 p
  simp only [massAdd, List.length_finRange] at h
  have e := balance d hn
  rw [reindex (permRange ha) (flag (Arc a b)), reindex (permRange hb) (flag (Arc a b)),
      reindex (permRange ha) (flag (rev (Arc a b))), reindex (permRange hb) (flag (rev (Arc a b)))] at h
  unfold penalty
  rw [massAdd]
  omega

/-- All possible colorings of the complement of a fixed identity matching. -/
def Possible (D : V → V → Prop) (x : V) : Prop :=
  ∃ c d C F : V → V, Separate c d ∧ Inverses c C ∧ Inverses d F ∧
    Arc c d = D ∧ Good c d x

open Classical in
noncomputable def permanent (D : V → V → Prop) (x : V) : Nat :=
  if Possible D x then 0 else 1

theorem possibleActive (h : Possible D x) : Active D x := by
  obtain ⟨c,d,C,F,s,_,_,rfl,e⟩ := h
  exact ⟨c (d x),c x,d x,s.ab x,.inl rfl,.inr rfl,.inr e.symm,.inl rfl⟩

open Classical in
theorem simultaneous (s : Separate a b) (ha : Inverses a A) (hb : Inverses b B)
    (hn : ¬ Hit (Edge a b)) :
    2 * n + penalty a b ≤ 6 * mass (List.finRange n) (permanent (Arc a b)) := by
  have both (l : List (Fin n)) : l.length ≤ mass l (flag (Arc a b)) +
      mass l (permanent (Arc a b)) := by
    induction l with
    | nil => exact Nat.le_refl 0
    | cons x l ih =>
      simp only [mass, List.map_cons, List.sum_cons, List.length_cons] at *
      have hx : 1 ≤ flag (Arc a b) x + permanent (Arc a b) x := by
        by_cases e : Possible (Arc a b) x
        · simp [flag,permanent,e,possibleActive e]
        · simp [permanent,e]
      omega
  have z := both (List.finRange n)
  rw [List.length_finRange] at z
  have := unionBound s ha hb hn
  omega

#print axioms unionBound
#print axioms simultaneous

/-- Relabel both sides independently, preserving simplicity. -/
theorem linksMap {E F : V → V → Prop} {f g : V → V}
    (e : ∀ i j, E i j → F (f i) (g j))
    (t : V) (xs ys : List V) (h : links E t xs ys) :
    links F (f t) (xs.map f) (ys.map g) := by
  induction xs generalizing ys with
  | nil => simp [links] at h
  | cons u us ih =>
    cases us with
    | nil =>
      match ys with
      | [] => simp [links] at h
      | [v] =>
        rw [links] at h
        exact ⟨e _ _ h.1,e _ _ h.2⟩
      | _ :: _ :: _ => simp [links] at h
    | cons v vs =>
      cases ys with
      | nil => simp [links] at h
      | cons w ws =>
        rw [links] at h
        exact ⟨e _ _ h.1,e _ _ h.2.1,ih ws h.2.2⟩

theorem cycleMap {E F : V → V → Prop} {f g : V → V}
    (fi : Function.Injective f) (gi : Function.Injective g)
    (e : ∀ i j, E i j → F (f i) (g j)) (h : Cycle E) : Cycle F := by
  obtain ⟨x,xs,ys,len,u,v,w⟩ := h
  exact ⟨f x,xs.map f,ys.map g,by simpa using len,
    (show ((x::xs).map f).Nodup from List.pairwise_map.mpr (u.imp fun ne eq => ne (fi eq))),
    List.pairwise_map.mpr (v.imp fun ne eq => ne (gi eq)),linksMap e _ _ _ w⟩

/-- For each choice of reference matching m, strip that matching off
and use its inverse to label the columns. -/
def residual (E : V → V → Prop) (m : V → V) (i j : V) := i ≠ j ∧ E i (m j)

theorem normalized {E : Fin n → Fin n → Prop} {m : Fin n → Fin n}
    (s : Separate a b)
    (e : ∀ i j, Edge a b i j ↔ E i (m j)) :
    residual E m = Arc a b := by
  funext i j
  apply propext
  unfold residual
  rw [← e]
  constructor
  · rintro ⟨ne, he⟩
    exact he.resolve_left ne
  · intro h
    refine ⟨?_,.inr h⟩
    rintro rfl
    exact h.elim (s.fa i) (s.fb i)

/-- The counted set is intrinsic to E and m. A different completion into
two additional matchings may be used separately at every label. -/
theorem everyMatching {E : Fin n → Fin n → Prop} (hn : ¬ Hit E)
    {m M : Fin n → Fin n} (hm : Inverses m M)
    (s : Separate a b) (ha : Inverses a A) (hb : Inverses b B)
    (e : ∀ i j, Edge a b i j ↔ E i (m j)) :
    2 * n + penalty a b ≤ 6 * mass (List.finRange n) (permanent (residual E m)) := by
  have inj : Function.Injective m := fun i j h =>
    (hm.left i).symm.trans ((congrArg M h).trans (hm.left j))
  rw [normalized s e]
  apply simultaneous s ha hb
  rintro (h|h)
  · exact hn (.inl (cycleMap (f := id) (fun _ _ u => u) inj (fun i j => (e i j).mp) h))
  · exact hn (.inr (cycleMap (g := id) inj (fun _ _ u => u) (fun i j => (e j i).mp) h))

#print axioms everyMatching
end Hex
