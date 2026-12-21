import Std
namespace Planar

variable {G : Type} [Zero G] [Sub G]

/-- Subtraction presentation. The first four laws hold in any abelian group. -/
structure Plane (D : G → Prop) : Prop where
  zero : ∀ x : G, x - 0 = x
  eq : ∀ x y : G, x - y = 0 ↔ x = y
  exchange : ∀ a b c d : G, a - b = c - d ↔ a - c = b - d
  medial : ∀ a b c d : G, (a-b)-(c-d) = (a-c)-(b-d)
  full : ∀ z : G, z ≠ 0 → ∃ x y, D x ∧ D y ∧ x - y = z
  unique : ∀ {x y u v}, D x → D y → D u → D v →
    x ≠ y → x - y = u - v → x = u ∧ y = v

structure Action (D : G → Prop) (a : G → G) : Prop where
  sub : ∀ x y, a (x-y) = a x - a y
  maps : ∀ {x}, D x → D (a x)
  inj : ∀ {x y}, a x = a y → x = y

/-- A difference of actions separates points away from its zero fiber. -/
structure Probe (D : G → Prop) (f : G → G) : Prop where
  sub : ∀ x y, f (x-y) = f x - f y
  sep : ∀ {x y}, D x → D y → f x ≠ 0 → f x = f y → x = y

variable {D : G → Prop} {a b c e f g : G → G}
variable (P : Plane D)
include P

theorem cancel {x y z : G} (h : x-y = x-z) : y = z :=
  (P.eq y z).mp (((P.exchange _ _ _ _).mp h).symm.trans ((P.eq x x).mpr rfl))

theorem negneg (x : G) : 0-(0-x) = x := by
  conv => rhs; rw [← P.zero x]
  exact (P.exchange _ _ _ _).mpr (by rw [P.zero])

theorem probe (A : Action D a) (B : Action D b) : Probe D (fun x => a x - b x) := by
  constructor
  · intro x y
    dsimp
    rw [A.sub,B.sub]
    exact P.medial _ _ _ _
  · intro x y hx hy hn h
    exact A.inj (P.unique (A.maps hx) (B.maps hx) (A.maps hy) (B.maps hy)
      (fun z => hn ((P.eq _ _).mpr z)) h).1

theorem odd {z : G} (hz : z ≠ 0) : z ≠ 0-z := by
  obtain ⟨x,y,hx,hy,h⟩ := P.full z hz
  intro he
  have swap : y-x = 0-z := (P.exchange _ _ _ _).mpr (by
    rw [P.zero, ← h]
    conv => lhs; rw [← P.zero y]
    exact ((P.exchange x (x-y) y 0).mpr (P.zero _).symm).symm)
  exact hz (h.symm.trans ((P.eq x y).mpr (P.unique hx hy hy hx
    (fun z' => hz (h.symm.trans ((P.eq _ _).mpr z'))) (h.trans (he.trans swap.symm))).1))

theorem origin (F : Probe D f) : f 0 = 0 := by
  have h := F.sub 0 0
  rwa [P.zero, (P.eq (f 0) _).mpr rfl] at h

theorem axes (F : Probe D f) (H : Probe D g)
    (cover : ∀ x, D x → f x = 0 ∨ g x = 0)
    {z : G} (hf : f z ≠ 0) (hg : g z ≠ 0) :
    (∃ p q, D p ∧ D q ∧ p-q = z ∧ f p = f z ∧ 0-g q = g z ∧ g p = 0 ∧ f q = 0) ∨
    (∃ p q, D p ∧ D q ∧ p-q = z ∧ 0-f q = f z ∧ g p = g z ∧ f p = 0 ∧ g q = 0) := by
  obtain ⟨p,q,hp,hq,rfl⟩ := P.full z (fun h => hf (h ▸ origin P F))
  rw [F.sub] at hf ⊢
  rw [H.sub] at hg ⊢
  rcases cover p hp with ep|ep <;> rcases cover q hq with eq|eq
  · exact False.elim (hf ((P.eq _ _).mpr (ep.trans eq.symm)))
  · exact Or.inr ⟨p,q,hp,hq,rfl,by rw [ep],by rw [eq,P.zero],ep,eq⟩
  · exact Or.inl ⟨p,q,hp,hq,rfl,by rw [eq,P.zero],by rw [ep],ep,eq⟩
  · exact False.elim (hg ((P.eq _ _).mpr (ep.trans eq.symm)))

theorem joint (F : Probe D f) (H : Probe D g)
    (cover : ∀ x, D x → f x = 0 ∨ g x = 0)
    {x y : G} (hx : D x) (hy : D y) (fx : f x ≠ 0) (gy : g y ≠ 0)
    {z : G} (fz : f z = 0) (gz : g z = 0) : z = 0 := by
  have gx := (cover x hx).resolve_left fx
  have fy := (cover y hy).resolve_right gy
  have other : ∀ t, t ≠ 0 → f t = 0 → g t = 0 →
      ∃ p q, D p ∧ D q ∧ p-q = (x-y)-t ∧ f q = 0-f x ∧ g p = 0-g y := by
    intro t ht ft gt
    have u : f ((x-y)-t) = f x := by rw [F.sub,ft,P.zero,F.sub,fy,P.zero]
    have v : g ((x-y)-t) = 0-g y := by rw [H.sub,gt,P.zero,H.sub,gx]
    rcases axes P F H cover (u ▸ fx : f ((x-y)-t) ≠ 0)
      (by rw [v]; exact fun h => gy ((P.eq _ _ |>.mp h).symm)) with h|h
    · obtain ⟨p,q,hp,hq,e,i,j,_⟩ := h
      have px := F.sep hx hp fx (i.trans u).symm
      have qy := H.sep hy hq gy (cancel P (j.trans v)).symm
      rw [← px,← qy] at e
      exact False.elim (ht (cancel P (e.symm.trans (P.zero _).symm)))
    · obtain ⟨p,q,hp,hq,e,i,j,_⟩ := h
      exact ⟨p,q,hp,hq,e,by rw [← i.trans u,negneg P],j.trans v⟩
  apply Classical.byContradiction
  intro bad
  obtain ⟨p,q,hp,hq,e,i,j⟩ := other z bad fz gz
  obtain ⟨r,s,hr,hs,e',i',j'⟩ := other (0-z)
    (fun h => bad ((P.eq _ _ |>.mp h).symm))
    (by rw [F.sub,origin P F,fz,P.zero]) (by rw [H.sub,origin P H,gz,P.zero])
  have pr := H.sep hp hr (by rw [j]; exact fun h => gy ((P.eq _ _ |>.mp h).symm)) (j.trans j'.symm)
  have qs := F.sep hq hs (by rw [i]; exact fun h => fx ((P.eq _ _ |>.mp h).symm)) (i.trans i'.symm)
  rw [pr,qs] at e
  exact odd P bad (cancel P (e.symm.trans e'))

theorem together (F : Probe D f) (H : Probe D g)
    (cover : ∀ x, D x → f x = 0 ∨ g x = 0)
    {x y : G} (hx : D x) (hy : D y) (fx : f x ≠ 0) (gy : g y ≠ 0)
    {r s : G} (u : f r = f s) (v : g r = g s) : r = s :=
  (P.eq _ _).mp (joint P F H cover hx hy fx gy
    (by rw [F.sub]; exact (P.eq _ _).mpr u) (by rw [H.sub]; exact (P.eq _ _).mpr v))

theorem reverse (a b : G) : 0-(a-b) = b-a := by
  have r := P.medial b b a b
  rw [(P.eq b b).mpr rfl,P.zero] at r
  exact r

theorem orient (F : Probe D f) (H : Probe D g)
    (cover : ∀ x, D x → f x = 0 ∨ g x = 0)
    {x y z : G} (hx : D x) (hy : D y) (fx : f x ≠ 0) (gy : g y ≠ 0)
    (fz : f z ≠ 0) (gz : g z = 0) : D z ∨ D (0-z) := by
  have u : f (z-y) = f z := by rw [F.sub,(cover y hy).resolve_right gy,P.zero]
  have v : g (z-y) = 0-g y := by rw [H.sub,gz]
  rcases axes P F H cover (u ▸ fz : f (z-y) ≠ 0)
    (by rw [v]; exact fun h => gy ((P.eq _ _ |>.mp h).symm)) with h|h
  · obtain ⟨p,q,hp,_,_,i,_,j,_⟩ := h
    exact Or.inl ((together P F H cover hx hy fx gy (i.trans u) (j.trans gz.symm)) ▸ hp)
  · obtain ⟨p,q,_,hq,_,i,_,_,j⟩ := h
    have hq' : q = 0-z := together P F H cover hx hy fx gy
      (by rw [F.sub,origin P F,← i.trans u,negneg P]) (by rw [H.sub,origin P H,gz,P.zero,j])
    exact Or.inr (hq' ▸ hq)

def Side (D : G → Prop) (f : G → G) (x : G) := D x ∧ f x ≠ 0

theorem tournament (F : Probe D f) (H : Probe D g)
    (cover : ∀ x, D x → f x = 0 ∨ g x = 0)
    {y : G} (hy : Side D g y) {a b : G} (ha : Side D f a) (hb : Side D f b)
    (hne : a ≠ b) : D (a-b) ∨ D (b-a) := by
  rw [← reverse P a b]
  exact orient P F H cover ha.1 hy.1 ha.2 hy.2
    (by rw [F.sub]; exact fun h => hne (F.sep ha.1 hb.1 ha.2 ((P.eq _ _).mp h)))
    (by rw [H.sub,(cover a ha.1).resolve_left ha.2,(cover b hb.1).resolve_left hb.2,P.zero])

theorem tail_unique {x a b : G} (hx : x ≠ 0) (ha : D a) (hb : D b)
    (h : D (a-x)) (k : D (b-x)) : a = b := by
  have t : ∀ u : G, u-(u-x) = x := fun u =>
    ((P.exchange _ _ _ _).mpr (P.zero (u-x)).symm : u-(u-x) = x-0).trans (P.zero x)
  exact (P.unique ha h hb k (fun e => hx ((t a).symm.trans ((P.eq _ _).mpr e)))
    ((t a).trans (t b).symm)).1

theorem three (F : Probe D f) (H : Probe D g)
    (cover : ∀ x, D x → f x = 0 ∨ g x = 0)
    {x y : G} (hx : Side D f x) (hy : Side D g y) :
    ∃ a b c, ∀ z, Side D f z → z = a ∨ z = b ∨ z = c := by
  have edge : ∀ {a b}, Side D f a → Side D f b → D (b-a) →
      ∃ c, ∀ z, Side D f z → z = a ∨ z = b ∨ z = c := by
    intro a b ha hb ab
    have force : ∀ z, Side D f z → z ≠ a → z ≠ b → D (a-z) := by
      intro z hz za zb
      exact (tournament P F H cover hy ha hz (Ne.symm za)).resolve_right
        (fun h => zb (tail_unique P (fun e => ha.2 (e ▸ origin P F)) hz.1 hb.1 h ab))
    by_cases ex : ∃ c, Side D f c ∧ c ≠ a ∧ c ≠ b
    · obtain ⟨c,hc,ca,cb⟩ := ex
      refine ⟨c, fun z hz => ?_⟩
      by_cases za : z = a
      · exact Or.inl za
      by_cases zb : z = b
      · exact Or.inr (Or.inl zb)
      by_cases zc : z = c
      · exact Or.inr (Or.inr zc)
      rcases tournament P F H cover hy hz hc zc with h|h
      · exact False.elim (za (tail_unique P (fun e => hc.2 (e ▸ origin P F)) hz.1 ha.1 h (force c hc ca cb)))
      · exact False.elim (ca (tail_unique P (fun e => hz.2 (e ▸ origin P F)) hc.1 ha.1 h (force z hz za zb)))
    · exact ⟨a,fun z hz => by
        by_cases za : z = a
        · exact Or.inl za
        exact Or.inr (Or.inl (Classical.byContradiction fun h => ex ⟨z,hz,za,h⟩))⟩
  by_cases ex : ∃ a, Side D f a ∧ a ≠ x
  · obtain ⟨a,ha,ax⟩ := ex
    rcases tournament P F H cover hy ha hx ax with h|h
    · exact ⟨x,a,edge hx ha h⟩
    · exact ⟨a,x,edge ha hx h⟩
  · exact ⟨x,x,x,fun z hz => Or.inl (Classical.byContradiction fun h => ex ⟨z,hz,h⟩)⟩

theorem opposite (F : Probe D f) (H : Probe D g)
    (cover : ∀ x, D x → f x = 0 ∨ g x = 0)
    {x y : G} (hx : Side D f x) (hy : Side D g y) :
    D (0-x) ∨ D (0-y) := by
  have u : f (x-(0-y)) = f x := by
    rw [F.sub,F.sub,origin P F,(cover y hy.1).resolve_right hy.2,P.zero,P.zero]
  have v : g (x-(0-y)) = g y := by
    rw [H.sub,H.sub,origin P H,(cover x hx.1).resolve_left hx.2,negneg P]
  rcases axes P F H cover (u ▸ hx.2 : f (x-(0-y)) ≠ 0) (v ▸ hy.2) with h|h
  · obtain ⟨p,q,_,hq,_,_,j,_,k⟩ := h
    have eq : q = 0-y := together P F H cover hx.1 hy.1 hx.2 hy.2
      (by rw [F.sub,origin P F,(cover y hy.1).resolve_right hy.2,P.zero,k])
      (by rw [H.sub,origin P H,← j.trans v,negneg P])
    exact Or.inr (eq ▸ hq)
  · obtain ⟨p,q,_,hq,_,i,_,_,j⟩ := h
    have eq : q = 0-x := together P F H cover hx.1 hy.1 hx.2 hy.2
      (by rw [F.sub,origin P F,← i.trans u,negneg P])
      (by rw [H.sub,origin P H,(cover x hx.1).resolve_left hx.2,P.zero,j])
    exact Or.inl (eq ▸ hq)

def Small (D : G → Prop) := ∃ a b c d e, ∀ z, D z →
  z = a ∨ z = b ∨ z = c ∨ z = d ∨ z = e

theorem bound (F : Probe D f) (H : Probe D g)
    (cover : ∀ x, D x → f x = 0 ∨ g x = 0)
    {x y : G} (hx : Side D f x) (hy : Side D g y)
    (sym : ∀ a, Side D f a → D (0-a)) : Small D := by
  have nx : x ≠ 0 := fun h => hx.2 (h ▸ origin P F)
  have flip : ∀ a, Side D f a → Side D f (0-a) := by
    intro a ha
    exact ⟨sym a ha,by rw [F.sub,origin P F]; exact fun e => ha.2 ((P.eq _ _).mp e).symm⟩
  have nd : ¬ D 0 := by
    intro h
    have no : ∀ {a b}, Side D f a → Side D f b → a ≠ b → ¬ D (a-b) := by
      intro a b ha hb ab hd
      have b0 := (P.unique ha.1 hb.1 hd h ab (P.zero _).symm).2
      exact hb.2 (b0 ▸ origin P F)
    exact (tournament P F H cover hy hx (flip x hx) (odd P nx)).elim
      (no hx (flip x hx) (odd P nx)) (no (flip x hx) hx (Ne.symm (odd P nx)))
  obtain ⟨c,d,e,rest⟩ := three P H F (fun z hz => (cover z hz).symm) hy hx
  refine ⟨x,0-x,c,d,e,fun z hz => ?_⟩
  by_cases fz : f z = 0
  · have gz : g z ≠ 0 := by
      intro gz
      have eq : z = 0 := together P F H cover hx.1 hy.1 hx.2 hy.2
        (fz.trans (origin P F).symm) (gz.trans (origin P H).symm)
      exact nd (eq ▸ hz)
    exact Or.inr (Or.inr (rest z ⟨hz,gz⟩))
  by_cases zx : z = x
  · exact Or.inl zx
  have h : z-x = (0-x)-(0-z) := by
    rw [P.medial,(P.eq 0 0).mpr rfl,reverse P]
  exact Or.inr (Or.inl (P.unique hz hx.1 (sym x hx) (sym z ⟨hz,fz⟩) zx h).1)

theorem rigidity (F : Probe D f) (H : Probe D g)
    (cover : ∀ x, D x → f x = 0 ∨ g x = 0)
    {x y : G} (hx : Side D f x) (hy : Side D g y) : Small D := by
  by_cases h : ∀ a, Side D f a → D (0-a)
  · exact bound P F H cover hx hy h
  apply bound P H F (fun z hz => (cover z hz).symm) hy hx
  intro v hv
  exact Classical.byContradiction fun bad =>
    h (fun u hu => (opposite P F H cover hu hv).resolve_right bad)

theorem same (A : Action D a) (B : Action D b)
    (h : ∀ x, D x → a x = b x) : a = b := by
  funext z
  by_cases hz : z = 0
  · exact (P.eq _ _).mp (hz ▸ origin P (probe P A B))
  obtain ⟨x,y,hx,hy,rfl⟩ := P.full z hz
  rw [A.sub,B.sub,h x hx,h y hy]

/-- Ordered nonzero differences of actions are unique for sets with six points or more. -/
theorem multiplierSidon (large : ¬ Small D) (A : Action D a) (B : Action D b)
    (C : Action D c) (E : Action D e) (ne : a ≠ b)
    (rel : ∀ x, D x → a x - b x = c x - e x) : a = c ∧ b = e := by
  have ac : a = c := by
    apply Classical.byContradiction
    intro bad
    have witness : ∀ {u}, Action D u → a ≠ u → ∃ x, Side D (fun z => a z-u z) x := by
      intro u U nu
      apply Classical.byContradiction
      intro no
      exact nu (same P A U fun z hz => (P.eq _ _).mp
        (Classical.byContradiction fun n => no ⟨z,hz,n⟩))
    obtain ⟨x,hx⟩ := witness B ne
    obtain ⟨y,hy⟩ := witness C bad
    apply large (rigidity P (probe P A B) (probe P A C) _ hx hy)
    intro z hz
    by_cases eq : a z = b z
    · exact Or.inl ((P.eq _ _).mpr eq)
    exact Or.inr ((P.eq _ _).mpr (P.unique (A.maps hz) (B.maps hz)
      (C.maps hz) (E.maps hz) eq (rel z hz)).1)
  subst c
  exact ⟨rfl,same P B E fun x hx => cancel P (rel x hx)⟩

#print axioms rigidity
#print axioms multiplierSidon
end Planar
