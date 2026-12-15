module

public import Base

@[expose] public section

/-!
A direct version of the six-word argument in Bhandari–Khetan §3.
Fix the first two directions. Two further directions are twins if their
contact pairs have the same projection onto those two coordinates.
-/
set_option autoImplicit false
namespace Contact399
open Finset
variable {n : ℕ} {C : Finset (W n)} {q r x y z A D B E X Y : W n}
  {a b c i j k : Fin n}

def Outside (a b c i : Fin n) : Prop := i ≠ a ∧ i ≠ b ∧ i ≠ c
def Same (a b c : Fin n) (q r : W n) : Prop :=
  ∀ i, Outside a b c i → q i = r i

def Triple (C : Finset (W n)) (q : W n) (a b c : Fin n) : Prop :=
  PairAt C q a ∧ PairAt C q b ∧ PairAt C q c

def Twin (C : Finset (W n)) (q : W n) (a b c : Fin n) : Prop :=
  ∃ j, Outside a b c j ∧ PairAt C q j ∧
    ∀ x, Touch C q c x → ∃ y, Touch C q j y ∧ y a = x a ∧ y b = x b

/-- Rows A,D,B,E,X,Y have normalized projections 012,021,101,202,110,220.
The actual symbol labels at each of the three coordinates are arbitrary. -/
structure Frame (C : Finset (W n)) (q : W n) (a b c : Fin n)
    (A D B E X Y : W n) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  ta : Touch C q a A
  td : Touch C q a D
  tb : Touch C q b B
  te : Touch C q b E
  tx : Touch C q c X
  ty : Touch C q c Y
  xa : X a ≠ Y a
  xb : X b ≠ Y b
  ca : A c ≠ D c
  ba : B a = X a
  ea : E a = Y a
  ax : A b = X b
  dy : D b = Y b
  ae : A c = E c
  db : D c = B c

theorem orient (h : Trifferent C) (hi : PairAt C q i) (hj : PairAt C q j)
    (hij : i ≠ j) (hx : x j ≠ q j) (hy : y j ≠ q j) (hne : x j ≠ y j) :
    ∃ u v, Touch C q i u ∧ Touch C q i v ∧ u ≠ v ∧ u j = x j ∧ v j = y j := by
  obtain ⟨u,v,hu,hv,hn⟩ := hi
  have hne' := opposite h hu hv hn hj hij
  have hh := hu.miss _ hij.symm
  have hh' := hv.miss _ hij.symm
  rcases two _ _ _ _ hx hh hh' with e | e | e
  · exact ⟨u,v,hu,hv,hn,e.symm,by omega⟩
  · exact ⟨v,u,hv,hu,hn.symm,e.symm,by omega⟩
  · contradiction

theorem frame_exists (h : Trifferent C) (t : Triple C q a b c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∃ A D B E X Y, Frame C q a b c A D B E X Y := by
  obtain ⟨X,Y,hx,hy,hxy⟩ := t.2.2
  have xa := opposite h hx hy hxy t.1 ac.symm
  have xb := opposite h hx hy hxy t.2.1 bc.symm
  obtain ⟨A,D,ha,hd,had,ax,dy⟩ :=
    orient h t.1 t.2.1 ab (hx.miss _ bc) (hy.miss _ bc) xb
  obtain ⟨B,E,hb,he,hbe,ba,ea⟩ :=
    orient h t.2.1 t.1 ab.symm (hx.miss _ ac) (hy.miss _ ac) xa
  have ca := opposite h ha hd had t.2.2 ac
  have cb := opposite h hb he hbe t.2.2 bc
  have cab : A c ≠ B c := by
    obtain ⟨i,hr⟩ := h A ha.mem B hb.mem X hx.mem (ha.ne hb ab) (ha.ne hx ac) (hb.ne hx bc)
    by_cases e : i = a
    · subst i; exact False.elim (hr.2.2 ba)
    by_cases f : i = b
    · subst i; exact False.elim (hr.2.1 ax)
    by_cases g : i = c
    · subst i; exact hr.1
    exact False.elim (three _ _ _ _ (ha.miss _ e) (hb.miss _ f) (hx.miss _ g) hr)
  have := ha.miss c ac.symm
  have := hd.miss c ac.symm
  have := hb.miss c bc.symm
  have := he.miss c bc.symm
  exact ⟨A,D,B,E,X,Y,ab,ac,bc,ha,hd,hb,he,hx,hy,xa,xb,ca,ba,ea,ax,dy,by omega,by omega⟩

theorem Frame.flip (s : Frame C q a b c A D B E X Y) : Frame C q a b c D A E B Y X :=
  ⟨s.ab,s.ac,s.bc,s.td,s.ta,s.te,s.tb,s.ty,s.tx,s.xa.symm,s.xb.symm,s.ca.symm,
    s.ea,s.ba,s.dy,s.ax,s.db,s.ae⟩

/-- Change the mask from 000 to 122, with the same six contacts regrouped. -/
def Other (q r : W n) (a b c : Fin n) (A X Y : W n) : Prop :=
  Same a b c q r ∧ r a = X a ∧ r b = Y b ∧ r c = A c

theorem Frame.exists_other (s : Frame C q a b c A D B E X Y) :
    ∃ r, Other q r a b c A X Y := by
  refine ⟨fun i => if i = a then X a else if i = b then Y b else
    if i = c then A c else q i, ?_, by simp, by simp [s.ab.symm], by simp [s.ac.symm,s.bc.symm]⟩
  intro i hi
  simp [hi.1, hi.2.1, hi.2.2]

def Avoid (a b c : Fin n) (q x : W n) : Prop :=
  ∀ i, Outside a b c i → x i ≠ q i

theorem Frame.rows (s : Frame C q a b c A D B E X Y) :
    Avoid a b c q A ∧ Avoid a b c q D ∧ Avoid a b c q B ∧
    Avoid a b c q E ∧ Avoid a b c q X ∧ Avoid a b c q Y :=
  ⟨fun i hi => s.ta.miss i hi.1,fun i hi => s.td.miss i hi.1,
   fun i hi => s.tb.miss i hi.2.1,fun i hi => s.te.miss i hi.2.1,
   fun i hi => s.tx.miss i hi.2.2,fun i hi => s.ty.miss i hi.2.2⟩

theorem Frame.regroup (s : Frame C q a b c A D B E X Y) (o : Other q r a b c A X Y) :
    Touch C r a B ∧ Touch C r a X ∧ Touch C r b D ∧
    Touch C r b Y ∧ Touch C r c A ∧ Touch C r c E := by
  obtain ⟨ho,ra,rb,rc⟩ := o
  have aux (w : W n) (i : Fin n) (hm : w ∈ C) (hv : Avoid a b c q w)
      (hi : w i = r i) (ha : a ≠ i → w a ≠ r a)
      (hb : b ≠ i → w b ≠ r b) (hc : c ≠ i → w c ≠ r c) : Touch C r i w := by
    refine ⟨hm,hi,fun u hu => ?_⟩
    by_cases e : u = a
    · subst u; exact ha hu
    by_cases f : u = b
    · subst u; exact hb hu
    by_cases g : u = c
    · subst u; exact hc hu
    rw [← ho _ ⟨e,f,g⟩]
    exact hv _ ⟨e,f,g⟩
  obtain ⟨va,vd,vb,ve,vx,vy⟩ := s.rows
  have := s.tx.miss a s.ac
  have := s.ty.miss b s.bc
  have := s.ta.miss c s.ac.symm
  have := s.xa
  have := s.xb
  have := s.ca
  have := s.ba
  have := s.ea
  have := s.ax
  have := s.dy
  have := s.ae
  have := s.db
  have := s.ta.hit
  have := s.td.hit
  have := s.tb.hit
  have := s.te.hit
  have := s.tx.hit
  have := s.ty.hit
  refine ⟨aux B a s.tb.mem vb ?_ ?_ ?_ ?_,aux X a s.tx.mem vx ?_ ?_ ?_ ?_,
    aux D b s.td.mem vd ?_ ?_ ?_ ?_,aux Y b s.ty.mem vy ?_ ?_ ?_ ?_,
    aux A c s.ta.mem va ?_ ?_ ?_ ?_,aux E c s.te.mem ve ?_ ?_ ?_ ?_⟩ <;> grind only

theorem Frame.alternatives (s : Frame C q a b c A D B E X Y) (h : Trifferent C)
    (t : Triple C r a b c) (ho : Same a b c q r) :
    q = r ∨ Other q r a b c A X Y ∨ Other q r a b c D Y X := by
  have aux (w : W n) (hm : w ∈ C) (hv : Avoid a b c q w) :
      w a = r a ∨ w b = r b ∨ w c = r c := by
    obtain ⟨i,hi⟩ := hole h t.1 hm
    by_contra! hn
    have hi' : Outside a b c i := by unfold Outside; grind only
    exact hv _ hi' (hi.trans (ho _ hi').symm)
  obtain ⟨va,vd,vb,ve,vx,vy⟩ := s.rows
  have := aux A s.ta.mem va
  have := aux D s.td.mem vd
  have := aux B s.tb.mem vb
  have := aux E s.te.mem ve
  have := aux X s.tx.mem vx
  have := aux Y s.ty.mem vy
  have := s.tx.miss a s.ac
  have := s.ty.miss a s.ac
  have := s.tx.miss b s.bc
  have := s.ty.miss b s.bc
  have := s.ta.miss c s.ac.symm
  have := s.td.miss c s.ac.symm
  have := s.xa
  have := s.xb
  have := s.ca
  have := s.ba
  have := s.ea
  have := s.ax
  have := s.dy
  have := s.ae
  have := s.db
  have := s.ta.hit
  have := s.td.hit
  have := s.tb.hit
  have := s.te.hit
  have := s.tx.hit
  have := s.ty.hit
  have eq : q a = r a → q b = r b → q c = r c → q = r := by
    intro ha hb hc
    funext i
    by_cases he : Outside a b c i
    · exact ho i he
    unfold Outside at he
    grind only
  unfold Other
  grind only
end Contact399
