import CrossGrid

/-! Nine-point tiles in elementary abelian groups of exponent three. -/
namespace Nine
open CrossGrid
abbrev F := Fin 3
abbrev L := F × F
abbrev Z (k : Nat) := Fin k → F
variable {k : Nat}

structure Base (k : Nat) where
  x : F
  y : F
  w : F
  z : Z k

def plus (u v : Base k) : Base k :=
  ⟨u.x + v.x, u.y + v.y, u.w + v.w, fun h => u.z h + v.z h⟩

def origin (k : Nat) : Base k := ⟨0,0,0,fun _ => 0⟩

/-- The nine points are (T l, l), one for each pair of last coordinates.
For target (t,i,j) and complement point (u,l), the only possible tile
label is (i-l.1,j-l.2). Exact says there is exactly one such point. -/
def Tiles (T : L → Base k) (C : Base k → L → Prop) :=
  ∀ i j : F, Exact C (fun u l => plus u (T (i-l.1,j-l.2)))

def Rigid (C : Base k → L → Prop) :=
  ∀ (v : Base k) (a b : F), (∀ u i j,
    C (plus u v) (i+a,j+b) ↔ C u (i,j)) → v = origin k ∧ a = 0 ∧ b = 0

def inc (x : F) := x+1
def step (h : Fin k) (z : Z k) : Z k := fun i => if i = h then inc (z i) else z i
def mark (i : F) : F := if i = 0 then 1 else 0
def A (k : Nat) (l : L) : Base k := ⟨mark l.1,mark l.2,0,fun _ => 0⟩
def D (k : Nat) (l : L) : Base k := ⟨0,0,mark l.2,fun _ => 0⟩
def B (h : Fin k) (l : L) : Base k := ⟨0,0,0,fun i => if i=h then mark l.1 else 0⟩

theorem cyc (f : F → Prop) (h : ∀ x, f (inc x) ↔ f x) (x y : F) : f x ↔ f y := by
  rcases (show ∀ a b : F, b=a ∨ b=inc a ∨ b=inc (inc a) by decide) x y with e|e|e
  · rw [e]
  · rw [e,h]
  · rw [e,h,h]

theorem generate (f : Z k → Prop) (H : ∀ h z, f (step h z) ↔ f z) (x y : Z k) :
    f x ↔ f y := by
  let s (n : Nat) : Z k := fun i => if i.val < n then y i else x i
  have run (n : Nat) (hn : n ≤ k) : f (s n) ↔ f x := by
    induction n with
    | zero => simp [s]
    | succ n ih =>
      let h : Fin k := ⟨n,hn⟩
      let t (a : F) : Z k := fun i => if i=h then a else s n i
      have e (a) : step h (t a) = t (inc a) := by
        funext i
        by_cases hi : i=h <;> simp [step,t,hi]
      have eq := cyc (fun a => f (t a)) (fun a => by change f (t (inc a)) ↔ f (t a); rw [← e]; exact H h _) (y h) (s n h)
      have u : t (y h) = s (n+1) := by
        funext i
        by_cases hi : i=h
        · subst i; simp [t,s,h]
        · have ne : i.val ≠ n := fun a => hi (Fin.ext a)
          simp only [t,if_neg hi,s,show i.val < n+1 ↔ i.val < n by omega]
      have v : t (s n h) = s n := by
        funext i
        by_cases hi : i=h <;> simp [t,hi]
      rw [u,v] at eq
      exact eq.trans (ih (by omega))
  have e : s k = y := by funext i; simp [s,i.isLt]
  rw [← e] -- use the path ending at y
  exact (run k (by omega)).symm

def grid (k : Nat) : Grid F F F (Z k) where
  sx := inc
  sy := inc
  sw := inc
  steps := fun s => ∃ h, s = step h
  xgen := fun f h => cyc f (fun x => by
    have a := (h (inc (inc x))).trans (h x)
    rw [show inc (inc (inc (inc x))) = inc x from
      (show ∀ t, inc (inc (inc (inc t))) = inc t by decide) x] at a
    exact a)
  ygen := cyc
  wgen := cyc
  zgen := fun f H => generate f (fun h => H _ ⟨h,rfl⟩)

theorem shift (x i p : F) : x + mark (i-p) = if p=i then inc x else x :=
  (show ∀ x i p : F, x + mark (i-p) = if p=i then inc x else x by decide) x i p

theorem ma (u : Base k) (i j : F) (l : L) :
    plus u (A k (i-l.1,j-l.2)) =
    ⟨if l.1=i then inc u.x else u.x, if l.2=j then inc u.y else u.y,u.w,u.z⟩ := by
  simp [plus,A,shift]
theorem md (u : Base k) (i j : F) (l : L) :
    plus u (D k (i-l.1,j-l.2)) =
    ⟨u.x,u.y,if l.2=j then inc u.w else u.w,u.z⟩ := by
  simp [plus,D,shift]
theorem mb (h : Fin k) (u : Base k) (i j : F) (l : L) :
    plus u (B h (i-l.1,j-l.2)) =
    ⟨u.x,u.y,u.w,if l.1=i then step h u.z else u.z⟩ := by
  simp only [plus,B,Fin.add_zero]
  congr 1
  funext r
  by_cases hr : r=h <;> by_cases hp : l.1=i <;> simp [step,hr,shift,hp] <;> rfl

variable {C : Base k → L → Prop}
theorem impossible (R : Rigid C) (a : Tiles (A k) C) (d : Tiles (D k) C)
    (b : ∀ h, Tiles (B h) C) : False := by
  unfold Tiles Exact at a d b
  simp only [ma,Base.mk.injEq] at a
  simp only [md,Base.mk.injEq] at d
  simp only [mb,Base.mk.injEq] at b
  have third (x y : F) : ∃ z, x ≠ z ∧ y ≠ z := by
    rcases (show ∀ i j : F, (i ≠ 0 ∧ j ≠ 0) ∨ (i ≠ 1 ∧ j ≠ 1) ∨ (i ≠ 2 ∧ j ≠ 2)
      by decide) x y with e|e|e
    · exact ⟨0,e⟩
    · exact ⟨1,e⟩
    · exact ⟨2,e⟩
  have out := shorter (grid k) (fun x y w z l => C ⟨x,y,w,z⟩ l) third
    (show ∀ x y, inc x = inc y → x=y by decide)
  have short : (∀ x y w z l, C ⟨x,inc y,w,z⟩ l ↔ C ⟨x,y,w,z⟩ l) ∨
      (∀ x y w z l, C ⟨inc x,y,w,z⟩ l ↔ C ⟨x,y,w,z⟩ l) := by
    apply out
    · intro w z i j
      constructor
      · rintro ⟨x,y⟩
        obtain ⟨⟨r,s,t,v⟩,l,h,e⟩ := (a i j).1 ⟨x,y,w,z⟩
        simp only [Base.mk.injEq] at e
        obtain ⟨ex,ey,rfl,rfl⟩ := e
        exact ⟨(r,s),l,h,Prod.ext ex ey⟩
      · rintro ⟨x,y⟩ l ⟨r,s⟩ m hl hm e
        have v := (a i j).2 _ _ _ _ hl hm ⟨congrArg Prod.fst e,congrArg Prod.snd e,rfl,rfl⟩
        exact ⟨Prod.ext (congrArg Base.x v.1) (congrArg Base.y v.1),v.2⟩
    · intro x y z j
      constructor
      · intro w
        obtain ⟨⟨r,s,t,v⟩,l,h,e⟩ := (d 0 j).1 ⟨x,y,w,z⟩
        simp only [Base.mk.injEq] at e
        obtain ⟨rfl,rfl,ew,rfl⟩ := e
        exact ⟨t,l,h,ew⟩
      · intro u l v m hl hm e
        have t := (d 0 j).2 _ _ _ _ hl hm ⟨rfl,rfl,e,rfl⟩
        exact ⟨congrArg Base.w t.1,t.2⟩
    · rintro _ ⟨h,rfl⟩ x y w i
      constructor
      · intro z
        obtain ⟨⟨r,s,t,v⟩,l,hl,e⟩ := (b h i 0).1 ⟨x,y,w,z⟩
        simp only [Base.mk.injEq] at e
        obtain ⟨rfl,rfl,rfl,ez⟩ := e
        exact ⟨v,l,hl,ez⟩
      · intro u l v m hl hm e
        have t := (b h i 0).2 _ _ _ _ hl hm ⟨rfl,rfl,rfl,e⟩
        exact ⟨congrArg Base.z t.1,t.2⟩
  rcases short with h|h
  · have e := R ⟨0,1,0,fun _ => 0⟩ 0 0 (fun u i j => by
      simpa [plus,inc] using h u.x u.y u.w u.z (i,j))
    simp [origin] at e
  · have e := R ⟨1,0,0,fun _ => 0⟩ 0 0 (fun u i j => by
      simpa [plus,inc] using h u.x u.y u.w u.z (i,j))
    simp [origin] at e

def graph (p q : Base k → F) (u : Base k) (l : L) := l = (p u,q u)
def Perm {U : Type} (f : U → U) := (∀ t, ∃ u, f u = t) ∧ Inj f

theorem liftGraph {p q : Base k → F} {T : L → Base k}
    (h : ∀ i j : F, Perm (fun u => plus u (T (i-p u,j-q u)))) :
    Tiles T (graph p q) := by
  intro i j
  constructor
  · intro t
    obtain ⟨u,e⟩ := (h i j).1 t
    exact ⟨u,(p u,q u),rfl,e⟩
  · intro u l v m hl hm e
    unfold graph at hl hm
    subst l m
    have eq := (h i j).2 u v e
    subst v
    exact ⟨rfl,rfl⟩

def move (i p x : F) := if p=i then inc x else x
def back (i p x : F) := if p=i then x-1 else x
@[simp] theorem mbk (i p x : F) : move i p (back i p x) = x :=
  (show ∀ a b c, move a b (back a b c) = c by decide) i p x
@[simp] theorem bkm (i p x : F) : back i p (move i p x) = x :=
  (show ∀ a b c, back a b (move a b c) = c by decide) i p x

theorem permInv {U : Type} (f g : U → U) (r : ∀ x, f (g x) = x)
    (l : ∀ x, g (f x) = x) : Perm f :=
  ⟨fun t => ⟨g t,r t⟩,fun u v e => (l u).symm.trans ((congrArg g e).trans (l v))⟩

theorem crossOK (p : F → F → Z k → F) (q : F → F → Z k → F)
    (switch : ∀ w z, (∀ y, p y w z = 0) ∨ (∀ x, q x w z = 0)) :
    Tiles (A k) (graph (fun u => p u.y u.w u.z) (fun u => q u.x u.w u.z)) := by
  apply liftGraph
  intro i j
  simp only [show ∀ (u : Base k) (r s : F), plus u (A k (i-r,j-s)) = Base.mk (move i r u.x) (move j s u.y) u.w u.z from fun u r s => ma u i j (r,s)]
  let f (w : F) (z : Z k) (v : F × F) :=
    (move i (p v.2 w z) v.1, move j (q v.1 w z) v.2)
  have good (w z) : Perm (f w z) := by
    rcases switch w z with e|e
    · apply permInv _ (fun v => (back i 0 v.1,back j (q (back i 0 v.1) w z) v.2))
      · intro v; simp [f,e]
      · intro v; simp [f,e]
    · apply permInv _ (fun v => (back i (p (back j 0 v.2) w z) v.1,back j 0 v.2))
      · intro v; simp [f,e]
      · intro v; simp [f,e]
  constructor
  · rintro ⟨x,y,w,z⟩
    obtain ⟨⟨r,s⟩,e⟩ := (good w z).1 (x,y)
    exact ⟨⟨r,s,w,z⟩,congrArg (fun v : F × F => Base.mk v.1 v.2 w z) e⟩
  · rintro ⟨x,y,w,z⟩ ⟨r,s,t,v⟩ e
    simp only [Base.mk.injEq] at e
    obtain ⟨ex,ey,rfl,rfl⟩ := e
    exact congrArg (fun a : F × F => Base.mk a.1 a.2 w z)
      ((good _ _).2 (x,y) (r,s) (Prod.ext ex ey))

theorem verticalOK (p : Base k → F) (q : F → Z k → F) :
    Tiles (D k) (graph p (fun u => q u.x u.z)) := by
  apply liftGraph
  intro i j
  simp only [show ∀ (u : Base k) (r s : F), plus u (D k (i-r,j-s)) = Base.mk u.x u.y (move j s u.w) u.z from fun u r s => md u i j (r,s)]
  change Perm (fun u : Base k => Base.mk u.x u.y (move j (q u.x u.z) u.w) u.z)
  apply permInv _ (fun u => ⟨u.x,u.y,back j (q u.x u.z) u.w,u.z⟩) <;> intro u <;> simp

def undo (h : Fin k) (z : Z k) : Z k := fun i => if i=h then z i-1 else z i

theorem armOK (h : Fin k) (p : F → F → Z k → F) (q : Base k → F)
    (stable : ∀ y w z, p y w (step h z) = p y w z) :
    Tiles (B h) (graph (fun u => p u.y u.w u.z) q) := by
  have r (z : Z k) : step h (undo h z) = z := by
    funext i
    by_cases hi : i=h <;> simp [step,undo,hi,inc,show ∀ a : F, a-1+1=a by decide]
  have l (z : Z k) : undo h (step h z) = z := by
    funext i
    by_cases hi : i=h <;> simp [step,undo,hi,inc,show ∀ a : F, a+1-1=a by decide]
  have inv (y w z) : p y w (undo h z) = p y w z := by rw [← stable y w (undo h z),r]
  apply liftGraph
  intro i j
  simp only [show ∀ (u : Base k) (r s : F), plus u (B h (i-r,j-s)) = Base.mk u.x u.y u.w (if r=i then step h u.z else u.z) from fun u r s => mb h u i j (r,s)]
  apply permInv _ (fun u => ⟨u.x,u.y,u.w,if p u.y u.w u.z=i then undo h u.z else u.z⟩)
  · intro u
    by_cases e : p u.y u.w u.z=i <;> simp [e,inv,r]
  · intro u
    by_cases e : p u.y u.w u.z=i <;> simp [e,stable,l]

noncomputable section
open Classical

def fstBit (P : Z k → Prop) (y w : F) (z : Z k) : F :=
  if y=0 ∧ w=0 ∧ P z then 1 else 0
def sndBit (Q : F → Prop) (t : Z k) (x w : F) (z : Z k) : F :=
  if x=0 ∧ Q w ∧ z=t then 1 else 0
def witness (P : Z k → Prop) (Q : F → Prop) (t : Z k) :=
  graph (fun u => fstBit P u.y u.w u.z) (fun u => sndBit Q t u.x u.w u.z)

theorem noDrift (a : F) (v : Base k) (f : Base k → F)
    (small : ∀ u, f u ≠ 2) (e : ∀ u, f (plus u v) = f u + a) : a = 0 := by
  let u := origin k
  have t := small (plus u v)
  have r := small (plus (plus u v) v)
  rw [e] at t
  rw [e,e] at r
  exact (show ∀ x y : F, x ≠ 2 → x+y ≠ 2 → x+y+y ≠ 2 → y=0 by decide)
    (f u) a (small u) t r

theorem rigid (P : Z k → Prop) (Q : F → Prop) (t : Z k)
    (hp : P (fun _ => 0)) (hq : ∃ w, Q w) : Rigid (witness P Q t) := by
  intro v a b H
  let p := fun u : Base k => fstBit P u.y u.w u.z
  let q := fun u : Base k => sndBit Q t u.x u.w u.z
  have eq (u) : (p (plus u v),q (plus u v)) = (p u+a,q u+b) :=
    ((H u (p u) (q u)).mpr rfl : (p u+a,q u+b) = (p (plus u v),q (plus u v))).symm
  have ep (u) : p (plus u v) = p u+a := congrArg Prod.fst (eq u)
  have eq' (u) : q (plus u v) = q u+b := congrArg Prod.snd (eq u)
  have ha := noDrift a v p (by intro u; unfold p fstBit; split <;> decide) ep
  have hb := noDrift b v q (by intro u; unfold q sndBit; split <;> decide) eq'
  subst a b
  obtain ⟨w,hw⟩ := hq
  have h := ep (origin k)
  have g := eq' ⟨0,0,w,t⟩
  have zadd : ∀ i : F, 0+i=i := by decide
  simp [origin,plus,p,fstBit,hp,zadd] at h
  simp [plus,q,sndBit,hw,zadd] at g
  have hz : v.z = fun _ => 0 := by
    funext i
    exact (show ∀ x y : F, x+y=x → y=0 by decide) (t i) (v.z i) (congrFun g.2.2 i)
  exact ⟨by cases v; rw [origin,Base.mk.injEq]; exact ⟨g.1,h.1,h.2.1,hz⟩,rfl,rfl⟩

theorem deletionA (k : Nat) : ∃ C : Base k → L → Prop,
    Rigid C ∧ Tiles (D k) C ∧ ∀ i, Tiles (B i) C := by
  refine ⟨witness (fun _ => True) (fun _ => True) (fun _ => 0),
    rigid _ _ _ trivial ⟨0,trivial⟩,?_,?_⟩
  · exact verticalOK _ (fun x z => sndBit (fun _ => True) (fun _ => 0) x 0 z)
  · intro i
    exact armOK i (fstBit (fun _ => True)) _ (fun _ _ _ => rfl)

theorem deletionD (k : Nat) : ∃ C : Base k → L → Prop,
    Rigid C ∧ Tiles (A k) C ∧ ∀ i, Tiles (B i) C := by
  refine ⟨witness (fun _ => True) (fun w => w ≠ 0) (fun _ => 0),
    rigid _ _ _ trivial ⟨1,by decide⟩,?_,?_⟩
  · apply crossOK (fstBit (fun _ => True)) (sndBit (fun w => w ≠ 0) (fun _ => 0))
    intro w z
    by_cases e : w=0
    · right; intro x; simp [sndBit,e]
    · left; intro y; simp [fstBit,e]
  · intro i
    exact armOK i (fstBit (fun _ => True)) _ (fun _ _ _ => rfl)

theorem deletionB (h : Fin k) : ∃ C : Base k → L → Prop,
    Rigid C ∧ Tiles (A k) C ∧ Tiles (D k) C ∧ ∀ i, i ≠ h → Tiles (B i) C := by
  let t : Z k := fun r => if r=h then 1 else 0
  let P := fun z : Z k => z h = 0
  refine ⟨witness P (fun _ => True) t,rigid _ _ _ rfl ⟨0,trivial⟩,?_,?_,?_⟩
  · apply crossOK (fstBit P) (sndBit (fun _ => True) t)
    intro w z
    by_cases e : z=t
    · left; intro y; simp [fstBit,P,e,t]
    · right; intro x; simp [sndBit,e]
  · exact verticalOK _ (fun x z => sndBit (fun _ => True) t x 0 z)
  · intro i hi
    apply armOK i (fstBit P)
    intro y w z
    simp [fstBit,P,step,Ne.symm hi]

end

/-- For every k, a minimal incompatible family of k+2 nine-point tiles
in the (k+5)-dimensional vector space over F₃. -/
theorem unbounded (k : Nat) :
    ∃ T : Fin (k+2) → L → Base k,
      (∀ i j, T i = T j → i = j) ∧
      (∀ i, ∃ C, Rigid C ∧ ∀ j, j ≠ i → Tiles (T j) C) ∧
      ¬ ∃ C, Rigid C ∧ ∀ j, Tiles (T j) C := by
  let T : Fin (k+2) → L → Base k := Fin.cases (A k) (Fin.cases (D k) B)
  have ta : T 0 = A k := rfl
  have td : T (Fin.succ 0) = D k := rfl
  have tb (i : Fin k) : T i.succ.succ = B i := by simp [T]
  have bad : ¬ ∃ C, Rigid C ∧ ∀ j, Tiles (T j) C := by
    rintro ⟨C,r,h⟩
    apply impossible r
    · rw [← ta]; exact h _
    · rw [← td]; exact h _
    · intro i; rw [← tb]; exact h _
  have good (i) : ∃ C, Rigid C ∧ ∀ j, j ≠ i → Tiles (T j) C := by
    refine Fin.cases ?_ (fun v => Fin.cases ?_ (fun h => ?_) v) i
    · obtain ⟨C,r,d,b⟩ := deletionA k
      refine ⟨C,r,?_⟩
      intro j
      refine Fin.cases (fun e => False.elim (e rfl)) (fun v => Fin.cases ?_ (fun l _ => ?_) v) j
      · rw [td]; exact fun _ => d
      · rw [tb]; exact b l
    · obtain ⟨C,r,a,b⟩ := deletionD k
      refine ⟨C,r,?_⟩
      intro j
      refine Fin.cases ?_ (fun v => Fin.cases (fun e => False.elim (e rfl)) (fun l _ => ?_) v) j
      · rw [ta]; exact fun _ => a
      · rw [tb]; exact b l
    · obtain ⟨C,r,a,d,b⟩ := deletionB h
      refine ⟨C,r,?_⟩
      intro j
      refine Fin.cases ?_ (fun v => Fin.cases ?_ (fun l ne => ?_) v) j
      · rw [ta]; exact fun _ => a
      · rw [td]; exact fun _ => d
      · rw [tb]; exact b l (fun e => ne (congrArg (fun s => Fin.succ (Fin.succ s)) e))
  refine ⟨T,?_,good,bad⟩
  intro i j e
  apply Classical.byContradiction
  intro h
  obtain ⟨C,r,g⟩ := good i
  apply bad
  refine ⟨C,r,?_⟩
  intro l
  by_cases f : l=i
  · rw [f,e]; exact g j (Ne.symm h)
  · exact g l f

#print axioms Nine.unbounded
end Nine

