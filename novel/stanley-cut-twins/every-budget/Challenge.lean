module
public import Init
@[expose] public section
/-! # Restricted U-polynomials
The two statements below use ordinary unlabelled partitions. All definitions
they need occur before the proof section. Both proofs are retained to keep the
entire submission free of admissions, including this statement module. -/
namespace UnitGap
abbrev H := Nat → Nat
def sum {α : Type} (l : List α) (f : α → Int) := (l.map f).sum
/-- A rooted tree expression. Glue identifies just the two roots.
    Stem adds one edge to a fresh root. -/
inductive T where
  | dot
  | glue (a b : T)
  | stem (a : T)
open T
def edges : T → Nat
  | dot => 0
  | glue a b => edges a + edges b
  | stem a => edges a + 1
abbrev Raw := Nat × List Nat
def bridge (a b : T) := glue a (stem b)
def degree : T → Nat
  | dot => 0
  | glue a b => degree a + degree b
  | stem _ => 1
def interior : T → Nat
  | dot => 0
  | glue a b => max (interior a) (interior b)
  | stem a => max (degree a + 1) (interior a)
def peak (a : T) := max (degree a) (interior a)
/-- Rooted unordered trees are forests of children under a single root.
    The equations are exactly the commutative monoid laws on each forest. -/
inductive RootIso : T → T → Prop where
  | refl (a) : RootIso a a
  | sym {a b} : RootIso a b → RootIso b a
  | trans {a b c} : RootIso a b → RootIso b c → RootIso a c
  | comm (a b) : RootIso (glue a b) (glue b a)
  | assoc (a b c) : RootIso (glue (glue a b) c) (glue a (glue b c))
  | unit (a) : RootIso (glue a dot) a
  | glueIso {a b c d} : RootIso a b → RootIso c d → RootIso (glue a c) (glue b d)
  | child {a b} : RootIso a b → RootIso (stem a) (stem b)

/-- Unrooted isomorphism additionally allows moving the root over an edge. -/
inductive Iso : T → T → Prop where
  | rooted {a b} : RootIso a b → Iso a b
  | slide (a b) : Iso (bridge a b) (bridge b a)
  | sym {a b} : Iso a b → Iso b a
  | trans {a b c} : Iso a b → Iso b c → Iso a c
open scoped Classical
noncomputable def indicator (k : Nat) (p : H) (g : Nat) (q : H) : Int :=
  if g=k ∧ q=p then 1 else 0
/-- One Boolean per edge. The two sets of edges in a glue are disjoint.
    In a stem, true deletes its new edge. -/
def Mask : T → Type
  | dot => Unit
  | glue a b => Mask a × Mask b
  | stem a => Mask a × Bool
def masks : (a : T) → List (Mask a)
  | dot => [()]
  | glue a b => (masks a).flatMap fun x => (masks b).map (fun y => (x,y))
  | stem a => (masks a).flatMap fun x => [(x,false),(x,true)]
noncomputable def hit {α : Type} (x y : α) : Int := if x=y then 1 else 0
/-- First entry = size minus one of the component at the root.
    Second entry = sizes of the remaining components. -/
def parts : (a : T) → Mask a → Raw
  | dot, _ => (0,[])
  | glue a b, (x,y) =>
    let p := parts a x
    let q := parts b y
    (p.1+q.1,p.2++q.2)
  | stem a, (x,d) =>
    let p := parts a x
    if d then (0,(p.1+1)::p.2) else (p.1+1,p.2)
def deleted : (a : T) → Mask a → Nat
  | dot, _ => 0
  | glue a b, (x,y) => deleted a x + deleted b y
  | stem a, (x,d) => deleted a x + if d then 1 else 0
def partition (a : T) (x : Mask a) : H :=
  fun i => (((parts a x).1+1) :: (parts a x).2).count i
noncomputable def maskCoeff (a : T) (k : Nat) (p : H) :=
  sum (masks a) fun x => indicator k p (deleted a x) (partition a x)
def Fits (d k n : Nat) : Prop :=
  (k ≤ 3*d → 3*n+2 + 10*(d*d) = 9*(k*d)) ∧
  (3*d ≤ k → 3*n+2 + 28*(d*d) = 15*(k*d))
def predicted (m : Nat) := (if m%2=0 then 6 else 9) * 2^(m/2) - 2
/-- Order, maximum degree, unrooted nonisomorphism, equality of ALL
    partition counts through m cuts, then a specified unit difference. -/
def Twins (n m : Nat) : Prop :=
  ∃ a b : T, edges a+1=n ∧ edges b+1=n ∧ peak a ≤ 7 ∧ peak b ≤ 7 ∧
    ¬ Iso a b ∧ (∀ k ≤ m, ∀ p : H, maskCoeff a k p = maskCoeff b k p) ∧
    ∃ p : H, maskCoeff a (m+1) p = maskCoeff b (m+1) p + 1
/-- Uniform refutation of Conjecture 15. -/
def Refutation : Prop := ∀ m : Nat, 5 ≤ m → ∃ n : Nat, n < predicted m ∧ Twins n m
/-- Unit coefficient separation for all orders from the explicit threshold. -/
def Separation : Prop := ∀ m : Nat, 2 ≤ m →
  ∃ N t : Nat, 2*2^t ≤ m+2 ∧ m+2 < 4*2^t ∧ Fits (2^t) (m+2) N ∧
    40*(3*N+2) ≤ 81*((m+2)*(m+2)) ∧ ∀ n ≥ N, Twins n m
end UnitGap
/-! ## Proof section -/
/-! ## Base -/
namespace UnitGap
open T
set_option autoImplicit false
set_option maxHeartbeats 4000000
def atom (i : Nat) : H := fun j => if j = i then 1 else 0
def plus (a b : H) : H := fun i => a i + b i
def nilH : H := fun _ => 0
structure S where
  g : Nat
  r : Nat
  p : H
@[ext] theorem S.eq {a b : S} (hg : a.g=b.g) (hr : a.r=b.r) (hp : ∀ i, a.p i=b.p i) : a=b := by
  cases a; cases b; simp_all; exact funext hp
def join (a b : S) : S := ⟨a.g+b.g,a.r+b.r,plus a.p b.p⟩
def keep (a : S) : S := ⟨a.g,a.r+1,a.p⟩
def cut (a : S) : S := ⟨a.g+1,0,plus a.p (atom (a.r+1))⟩
def close (a : S) : H := plus a.p (atom (a.r+1))
def base (n : Nat) : S := ⟨0,n,nilH⟩
variable {α β : Type}
@[simp] theorem snil (f : α → Int) : sum [] f = 0 := rfl
@[simp] theorem scons (x : α) (l : List α) (f : α → Int) :
    sum (x::l) f = f x + sum l f := by simp [sum]
@[simp] theorem szero (l : List α) : sum l (fun _ => 0) = 0 := by induction l <;> simp_all
theorem sadd (l : List α) (f h : α → Int) :
    sum l (fun x => f x + h x) = sum l f + sum l h := by
  induction l <;> simp_all <;> omega
theorem ssub (l : List α) (f h : α → Int) :
    sum l (fun x => f x - h x) = sum l f - sum l h := by
  induction l <;> simp_all <;> omega
theorem swap (l : List α) (m : List β) (f : α → β → Int) :
    sum l (fun x => sum m (f x)) = sum m (fun y => sum l (fun x => f x y)) := by
  induction l <;> simp_all [sadd]
theorem sp {l m : List α} (h : l.Perm m) (f : α → Int) : sum l f = sum m f := by
  induction h <;> simp_all <;> omega
theorem sapp (l m : List α) (f : α → Int) : sum (l++m) f = sum l f + sum m f := by
  induction l <;> simp_all <;> omega
theorem sflat (l : List α) (q : α → List β) (f : β → Int) :
    sum (l.flatMap q) f = sum l (fun a => sum (q a) f) := by
  induction l <;> simp_all [sapp]
theorem smap (l : List α) (q : α → β) (f : β → Int) :
    sum (l.map q) f = sum l (fun a => f (q a)) := by simp [sum,Function.comp_def]
def raw : T → List Raw
  | dot => [(0,[])]
  | glue a b => (raw a).flatMap fun x => (raw b).map fun y => (x.1+y.1,x.2++y.2)
  | stem a => (raw a).flatMap fun x => [(x.1+1,x.2),(0,(x.1+1)::x.2)]
def readS (x : Raw) : S := ⟨x.2.length,x.1,fun i => x.2.count i⟩
def deck (a : T) := (raw a).map readS
def E (a : T) (f : S → Int) := sum (deck a) f
theorem glueE (a b : T) (f : S → Int) :
    E (glue a b) f = E a (fun x => E b (fun y => f (join x y))) := by
  simp only [E,deck,raw,smap,sflat]
  have eq (x y : Raw) : readS (x.1+y.1,x.2++y.2) = join (readS x) (readS y) := by
    apply S.eq <;> simp [readS,join,plus,List.count_append]
  simp only [eq]
theorem stemE (a : T) (f : S → Int) :
    E (stem a) f = E a (fun x => f (keep x) + f (cut x)) := by
  have eq (x : Raw) : readS (0,(x.1+1)::x.2) = cut (readS x) := by
    apply S.eq <;> simp [readS,cut,plus,atom,List.count_cons] <;> grind
  simp only [E,deck,raw,smap,sflat,scons,snil,Int.add_zero,eq]
  rfl
theorem emptyE (a : T) (f : S → Int) (h : ∀ x : S, 0 < x.g → f x = 0) :
    E a f = f (base (edges a)) := by
  induction a generalizing f with
  | dot => simp [E,deck,raw,edges]; rfl
  | stem a ih =>
    rw [stemE,ih]
    · rw [h (cut _) (by simp [cut,base])]
      simp [edges,base,keep]
    · intro x hx
      rw [h _ (by simpa [keep]),h _ (by simp [cut]),Int.add_zero]
  | glue a b ia ib =>
    rw [glueE,ia,ib]
    · rfl
    · intro x hx; apply h; simp [join,base,hx]
    · intro x hx
      have z : (fun y => f (join x y)) = fun _ => 0 := by
        funext y; apply h; simp only [join]; omega
      rw [z]; exact szero _
end UnitGap
/-! ## Mix -/
namespace UnitGap
open T
set_option autoImplicit false
set_option maxHeartbeats 4000000
def Lower (p q : H) : Prop := ∃ i, p i < q i ∧ ∀ j, i < j → p j = q j
structure Pair where
  a : T
  b : T
  top : S
  cap : Nat
def Bad (x : Pair) (u : S) :=
  u.g = x.top.g ∧ (∀ i, x.cap < i → u.p i = x.top.p i) ∧
  (u.r < x.top.r ∨ u.r = x.top.r ∧ Lower u.p x.top.p)
def OK (x : Pair) (u : S) := u = x.top ∨ Bad x u
structure Good (x : Pair) : Prop where
  equal : edges x.a = edges x.b
  small : x.top.r < edges x.b
  bounded : ∀ i, edges x.b < i → x.top.p i = 0
  pos : 0 < x.top.r
  limit : x.cap ≤ x.top.r + 1
  exactAt : ∀ f : S → Int, (∀ u, x.top.g < u.g → f u = 0) →
    (∀ u, Bad x u → f u = 0) → E x.a f - E x.b f = f x.top
def P (x : Pair) (F : S → S → Int) := E x.a (fun a => E x.b (F a))
theorem exchange (a b : T) (F : S → S → Int) :
    E a (fun u => E b (F u)) = E b (fun v => E a (fun u => F u v)) :=
  swap _ _ _
theorem econgr (a : T) {f g : S → Int} (h : ∀ x, f x = g x) : E a f = E a g :=
  congrArg (E a) (funext h)
theorem ez (a : T) {f : S → Int} (h : ∀ x, f x = 0) : E a f = 0 :=
  (econgr a h).trans (szero _)
theorem esub (a : T) (f g : S → Int) :
    E a (fun u => f u - g u) = E a f - E a g := ssub _ _ _
theorem elim {x : Pair} (hx : Good x) (F : S → S → Int)
    (anti : ∀ a b, F a b = 0 - F b a)
    (hi : ∀ a b, x.top.g < a.g+b.g → F a b = 0)
    (lo : ∀ a, Bad x a → F a (base (edges x.b)) = 0) :
    P x F = F x.top (base (edges x.b)) := by
  have cancel : E x.b (fun a => E x.b (F a)) = 0 := by
    have e := exchange x.b x.b F
    have aux : E x.b (fun v => E x.b (fun u => F u v)) =
        0 - E x.b (fun v => E x.b (F v)) := by
      conv => rhs; lhs; rw [← show E x.b (fun _ => 0) = 0 from szero _]
      rw [← esub]
      apply econgr; intro v
      rw [← show E x.b (fun _ => 0) = 0 from szero _, ← esub]
      exact econgr _ (fun u => anti u v)
    omega
  have e := hx.exactAt (fun a => E x.b (F a))
    (fun a ha => ez _ (fun b => hi a b (by omega))) (by
      intro a ha
      rw [emptyE,lo a ha]
      intro b hb; exact hi a b (by have := ha.1; omega))
  rw [cancel,Int.sub_zero,emptyE x.b (F x.top) (fun b hb => hi _ _ (by omega))] at e
  exact e
abbrev Four := S → S → S → S → Int
def Q (x y : Pair) (F : Four) := P x fun a b => P y (F a b)
theorem mix {x y : Pair} (hx : Good x) (hy : Good y) (F : Four)
    (ax : ∀ a b c d, F a b c d = 0 - F b a c d)
    (ay : ∀ a b c d, F a b c d = 0 - F a b d c)
    (hi : ∀ a b c d, x.top.g+y.top.g < a.g+b.g+c.g+d.g → F a b c d = 0)
    (low : ∀ a c, OK x a → OK y c → (Bad x a ∨ Bad y c) →
      F a (base (edges x.b)) c (base (edges y.b)) = 0) :
    Q x y F = F x.top (base (edges x.b)) y.top (base (edges y.b)) := by
  have reduce (a b : S) (hab : x.top.g ≤ a.g+b.g)
      (h : ∀ c, Bad y c → F a b c (base (edges y.b)) = 0) :
      P y (F a b) = F a b y.top (base (edges y.b)) :=
    elim hy _ (ay a b) (fun c d e => hi _ _ _ _ (by omega)) h
  unfold Q
  rw [elim hx]
  · apply reduce _ _ (by simp [base])
    exact fun c hc => low _ _ (.inl rfl) (.inr hc) (.inr hc)
  · intro a b
    unfold P
    conv => rhs; lhs; rw [← show E y.a (fun _ => 0) = 0 from szero _]
    rw [← esub]
    apply econgr; intro c
    rw [← show E y.b (fun _ => 0) = 0 from szero _, ← esub]
    exact econgr _ (ax a b c)
  · intro a b hab
    rw [reduce a b (by omega)]
    · exact hi _ _ _ _ (by simp only [base]; omega)
    · intro c hc; exact hi _ _ _ _ (by have := hc.1; simp only [base]; omega)
  · intro a ha
    rw [reduce _ _ (by have := ha.1; omega)]
    · exact low _ _ (.inr ha) (.inl rfl) (.inl ha)
    · exact fun c hc => low _ _ (.inr ha) (.inr hc) (.inl ha)
end UnitGap
/-! ## Cross -/
namespace UnitGap
open T
set_option maxHeartbeats 4000000
def flipDiff (F : S → S → Int) (a b c d : S) :=
  F (join a c) (join b d) - F (join a d) (join b c)
def left (w : T → T → T) (x y : Pair) := w (glue x.a y.a) (glue x.b y.b)
def right (w : T → T → T) (x y : Pair) := w (glue x.a y.b) (glue x.b y.a)
def half (x y : Pair) := edges x.b + edges y.b + 1
def rank (x y : Pair) := x.top.g + y.top.g + 1
def tag (x y : Pair) := close (join x.top y.top)
theorem crossEval (x y : Pair) (w : T → T → T) (f : S → Int)
    (F : S → S → Int) (h : ∀ u v, E (w u v) f = E u fun a => E v (F a)) :
    E (left w x y) f - E (right w x y) f = Q x y (flipDiff F) := by
  unfold left right Q P flipDiff
  simp only [h,glueE,esub]
  congr 1
  · apply econgr; intro a; rw [exchange y.a x.b]
  · apply econgr; intro a; rw [exchange y.b x.b]
    apply econgr; intro b; rw [exchange y.b y.a]
theorem crossAt {x y : Pair} (hx : Good x) (hy : Good y)
    (F : S → S → Int) (sym : ∀ u v, F u v = F v u)
    (hi : ∀ a b c d, x.top.g+y.top.g < a.g+b.g+c.g+d.g → flipDiff F a b c d = 0)
    (lo : ∀ a c, OK x a → OK y c → (Bad x a ∨ Bad y c) →
      flipDiff F a (base (edges x.b)) c (base (edges y.b)) = 0) :
    Q x y (flipDiff F) =
      flipDiff F x.top (base (edges x.b)) y.top (base (edges y.b)) := by
  apply mix hx hy _ _ _ hi lo
  · intro a b c d; unfold flipDiff
    rw [sym (join b c),sym (join b d)]; omega
  · intro a b c d; unfold flipDiff; omega
theorem okFacts {x : Pair} {a : S} (hx : Good x) (ha : OK x a) :
    a.g=x.top.g ∧ a.r ≤ x.top.r ∧ a.r < edges x.b ∧
    (∀ i, x.cap < i → a.p i=x.top.p i) ∧ (∀ i, edges x.b < i → a.p i=0) := by
  have s := hx.small
  have l := hx.limit
  rcases ha with rfl|⟨hg,hp,hr⟩
  · exact ⟨rfl,by omega,s,fun _ _ => rfl,hx.bounded⟩
  · exact ⟨hg,by omega,by omega,hp,fun i hi => (hp i (by omega)).trans (hx.bounded i hi)⟩
theorem lowPlus {a b c d : H} (l : a=b ∨ Lower a b) (r : c=d ∨ Lower c d)
    (h : Lower a b ∨ Lower c d) : Lower (plus a c) (plus b d) := by
  unfold Lower at *
  unfold plus
  rcases l with rfl|⟨i,li,hi⟩ <;> rcases r with rfl|⟨j,lj,hj⟩
  · rcases h with ⟨k,hk,_⟩|⟨k,hk,_⟩ <;> omega
  · exact ⟨j,by omega,fun k hk => by rw [hj k hk]⟩
  · exact ⟨i,by omega,fun k hk => by rw [hi k hk]⟩
  · refine ⟨max i j,?_,fun k hk => by rw [hi k (by omega),hj k (by omega)]⟩
    rcases Nat.lt_trichotomy i j with e|e|e
    · rw [Nat.max_eq_right (by omega),hi j e]; omega
    · subst j; simp; omega
    · rw [Nat.max_eq_left (by omega),hj i e]; omega
theorem lowerTag {x y : Pair} (hx : Good x) (hy : Good y)
    {a c : S} (ha : OK x a) (hc : OK y c) (bad : Bad x a ∨ Bad y c) :
    Lower (close (join a c)) (tag x y) := by
  obtain ⟨_,ra,_,pa,_⟩ := okFacts hx ha
  obtain ⟨_,rc,_,pc,_⟩ := okFacts hy hc
  have := hx.limit
  have := hy.limit
  have := hx.pos
  have := hy.pos
  unfold tag close join
  dsimp only
  by_cases eq : a.r+c.r = x.top.r+y.top.r
  · rw [eq]
    have ea : a.r=x.top.r := by omega
    have ec : c.r=y.top.r := by omega
    have l : a.p=x.top.p ∨ Lower a.p x.top.p := by
      rcases ha with rfl|⟨_,_,h⟩
      · exact .inl rfl
      · exact .inr ((h.resolve_left (by omega)).2)
    have r : c.p=y.top.p ∨ Lower c.p y.top.p := by
      rcases hc with rfl|⟨_,_,h⟩
      · exact .inl rfl
      · exact .inr ((h.resolve_left (by omega)).2)
    have u := lowPlus l r (by
      rcases bad with h|h
      · exact .inl ((h.2.2.resolve_left (by omega)).2)
      · exact .inr ((h.2.2.resolve_left (by omega)).2))
    exact lowPlus (.inr u) (.inl rfl) (.inl u)
  · refine ⟨x.top.r+y.top.r+1,?_,?_⟩
    · unfold plus atom
      rw [pa _ (by omega),pc _ (by omega),ite_eq_left rfl,ite_eq_right (by omega)]
      omega
    · intro j hj
      unfold plus atom
      rw [pa _ (by omega),pc _ (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
end UnitGap
/-! ## Seeds -/
namespace UnitGap
open T
set_option maxHeartbeats 10000000
set_option maxRecDepth 100000
def tip := stem dot
def cherry := glue tip tip
def path := stem tip
def two : Pair := ⟨cherry,path,readS (1,[1]),2⟩
def three : Pair := ⟨glue cherry (stem path),glue path (stem cherry),readS (1,[1,3]),2⟩
def four : Pair :=
  let l := stem (glue cherry cherry)
  let r := stem (glue path path)
  let m := stem (glue cherry path)
  ⟨glue l r,glue m m,readS (5,[1,1,3]),5⟩
def ins {α : Type} (key : α → Nat) (x : α) : List α → List α
  | [] => [x]
  | a::l => if key x ≤ key a then x::a::l else a::ins key x l
def sorted {α : Type} (key : α → Nat) : List α → List α
  | [] => []
  | a::l => ins key a (sorted key l)
theorem insP {α : Type} (key : α → Nat) (x : α) (l : List α) :
    (ins key x l).Perm (x::l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons a l ih =>
    rw [ins]; split
    · exact List.Perm.refl _
    · exact (ih.cons a).trans (List.Perm.swap _ _ _)
theorem sortP {α : Type} (key : α → Nat) (l : List α) :
    (sorted key l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons a l ih => exact (insP _ _ _).trans (ih.cons a)
def code : List Nat → Nat
  | [] => 0
  | x::xs => (x+1)+16*code xs
def norm (x : Raw) : Raw := (x.1,sorted id x.2)
def trunc (k : Nat) (a : T) :=
  ((raw a).filter fun x => decide (x.2.length ≤ k)).map norm
def ordered (l : List Raw) := sorted (fun x => code (x.1::x.2)) l
theorem normOK (x : Raw) : readS (norm x) = readS x := by
  have h := sortP id x.2
  exact S.eq h.length_eq rfl h.count_eq
theorem truncOK (a : T) (k : Nat) (f : S → Int) (h : ∀ u, k < u.g → f u = 0) :
    sum (trunc k a) (fun u => f (readS u)) = E a f := by
  unfold trunc E deck
  rw [smap,smap]
  simp only [normOK]
  induction raw a with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons]
    split
    · simp only [scons,ih]
    · rename_i he
      rw [scons,h _ (by simp [readS]; simpa using he),Int.zero_add,ih]
theorem seed (x : Pair) (t : Raw) (pos neg : List Raw)
    (ht : readS t = x.top)
    (e : ordered (trunc x.top.g x.a ++ neg) =
         ordered (trunc x.top.g x.b ++ (t::pos)))
    (hp : ∀ u ∈ pos, Bad x (readS u)) (hn : ∀ u ∈ neg, Bad x (readS u)) :
    ∀ f : S → Int, (∀ u, x.top.g < u.g → f u = 0) →
    (∀ u, Bad x u → f u = 0) → E x.a f - E x.b f = f x.top := by
  intro f hi lo
  have p (l : List Raw) : (ordered l).Perm l := sortP _ _
  have h := (p (trunc x.top.g x.a ++ neg)).symm
  rw [e] at h
  replace h := h.trans (p _)
  have z (l : List Raw) (hl : ∀ u ∈ l, Bad x (readS u)) :
      sum l (fun u => f (readS u)) = 0 := by
    unfold sum
    rw [List.map_congr_left (g := fun _ => (0:Int)) (fun u hu => lo _ (hl u hu))]
    exact szero _
  have eq := sp h (fun u => f (readS u))
  rw [sapp,sapp,scons,ht,z _ hp,z _ hn,truncOK _ _ _ hi,truncOK _ _ _ hi] at eq
  omega
def plus4 : List Raw := [(4,[1,2,3]),(4,[1,2,3]),(3,[1,2,4]),(3,[1,2,4]),
  (3,[1,1,5]),(1,[2,2,5])]
def minus4 : List Raw := [(2,[1,2,5]),(2,[1,2,5]),(3,[2,2,3]),(3,[2,2,3]),
  (4,[1,1,4]),(4,[1,1,4]),(5,[1,2,2])]
theorem check4 : ordered (trunc 3 four.a ++ minus4) =
    ordered (trunc 3 four.b ++ ((5,[1,1,3])::plus4)) := by decide +kernel
theorem good2 : Good two := by
  refine ⟨by decide,by decide,?_,by decide,by decide,
    seed two (1,[1]) [] [(0,[2])] rfl (by decide +kernel) (by simp) ?_⟩
  · intro i hi; change 2 < i at hi
    simp [two,readS,List.count_cons]; grind
  · simp only [List.mem_singleton,forall_eq]
    refine ⟨rfl,?_,.inl (by decide)⟩
    intro i hi; change 2 < i at hi
    simp [two,readS,List.count_cons]; grind
theorem good3 : Good three := by
  refine ⟨by decide,by decide,?_,by decide,by decide,
    seed three (1,[1,3]) [] [(0,[2,3])] rfl (by decide +kernel) (by simp) ?_⟩
  · intro i hi; change 5 < i at hi
    simp [three,readS,List.count_cons]; grind
  · simp only [List.mem_singleton,forall_eq]
    refine ⟨rfl,?_,.inl (by decide)⟩
    intro i hi; change 2 < i at hi
    simp [three,readS,List.count_cons]; grind
theorem good4 : Good four := by
  refine ⟨by decide,by decide,?_,by decide,by decide,
    seed four (5,[1,1,3]) plus4 minus4 rfl check4 ?_ ?_⟩
  · intro i hi; change 10 < i at hi
    simp [four,readS,List.count_cons]; grind
  all_goals
    intro u hu
    simp only [plus4,minus4,List.mem_cons,List.not_mem_nil] at hu
    repeat' first | (apply False.elim; exact hu) | (rcases hu with (rfl|hu))
    all_goals refine ⟨rfl,?_,?_⟩
    all_goals first
      | exact Or.inl (by decide)
      | (intro i hi; change 5 < i at hi; simp [four,readS,List.count_cons]; grind)
      | (refine Or.inr ⟨rfl,3,by decide,?_⟩; intro i hi; simp [four,readS,List.count_cons]; grind)
end UnitGap
/-! ## Step -/
namespace UnitGap
open T
set_option maxHeartbeats 5000000
def fork (a b : T) := glue (stem a) (stem b)
def next (x y : Pair) : Pair :=
  ⟨left fork x y,right fork x y,⟨rank x y,half x y,tag x y⟩,half x y⟩
def J (f : S → Int) (p q : S) :=
  f (join (keep p) (cut q)) + f (join (cut p) (keep q)) + f (join (cut p) (cut q))
theorem jc (p q : S) : join p q = join q p := by
  apply S.eq <;> simp [join,plus,Nat.add_comm]
theorem jSym (f : S → Int) (p q : S) : J f p q = J f q p := by
  unfold J
  rw [jc (keep q),jc (cut q) (keep p),jc (cut q) (cut p)]
  omega
theorem rearrange (a b c d : S) :
    join (join a c) (join b d) = join (join a d) (join b c) := by
  apply S.eq <;> simp only [join,plus] <;> omega
theorem stepEval (x y : Pair) (f : S → Int) :
    E (next x y).a f - E (next x y).b f = Q x y (flipDiff (J f)) := by
  let F := fun p q => f (join (keep p) (keep q)) + J f p q
  have eq (u v : T) : E (fork u v) f = E u (fun a => E v (F a)) := by
    unfold fork
    rw [glueE,stemE]
    apply econgr; intro a
    rw [stemE,stemE]
    unfold E; rw [← sadd]
    apply congrArg (sum _); funext b; unfold F J; omega
  have ff : flipDiff F = flipDiff (J f) := by
    funext a b c d
    have he : join (keep (join a c)) (keep (join b d)) =
        join (keep (join a d)) (keep (join b c)) := by
      apply S.eq <;> simp only [join,keep,plus] <;> omega
    unfold flipDiff F; rw [he]; omega
  exact (crossEval x y fork f F eq).trans (congrArg (Q x y) ff)
theorem nextSize {x y : Pair} (hx : Good x) (hy : Good y) :
    edges (next x y).a = 2*half x y ∧ edges (next x y).b = 2*half x y := by
  simp only [next,left,right,fork,edges,hx.equal,hy.equal,half]; omega
theorem tagBound {x y : Pair} (hx : Good x) (hy : Good y)
    {a c : S} (ha : OK x a) (hc : OK y c) (i : Nat) (hi : half x y ≤ i) :
    close (join a c) i = 0 := by
  obtain ⟨_,_,ra,_,pa⟩ := okFacts hx ha
  obtain ⟨_,_,rc,_,pc⟩ := okFacts hy hc
  unfold half at hi
  simp only [close,join,plus,atom,pa i (by omega),pc i (by omega)]
  change 0 + 0 + (if i = a.r+c.r+1 then 1 else 0) = (0 : Nat)
  simp [show i ≠ a.r+c.r+1 by omega]
theorem nextGood {x y : Pair} (hx : Good x) (hy : Good y) : Good (next x y) := by
  obtain ⟨ea,eb⟩ := nextSize hx hy
  have hh : 0 < half x y := by unfold half; omega
  have topZero := tagBound hx hy (Or.inl rfl) (Or.inl rfl)
  refine ⟨ea.trans eb.symm,?_,?_,hh,Nat.le_succ _,?_⟩
  · change half x y < _; omega
  · intro i hi; exact topZero i (by omega)
  intro f high low
  have hot (u : S) (h : rank x y < u.g) := high u h
  have cold (u : S) (hg : u.g = rank x y) (hr : u.r < half x y)
      (hp : ∀ i, half x y < i → u.p i = 0) : f u = 0 :=
    low u ⟨hg,fun i hi => (hp i hi).trans (topZero i (Nat.le_of_lt hi)).symm,.inl hr⟩
  have eval (a c : S) (ha : OK x a) (hc : OK y c) :
      flipDiff (J f) a (base (edges x.b)) c (base (edges y.b)) =
        f ⟨rank x y,half x y,close (join a c)⟩ := by
    obtain ⟨ga,_,ra,_,pa⟩ := okFacts hx ha
    obtain ⟨gc,_,rc,_,pc⟩ := okFacts hy hc
    have same : join (cut (join a c)) (keep (join (base (edges x.b)) (base (edges y.b)))) =
        ⟨rank x y,half x y,close (join a c)⟩ := by
      apply S.eq <;> simp [join,cut,keep,rank,half,close,base,plus,nilH,ga,gc]
    unfold flipDiff J
    rw [same]
    have h0 : ∀ i, half x y < i → a.p i = 0 ∧ c.p i = 0 := by
      unfold half; intro i hi; exact ⟨pa i (by omega),pc i (by omega)⟩
    repeat' rw [hot (join (cut _) (cut _)) (by simp only [rank,join,cut,base]; omega)]
    have vanish (p q : S) (g : p.g+q.g=x.top.g+y.top.g)
        (rp : p.r+1<half x y) (rq : q.r+1≤half x y)
        (z : ∀ i, half x y < i → p.p i = 0 ∧ q.p i = 0) :
        f (join (keep p) (cut q)) = 0 := by
      apply cold
      · simp only [join,keep,cut,rank]; omega
      · simpa [join,keep,cut] using rp
      · intro i hi
        simp [join,keep,cut,plus,atom,(z i hi).1,(z i hi).2,show i ≠ q.r+1 by omega]
    rw [jc (cut (join a (base _))) (keep _)]
    repeat' rw [vanish _ _ (by simp only [join,base]; omega)
      (by simp only [join,base,half]; omega) (by simp only [join,base,half]; omega)
      (by intro i hi; simp [join,base,plus,nilH,(h0 i hi).1,(h0 i hi).2])]
    omega
  rw [stepEval,crossAt hx hy _ (jSym _)]
  · exact eval _ _ (.inl rfl) (.inl rfl)
  · intro a b c d h
    unfold flipDiff J
    repeat' rw [hot _ (by simp only [rank,join,cut,keep]; omega)]
    omega
  · intro a c ha hc bad
    rw [eval a c ha hc]
    apply low
    exact ⟨rfl,fun i hi => (tagBound hx hy ha hc i (Nat.le_of_lt hi)).trans
      (topZero i (Nat.le_of_lt hi)).symm,.inr ⟨rfl,lowerTag hx hy ha hc bad⟩⟩
end UnitGap
/-! ## Bridge -/
namespace UnitGap
open T
set_option maxHeartbeats 4000000
def K (f : Nat → H → Int) (p q : S) :=
  f (p.g+q.g+1) (plus (close p) (close q))
theorem ksym (f : Nat → H → Int) (p q : S) : K f p q = K f q p := by
  unfold K
  rw [Nat.add_comm p.g q.g]
  congr 1; funext i; exact Nat.add_comm _ _
def U (a : T) (f : Nat → H → Int) := E a fun s => f s.g (close s)
theorem bridgeEval (x y : Pair) (f : Nat → H → Int) :
    U (left bridge x y) f - U (right bridge x y) f = Q x y (flipDiff (K f)) := by
  let F := fun p q => f (join p q).g (close (keep (join p q))) + K f p q
  have eq (u v : T) : U (bridge u v) f = E u (fun a => E v (F a)) := by
    unfold U bridge; rw [glueE]
    apply econgr; intro a; rw [stemE]
    apply econgr; intro b
    unfold F K
    have e : close (join a (cut b)) = plus (close a) (close b) := by
      funext i; simp only [close,join,cut,plus,Nat.add_zero]; omega
    rw [e]
    have h : join a (keep b) = keep (join a b) := by
      apply S.eq <;> simp [join,keep,Nat.add_assoc]
    rw [h]
    simp [join,cut,keep,Nat.add_assoc]
  have ff : flipDiff F = flipDiff (K f) := by
    funext a b c d
    unfold flipDiff F; rw [rearrange]; omega
  exact (crossEval x y bridge (fun s => f s.g (close s)) F eq).trans (congrArg (Q x y) ff)
def marker (x y : Pair) (n : Nat) := plus (tag x y) (atom n)
theorem lowerNe {p q : H} (h : Lower p q) : p ≠ q := by
  obtain ⟨i,hi,_⟩ := h; intro e; rw [e] at hi; omega
theorem bridgeGap {x y : Pair} (hx : Good x) (hy : Good y)
    (f : Nat → H → Int)
    (high : ∀ g p, rank x y < g → f g p = 0)
    (other : ∀ p, p ≠ marker x y (half x y) → f (rank x y) p = 0) :
    U (left bridge x y) f - U (right bridge x y) f =
      f (rank x y) (marker x y (half x y)) := by
  have single (a c : S) (ha : OK x a) (hc : OK y c) :
      flipDiff (K f) a (base (edges x.b)) c (base (edges y.b)) =
        f (rank x y) (plus (close (join a c)) (atom (half x y))) := by
    obtain ⟨ga,_,ra,_,pa⟩ := okFacts hx ha
    obtain ⟨gc,_,rc,_,pc⟩ := okFacts hy hc
    have full : close (join (base (edges x.b)) (base (edges y.b))) = atom (half x y) := by
      funext i; simp [close,join,base,half,plus,nilH]
    have neq : plus (close (join a (base (edges y.b)))) (close (join (base (edges x.b)) c))
        ≠ marker x y (half x y) := by
      intro e
      have v := congrFun e (half x y)
      have va := pa (half x y) (by unfold half; omega)
      have vc := pc (half x y) (by unfold half; omega)
      have ne : half x y ≠ a.r+edges y.b+1 := by unfold half; omega
      have nf : half x y ≠ edges x.b+c.r+1 := by unfold half; omega
      simp [marker,close,join,base,plus,nilH,atom,va,vc,ne,nf] at v
    unfold flipDiff K
    rw [full,show (join a c).g + (join (base (edges x.b)) (base (edges y.b))).g+1 = rank x y by
      simp [join,base,rank,ga,gc],
      show (join a (base (edges y.b))).g+(join (base (edges x.b)) c).g+1 = rank x y by
        simp [join,base,rank,ga,gc],other _ neq,Int.sub_zero]
  rw [bridgeEval,crossAt hx hy _ (ksym _)]
  · exact single _ _ (.inl rfl) (.inl rfl)
  · intro a b c d h; unfold flipDiff K
    rw [high _ _ (by simp only [join,rank]; omega),high _ _ (by simp only [join,rank]; omega)]
    rfl
  · intro a c ha hc bad
    rw [single _ _ ha hc]
    apply other; intro e
    apply lowerNe (lowerTag hx hy ha hc bad)
    funext i; exact Nat.add_right_cancel (congrFun e i)
def pad : Nat → T → T
  | 0, a => a
  | n+1, a => stem (pad n a)
theorem padSize (n : Nat) (a : T) : edges (pad n a) = edges a+n := by
  induction n <;> simp_all [pad,edges,Nat.add_assoc]
def shift (s : S) (n : Nat) : S := ⟨s.g,s.r+n,s.p⟩
theorem padGood {x : Pair} (hx : Good x) (n : Nat) (f : S → Int)
    (hi : ∀ u, x.top.g < u.g → f u = 0)
    (lo : ∀ u, Bad x u → f (shift u n) = 0) :
    E (pad n x.a) f - E (pad n x.b) f = f (shift x.top n) := by
  induction n generalizing f with
  | zero => exact hx.exactAt f hi lo
  | succ n ih =>
    rw [pad,pad,stemE,stemE,ih]
    · rw [hi (cut _) (by simp [cut,shift]),Int.add_zero]; rfl
    · intro u hu
      rw [hi (keep _) hu,hi (cut _) (by simp only [cut]; omega)]; rfl
    · intro u hu
      rw [hi (cut _) (by simp [cut,shift,hu.1]),Int.add_zero]
      exact lo u hu
theorem paddedGap {x y : Pair} (hx : Good x) (hy : Good y) (n : Nat)
    (f : Nat → H → Int)
    (high : ∀ g p, rank x y < g → f g p = 0)
    (other : ∀ p, p ≠ marker x y (half x y+n+1) → f (rank x y) p = 0) :
    U (pad n (next x y).a) f - U (pad n (next x y).b) f =
      f (rank x y) (marker x y (half x y+n+1)) := by
  apply padGood (nextGood hx hy) n (fun s => f s.g (close s)) (fun u => high _ _)
  intro u hu
  change f u.g _ = 0
  rw [hu.1]
  apply other
  intro e
  rcases hu.2.2 with lt | ⟨eq,l⟩
  · change u.r < half x y at lt
    have z := hu.2.1 (half x y+n+1) (by change half x y < _; omega)
    have h := congrFun e (half x y+n+1)
    change u.p _ = tag x y _ at z
    simp [close,shift,marker,plus,atom,z] at h; omega
  · apply lowerNe l
    change u.r = half x y at eq
    funext i
    have h := congrFun e i
    simp only [close,shift,marker,plus,eq] at h
    exact Nat.add_right_cancel h
end UnitGap
/-! ## Degree -/
namespace UnitGap
open T
def Safe (a : T) : Prop := degree a ≤ 3 ∧ interior a ≤ 7
def SafePair (x : Pair) : Prop := Safe x.a ∧ Safe x.b
theorem ds {a b c d : T} (ha : Safe a) (hb : Safe b) (hc : Safe c) (hd : Safe d) :
    Safe (fork (glue a b) (glue c d)) ∧ peak (bridge (glue a b) (glue c d)) ≤ 7 := by
  simp only [Safe,peak,bridge,fork,degree,interior] at *
  omega
theorem safeNext {x y : Pair} (hx : SafePair x) (hy : SafePair y) : SafePair (next x y) :=
  ⟨(ds hx.1 hy.1 hx.2 hy.2).1,(ds hx.1 hy.2 hx.2 hy.1).1⟩
theorem safePad {a : T} (h : Safe a) (n : Nat) : Safe (pad n a) := by
  induction n with
  | zero => exact h
  | succ n ih => simp only [Safe,pad,degree,interior] at *; omega
theorem padPeak {a : T} (h : Safe a) (n : Nat) : peak (pad n a) ≤ 7 := by
  have := safePad h n; unfold Safe at this; unfold peak; omega
end UnitGap
/-! ## Size -/
namespace UnitGap
set_option maxHeartbeats 5000000
theorem combine {d i j a b : Nat} (x : Fits d i a) (y : Fits d j b)
    (ij : i ≤ j) (ji : j ≤ i+1) :
    Fits (d*2) (i+j) (2*(a+b+1)) := by
  unfold Fits
  have e : d*2*(d*2) = 4*(d*d) := by grind
  have f : (i+j)*(d*2) = 2*(i*d)+2*(j*d) := by grind
  rw [e,f]
  constructor
  · intro h
    have := x.1 (by omega)
    have := y.1 (by omega)
    omega
  · intro h
    have := x.2 (by omega)
    have := y.2 (by omega)
    omega
def Sized (d k : Nat) (x : Pair) := Good x ∧ SafePair x ∧ x.top.g+1=k ∧ Fits d k (edges x.b)
theorem level (t k : Nat) (lo : 2*2^t ≤ k) (hi : k ≤ 4*2^t) :
    ∃ x, Sized (2^t) k x := by
  induction t generalizing k with
  | zero =>
    simp only [Nat.pow_zero] at *
    have h : k=2 ∨ k=3 ∨ k=4 := by omega
    rcases h with rfl|rfl|rfl
    · exact ⟨two,good2,by unfold SafePair Safe; decide,rfl,by unfold Fits; decide⟩
    · exact ⟨three,good3,by unfold SafePair Safe; decide,rfl,by unfold Fits; decide⟩
    · exact ⟨four,good4,by unfold SafePair Safe; decide,rfl,by unfold Fits; decide⟩
  | succ t ih =>
    rw [Nat.pow_succ] at lo hi ⊢
    obtain ⟨x,hx,dx,gx,sx⟩ := ih (k/2) (by omega) (by omega)
    obtain ⟨y,hy,dy,gy,sy⟩ := ih (k-k/2) (by omega) (by omega)
    refine ⟨next x y,nextGood hx hy,safeNext dx dy,?_,?_⟩
    · simp only [next,rank]; omega
    · have c := combine sx sy (by omega) (by omega)
      rw [show k/2+(k-k/2)=k by omega] at c
      rw [(nextSize hx hy).2]; exact c
theorem bracket (k : Nat) (h : 4 ≤ k) :
    ∃ t : Nat, 4*2^t ≤ k ∧ k < 8*2^t := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases b : k<4
    · exact ⟨0,by simp; omega,by simp; omega⟩
    obtain ⟨t,lo,hi⟩ := ih (by omega)
    by_cases w : k+1<8*2^t
    · exact ⟨t,by omega,w⟩
    refine ⟨t+1,?_⟩
    rw [Nat.pow_succ]; omega
theorem build (m : Nat) (h : 2 ≤ m) :
    ∃ x y : Pair, Good x ∧ Good y ∧ SafePair x ∧ SafePair y ∧ rank x y = m+1 ∧
    ∃ t : Nat, 2*2^t ≤ m+2 ∧ m+2 < 4*2^t ∧ Fits (2^t) (m+2) (2*half x y) := by
  obtain ⟨t,lo,hi⟩ := bracket (m+2) (by omega)
  obtain ⟨x,hx,dx,gx,sx⟩ := level t ((m+2)/2) (by omega) (by omega)
  obtain ⟨y,hy,dy,gy,sy⟩ := level t (m+2-(m+2)/2) (by omega) (by omega)
  refine ⟨x,y,hx,hy,dx,dy,by unfold rank; omega,t+1,?_⟩
  rw [Nat.pow_succ]
  have c := combine sx sy (by omega) (by omega)
  rw [show (m+2)/2+(m+2-(m+2)/2)=m+2 by omega] at c
  exact ⟨by omega,by omega,c⟩
theorem sq (a b : Nat) : 2*(a*b) ≤ a*a + b*b := by
  rcases Nat.le_total a b with h|h
  · have := Nat.mul_le_mul_left a h
    have := Nat.mul_le_mul_right b h
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    grind
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    grind
theorem quadratic {d k n : Nat} (h : Fits d k n) :
    40*(3*n+2) ≤ 81*(k*k) := by
  rcases Nat.le_total k (3*d) with l|l
  · have := h.1 l
    have s : 360*(k*d) ≤ 81*(k*k)+400*(d*d) := by
      have := sq (9*k) (20*d)
      grind
    omega
  · have := h.2 l
    have s : 5400*(k*d) ≤ 729*(k*k)+10000*(d*d) := by
      have := sq (27*k) (100*d)
      grind
    omega
theorem beats (m : Nat) (hm : 5 ≤ m) : 81*((m+2)*(m+2)) < 40*(3*predicted m+2) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : m < 7
    · have : m=5 ∨ m=6 := by omega
      rcases this with rfl|rfl <;> decide
    obtain ⟨t,rfl⟩ : ∃ t : Nat, m=t+2 := ⟨m-2,by omega⟩
    have prev := ih t (by omega) (by omega)
    have scale : predicted (t+2) = 2*predicted t+2 := by
      unfold predicted at *
      rw [show (t+2)%2=t%2 by omega,show (t+2)/2=t/2+1 by omega,
        Nat.pow_succ,← Nat.mul_assoc]
      have hp : 0 < (2:Nat)^(t/2) := Nat.pow_pos (by decide)
      split <;> omega
    have grow := Nat.mul_le_mul_right (t+2) (show 7 ≤ t+2 by omega)
    rw [Nat.add_mul (t+2) 2,Nat.mul_add (t+2) (t+2) 2]
    omega
end UnitGap
/-! ## Trees -/
namespace UnitGap
open T
set_option maxHeartbeats 4000000
theorem rootedInv {a b : T} (h : RootIso a b) (f : S → Int) : E a f = E b f := by
  induction h generalizing f with
  | refl => rfl
  | sym _ ih => exact (ih f).symm
  | trans _ _ i j => exact (i f).trans (j f)
  | child _ i => rw [stemE,stemE,i]
  | glueIso _ _ i j =>
    rw [glueE,glueE,i]; apply econgr; intro u; exact j _
  | comm a b =>
    rw [glueE,glueE,exchange]
    apply econgr; intro u; apply econgr; intro v; rw [jc]
  | assoc a b c =>
    simp only [glueE]
    apply econgr; intro u; apply econgr; intro v; apply econgr; intro w
    congr 1; apply S.eq <;> simp [join,plus,Nat.add_assoc]
  | unit a =>
    rw [glueE]; apply econgr; intro u
    have d (g : S → Int) : E dot g = g (base 0) := by simp [E,deck,raw]; rfl
    rw [d]
    rfl
theorem invariant {a b : T} (h : Iso a b) (f : Nat → H → Int) : U a f = U b f := by
  induction h with
  | rooted h => exact rootedInv h _
  | sym _ i => exact i.symm
  | trans _ _ i j => exact i.trans j
  | slide a b =>
    unfold U bridge; rw [glueE,glueE,exchange,stemE]
    apply econgr; intro p; rw [stemE]
    have ea (g : S → Int) (h : S → Int) :
        E a g + E a h = E a (fun u => g u + h u) := (sadd _ _ _).symm
    rw [ea]; apply econgr; intro q
    have e : join q (keep p) = join p (keep q) := by
      apply S.eq <;> simp only [join,keep,plus] <;> omega
    have r : (join q (cut p)).g = (join p (cut q)).g := by simp only [join,cut]; omega
    have t : close (join q (cut p)) = close (join p (cut q)) := by
      funext i; simp only [join,close,cut,plus,Nat.add_zero]; omega
    rw [e,r,t]
/-- Coefficient of the ordinary unlabelled component-size partition p
    after deleting exactly k edges. -/
noncomputable def coeff (a : T) (k : Nat) (p : H) := U a (indicator k p)
def Gap (a b : T) (r : Nat) (p : H) : Prop :=
  ∀ f : Nat → H → Int, (∀ g q, r < g → f g q = 0) →
    (∀ q, q ≠ p → f r q = 0) → U a f - U b f = f r p
theorem readGap {a b : T} {r : Nat} {p : H} (h : Gap a b r p) :
    ¬Iso a b ∧ (∀ k < r, ∀ q, coeff a k q = coeff b k q) ∧
    coeff a r p = coeff b r p + 1 := by
  have top := h (indicator r p)
    (by intro g q hg; simp [indicator,show g≠r by omega])
    (by intro q hq; simp [indicator,hq])
  have v : indicator r p r p = 1 := by simp [indicator]
  rw [v] at top
  refine ⟨fun e => ?_,?_,?_⟩
  · rw [invariant e] at top; omega
  · intro k hk q
    have low := h (indicator k q)
      (by intro g u hg; simp [indicator,show g≠k by omega])
      (by intro u _; simp [indicator,show r≠k by omega])
    rw [show indicator k q r p = 0 by simp [indicator,show r≠k by omega]] at low
    unfold coeff; omega
  · unfold coeff; omega
end UnitGap
/-! ## Masks -/
namespace UnitGap
open T
set_option maxHeartbeats 4000000
open scoped Classical
theorem once (a : T) (x : Mask a) : sum (masks a) (hit x) = 1 := by
  induction a with
  | dot =>
    change Unit at x; change sum [()] (hit x) = 1
    cases x; simp [hit]
  | glue a b ia ib =>
    change Mask a × Mask b at x
    obtain ⟨x,y⟩ := x
    rw [masks,sflat]
    refine Eq.trans ?_ (ia x)
    apply congrArg (sum _); funext u
    erw [smap]
    change sum (masks b) (fun v => hit (x,y) (u,v)) = hit x u
    by_cases h : x=u
    · subst u
      have v := ib y
      unfold hit at v
      simpa [hit] using v
    · simp [hit,h]
  | stem a ia =>
    change Mask a × Bool at x
    obtain ⟨x,y⟩ := x
    rw [masks,sflat]
    refine Eq.trans ?_ (ia x)
    apply congrArg (sum _); funext u
    change sum [(u,false),(u,true)] (hit (x,y)) = hit x u
    cases y <;> simp [hit]
theorem pieces (a : T) (x : Mask a) :
    (parts a x).2.length = deleted a x ∧
    (parts a x).1 + (parts a x).2.sum = edges a := by
  induction a with
  | dot => exact ⟨rfl,rfl⟩
  | glue a b ia ib =>
    change Mask a × Mask b at x
    obtain ⟨x,y⟩ := x
    have := ia x; have := ib y
    simp [parts,deleted,edges,List.sum_append]; omega
  | stem a ia =>
    change Mask a × Bool at x
    obtain ⟨x,y⟩ := x
    have := ia x; cases y <;> simp [parts,deleted,edges] <;> omega
theorem masks_raw (a : T) : (masks a).map (parts a) = raw a := by
  induction a with
  | dot => rfl
  | stem a ia =>
    rw [masks,List.map_flatMap,raw,← ia,List.flatMap_map]
    rfl
  | glue a b ia ib =>
    rw [masks,List.map_flatMap,raw,← ia,← ib,List.flatMap_map]
    apply congrArg (fun g => (masks a).flatMap g)
    funext x
    erw [List.map_map,List.map_map]; rfl
theorem semantics (a : T) (k : Nat) (p : H) : coeff a k p = maskCoeff a k p := by
  unfold coeff U E deck maskCoeff
  rw [← masks_raw,smap,smap]
  apply congrArg (sum _); funext x
  have hp : close (readS (parts a x)) = partition a x := by
    funext i; simp [close,readS,plus,atom,partition,List.count_cons]; grind
  rw [hp]; simp [readS,(pieces a x).1]
end UnitGap
/-! ## Uniform -/
namespace UnitGap
set_option maxHeartbeats 4000000
theorem realize {a b : T} {n m : Nat} {p : H}
    (ea : edges a+1=n) (eb : edges b+1=n) (da : peak a ≤ 7) (db : peak b ≤ 7)
    (gap : Gap a b (m+1) p) : Twins n m := by
  obtain ⟨ni,e,u⟩ := readGap gap
  unfold Twins; simp only [← semantics]
  exact ⟨a,b,ea,eb,da,db,ni,fun k hk => e k (by omega),p,u⟩
theorem allOrders {x y : Pair} (hx : Good x) (hy : Good y)
    (dx : SafePair x) (dy : SafePair y) {m : Nat} (g : rank x y = m+1)
    (n : Nat) (hn : 2*half x y ≤ n) : Twins n m := by
  by_cases eq : n=2*half x y
  · have gap : Gap (left bridge x y) (right bridge x y) (rank x y) (marker x y (half x y)) :=
      bridgeGap hx hy
    rw [g] at gap
    apply realize _ _ (ds dx.1 dy.1 dx.2 dy.2).2 (ds dx.1 dy.2 dx.2 dy.1).2 gap
    · simp only [eq,bridge,edges,half,hx.equal,hy.equal]; omega
    · simp only [eq,bridge,edges,half,hx.equal,hy.equal]; omega
  · obtain ⟨l,rfl⟩ : ∃ l, n=2*half x y+1+l := ⟨n-(2*half x y+1),by omega⟩
    have gap : Gap (pad l (next x y).a) (pad l (next x y).b) (rank x y)
        (marker x y (half x y+l+1)) := paddedGap hx hy l
    rw [g] at gap
    apply realize _ _ (padPeak (safeNext dx dy).1 l) (padPeak (safeNext dx dy).2 l) gap
    · rw [padSize,(nextSize hx hy).1]; omega
    · rw [padSize,(nextSize hx hy).2]; omega
theorem unit_coefficient (m : Nat) (hm : 2 ≤ m) :
    ∃ N t : Nat, 2*2^t ≤ m+2 ∧ m+2 < 4*2^t ∧ Fits (2^t) (m+2) N ∧
      40*(3*N+2) ≤ 81*((m+2)*(m+2)) ∧ ∀ n ≥ N, Twins n m := by
  obtain ⟨x,y,hx,hy,dx,dy,g,t,lo,hi,fit⟩ := build m hm
  exact ⟨_,t,lo,hi,fit,quadratic fit,allOrders hx hy dx dy g⟩
theorem uniform_refutation (m : Nat) (hm : 5 ≤ m) :
    ∃ n : Nat, n < predicted m ∧ Twins n m := by
  obtain ⟨N,_,_,_,_,q,h⟩ := unit_coefficient m (by omega)
  have := beats m hm
  exact ⟨N,by omega,h N (Nat.le_refl _)⟩
end UnitGap
namespace UnitGap
example : Refutation := uniform_refutation
example : Separation := unit_coefficient
end UnitGap
