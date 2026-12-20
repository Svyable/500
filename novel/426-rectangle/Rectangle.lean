import Init

/-! A minimal obstruction of every rectangular shape in
    (Z/3)^I × (Z/3)^J × (Z/2)^2. No dilation assumption. -/
namespace Rectangle
variable {I J : Type}

structure Point (I J : Type) where
  x : I → Fin 3
  y : J → Fin 3
  u : Bool
  v : Bool

abbrev Family (I J : Type) := Point I J → Prop

def add (c d : Point I J) : Point I J :=
  ⟨fun i => c.x i + d.x i, fun j => c.y j + d.y j, c.u ^^ d.u, c.v ^^ d.v⟩

def zero : Point I J := ⟨fun _ => 0, fun _ => 0, false, false⟩

def Free (C : Family I J) : Prop :=
  ∀ d, (∀ c, C c → C (add c d)) → d = zero

def tile (i : I) (j : J) (c : Point I J) : Prop :=
  c.u = decide (c.x i ≠ 0) ∧ c.v = decide (c.y j ≠ 0)

def Tiles (i : I) (j : J) (C : Family I J) : Prop :=
  ∀ z, ∃ c, C c ∧ (∃ t, tile i j t ∧ add c t = z) ∧
    ∀ d, C d → (∃ t, tile i j t ∧ add d t = z) → d = c

def bit (x a : Fin 3) (u : Bool) := u ^^ decide (x ≠ a)

def Hits (i : I) (j : J) (z c : Point I J) :=
  bit (c.x i) (z.x i) c.u = z.u ∧ bit (c.y j) (z.y j) c.v = z.v

private theorem shift : ∀ a b : Fin 3, a + (b - a) = b := by decide
private theorem test : ∀ a b : Fin 3, decide (b - a ≠ 0) = decide (a ≠ b) := by decide
private theorem test' : ∀ a b : Fin 3, decide (b ≠ 0) = decide (a ≠ a+b) := by decide

theorem hits (i : I) (j : J) (z c : Point I J) :
    (∃ t, tile i j t ∧ add c t = z) ↔ Hits i j z c := by
  constructor
  · rintro ⟨t, ⟨hu,hv⟩, rfl⟩
    simp only [Hits, bit, add, hu, hv, ← test', and_self]
  · rintro ⟨hu,hv⟩
    refine ⟨⟨fun k => z.x k - c.x k, fun k => z.y k - c.y k,
      decide (c.x i ≠ z.x i), decide (c.y j ≠ z.y j)⟩, ?_, ?_⟩
    · simp only [tile, test, and_self]
    · unfold bit at hu hv
      simp only [add, shift, hu, hv]

private theorem align : ∀ x y : Fin 3, ∀ u v : Bool,
    (x = y → u = v) → ∃ a, bit x a u = bit y a v := by
  intro x y u v
  have h : ∀ x y : Fin 3, ∀ u v : Bool, (x = y → u = v) →
      bit x x u = bit y x v ∨ bit x 0 u = bit y 0 v ∨
      bit x 1 u = bit y 1 v ∨ bit x 2 u = bit y 2 v := by decide
  intro e
  rcases h x y u v e with a|a|a|a
  · exact ⟨x,a⟩
  · exact ⟨0,a⟩
  · exact ⟨1,a⟩
  · exact ⟨2,a⟩

theorem collision {C : Family I J} {i : I} {j : J} (h : Tiles i j C)
    {c d} (hc : C c) (hd : C d)
    (hx : c.x i = d.x i → c.u = d.u)
    (hy : c.y j = d.y j → c.v = d.v) : c = d := by
  obtain ⟨a,ha⟩ := align _ _ _ _ hx
  obtain ⟨b,hb⟩ := align _ _ _ _ hy
  let z : Point I J := ⟨fun _ => a, fun _ => b, bit (d.x i) a d.u, bit (d.y j) b d.v⟩
  obtain ⟨w,_,_,uniq⟩ := h z
  exact (uniq c hc ((hits i j z c).mpr ⟨ha,hb⟩)).trans
    (uniq d hd ((hits i j z d).mpr ⟨rfl,rfl⟩)).symm

theorem pair [Nonempty I] [Nonempty J] {C : Family I J} (h : ∀ i j, Tiles i j C)
    {c d} (hc : C c) (hd : C d) (ne : c ≠ d) :
    (c.x = d.x ∧ c.u ≠ d.u) ∨ (c.y = d.y ∧ c.v ≠ d.v) := by
  apply Classical.byContradiction
  intro bad
  have side {K : Type} [Nonempty K] (x y : K → Fin 3) (u v : Bool)
      (no : ¬ (x = y ∧ u ≠ v)) : ∃ i, x i = y i → u = v := by
    apply Classical.byContradiction
    intro hn
    have eq := funext (fun k => Classical.byContradiction
      (fun neq : x k ≠ y k => hn ⟨k,fun e => (neq e).elim⟩))
    exact no ⟨eq,fun e => hn ⟨(Classical.choice (inferInstance : Nonempty K)),fun _ => e⟩⟩
  obtain ⟨i,hi⟩ := side c.x d.x c.u d.u (fun a => bad (.inl a))
  obtain ⟨j,hj⟩ := side c.y d.y c.v d.v (fun a => bad (.inr a))
  exact ne (collision (h i j) hc hd hi hj)

theorem obstruction [Nonempty I] [Nonempty J] {C : Family I J}
    (h : ∀ i j, Tiles i j C) : ¬ Free C := by
  intro free
  let i := (Classical.choice (inferInstance : Nonempty I))
  let j := (Classical.choice (inferInstance : Nonempty J))
  have axis (c d) (hc : C c) (hd : C d) : c.x = d.x ∨ c.y = d.y := by
    by_cases e : c = d
    · exact .inl (congrArg Point.x e)
    rcases pair h hc hd e with a|b
    · exact .inl a.1
    · exact .inr b.1
  have dich : (∀ c d, C c → C d → c.x = d.x) ∨
      (∀ c d, C c → C d → c.y = d.y) := by
    by_cases all : ∀ c d, C c → C d → c.x = d.x
    · exact .inl all
    right
    intro c d hc hd
    apply Classical.byContradiction
    intro ne
    have same (w) (hw : C w) : w.x = c.x := by
      rcases axis w c hw hc with a|b
      · exact a
      rcases axis w d hw hd with a|a
      · exact a.trans ((axis c d hc hd).resolve_right ne).symm
      exact (ne (b.symm.trans a)).elim
    exact all fun w z hw hz => (same w hw).trans (same z hz).symm
  rcases dich with all|all
  · let p : Point I J := {zero with v := true}
    have e := free p (by
      intro c hc
      obtain ⟨d,hd,hit,_⟩ := h i j (add c p)
      obtain ⟨hu,hv⟩ := (hits i j _ _).mp hit
      have ex := all d c hd hc
      simp [p, add, zero, bit, ex] at hu
      have ey : d.y = c.y := by
        by_cases eq : d = c
        · rw [eq]
        exact ((pair h hd hc eq).resolve_left (fun a => a.2 hu)).1
      simp [p, add, zero, bit, ey] at hv
      have eq : d = add c p := by
        cases d
        cases c
        simp [p, add, zero]
        exact ⟨ex,ey,hu,hv⟩
      exact eq ▸ hd)
    exact Bool.noConfusion (congrArg Point.v e)
  · let p : Point I J := {zero with u := true}
    have e := free p (by
      intro c hc
      obtain ⟨d,hd,hit,_⟩ := h i j (add c p)
      obtain ⟨hu,hv⟩ := (hits i j _ _).mp hit
      have ey := all d c hd hc
      simp [p, add, zero, bit, ey] at hv
      have ex : d.x = c.x := by
        by_cases eq : d = c
        · rw [eq]
        exact ((pair h hd hc eq).resolve_right (fun a => a.2 hv)).1
      simp [p, add, zero, bit, ex] at hu
      have eq : d = add c p := by
        cases d
        cases c
        simp [p, add, zero]
        exact ⟨ex,ey,hu,hv⟩
      exact eq ▸ hd)
    exact Bool.noConfusion (congrArg Point.u e)

section
variable [DecidableEq I] [DecidableEq J]

def spike {K : Type} [DecidableEq K] (a : K) (v : Bool) (k : K) : Fin 3 :=
  if k = a ∧ v = true then 1 else 0

def graph (a : I) (b : J) (u v : Bool) : Point I J :=
  ⟨spike a v, spike b u, u, v⟩

def witness (a : I) (b : J) : Family I J :=
  fun c => c = graph a b c.u c.v

theorem aperiodic (a : I) (b : J) : Free (witness a b) := by
  intro d move
  have h := move (graph a b false false) rfl
  have h' := move (graph a b true true) rfl
  unfold witness at h h'
  have hx := congrFun (congrArg Point.x h) a
  have hy := congrFun (congrArg Point.y h) b
  have hx' := congrFun (congrArg Point.x h') a
  have hy' := congrFun (congrArg Point.y h') b
  have hv : d.v = false := by
    cases e : d.v
    · rfl
    · simp [add, graph, spike, e] at hx hx'
      rw [hx] at hx'
      contradiction
  have hu : d.u = false := by
    cases e : d.u
    · rfl
    · simp [add, graph, spike, e] at hy hy'
      rw [hy] at hy'
      contradiction
  cases d
  simp_all [add, graph, spike, zero, funext_iff]

private theorem inv : ∀ x y : Fin 3, ∀ u v, bit x y u = v ↔ u = bit x y v := by decide

theorem deletion (a : I) (b : J) (i : I) (j : J) (ne : (i,j) ≠ (a,b)) :
    Tiles i j (witness a b) := by
  intro z
  let f := fun v => bit (spike a v i) (z.x i) z.u
  let g := fun u => bit (spike b u j) (z.y j) z.v
  have spec (u v) : Hits i j z (graph a b u v) ↔ u = f v ∧ v = g u :=
    and_congr (inv _ _ _ _) (inv _ _ _ _)
  have build (u v) (hu : u = f v) (hv : v = g u)
      (uniq : ∀ r s, r = f s → s = g r → r = u ∧ s = v) :
      ∃ c, witness a b c ∧ (∃ t, tile i j t ∧ add c t = z) ∧
        ∀ d, witness a b d → (∃ t, tile i j t ∧ add d t = z) → d = c := by
    refine ⟨graph a b u v, rfl, (hits i j z _).mpr ((spec u v).mpr ⟨hu,hv⟩), ?_⟩
    intro d hd hit
    have s := (hits i j z d).mp hit
    unfold witness at hd
    rw [hd] at s
    obtain ⟨hr,hs⟩ := (spec _ _).mp s
    obtain ⟨e,e'⟩ := uniq _ _ hr hs
    exact hd.trans (by rw [e,e'])
  by_cases hi : i = a
  · have hj : j ≠ b := fun h => ne (by rw [hi,h])
    have cg (u) : g u = g false := by simp [g,spike,hj]
    apply build (f (g false)) (g false) rfl (cg _).symm
    intro r s hr hs
    exact ⟨hr.trans (congrArg f (hs.trans (cg r))),hs.trans (cg r)⟩
  · have cf (v) : f v = f false := by simp [f,spike,hi]
    apply build (f false) (g (f false)) (cf _).symm rfl
    intro r s hr hs
    exact ⟨hr.trans (cf s),hs.trans (congrArg g (hr.trans (cf s)))⟩

theorem classification [Nonempty I] [Nonempty J] (S : I → J → Prop) :
    (∃ C, Free C ∧ ∀ i j, S i j → Tiles i j C) ↔ ∃ a b, ¬ S a b := by
  constructor
  · rintro ⟨C,free,h⟩
    apply Classical.byContradiction
    intro none
    exact obstruction (fun i j => h i j (Classical.byContradiction
      (fun miss => none ⟨i,j,miss⟩))) free
  · rintro ⟨a,b,miss⟩
    refine ⟨witness a b, aperiodic a b, fun i j hij => deletion a b i j ?_⟩
    intro eq
    cases eq
    exact miss hij

theorem distinct [Nonempty I] [Nonempty J] {a i : I} {b j : J}
    (diff : (i,j) ≠ (a,b)) : tile i j ≠ tile a b := by
  intro same
  apply obstruction (C := witness a b) _ (aperiodic a b)
  intro r s
  by_cases e : (r,s) = (a,b)
  · cases e
    have h := deletion a b i j diff
    unfold Tiles at h ⊢
    rw [same] at h
    exact h
  exact deletion a b r s e
end

theorem cancel (c t w : Point I J) (h : add c t = add c w) : t = w := by
  have f : ∀ x y z : Fin 3, x+y = x+z → y = z := by decide
  have hx := funext fun i => f _ _ _ (congrFun (congrArg Point.x h) i)
  have hy := funext fun j => f _ _ _ (congrFun (congrArg Point.y h) j)
  have hu := Bool.xor_right_inj.mp (congrArg Point.u h)
  have hv := Bool.xor_right_inj.mp (congrArg Point.v h)
  cases t
  cases w
  rw [Point.mk.injEq]
  exact ⟨hx,hy,hu,hv⟩
end Rectangle

#print axioms Rectangle.obstruction
#print axioms Rectangle.aperiodic
#print axioms Rectangle.deletion
#print axioms Rectangle.classification

#print axioms Rectangle.distinct
#print axioms Rectangle.cancel

/-! The graph criterion for integer coordinates after horizontal dilation.
U and V need not be prime fields. Entries encode residues as naturals. -/
namespace DilationGrid
variable {I J U V : Type}

structure Graph (I J U V : Type) where
  row : U → V → I → Nat
  col : U → V → J → Nat

def Separates (g : Graph I J U V) (i : I) (j : J) : Prop :=
  ∀ u v w z, (u,v) ≠ (w,z) →
    (g.row u v i = g.row w z i ∧ u ≠ w) ∨
    (g.col u v j = g.col w z j ∧ v ≠ z)

def Essential (g : Graph I J U V) : Prop :=
  (∃ u w v, (g.row u v,g.col u v) ≠ (g.row w v,g.col w v)) ∧
  (∃ u v z, (g.row u v,g.col u v) ≠ (g.row u z,g.col u z))

/-- Full separation forces a zero direction, using only three corners. -/
theorem collapse [Nonempty I] [Nonempty J] (g : Graph I J U V)
    (all : ∀ i j, Separates g i j) : ¬ Essential g := by
  let i := Classical.choice (inferInstance : Nonempty I)
  let j := Classical.choice (inferInstance : Nonempty J)
  have row (u w : U) (v : V) : g.row u v = g.row w v := by
    by_cases h : u = w
    · rw [h]
    exact funext fun k => ((all k j u v w v (fun e => h (congrArg Prod.fst e))).resolve_right
      (fun s => s.2 rfl)).1
  have col (u : U) (v z : V) : g.col u v = g.col u z := by
    by_cases h : v = z
    · rw [h]
    exact funext fun k => ((all i k u v u z (fun e => h (congrArg Prod.snd e))).resolve_left
      (fun s => s.2 rfl)).1
  rintro ⟨⟨u,w,t,hc⟩,⟨r,v,z,hr⟩⟩
  have ne : (u,v) ≠ (w,z) := by
    intro e
    exact hc (by rw [show u = w from congrArg Prod.fst e])
  have cr : g.row u v ≠ g.row w z := by
    intro e
    exact hr (Prod.ext ((row r u v).trans (e.trans (row w r z))) (col r v z))
  have cc : g.col u v ≠ g.col w z := by
    intro e
    exact hc (Prod.ext (row u w t) ((col u t v).trans (e.trans (col w z t))))
  apply cr
  apply funext
  intro k
  apply Classical.byContradiction
  intro bad
  exact cc (funext fun l => ((all k l u v w z ne).resolve_left (fun s => bad s.1)).1)

variable [DecidableEq I] [DecidableEq J] [DecidableEq U] [DecidableEq V]

def crossed (a : I) (b : J) (s : U) (t : V) : Graph I J U V where
  row _ v i := if i = a ∧ v ≠ t then 1 else 0
  col u _ j := if j = b ∧ u ≠ s then 1 else 0

theorem deletion (a : I) (b : J) (s : U) (t : V) (i : I) (j : J)
    (miss : (i,j) ≠ (a,b)) : Separates (crossed a b s t) i j := by
  intro u v w z ne
  by_cases p : u = w
  · subst w
    exact .inr ⟨rfl,fun e => ne (by rw [e])⟩
  by_cases q : v = z
  · subst z
    exact .inl ⟨rfl,p⟩
  by_cases h : i = a
  · have hj : j ≠ b := fun e => miss (by rw [e,h])
    exact .inr ⟨by simp [crossed,hj],q⟩
  exact .inl ⟨by simp [crossed,h],p⟩

theorem criterion [Nonempty I] [Nonempty J] (s w : U) (t z : V)
    (hu : w ≠ s) (hv : z ≠ t) (S : I → J → Prop) :
    (∃ g : Graph I J U V, Essential g ∧ ∀ i j, S i j → Separates g i j) ↔
      ∃ a b, ¬ S a b := by
  constructor
  · rintro ⟨g,e,h⟩
    apply Classical.byContradiction
    intro no
    exact collapse g (fun i j => h i j (Classical.byContradiction
      (fun m => no ⟨i,j,m⟩))) e
  · rintro ⟨a,b,m⟩
    refine ⟨crossed a b s t, ⟨⟨s,w,t,?_⟩,⟨s,t,z,?_⟩⟩, ?_⟩
    · intro h
      have e := congrFun (congrArg Prod.snd h) b
      simp [crossed,hu] at e
    · intro h
      have e := congrFun (congrArg Prod.fst h) a
      simp [crossed,hv] at e
    · intro i j h
      apply deletion
      intro e
      cases e
      exact m h

end DilationGrid
#print axioms DilationGrid.criterion
