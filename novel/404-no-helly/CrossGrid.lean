import Init

/-! The graph obstruction for arbitrary coprime label sizes.
After fixing both target labels, the required tile label in a coordinate
is zero exactly when the graph label equals the target. The following
maps therefore record the base coordinates of the sum. -/
namespace CrossGrid

structure Grid (X Y W Z : Type) where
  sx : X → X
  sy : Y → Y
  sw : W → W
  steps : (Z → Z) → Prop
  xgen : ∀ f : X → Prop, (∀ x, f (sx (sx x)) ↔ f x) → ∀ x x', f x ↔ f x'
  ygen : ∀ f : Y → Prop, (∀ y, f (sy y) ↔ f y) → ∀ y y', f y ↔ f y'
  wgen : ∀ f : W → Prop, (∀ w, f (sw w) ↔ f w) → ∀ w w', f w ↔ f w'
  zgen : ∀ f : Z → Prop, (∀ s, steps s → ∀ z, f (s z) ↔ f z) →
    ∀ z z', f z ↔ f z'

variable {X Y W Z I J : Type} [DecidableEq I] [DecidableEq J]
  (g : Grid X Y W Z) (p : X → Y → W → Z → I) (q : X → Y → W → Z → J)

def Inj {A : Type} (f : A → A) := ∀ u v, f u = f v → u = v

def cross (w : W) (z : Z) (i : I) (j : J) (u : X × Y) : X × Y :=
  (if p u.1 u.2 w z = i then g.sx u.1 else u.1,
   if q u.1 u.2 w z = j then g.sy u.2 else u.2)

theorem obstruction
    (third : ∀ a b : J, ∃ c, a ≠ c ∧ b ≠ c)
    (A : ∀ w z i j, Inj (cross g p q w z i j))
    (D : ∀ x y z j, Inj (fun w => if q x y w z = j then g.sw w else w))
    (B : ∀ s, g.steps s → ∀ x y w i, Inj (fun z => if p x y w z = i then s z else z)) :
    (∀ x y w z, p x (g.sy y) w z = p x y w z ∧ q x (g.sy y) w z = q x y w z) ∨
    (∀ x y w z, p (g.sx x) y w z = p x y w z ∧ q (g.sx x) y w z = q x y w z) := by
  have px (x y w z) : p (g.sx x) y w z = p x y w z := by
    apply Classical.byContradiction
    intro h
    obtain ⟨j, hj, hj'⟩ := third (q x y w z) (q (g.sx x) y w z)
    have e := A w z (p x y w z) j (x,y) (g.sx x,y) (by simp [cross,h,hj,hj'])
    exact h (congrArg (fun u : X × Y => p u.1 y w z) e.symm)
  have pz (x y w s) (hs : g.steps s) (z) : p x y w (s z) = p x y w z := by
    apply Classical.byContradiction
    intro h
    have e := B s hs x y w (p x y w z) z (s z) (by simp [h])
    exact h (congrArg (p x y w) e.symm)
  have qw (x y w z) : q x y (g.sw w) z = q x y w z := by
    apply Classical.byContradiction
    intro h
    have e := D x y z (q x y w z) w (g.sw w) (by simp [h])
    exact h (congrArg (fun t => q x y t z) e.symm)
  have uniform (x y w z x' z') : p x y w z = p x' y w z' := by
    calc
      _ = p x' y w z := (g.xgen (fun t => p t y w z = p x' y w z)
        (by intro t; simp only [px]) x x').mpr rfl
      _ = _ := (g.zgen (fun t => p x' y w t = p x' y w z')
        (by intro s hs t; simp only [pz x' y w s hs]) z z').mpr rfl
  have diag (y w z) (change : ∀ x, p x (g.sy y) w z ≠ p x y w z) (x) :
      q x (g.sy y) w z = q (g.sx x) y w z ∧ q (g.sx x) (g.sy y) w z = q x y w z := by
    constructor
    · apply Classical.byContradiction
      intro h
      have e := A w z (p x (g.sy y) w z) (q (g.sx x) y w z)
        (g.sx x,y) (x,g.sy y) (by simp [cross,px,Ne.symm (change x),h])
      exact h (congrArg (fun u : X × Y => q u.1 u.2 w z) e.symm)
    · apply Classical.byContradiction
      intro h
      have e := A w z (p x y w z) (q x y w z)
        (x,y) (g.sx x,g.sy y) (by simp [cross,px,change x,h])
      exact h (congrArg (fun u : X × Y => q u.1 u.2 w z) e.symm)
  have flat (x y w z) (h : p x (g.sy y) w z ≠ p x y w z) (t : X) :
      q (g.sx t) y w z = q t y w z := by
    have d := diag y w z (fun u e => h ((uniform x _ w z u z).trans
      (e.trans (uniform u y w z x z))))
    have per (u) : q (g.sx (g.sx u)) y w z = q u y w z :=
      (d (g.sx u)).1.symm.trans (d u).2
    exact (g.xgen (fun u => q u y w z = q t y w z)
      (by intro u; simp only [per]) (g.sx t) t).mpr rfl
  have qy (x y w z) : q x (g.sy y) w z = q x y w z := by
    by_cases h : p x (g.sy y) w z = p x y w z
    · apply Classical.byContradiction
      intro hn
      have e := A w z (p x y w z) (q x y w z)
        (x,y) (x,g.sy y) (by simp [cross,h,hn])
      exact hn (congrArg (fun u : X × Y => q u.1 u.2 w z) e.symm)
    · exact (diag y w z (fun u e => h ((uniform x _ w z u z).trans
        (e.trans (uniform u y w z x z)))) x).1.trans (flat x y w z h x)
  by_cases h : ∀ x y w z, p x (g.sy y) w z = p x y w z
  · exact .inl (fun x y w z => ⟨h x y w z, qy x y w z⟩)
  right
  intro x y w z
  refine ⟨px x y w z, ?_⟩
  obtain ⟨a, ha⟩ := Classical.not_forall.mp h
  obtain ⟨b, hb⟩ := Classical.not_forall.mp ha
  obtain ⟨c, hc⟩ := Classical.not_forall.mp hb
  obtain ⟨d, hd⟩ := Classical.not_forall.mp hc
  have k : p a (g.sy b) c z ≠ p a b c z := fun e =>
    hd ((uniform a _ c d a z).trans (e.trans (uniform a b c z a d)))
  apply (g.ygen (fun u => q (g.sx x) u w z = q x u w z)
    (by intro u; simp only [qy]) y b).mpr
  exact (g.wgen (fun u => q (g.sx x) b u z = q x b u z)
    (by intro u; simp only [qw]) w c).mpr (flat a b c z k x)

/-- At each target label, each base point has exactly one source in the relation. -/
def Exact {U L : Type} (C : U → L → Prop) (f : U → L → U) :=
  (∀ t, ∃ u l, C u l ∧ f u l = t) ∧
  (∀ u l v m, C u l → C v m → f u l = f v m → u = v ∧ l = m)

variable (C : X → Y → W → Z → I × J → Prop)

theorem shorter [Nonempty J]
    (third : ∀ a b : J, ∃ c, a ≠ c ∧ b ≠ c)
    (cancel : Inj g.sw)
    (A : ∀ w z (i : I) (j : J), Exact (fun u : X × Y => C u.1 u.2 w z)
      (fun u l => (if l.1 = i then g.sx u.1 else u.1, if l.2 = j then g.sy u.2 else u.2)))
    (D : ∀ x y z (j : J), Exact (fun w => C x y w z)
      (fun w l => if l.2 = j then g.sw w else w))
    (B : ∀ s, g.steps s → ∀ x y w (i : I), Exact (C x y w)
      (fun z l => if l.1 = i then s z else z)) :
    (∀ x y w z l, C x (g.sy y) w z l ↔ C x y w z l) ∨
    (∀ x y w z l, C (g.sx x) y w z l ↔ C x y w z l) := by
  have uniq (x y w z l m) (hl : C x y w z l) (hm : C x y w z m) : l = m := by
    obtain ⟨j,h,k⟩ := third l.2 m.2
    exact ((D x y z j).2 w l w m hl hm (by simp [h,k])).2
  have total (x y w z) : ∃ l, C x y w z l := by
    obtain ⟨u,l,hl,e⟩ := (D x y z (Classical.ofNonempty : J)).1 w
    by_cases h : u = w
    · exact ⟨l, h ▸ hl⟩
    have eu : g.sw u = w := by
      change (if l.2 = (Classical.ofNonempty : J) then g.sw u else u) = w at e
      split at e
      · exact e
      · exact False.elim (h e)
    obtain ⟨j,hj,_⟩ := third l.2 l.2
    obtain ⟨v,m,hm,f⟩ := (D x y z j).1 w
    change (if m.2 = j then g.sw v else v) = w at f
    by_cases k : m.2 = j
    · rw [if_pos k] at f
      have r := cancel v u (f.trans eu.symm)
      subst v
      exact False.elim (hj (by rw [uniq x y u z l m hl hm,k]))
    · rw [if_neg k] at f
      exact ⟨m, f ▸ hm⟩
  let L := fun x y w z => Classical.choose (total x y w z)
  have mem (x y w z) : C x y w z (L x y w z) := Classical.choose_spec (total x y w z)
  have graph (x y w z l) : C x y w z l ↔ l = L x y w z :=
    ⟨fun h => uniq _ _ _ _ _ _ h (mem x y w z), fun e => e.symm ▸ mem x y w z⟩
  have result := obstruction g (fun x y w z => (L x y w z).1)
    (fun x y w z => (L x y w z).2) third
    (fun w z i j u v e => ((A w z i j).2 u _ v _ (mem u.1 u.2 w z) (mem v.1 v.2 w z) e).1)
    (fun x y z j u v e => ((D x y z j).2 u _ v _ (mem x y u z) (mem x y v z) e).1)
    (fun s hs x y w i u v e => ((B s hs x y w i).2 u _ v _ (mem x y w u) (mem x y w v) e).1)
  cases result with
  | inl h =>
    left
    intro x y w z l
    rw [graph,graph,Prod.ext (h x y w z).1 (h x y w z).2]
  | inr h =>
    right
    intro x y w z l
    rw [graph,graph,Prod.ext (h x y w z).1 (h x y w z).2]

#print axioms obstruction
#print axioms shorter
end CrossGrid
