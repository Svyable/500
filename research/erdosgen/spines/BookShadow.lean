import Lean

namespace ErdosGen.BookShadow

structure Word (A B C : Type) where
  x : A
  y : B
  z : C

variable {A B C : Type}

def separated {T U : Type} (f : T → U) (p q r : T) : Prop :=
  f p ≠ f q ∧ f p ≠ f r ∧ f q ≠ f r

def Trifferent (S : (Word A B C) → Prop) : Prop :=
  ∀ p q r, S p → S q → S r → p ≠ q → p ≠ r → q ≠ r →
    separated Word.x p q r ∨ separated Word.y p q r ∨ separated Word.z p q r

/-- The three pair projections determine exactly the original words:
there are no extra triangles in the tripartite pair-shadow. -/
def ShadowClosed (S : (Word A B C) → Prop) : Prop :=
  ∀ t : (Word A B C),
    (∃ p, S p ∧ p.x = t.x ∧ p.y = t.y) →
    (∃ q, S q ∧ q.x = t.x ∧ q.z = t.z) →
    (∃ r, S r ∧ r.y = t.y ∧ r.z = t.z) → S t

/-- If an edge of the pair-shadow is in more than one triangle, the
opposite vertex of each such triangle is private to that triangle. -/
def PrivatePages (S : (Word A B C) → Prop) : Prop :=
  (∀ p q, S p → S q → p ≠ q → p.x = q.x → p.y = q.y →
      ∀ r, S r → r.z = p.z → r = p) ∧
  (∀ p q, S p → S q → p ≠ q → p.x = q.x → p.z = q.z →
      ∀ r, S r → r.y = p.y → r = p) ∧
  (∀ p q, S p → S q → p ≠ q → p.y = q.y → p.z = q.z →
      ∀ r, S r → r.x = p.x → r = p)

theorem eq_fields {p q : (Word A B C)} (hx : p.x = q.x) (hy : p.y = q.y)
    (hz : p.z = q.z) : p = q := by
  cases p
  cases q
  simp_all

theorem closed_of_trifferent {S : (Word A B C) → Prop} (h : Trifferent S) : ShadowClosed S := by
  intro t hp hq hr
  obtain ⟨p, hp, hpx, hpy⟩ := hp
  obtain ⟨q, hq, hqx, hqz⟩ := hq
  obtain ⟨r, hr, hry, hrz⟩ := hr
  apply Classical.byContradiction
  intro ht
  have hpq : p ≠ q := by intro e; subst q; exact ht (eq_fields hpx hpy hqz ▸ hp)
  have hpr : p ≠ r := by intro e; subst r; exact ht (eq_fields hpx hpy hrz ▸ hp)
  have hqr : q ≠ r := by intro e; subst r; exact ht (eq_fields hqx hry hqz ▸ hq)
  rcases h p q r hp hq hr hpq hpr hqr with e | e | e
  · exact e.1 (hpx.trans hqx.symm)
  · exact e.2.1 (hpy.trans hry.symm)
  · exact e.2.2 (hqz.trans hrz.symm)

theorem private_of_trifferent {S : (Word A B C) → Prop} (h : Trifferent S) : PrivatePages S := by
  refine ⟨?_, ?_, ?_⟩
  · intro p q hp hq hpq hx hy r hr hz
    apply Classical.byContradiction
    intro hrp
    have hpr : p ≠ r := Ne.symm hrp
    have hqr : q ≠ r := by
      intro hqr
      subst r
      exact hpq (eq_fields hx hy hz.symm)
    rcases h p q r hp hq hr hpq hpr hqr with e | e | e
    · exact e.1 hx
    · exact e.1 hy
    · exact e.2.1 hz.symm
  · intro p q hp hq hpq hx hz r hr hy
    apply Classical.byContradiction
    intro hrp
    have hpr : p ≠ r := Ne.symm hrp
    have hqr : q ≠ r := by
      intro hqr
      subst r
      exact hpq (eq_fields hx hy.symm hz)
    rcases h p q r hp hq hr hpq hpr hqr with e | e | e
    · exact e.1 hx
    · exact e.2.1 hy.symm
    · exact e.1 hz
  · intro p q hp hq hpq hy hz r hr hx
    apply Classical.byContradiction
    intro hrp
    have hpr : p ≠ r := Ne.symm hrp
    have hqr : q ≠ r := by
      intro hqr
      subst r
      exact hpq (eq_fields hx.symm hy hz)
    rcases h p q r hp hq hr hpq hpr hqr with e | e | e
    · exact e.2.1 hx.symm
    · exact e.1 hy
    · exact e.1 hz

/-- Three pairwise overlaps on distinct coordinates create a forced
shadow triangle. It is incompatible with private pages. -/
theorem cycle_forbidden {S : (Word A B C) → Prop} (hc : ShadowClosed S) (hpv : PrivatePages S)
    {p q r : (Word A B C)} (hp : S p) (hq : S q) (hr : S r)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hx : p.x = q.x) (hy : p.y = r.y) (hz : q.z = r.z) : False := by
  let t : (Word A B C) := ⟨p.x,p.y,q.z⟩
  have ht : S t := hc t ⟨p,hp,rfl,rfl⟩ ⟨q,hq,hx.symm,rfl⟩ ⟨r,hr,hy.symm,hz.symm⟩
  by_cases htp : t = p
  · have hpz : p.z = q.z := by
      have e := congrArg Word.z htp
      exact e.symm
    exact hpr (hpv.2.1 p q hp hq hpq hx hpz r hr hy.symm).symm
  · have hqt : q = t := hpv.1 t p ht hp htp rfl rfl q hq rfl
    have hpy : p.y = q.y := by
      have e := congrArg Word.y hqt
      exact e.symm
    exact hqr (hpv.1 q p hq hp hpq.symm hx.symm hpy.symm r hr hz.symm).symm

theorem collision_of_not_separated {T U : Type} {f : T → U} {p q r : T}
    (h : ¬ separated f p q r) : f p = f q ∨ f p = f r ∨ f q = f r := by
  classical
  apply Classical.byContradiction
  intro hn
  apply h
  exact ⟨fun e => hn (Or.inl e), fun e => hn (Or.inr (Or.inl e)),
    fun e => hn (Or.inr (Or.inr e))⟩

theorem trifferent_of_shadow_private {S : (Word A B C) → Prop} (hc : ShadowClosed S)
    (hpv : PrivatePages S) : Trifferent S := by
  intro p q r hp hq hr hpq hpr hqr
  classical
  apply Classical.byContradiction
  intro hn
  have nx : ¬ separated Word.x p q r := fun h => hn (Or.inl h)
  have ny : ¬ separated Word.y p q r := fun h => hn (Or.inr (Or.inl h))
  have nz : ¬ separated Word.z p q r := fun h => hn (Or.inr (Or.inr h))
  have cx := collision_of_not_separated nx
  have cy := collision_of_not_separated ny
  have cz := collision_of_not_separated nz
  obtain ⟨privxy, privxz, privyz⟩ := hpv
  have badxy (a b c : (Word A B C)) (ha : S a) (hb : S b) (hc' : S c)
      (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
      (ex : a.x = b.x) (ey : a.y = b.y) : separated Word.z a b c :=
    ⟨fun ez => hab (eq_fields ex ey ez),
      fun ez => hac (privxy a b ha hb hab ex ey c hc' ez.symm).symm,
      fun ez => hbc (privxy b a hb ha hab.symm ex.symm ey.symm c hc' ez.symm).symm⟩
  have badxz (a b c : (Word A B C)) (ha : S a) (hb : S b) (hc' : S c)
      (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
      (ex : a.x = b.x) (ez : a.z = b.z) : separated Word.y a b c :=
    ⟨fun ey => hab (eq_fields ex ey ez),
      fun ey => hac (privxz a b ha hb hab ex ez c hc' ey.symm).symm,
      fun ey => hbc (privxz b a hb ha hab.symm ex.symm ez.symm c hc' ey.symm).symm⟩
  have badyz (a b c : (Word A B C)) (ha : S a) (hb : S b) (hc' : S c)
      (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
      (ey : a.y = b.y) (ez : a.z = b.z) : separated Word.x a b c :=
    ⟨fun ex => hab (eq_fields ex ey ez),
      fun ex => hac (privyz a b ha hb hab ey ez c hc' ex.symm).symm,
      fun ex => hbc (privyz b a hb ha hab.symm ey.symm ez.symm c hc' ex.symm).symm⟩
  have perm1 {U : Type} {f : (Word A B C) → U} :
    separated f p r q → separated f p q r :=
    fun h => ⟨h.2.1, h.1, h.2.2.symm⟩
  have perm2 {U : Type} {f : (Word A B C) → U} :
    separated f q r p → separated f p q r :=
    fun h => ⟨h.2.1.symm,h.2.2.symm,h.1⟩
  rcases cx with x | x | x <;> rcases cy with y | y | y <;> rcases cz with z | z | z
  all_goals first
    | exact nz (badxy p q r hp hq hr hpq hpr hqr x y)
    | exact nz (perm1 (badxy p r q hp hr hq hpr hpq hqr.symm x y))
    | exact nz (perm2 (badxy q r p hq hr hp hqr hpq.symm hpr.symm x y))
    | exact ny (badxz p q r hp hq hr hpq hpr hqr x z)
    | exact ny (perm1 (badxz p r q hp hr hq hpr hpq hqr.symm x z))
    | exact ny (perm2 (badxz q r p hq hr hp hqr hpq.symm hpr.symm x z))
    | exact nx (badyz p q r hp hq hr hpq hpr hqr y z)
    | exact nx (perm1 (badyz p r q hp hr hq hpr hpq hqr.symm y z))
    | exact nx (perm2 (badyz q r p hq hr hp hqr hpq.symm hpr.symm y z))
    | exact cycle_forbidden hc ⟨privxy,privxz,privyz⟩ hp hq hr hpq hpr hqr x y z
    | exact cycle_forbidden hc ⟨privxy,privxz,privyz⟩ hq hp hr hpq.symm hqr hpr x.symm y z
    | exact cycle_forbidden hc ⟨privxy,privxz,privyz⟩ hp hr hq hpr hpq hqr.symm x y z.symm
    | exact cycle_forbidden hc ⟨privxy,privxz,privyz⟩ hr hp hq hpr.symm hqr.symm hpq x.symm y.symm z
    | exact cycle_forbidden hc ⟨privxy,privxz,privyz⟩ hq hr hp hqr hpq.symm hpr.symm x y.symm z.symm
    | exact cycle_forbidden hc ⟨privxy,privxz,privyz⟩ hr hq hp hqr.symm hpr.symm hpq.symm x.symm y.symm z.symm

/-- Exact characterization of three-coordinate trifference by the
tripartite pair-shadow and a private-page condition on books. -/
theorem trifferent_iff_shadow_private {S : (Word A B C) → Prop} :
    Trifferent S ↔ ShadowClosed S ∧ PrivatePages S :=
  ⟨fun h => ⟨closed_of_trifferent h,private_of_trifferent h⟩,
    fun h => trifferent_of_shadow_private h.1 h.2⟩
#print axioms trifferent_iff_shadow_private

end ErdosGen.BookShadow

namespace ErdosGen.BookShadow

variable {A B C : Type}

def Linear (S : Word A B C → Prop) : Prop :=
  ∀ p q, S p → S q →
    ((p.x=q.x ∧ p.y=q.y) ∨ (p.x=q.x ∧ p.z=q.z) ∨ (p.y=q.y ∧ p.z=q.z)) → p=q

def NoPrivate (S : Word A B C → Prop) : Prop :=
  ∀ p, S p →
    (∃ q, S q ∧ p ≠ q ∧ p.x = q.x) ∧
    (∃ q, S q ∧ p ≠ q ∧ p.y = q.y) ∧
    (∃ q, S q ∧ p ≠ q ∧ p.z = q.z)

theorem linear_of_private_pages_no_private {S : Word A B C → Prop}
    (h : PrivatePages S) (hn : NoPrivate S) : Linear S := by
  intro p q hp hq e
  apply Classical.byContradiction
  intro hnq
  obtain ⟨hx,hy,hz⟩ := hn p hp
  rcases e with ⟨ex,ey⟩ | ⟨ex,ez⟩ | ⟨ey,ez⟩
  · obtain ⟨r,hr,hpr,hrz⟩ := hz
    exact hpr (h.1 p q hp hq hnq ex ey r hr hrz.symm).symm
  · obtain ⟨r,hr,hpr,hry⟩ := hy
    exact hpr (h.2.1 p q hp hq hnq ex ez r hr hry.symm).symm
  · obtain ⟨r,hr,hpr,hrx⟩ := hx
    exact hpr (h.2.2 p q hp hq hnq ey ez r hr hrx.symm).symm

theorem private_pages_of_linear {S : Word A B C → Prop} (h : Linear S) :
    PrivatePages S := by
  constructor
  · intro p q hp hq hn hx hy
    exact False.elim (hn (h p q hp hq (Or.inl ⟨hx,hy⟩)))
  constructor
  · intro p q hp hq hn hx hz
    exact False.elim (hn (h p q hp hq (Or.inr (Or.inl ⟨hx,hz⟩))))
  · intro p q hp hq hn hy hz
    exact False.elim (hn (h p q hp hq (Or.inr (Or.inr ⟨hy,hz⟩))))

/-- In a private-free core, three-coordinate trifference is exactly
the edge-disjoint, triangle-closed condition for its tripartite shadow. -/
theorem core_iff_shadow_linear {S : Word A B C → Prop} (hn : NoPrivate S) :
    Trifferent S ↔ ShadowClosed S ∧ Linear S :=
  ⟨fun h => ⟨closed_of_trifferent h,linear_of_private_pages_no_private (private_of_trifferent h) hn⟩,
    fun h => trifferent_of_shadow_private h.1 (private_pages_of_linear h.2)⟩

def AddWord (S : Word A B C → Prop) (t : Word A B C) : Word A B C → Prop :=
  fun p => S p ∨ p = t

/-- An existing third letter occurs both in the chosen row and column. -/
def CommonColor (S : Word A B C → Prop) (t : Word A B C) : Prop :=
  ∃ p q, S p ∧ S q ∧ p.x = t.x ∧ q.y = t.y ∧ p.z = q.z

/-- A fresh-color page can attach to a private-free core if and only if
the chosen row and column have no common old color. This includes the
case of an already occupied cell (p=q witnesses the obstruction). -/
theorem fresh_color_extension_iff {S : Word A B C → Prop}
    (h : Trifferent S) (hn : NoPrivate S) (t : Word A B C)
    (fresh : ∀ p, S p → p.z ≠ t.z) :
    Trifferent (AddWord S t) ↔ ¬ CommonColor S t := by
  have lin := (core_iff_shadow_linear hn).mp h |>.2
  have tx : ∀ p, S p → t ≠ p := fun p hp e => fresh p hp (congrArg Word.z e.symm)
  constructor
  · intro he hc
    obtain ⟨p,q,hp,hq,hpx,hqy,hpqz⟩ := hc
    by_cases epq : p=q
    · subst q
      obtain ⟨r,hr,hpr,hprz⟩ := (hn p hp).2.2
      rcases he t p r (Or.inr rfl) (Or.inl hp) (Or.inl hr) (tx p hp) (tx r hr) hpr with e|e|e
      · exact e.1 hpx.symm
      · exact e.1 hqy.symm
      · exact e.2.2 hprz
    · rcases he t p q (Or.inr rfl) (Or.inl hp) (Or.inl hq) (tx p hp) (tx q hq) epq with e|e|e
      · exact e.1 hpx.symm
      · exact e.2.1 hqy.symm
      · exact e.2.2 hpqz
  · intro noCommon
    have freshCase : ∀ p q, S p → S q → p≠q →
        separated Word.x t p q ∨ separated Word.y t p q ∨ separated Word.z t p q := by
      intro p q hp hq hpq
      classical
      by_cases hz : p.z=q.z
      · have hx : p.x ≠ q.x := fun ex => hpq (lin p q hp hq (Or.inr (Or.inl ⟨ex,hz⟩)))
        have hy : p.y ≠ q.y := fun ey => hpq (lin p q hp hq (Or.inr (Or.inr ⟨ey,hz⟩)))
        by_cases hxp : t.x = p.x
        · right; left
          refine ⟨?_,?_,hy⟩
          · intro e; exact noCommon ⟨p,p,hp,hp,hxp.symm,e.symm,rfl⟩
          · intro e; exact noCommon ⟨p,q,hp,hq,hxp.symm,e.symm,hz⟩
        · by_cases hxq : t.x = q.x
          · right; left
            refine ⟨?_,?_,hy⟩
            · intro e; exact noCommon ⟨q,p,hq,hp,hxq.symm,e.symm,hz.symm⟩
            · intro e; exact noCommon ⟨q,q,hq,hq,hxq.symm,e.symm,rfl⟩
          · exact Or.inl ⟨hxp,hxq,hx⟩
      · exact Or.inr (Or.inr ⟨(fresh p hp).symm,(fresh q hq).symm,hz⟩)
    intro p q r hp hq hr hpq hpr hqr
    rcases hp with hp|rfl <;> rcases hq with hq|rfl <;> rcases hr with hr|rfl
    · exact h p q r hp hq hr hpq hpr hqr
    · have sep := freshCase p q hp hq hpq
      rcases sep with e|e|e <;>
        first
        | exact Or.inl ⟨e.2.2,e.1.symm,e.2.1.symm⟩
        | exact Or.inr (Or.inl ⟨e.2.2,e.1.symm,e.2.1.symm⟩)
        | exact Or.inr (Or.inr ⟨e.2.2,e.1.symm,e.2.1.symm⟩)
    · have sep := freshCase p r hp hr hpr
      rcases sep with e|e|e <;>
        first
        | exact Or.inl ⟨e.1.symm,e.2.2,e.2.1⟩
        | exact Or.inr (Or.inl ⟨e.1.symm,e.2.2,e.2.1⟩)
        | exact Or.inr (Or.inr ⟨e.1.symm,e.2.2,e.2.1⟩)
    · exact False.elim (hqr rfl)
    · exact freshCase q r hq hr hqr
    · exact False.elim (hpr rfl)
    · exact False.elim (hpq rfl)
    · exact False.elim (hpq rfl)

#print axioms core_iff_shadow_linear
#print axioms fresh_color_extension_iff

end ErdosGen.BookShadow

namespace ErdosGen.BookShadow
variable {A B C : Type}

def UnionWords (S T : Word A B C → Prop) : Word A B C → Prop :=
  fun p => S p ∨ T p

def NoOldRectangle (S T : Word A B C → Prop) : Prop :=
  ∀ t u p, T t → T u → S p → p.x=t.x → p.y=u.y → False

def NewMatching (T : Word A B C → Prop) : Prop :=
  ∀ p q, T p → T q → p ≠ q → p.x ≠ q.x ∧ p.y ≠ q.y

def TripleSeparated (p q r : Word A B C) : Prop :=
  separated Word.x p q r ∨ separated Word.y p q r ∨ separated Word.z p q r

theorem sep_rotate {U V : Type} {f : U → V} {p q r : U}
    (h : separated f p q r) : separated f q r p :=
  ⟨h.2.2,h.1.symm,h.2.1.symm⟩
theorem triple_rotate {p q r : Word A B C} (h : TripleSeparated p q r) :
    TripleSeparated q r p := by
  rcases h with hx|hy|hz
  · exact Or.inl (sep_rotate hx)
  · exact Or.inr (Or.inl (sep_rotate hy))
  · exact Or.inr (Or.inr (sep_rotate hz))

/-- Simultaneous insertion of a whole fresh-color matching into a private-free
core has exactly two static tests: each new cell has disjoint old palettes,
and the Cartesian product of the selected rows and columns is old-edge-free. -/
theorem fresh_matching_extension_iff {S T : Word A B C → Prop}
    (h : Trifferent S) (hn : NoPrivate S) (c : C)
    (fresh : ∀ p, S p → p.z ≠ c) (mono : ∀ p, T p → p.z=c)
    (hm : NewMatching T) :
    Trifferent (UnionWords S T) ↔
      (∀ t, T t → ¬ CommonColor S t) ∧ NoOldRectangle S T := by
  have distinctST : ∀ s t, S s → T t → s ≠ t := by
    intro s t hs ht he
    exact fresh s hs ((congrArg Word.z he).trans (mono t ht))
  constructor
  · intro hu
    have safe : ∀ t, T t → ¬ CommonColor S t := by
      intro t ht
      apply (fresh_color_extension_iff h hn t (fun p hp e => fresh p hp (e.trans (mono t ht)))).mp
      intro p q r hp hq hr hpq hpr hqr
      have sub : ∀ a, AddWord S t a → UnionWords S T a := by
        intro a ha; rcases ha with ha|ha
        · exact Or.inl ha
        · exact Or.inr (ha.symm ▸ ht)
      exact hu p q r (sub p hp) (sub q hq) (sub r hr) hpq hpr hqr
    refine ⟨safe,?_⟩
    intro t u p ht hu' hp hx hy
    by_cases etu : t=u
    · subst u
      exact safe t ht ⟨p,p,hp,hp,hx,hy,rfl⟩
    · rcases hu t u p (Or.inr ht) (Or.inr hu') (Or.inl hp) etu
        (distinctST p t hp ht).symm (distinctST p u hp hu').symm with e|e|e
      · exact e.2.1 hx.symm
      · exact e.2.2 hy.symm
      · exact e.1 ((mono t ht).trans (mono u hu').symm)
  · intro ⟨safe,hrect⟩
    have oneNew : ∀ t p q, T t → S p → S q → p≠q → TripleSeparated t p q := by
      intro t p q ht hp hq hpq
      have hf : ∀ a, S a → a.z ≠ t.z := fun a ha e => fresh a ha (e.trans (mono t ht))
      have ext := (fresh_color_extension_iff h hn t hf).mpr (safe t ht)
      exact ext t p q (Or.inr rfl) (Or.inl hp) (Or.inl hq)
        (distinctST p t hp ht).symm (distinctST q t hq ht).symm hpq
    have twoNew : ∀ t u p, T t → T u → S p → t≠u → TripleSeparated t u p := by
      intro t u p ht hu hp htu
      have e := hm t u ht hu htu
      by_cases hx : p.x=t.x
      · exact Or.inr (Or.inl ⟨e.2, fun hy => hrect t t p ht ht hp hx hy.symm,
          fun hy => hrect t u p ht hu hp hx hy.symm⟩)
      · by_cases hx' : p.x=u.x
        · exact Or.inr (Or.inl ⟨e.2, fun hy => hrect u t p hu ht hp hx' hy.symm,
            fun hy => hrect u u p hu hu hp hx' hy.symm⟩)
        · exact Or.inl ⟨e.1,fun h => hx h.symm,fun h => hx' h.symm⟩
    intro p q r hp hq hr hpq hpr hqr
    rcases hp with hp|hp <;> rcases hq with hq|hq <;> rcases hr with hr|hr
    · exact h p q r hp hq hr hpq hpr hqr
    · exact triple_rotate (oneNew r p q hr hp hq hpq)
    · exact triple_rotate (triple_rotate (oneNew q r p hq hr hp hpr.symm))
    · exact triple_rotate (triple_rotate (twoNew q r p hq hr hp hqr))
    · exact oneNew p q r hp hq hr hqr
    · exact triple_rotate (twoNew r p q hr hp hq hpr.symm)
    · exact twoNew p q r hp hq hr hpq
    · exact Or.inl ⟨(hm p q hp hq hpq).1,(hm p r hp hr hpr).1,(hm q r hq hr hqr).1⟩

#print axioms fresh_matching_extension_iff
end ErdosGen.BookShadow
