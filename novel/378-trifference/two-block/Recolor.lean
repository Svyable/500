import Density
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators

open Finset
namespace Trifference.ThreeBlock.Recolor
open scoped Classical
noncomputable section

variable {W A B : Type*} {a : W → A} {b : W → B} {c d : W → Fin 3}
set_option maxHeartbeats 1200000

/-- A triple which needs the last coordinate. -/
def Need (a : W → A) (b : W → B) (x y z : W) :=
  x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ¬ Apart a x y z ∧ ¬ Apart b x y z

def Valid (a : W → A) (b : W → B) (c : W → Fin 3) :=
  ∀ x y z, Need a b x y z → Apart c x y z

def Link (a : W → A) (b : W → B) (x y : W) := ∃ z, Need a b x y z

def Active (a : W → A) (b : W → B) (x : W) := ∃ y, Link a b x y

def block (a : W → A) (b : W → B) (x : W) : Set W :=
  {y | Relation.EqvGen (Link a b) x y}

private theorem flip {x y z : W} (t : Need a b x y z) : Need a b y x z := by
  unfold Need Apart at *
  grind

private theorem turn {x y z : W} (t : Need a b x y z) : Need a b x z y := by
  unfold Need Apart at *
  grind

private theorem cover {x y z : W} (h : Apart c x y z) (i : Fin 3) :
    i = c x ∨ i = c y ∨ i = c z := by
  unfold Apart at h
  omega

private theorem agree {x y z : W} (hc : Apart c x y z) (hd : Apart d x y z) :
    ∃ p : Equiv.Perm (Fin 3), p (c x) = d x ∧ p (c y) = d y ∧ p (c z) = d z := by
  let f (i : Fin 3) := if i = c x then d x else if i = c y then d y else d z
  have inj : Function.Injective f := by
    intro i j e
    have hi := cover hc i
    have hj := cover hc j
    unfold f at e
    unfold Apart at hd hc
    grind
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),?_⟩
  change f (c x) = _ ∧ f (c y) = _ ∧ f (c z) = _
  unfold Apart at hc
  unfold f
  grind

private theorem force (hc : Valid a b c) (hd : Valid a b d) (p : Equiv.Perm (Fin 3))
    {x y z : W} (t : Need a b x y z) (u : p (c x) = d x) (v : p (c y) = d y) :
    p (c z) = d z := by
  have h := hc _ _ _ t
  have k := hd _ _ _ t
  have i := p.injective.ne h.2.1
  have j := p.injective.ne h.2.2
  unfold Apart at k
  omega

/-- A word sharing a coordinate with a vertex of a constrained triple
forms another constrained triple with two of its vertices. -/
private theorem bridge {x y z w : W} (t : Need a b x y z)
    (near : a x = a w ∨ b x = b w) (i : x ≠ w) (j : y ≠ w) (k : z ≠ w) :
    Need a b x y w ∨ Need a b x z w ∨ Need a b y z w := by
  unfold Need Apart at *
  grind

private theorem localPerm (hc : Valid a b c) (hd : Valid a b d) (x : W) :
    ∃ p : Equiv.Perm (Fin 3), ∀ y z, Need a b x y z →
      p (c x) = d x ∧ p (c y) = d y ∧ p (c z) = d z := by
  by_cases hx : Active a b x
  swap
  · exact ⟨Equiv.refl _,fun y z t => (hx ⟨y,z,t⟩).elim⟩
  obtain ⟨y,z,t⟩ := hx
  obtain ⟨p,px,py,pz⟩ := agree (hc _ _ _ t) (hd _ _ _ t)
  have near (w : W) (h : a x = a w ∨ b x = b w) : p (c w) = d w := by
    by_cases i : x = w
    · exact i ▸ px
    by_cases j : y = w
    · exact j ▸ py
    by_cases k : z = w
    · exact k ▸ pz
    rcases bridge t h i j k with e|e|e
    · exact force hc hd p e px py
    · exact force hc hd p e px pz
    · exact force hc hd p e py pz
  refine ⟨p,?_⟩
  intro u v e
  by_cases hu : p (c u) = d u
  · exact ⟨px,hu,force hc hd p e px hu⟩
  by_cases hv : p (c v) = d v
  · exact ⟨px,force hc hd p (turn e) px hv,hv⟩
  have nu : ¬ (a x = a u ∨ b x = b u) := fun h => hu (near u h)
  have nv : ¬ (a x = a v ∨ b x = b v) := fun h => hv (near v h)
  have par : a u = a v ∧ b u = b v := by unfold Need Apart at e; grind
  have yu : y ≠ u := by intro h; subst u; exact hu py
  have yv : y ≠ v := by intro h; subst v; exact hv py
  have other : Need a b y u v := by unfold Need Apart at e ⊢; grind
  have h := hc _ _ _ t
  have i := hc _ _ _ e
  have j := hc _ _ _ other
  unfold Apart at h i j
  omega

private theorem coherent (hc : Valid a b c) (hd : Valid a b d) :
    ∃ p : W → Equiv.Perm (Fin 3),
      (∀ x, Active a b x → p x (c x) = d x) ∧
      ∀ x y, Relation.EqvGen (Link a b) x y → p x = p y := by
  choose p hp using localPerm hc hd
  refine ⟨p,?_,?_⟩
  · rintro x ⟨y,z,t⟩
    exact (hp x y z t).1
  intro x y h
  induction h with
  | rel x y r =>
    obtain ⟨z,t⟩ := r
    obtain ⟨u,v,w⟩ := hp x y z t
    obtain ⟨i,j,k⟩ := hp y x z (flip t)
    apply Equiv.ext
    intro l
    rcases cover (hc _ _ _ t) l with e|e|e
    · rw [e,u,j]
    · rw [e,v,i]
    · rw [e,w,k]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh

variable [Fintype W]

/-- Only components containing a constrained triple are included. -/
def blocks (a : W → A) (b : W → B) : Finset (Set W) :=
  (univ.filter (Active a b)).image (block a b)

def free (a : W → A) (b : W → B) := univ.filter (fun x => ¬ Active a b x)

private def key (x : W) (h : Active a b x) : ↥(blocks a b) :=
  ⟨block a b x,mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩⟩

private theorem same {x y : W} (hx : Active a b x) (hy : Active a b y) (l : Link a b x y) :
    key x hx = key y hy := by
  apply Subtype.ext
  change block a b x = block a b y
  apply Set.ext
  intro z
  have r := Relation.EqvGen.rel x y l
  exact ⟨fun t => .trans y x z (.symm x y r) t,fun t => .trans x y z r t⟩

private theorem rep (u : ↥(blocks a b)) :
    ∃ x, ∃ h : Active a b x, key x h = u := by
  obtain ⟨x,hx,e⟩ := mem_image.mp u.property
  exact ⟨x,(mem_filter.mp hx).2,Subtype.ext e⟩

abbrev Data (a : W → A) (b : W → B) :=
  (↥(blocks a b) → Equiv.Perm (Fin 3)) × (↥(free a b) → Fin 3)

def paint (c : W → Fin 3) (u : Data a b) (x : W) :=
  if h : Active a b x then u.1 (key x h) (c x)
  else u.2 ⟨x,mem_filter.mpr ⟨mem_univ _,h⟩⟩

private theorem paintTriple (u : Data a b) {x y z : W} (t : Need a b x y z)
    (hx : Active a b x) :
    paint c u x = u.1 (key x hx) (c x) ∧
    paint c u y = u.1 (key x hx) (c y) ∧ paint c u z = u.1 (key x hx) (c z) := by
  have hy : Active a b y := ⟨x,z,flip t⟩
  have hz : Active a b z := ⟨x,y,flip (turn t)⟩
  simp only [paint,dite_eq_left hx,dite_eq_left hy,dite_eq_left hz,
    ← same hx hy ⟨z,t⟩,← same hx hz ⟨y,turn t⟩,and_self]

theorem paint_valid (hc : Valid a b c) (u : Data a b) : Valid a b (paint c u) := by
  intro x y z t
  have hx : Active a b x := ⟨y,z,t⟩
  obtain ⟨i,j,k⟩ := paintTriple (c := c) u t hx
  have h := hc x y z t
  have inj := (u.1 (key x hx)).injective
  unfold Apart
  rw [i,j,k]
  exact ⟨inj.ne h.1,inj.ne h.2.1,inj.ne h.2.2⟩

private theorem unique (hc : Valid a b c) : Function.Injective (paint (a := a) (b := b) c) := by
  intro u v e
  apply Prod.ext
  · funext r
    obtain ⟨x,hx,rfl⟩ := rep r
    obtain ⟨y,z,t⟩ := hx
    have h : Active a b x := ⟨y,z,t⟩
    obtain ⟨i,j,k⟩ := paintTriple (c := c) u t h
    obtain ⟨l,m,n⟩ := paintTriple (c := c) v t h
    apply Equiv.ext
    intro w
    rcases cover (hc _ _ _ t) w with q|q|q
    · exact q.symm ▸ i.symm.trans ((congrFun e x).trans l)
    · exact q.symm ▸ j.symm.trans ((congrFun e y).trans m)
    · exact q.symm ▸ k.symm.trans ((congrFun e z).trans n)
  · funext r
    have h : ¬ Active a b r.val := (mem_filter.mp r.property).2
    simpa only [paint,dite_eq_right h] using congrFun e r.val

private theorem complete (hc : Valid a b c) (hd : Valid a b d) :
    ∃ u : Data a b, paint c u = d := by
  obtain ⟨p,hp,h⟩ := coherent hc hd
  choose r hr er using (fun u : ↥(blocks a b) => rep u)
  refine ⟨(fun i => p (r i),fun i => d i.val),?_⟩
  funext x
  by_cases hx : Active a b x
  · have e : block a b (r (key x hx)) = block a b x := congrArg Subtype.val (er (key x hx))
    have l : x ∈ block a b (r (key x hx)) := by
      rw [e]
      exact Relation.EqvGen.refl x
    simp only [paint,dite_eq_left hx,h _ _ l,hp x hx]
  · simp only [paint,dite_eq_right hx]

theorem valid_iff : Valid a b c ↔ Separates univ a b c := by
  constructor
  · intro h x _ y _ z _ i j k
    by_cases u : Apart a x y z
    · exact .inl u
    by_cases v : Apart b x y z
    · exact .inr (.inl v)
    exact .inr (.inr (h _ _ _ ⟨i,j,k,u,v⟩))
  · rintro h x y z ⟨i,j,k,u,v⟩
    exact ((h x (mem_univ _) y (mem_univ _) z (mem_univ _) i j k).resolve_left u).resolve_left v

/-- Every valid colouring is obtained uniquely by independently permuting
each active component and choosing the remaining colours arbitrarily. -/
theorem classification (hc : Separates univ a b c) (d : W → Fin 3) :
    Separates univ a b d ↔ ∃! u : Data a b, paint c u = d := by
  have h := valid_iff.mpr hc
  constructor
  · intro hd
    obtain ⟨u,e⟩ := complete h (valid_iff.mpr hd)
    exact ⟨u,e,fun _ f => unique h (f.trans e.symm)⟩
  · rintro ⟨u,rfl,_⟩
    exact valid_iff.mp (paint_valid h u)

/-- Count labelled third-coordinate assignments, including all free words. -/
theorem count (hc : Separates univ a b c) :
    Fintype.card {d : W → Fin 3 // Separates univ a b d} =
      6 ^ (blocks a b).card * 3 ^ (free a b).card := by
  let f : Data a b → {d : W → Fin 3 // Separates univ a b d} :=
    fun u => ⟨paint c u,valid_iff.mp (paint_valid (valid_iff.mpr hc) u)⟩
  have bij : Function.Bijective f := by
    constructor
    · exact fun _ _ e => unique (valid_iff.mpr hc) (congrArg Subtype.val e)
    · intro d
      obtain ⟨u,e,_⟩ := (classification hc d.val).mp d.property
      exact ⟨u,Subtype.ext e⟩
  rw [← Fintype.card_congr (Equiv.ofBijective f bij)]
  simp only [Data,Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,
    Fintype.card_perm,Fintype.card_fin]
  rfl

/-- No feasibility hypothesis is needed for the dichotomy. -/
theorem count_all (a : W → A) (b : W → B) :
    Fintype.card {d : W → Fin 3 // Separates univ a b d} =
      if ∃ c : W → Fin 3, Separates univ a b c then
        6 ^ (blocks a b).card * 3 ^ (free a b).card else 0 := by
  split
  · rename_i h
    obtain ⟨c,hc⟩ := h
    exact count hc
  · rename_i h
    let _ : IsEmpty {d : W → Fin 3 // Separates univ a b d} :=
      ⟨fun d => h ⟨d.val,d.property⟩⟩
    exact Fintype.card_eq_zero

#print axioms count_all

/-- With three fixed coordinates two constrained triples may meet at a
single index without forcing a common relabelling. -/
theorem four_block_failure :
    ∃ a b e c d : Fin 5 → Fin 3,
      (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
        Apart a i j k ∨ Apart b i j k ∨ Apart e i j k ∨ (Apart c i j k ∧ Apart d i j k)) ∧
      (Need a b 0 1 2 ∧ ¬ Apart e 0 1 2) ∧
      (Need a b 0 3 4 ∧ ¬ Apart e 0 3 4) ∧
      ¬ ∃ p : Equiv.Perm (Fin 3), ∀ i, p (c i) = d i := by
  let a (i : Fin 5) : Fin 3 := if i = 2 then 2 else if i = 4 then 1 else 0
  let b (i : Fin 5) : Fin 3 := if i = 1 then 2 else if i = 3 then 1 else 0
  let e (i : Fin 5) : Fin 3 := if i = 0 then 0 else if i.val ≤ 2 then 2 else 1
  let c (i : Fin 5) : Fin 3 := if i = 0 then 0 else if i = 1 ∨ i = 3 then 1 else 2
  let d (i : Fin 5) : Fin 3 := if i = 0 then 0 else if i = 1 ∨ i = 4 then 1 else 2
  refine ⟨a,b,e,c,d,?_,?_,?_,?_⟩
  · unfold Apart a b e c d
    decide +kernel
  · unfold Need Apart a b e
    decide
  · unfold Need Apart a b e
    decide
  · rintro ⟨p,h⟩
    have u : p 1 = 1 := h 1
    have v : p 1 = 2 := h 3
    exact absurd (u.symm.trans v) (by decide)

#print axioms four_block_failure

#print axioms classification
#print axioms count
end
end Trifference.ThreeBlock.Recolor
