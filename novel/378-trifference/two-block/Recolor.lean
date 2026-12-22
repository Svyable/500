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

/-- A word sharing a coordinate with a vertex of a constrained triple
forms another constrained triple with two of its vertices. -/
private theorem bridge {x y z w : W} (t : Need a b x y z)
    (near : a x = a w ∨ b x = b w) (i : x ≠ w) (j : y ≠ w) (k : z ≠ w) :
    Need a b x y w ∨ Need a b x z w ∨ Need a b y z w := by
  unfold Need Apart at *
  grind


/-- Two tips opposite the same pair must have equal colours. -/
def Tips (a : W → A) (b : W → B) (u v : W) :=
  ∃ x y, Need a b x y u ∧ Need a b x y v

def tag (a : W → A) (b : W → B) (x : W) : Set W :=
  {y | Relation.EqvGen (Tips a b) x y}

/-- Check only the two fixed coordinates. No linked indices may be merged. -/
def Clean (a : W → A) (b : W → B) :=
  ∀ x y, Link a b x y → tag a b x ≠ tag a b y

private theorem mergeTips {x y u v : W} (t : Need a b x y u) (s : Need a b x y v) :
    tag a b u = tag a b v := by
  apply Set.ext
  intro w
  have r := Relation.EqvGen.rel (r := Tips a b) u v ⟨x,y,t,s⟩
  exact ⟨fun h => .trans v u w (.symm u v r) h, fun h => .trans u v w r h⟩

private theorem fixed (hc : Valid a b c) {i j : W} (e : tag a b i = tag a b j) :
    c i = c j := by
    have p : j ∈ tag a b i := by rw [e]; exact Relation.EqvGen.refl j
    change Relation.EqvGen (Tips a b) i j at p
    clear e
    induction p with
    | rel u v r =>
      obtain ⟨l,m,h,k⟩ := r
      have a₁ := hc _ _ _ h
      have a₂ := hc _ _ _ k
      unfold Apart at a₁ a₂
      omega
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih jh => exact ih.trans jh

private theorem necessary (hc : Valid a b c) : Clean a b := by
  rintro x y ⟨z,t⟩ eq
  exact (hc _ _ _ t).1 (fixed hc eq)

/-- Sharing even a single index preserves the three classes. -/
private theorem overlap (ok : Clean a b) {x y z u v : W}
    (t : Need a b x y z) (e : Need a b x u v) :
    tag a b u = tag a b y ∨ tag a b u = tag a b z := by
  have close {i j : W} (d : Need a b x i j) (near : a x = a i ∨ b x = b i) :
      (tag a b i = tag a b y ∧ tag a b j = tag a b z) ∨
      (tag a b i = tag a b z ∧ tag a b j = tag a b y) := by
    by_cases p : y = i
    · subst i; exact .inl ⟨rfl,mergeTips d t⟩
    by_cases q : z = i
    · subst i; exact .inr ⟨rfl,mergeTips d (turn t)⟩
    rcases bridge t near d.1 p q with h|h|h
    · exact .inr ⟨mergeTips h t,mergeTips d (turn h)⟩
    · exact .inl ⟨mergeTips h (turn t),mergeTips d (turn h)⟩
    · exact False.elim (ok x i ⟨j,d⟩ (mergeTips (turn (flip t)) h))
  by_cases hu : a x = a u ∨ b x = b u
  · exact (close e hu).imp And.left And.left
  by_cases hv : a x = a v ∨ b x = b v
  · exact (close (turn e) hv).symm.imp And.right And.right
  by_cases yu : y = u
  · subst u; exact .inl rfl
  by_cases yv : y = v
  · subst v; exact .inr (mergeTips (turn e) t)
  have other : Need a b u v y := by unfold Need Apart at e ⊢; grind
  exact False.elim (ok x y ⟨z,t⟩ (mergeTips (turn (flip e)) other))

private theorem spread (ok : Clean a b) {x y z : W} (t : Need a b x y z)
    (w : W) (p : w ∈ block a b x) :
    tag a b w = tag a b x ∨ tag a b w = tag a b y ∨ tag a b w = tag a b z := by
  let good (i : W) := tag a b i = tag a b x ∨ tag a b i = tag a b y ∨ tag a b i = tag a b z
  let ready (i : W) := good i ∧ ∃ j k, Need a b i j k ∧ good j ∧ good k
  have step (i j : W) (l : Link a b i j) (h : ready i) : ready j := by
    obtain ⟨k,e⟩ := l
    obtain ⟨gi,u,v,d,gu,gv⟩ := h
    have gj := overlap ok d e
    have gk := overlap ok d (turn e)
    refine ⟨?_,i,k,flip e,gi,?_⟩ <;> unfold good at * <;> grind
  have walk (i j : W) (r : Relation.EqvGen (Link a b) i j) : ready i ↔ ready j := by
    induction r with
    | rel u v l =>
      obtain ⟨k,h⟩ := l
      exact ⟨step u v ⟨k,h⟩,step v u ⟨k,flip h⟩⟩
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih jh => exact ih.trans jh
  exact ((walk x w p).mp ⟨.inl rfl,y,z,t,.inr (.inl rfl),.inr (.inr rfl)⟩).1

private theorem localPerm (hc : Valid a b c) (hd : Valid a b d) (x : W) :
    ∃ p : Equiv.Perm (Fin 3), ∀ y z, Need a b x y z →
      p (c x) = d x ∧ p (c y) = d y ∧ p (c z) = d z := by
  by_cases hx : Active a b x
  swap
  · exact ⟨Equiv.refl _,fun y z t => (hx ⟨y,z,t⟩).elim⟩
  obtain ⟨y,z,t⟩ := hx
  obtain ⟨p,px,py,pz⟩ := agree (hc _ _ _ t) (hd _ _ _ t)
  have carry {u v : W} (e : Need a b x u v) : p (c u) = d u := by
    rcases overlap (necessary hc) t e with h|h
    · rw [fixed hc h,py,fixed hd h]
    · rw [fixed hc h,pz,fixed hd h]
  exact ⟨p,fun _ _ e => ⟨px,carry e,carry (turn e)⟩⟩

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


/-- Every active component has exactly the three classes of any seed triple. -/
private theorem palette (ok : Clean a b) (u : ↥(blocks a b)) :
    ∃ f : W → Fin 3, ∀ x ∈ u.val, ∀ y ∈ u.val, f x = f y → tag a b x = tag a b y := by
  obtain ⟨i,hi,rfl⟩ := rep u
  obtain ⟨j,k,t⟩ := hi
  let f (x : W) : Fin 3 := if tag a b x = tag a b i then 0
    else if tag a b x = tag a b j then 1 else 2
  refine ⟨f,?_⟩
  intro x hx y hy e
  have m := spread ok t x hx
  have n := spread ok t y hy
  unfold f at e
  grind

private theorem sufficient (ok : Clean a b) : ∃ c : W → Fin 3, Valid a b c := by
  choose f hf using palette ok
  let c (x : W) : Fin 3 := if h : Active a b x then f (key x h) x else 0
  have diff {x y : W} (l : Link a b x y) : c x ≠ c y := by
    obtain ⟨z,t⟩ := l
    have hx : Active a b x := ⟨y,z,t⟩
    have hy : Active a b y := ⟨x,z,flip t⟩
    intro e
    simp only [c,dite_eq_left hx,dite_eq_left hy,← same hx hy ⟨z,t⟩] at e
    exact ok x y ⟨z,t⟩ (hf (key x hx) x (Relation.EqvGen.refl x)
      y (Relation.EqvGen.rel x y ⟨z,t⟩) e)
  exact ⟨c,fun _ _ _ t => ⟨diff ⟨_,t⟩,diff ⟨_,turn t⟩,diff ⟨_,turn (flip t)⟩⟩⟩

/-- Projection-only feasibility. Merge opposite tips transitively, then
check that no constrained pair lies inside one class. -/
theorem feasible (a : W → A) (b : W → B) :
    (∃ c : W → Fin 3, Separates univ a b c) ↔ Clean a b := by
  constructor
  · rintro ⟨c,h⟩
    exact necessary (valid_iff.mpr h)
  · intro ok
    obtain ⟨c,h⟩ := sufficient ok
    exact ⟨c,valid_iff.mp h⟩

/-- The zero case and the nonzero count now use only the projection. -/
theorem exact_count (a : W → A) (b : W → B) :
    Fintype.card {d : W → Fin 3 // Separates univ a b d} =
      if Clean a b then 6 ^ (blocks a b).card * 3 ^ (free a b).card else 0 := by
  rw [count_all]
  simp only [feasible]

set_option synthInstance.maxSize 5000 in
/-- An eight-cycle passes every direct tip test but fails after two merges. -/
theorem closure_needed :
    ∃ a b : Fin 8 → Fin 4,
      (∀ i j, Link a b i j → ¬ Tips a b i j) ∧
      ¬ ∃ c : Fin 8 → Fin 3, Separates univ a b c := by
  let a (i : Fin 8) : Fin 4 := ⟨i.val / 2, by omega⟩
  let b (i : Fin 8) : Fin 4 := ⟨((i.val + 1) % 8) / 2, by omega⟩
  refine ⟨a,b,?_,?_⟩
  · simp only [Link,Tips,not_exists,exists_imp]
    unfold Need Apart a b
    decide +kernel
  · rw [feasible]
    intro ok
    have edge : Link a b 0 6 := ⟨7,by unfold Need Apart a b; decide⟩
    have u : tag a b 0 = tag a b 3 :=
      mergeTips (x := 1) (y := 2) (by unfold Need Apart a b; decide)
        (by unfold Need Apart a b; decide)
    have v : tag a b 3 = tag a b 6 :=
      mergeTips (x := 4) (y := 5) (by unfold Need Apart a b; decide)
        (by unfold Need Apart a b; decide)
    exact ok 0 6 edge (u.trans v)

#print axioms closure_needed
#print axioms feasible
#print axioms exact_count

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
