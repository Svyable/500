module
public import TwoBlock

@[expose] public section


namespace Trifference.TwoBlock
open Finset
open scoped Classical
variable {A B : Type*} [Fintype A] [Fintype B]

/-- Repeated symbols on one side of a support. -/
noncomputable def repeated (s : Finset (A × B)) : Finset A := by
  classical
  exact univ.filter fun a => ∃ b c, (a,b) ∈ s ∧ (a,c) ∈ s ∧ b ≠ c

noncomputable def centers (s : Finset (A × B)) : Finset (A × B) := by
  classical
  exact s.filter fun p => p.1 ∈ repeated s ∧ p.2 ∈ repeated (s.image Prod.swap)

theorem mem_centers (s : Finset (A × B)) (a : A) (b : B) :
    (a,b) ∈ centers s ↔ (a,b) ∈ s ∧
      (∃ d, (a,d) ∈ s ∧ b ≠ d) ∧ (∃ c, (c,b) ∈ s ∧ a ≠ c) := by
  classical
  have sw (u : B) (v : A) : (u,v) ∈ s.image Prod.swap ↔ (v,u) ∈ s := by
    constructor
    · rintro h
      obtain ⟨p,hp,eq⟩ := mem_image.mp h
      have e : p = (v,u) := congrArg Prod.swap eq
      exact e ▸ hp
    · exact fun h => mem_image.mpr ⟨(v,u),h,rfl⟩
  simp only [centers, repeated, mem_filter, mem_univ, true_and, sw]
  constructor
  · rintro ⟨h,⟨d,e,hd,he,hde⟩,c,f,hc,hf,hcf⟩
    refine ⟨h,?_,?_⟩
    · by_cases eq : b = d
      · exact ⟨e,he,eq.symm ▸ hde⟩
      · exact ⟨d,hd,eq⟩
    · by_cases eq : a = c
      · exact ⟨f,hf,eq.symm ▸ hcf⟩
      · exact ⟨c,hc,eq⟩
  · rintro ⟨h,⟨d,hd,hbd⟩,c,hc,hac⟩
    exact ⟨h,⟨b,d,h,hd,hbd⟩,a,c,h,hc,hac⟩

/-- A noncenter can be decoded from a single unrepeated endpoint. -/
theorem center_budget (s : Finset (A × B)) :
    let r := (repeated s).card
    let c := (repeated (s.image Prod.swap)).card
    s.card + r + c ≤ Fintype.card A + Fintype.card B + (centers s).card ∧
      (centers s).card ≤ r*c := by
  classical
  let R : Finset A := repeated s
  let C : Finset B := repeated (s.image Prod.swap)
  let X := s.filter fun p => p.1 ∉ R
  let Y := s.filter fun p => p.2 ∉ C
  have hx : X.card ≤ (univ \ R).card := by
    apply card_le_card_of_injOn Prod.fst
    · exact fun p hp => mem_sdiff.mpr ⟨mem_univ _,(mem_filter.mp hp).2⟩
    · rintro ⟨a,b⟩ hp ⟨d,e⟩ hq eq
      change a = d at eq
      subst d
      refine Prod.ext rfl ?_
      by_contra ne
      exact (mem_filter.mp hp).2 (mem_filter.mpr
        ⟨mem_univ _,b,e,(mem_filter.mp hp).1,(mem_filter.mp hq).1,ne⟩)
  have hy : Y.card ≤ (univ \ C).card := by
    apply card_le_card_of_injOn Prod.snd
    · exact fun p hp => mem_sdiff.mpr ⟨mem_univ _,(mem_filter.mp hp).2⟩
    · rintro ⟨a,b⟩ hp ⟨d,e⟩ hq eq
      change b = e at eq
      subst e
      refine Prod.ext ?_ rfl
      by_contra ne
      exact (mem_filter.mp hp).2 (mem_filter.mpr
        ⟨mem_univ _,a,d,mem_image.mpr ⟨(a,b),(mem_filter.mp hp).1,rfl⟩,
          mem_image.mpr ⟨(d,b),(mem_filter.mp hq).1,rfl⟩,ne⟩)
  have cover : s ⊆ X ∪ Y ∪ centers s := by
    intro p hp
    by_cases hr : p.1 ∈ R
    · by_cases hc : p.2 ∈ C
      · exact mem_union_right _ (mem_filter.mpr ⟨hp,hr,hc⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp,hc⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp,hr⟩))
  constructor
  · have h := card_le_card cover
    have h₁ := card_union_le X Y
    have h₂ := card_union_le (X ∪ Y) (centers s)
    have ha := card_sdiff_add_card_eq_card (subset_univ R)
    have hb := card_sdiff_add_card_eq_card (subset_univ C)
    rw [card_univ] at ha hb
    change s.card + R.card + C.card ≤ _
    omega
  · rw [← card_product]
    exact card_le_card fun p hp => mem_product.mpr (mem_filter.mp hp).2

/-- At least two above the sharp cap, the number of distinct corner
centers is at least the excess plus two. The double star with its
central edge restored shows why one above the cap is different. -/
theorem center_surplus (s : Finset (A × B))
    (ha2 : 2 ≤ Fintype.card A) (hb2 : 2 ≤ Fintype.card B)
    (h : Fintype.card A + Fintype.card B ≤ s.card) :
    s.card + 4 ≤ Fintype.card A + Fintype.card B + (centers s).card := by
  obtain ⟨budget, area⟩ := center_budget s
  generalize (repeated s).card = r at budget area
  generalize (repeated (s.image Prod.swap)).card = c at budget area
  by_cases hr : r ≤ 1
  · have k := Nat.mul_le_mul_right c hr
    rw [one_mul] at k
    by_cases hz : r = 0
    · rw [hz, Nat.zero_mul] at area
      have empty : centers s = ∅ := card_eq_zero.mp (by omega)
      have nc : NoCorner s := by
        intro a a' b b' ha hb hab hab' ha'b
        have bad := (mem_centers s a b).mpr ⟨hab,⟨b',hab',hb⟩,a',ha'b,ha⟩
        simp [empty] at bad
      have cap := card_le_of_noCorner s nc ha2 hb2
      omega
    · omega
  by_cases hc : c ≤ 1
  · have k := Nat.mul_le_mul_left r hc
    rw [mul_one] at k
    by_cases hz : c = 0
    · rw [hz, Nat.mul_zero] at area
      omega
    omega
  omega

#print axioms center_surplus
#print axioms mem_centers
#print axioms center_budget
end Trifference.TwoBlock

/-! ## Three-block decoding
Use arbitrary block maps on the original words. Repetition is measured before
discarding any words, so this also applies to a single pass of pruning. -/

namespace Trifference.ThreeBlock
open Finset
open scoped Classical
variable {W A B C : Type*}

def Apart (a : W → A) (x y z : W) : Prop :=
  a x ≠ a y ∧ a x ≠ a z ∧ a y ≠ a z

def Separates (s : Finset W) (a : W → A) (b : W → B) (c : W → C) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x ≠ y → x ≠ z → y ≠ z →
    Apart a x y z ∨ Apart b x y z ∨ Apart c x y z

def Shared (s : Finset W) (a : W → A) (x : W) : Prop :=
  ∃ y ∈ s, x ≠ y ∧ a x = a y

variable {s : Finset W} {a : W → A} {b : W → B} {c : W → C}

def Faithful (s : Finset W) (a : W → A) (b : W → B) (c : W → C) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, a x = a y → b x = b y → c x = c y → x = y

/-- A collision in two blocks makes the remaining symbol private. -/
theorem private_of_collision (h : Separates s a b c) (f : Faithful s a b c) {x y : W}
    (hx : x ∈ s) (hy : y ∈ s) (ne : x ≠ y) (ea : a x = a y) (eb : b x = b y) :
    ¬ Shared s c x := by
  rintro ⟨z,hz,hxz,ec⟩
  have hyz : y ≠ z := by
    intro eq
    subst z
    exact ne (f x hx y hy ea eb ec)
  rcases h x hx y hy z hz ne hxz hyz with ha | hb | hc
  · exact ha.1 ea
  · exact hb.1 eb
  · exact hc.2.1 ec

/-- Retain words whose first two symbols each occur at least twice. -/
noncomputable def core (s : Finset W) (a : W → A) (b : W → B) : Finset W :=
  s.filter fun x => Shared s a x ∧ Shared s b x

noncomputable def fiber (t : Finset W) (a : W → A) (e : W) : Finset W :=
  t.filter fun x => a x = a e

/-- The pivot can be outside the retained set. The decoder does not need
a bit telling it which of the two fibers supplied the word. -/
theorem decode (h : Separates s a b c) (f : Faithful s a b c)
    {e : W} (he : e ∈ s) :
    Set.InjOn c ↑(fiber (core s a b) a e ∪ fiber (core s a b) b e) := by
  classical
  have unpack (x : W)
      (hx : x ∈ fiber (core s a b) a e ∪ fiber (core s a b) b e) :
      (x ∈ s ∧ Shared s a x ∧ Shared s b x) ∧ (a x = a e ∨ b x = b e) := by
    rcases mem_union.mp hx with ha | hb
    · exact ⟨mem_filter.mp (mem_filter.mp ha).1, Or.inl (mem_filter.mp ha).2⟩
    · exact ⟨mem_filter.mp (mem_filter.mp hb).1, Or.inr (mem_filter.mp hb).2⟩
  intro x hx y hy ec
  obtain ⟨⟨xs,xa,xb⟩,xp⟩ := unpack x hx
  obtain ⟨⟨ys,_,_⟩,yp⟩ := unpack y hy
  by_contra ne
  have na : a x ≠ a y := by
    intro eq
    have h' : Separates s a c b := fun u hu v hv w hw i j k =>
      (h u hu v hv w hw i j k).imp_right Or.symm
    have f' : Faithful s a c b := fun u hu v hv i j k => f u hu v hv i k j
    exact private_of_collision h' f' xs ys ne eq ec xb
  have nb : b x ≠ b y := by
    intro eq
    have h' : Separates s b c a := by
      intro u hu v hv w hw i j k
      rcases h u hu v hv w hw i j k with r | r | r
      · exact Or.inr (Or.inr r)
      · exact Or.inl r
      · exact Or.inr (Or.inl r)
    have f' : Faithful s b c a := fun u hu v hv i j k => f u hu v hv k i j
    exact private_of_collision h' f' xs ys ne eq ec xa
  have xe : x ≠ e := by
    intro eq
    subst e
    exact yp.elim (fun t => na t.symm) (fun t => nb t.symm)
  have ye : y ≠ e := by
    intro eq
    subst e
    exact xp.elim na nb
  rcases h x xs y ys e he ne xe ye with ha | hb | hc
  · exact nb ((xp.resolve_left ha.2.1).trans (yp.resolve_left ha.2.2).symm)
  · exact na ((xp.resolve_right hb.2.1).trans (yp.resolve_right hb.2.2).symm)
  · exact hc.1 ec

/-- Exact overlap correction. A repeated third symbol at the pivot
makes the overlap at most one, even for a non-linear original code. -/
theorem degree_budget [Fintype C] (h : Separates s a b c) (f : Faithful s a b c)
    {e : W} (he : e ∈ s) (hc : Shared s c e) :
    (fiber (core s a b) a e).card + (fiber (core s a b) b e).card ≤
      Fintype.card C + 1 := by
  classical
  let X := fiber (core s a b) a e
  let Y := fiber (core s a b) b e
  have hu : (X ∪ Y).card ≤ (univ : Finset C).card :=
    card_le_card_of_injOn c (fun _ _ => mem_univ _) (decode h f he)
  have sub : X ∩ Y ⊆ ({e} : Finset W) := by
    intro x hx
    obtain ⟨hx,hy⟩ := mem_inter.mp hx
    apply mem_singleton.mpr
    by_contra ne
    exact private_of_collision h f he (mem_filter.mp (mem_filter.mp hx).1).1
      (Ne.symm ne) (mem_filter.mp hx).2.symm (mem_filter.mp hy).2.symm hc
  have hi := card_le_card sub
  rw [card_singleton] at hi
  rw [card_univ] at hu
  change X.card + Y.card ≤ _
  rw [← card_union_add_card_inter]
  exact Nat.add_le_add hu hi

#print axioms private_of_collision
#print axioms decode
#print axioms degree_budget
end Trifference.ThreeBlock
