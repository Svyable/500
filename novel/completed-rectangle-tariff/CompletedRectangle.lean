/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the repository LICENSE.
Authors: Sven Hardy Benson
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Completed-rectangle tariff

An independent finite combinatorial adapter for Peng and Wu, "Zero-error
directed network coding separation", Hexagon 2612.08517v1, Lemma 2
(counting proof, equation (area)); source e56e0b5d43d7b6a902847790ad62a608bc31ab11,
MIT license. We use only the generic completed-rectangle geometry, not their network.
Within each label slice two coordinates are injective. A decoder on the
*completed* Cartesian products, not just on the observed pairs, separates labels.
The square-cardinality bound follows from disjoint rectangle area and Cauchy–Schwarz.
-/

open Finset
open scoped BigOperators

namespace CompletedRectangle

variable {Ω C A B : Type*} [DecidableEq C] [DecidableEq A] [DecidableEq B]

/-- Records in one fixed-label slice. -/
def fiber (S : Finset Ω) (label : Ω → C) (c : C) : Finset Ω :=
  S.filter fun x => label x = c

/-- Complete the two observed coordinate images into a Cartesian rectangle. -/
def rectangle (S : Finset Ω) (label : Ω → C) (left : Ω → A) (right : Ω → B)
    (c : C) : Finset (A × B) :=
  ((fiber S label c).image left).product ((fiber S label c).image right)

/-- Every pair in the completion of a label's slice must decode to that label. -/
def CompletionDecoder (S : Finset Ω) (label : Ω → C) (left : Ω → A)
    (right : Ω → B) (decode : A → B → C) : Prop :=
  ∀ c, ∀ p ∈ rectangle S label left right c, decode p.1 p.2 = c

/-- Exact disjointness of label rectangles in the common observation grid gives
a sum-of-squared-slice-size tariff. -/
theorem sum_fiber_sq_le (S : Finset Ω) (label : Ω → C) (left : Ω → A) (right : Ω → B)
    (decode : A → B → C)
    (hl : ∀ c, Set.InjOn left (fiber S label c))
    (hr : ∀ c, Set.InjOn right (fiber S label c))
    (hd : CompletionDecoder S label left right decode) :
    (∑ c ∈ S.image label, (fiber S label c).card ^ 2) ≤
      (S.image left).card * (S.image right).card := by
  classical
  have hdisj : ((S.image label : Finset C) : Set C).PairwiseDisjoint
      (rectangle S label left right) := by
    intro i _ j _ hij
    change Disjoint (rectangle S label left right i) (rectangle S label left right j)
    rw [Finset.disjoint_left]
    intro z hi hj
    exact hij ((hd i z hi).symm.trans (hd j z hj))
  have hsub : (S.image label).biUnion (rectangle S label left right) ⊆
      (S.image left).product (S.image right) := by
    intro z hz
    obtain ⟨c, _, hzc⟩ := mem_biUnion.mp hz
    rcases mem_product.mp hzc with ⟨hL, hR⟩
    obtain ⟨p, hp, hpz⟩ := mem_image.mp hL
    obtain ⟨q, hq, hqz⟩ := mem_image.mp hR
    exact mem_product.mpr
      ⟨mem_image.mpr ⟨p, (mem_filter.mp hp).1, hpz⟩,
       mem_image.mpr ⟨q, (mem_filter.mp hq).1, hqz⟩⟩
  calc
    _ = ∑ c ∈ S.image label, (rectangle S label left right c).card := by
      apply sum_congr rfl
      intro c _
      change (fiber S label c).card ^ 2 =
        (((fiber S label c).image left) ×ˢ ((fiber S label c).image right)).card
      rw [card_product, card_image_of_injOn (hl c), card_image_of_injOn (hr c), pow_two]
    _ = ((S.image label).biUnion (rectangle S label left right)).card :=
      (card_biUnion hdisj).symm
    _ ≤ ((S.image left).product (S.image right)).card := card_le_card hsub
    _ = _ := card_product _ _

/-- The number of records squared is bounded by the product of the three observed
alphabet sizes. Empty slices cost nothing; the label count is the actual image. -/
theorem card_sq_le_image_product (S : Finset Ω) (label : Ω → C)
    (left : Ω → A) (right : Ω → B) (decode : A → B → C)
    (hl : ∀ c, Set.InjOn left (fiber S label c))
    (hr : ∀ c, Set.InjOn right (fiber S label c))
    (hd : CompletionDecoder S label left right decode) :
    S.card ^ 2 ≤ (S.image left).card * (S.image right).card * (S.image label).card := by
  classical
  have hsum : S.card = ∑ c ∈ S.image label, (fiber S label c).card :=
    card_eq_sum_card_image label S
  have h := Finset.sum_mul_sq_le_sq_mul_sq (S.image label)
    (fun _ => (1 : ℕ)) (fun c => (fiber S label c).card)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
  rw [← hsum] at h
  calc
    _ ≤ (S.image label).card * ∑ c ∈ S.image label, (fiber S label c).card ^ 2 := h
    _ ≤ (S.image label).card * ((S.image left).card * (S.image right).card) :=
      Nat.mul_le_mul_left _ (sum_fiber_sq_le S label left right decode hl hr hd)
    _ = _ := by ac_rfl

variable {X Y : Type*}

/-- Two separate encoders of a shared label and independent private coordinates.
The decoder is exact on every crossed input. In the retained subset, each
private coordinate identifies its record within a fixed-label slice.
These hypotheses imply the squared observation-alphabet bound. -/
theorem separate_encoder_bound (S : Finset (C × X × Y))
    (l : C → X → A) (r : C → Y → B) (decode : A → B → C × X × Y)
    (hfull : ∀ c x y, decode (l c x) (r c y) = (c, x, y))
    (hx : ∀ c, Set.InjOn (fun z : C × X × Y => z.2.1) (fiber S Prod.fst c))
    (hy : ∀ c, Set.InjOn (fun z : C × X × Y => z.2.2) (fiber S Prod.fst c)) :
    S.card ^ 2 ≤ (S.image (fun z => l z.1 z.2.1)).card *
      (S.image (fun z => r z.1 z.2.2)).card * (S.image Prod.fst).card := by
  apply card_sq_le_image_product S Prod.fst (fun z => l z.1 z.2.1)
    (fun z => r z.1 z.2.2) (fun a b => (decode a b).1)
  · intro c p hp q hq he
    have hp' : p.1 = c := (mem_filter.mp hp).2
    have hq' : q.1 = c := (mem_filter.mp hq).2
    apply hx c hp hq
    have h := congrArg (fun a => decode a (r c p.2.2)) he
    change decode (l p.1 p.2.1) (r c p.2.2) = decode (l q.1 q.2.1) (r c p.2.2) at h
    rw [hp', hq', hfull, hfull] at h
    have h' := congrArg (fun z : C × X × Y => z.2.1) h
    exact h'
  · intro c p hp q hq he
    have hp' : p.1 = c := (mem_filter.mp hp).2
    have hq' : q.1 = c := (mem_filter.mp hq).2
    apply hy c hp hq
    have h := congrArg (fun b => decode (l c p.2.1) b) he
    change decode (l c p.2.1) (r p.1 p.2.2) = decode (l c p.2.1) (r q.1 q.2.2) at h
    rw [hp', hq', hfull, hfull] at h
    have h' := congrArg (fun z : C × X × Y => z.2.2) h
    exact h'
  · intro c p hp
    rcases mem_product.mp hp with ⟨hL, hR⟩
    obtain ⟨x, hx', heL⟩ := mem_image.mp hL
    obtain ⟨y, hy', heR⟩ := mem_image.mp hR
    have hxc : x.1 = c := (mem_filter.mp hx').2
    have hyc : y.1 = c := (mem_filter.mp hy').2
    change (decode p.1 p.2).1 = c
    rw [← heL, ← heR, hxc, hyc, hfull]

/-! ## Regression controls -/

/-- Two diagonal matchings on the same two-by-two observation grid.
Every observed pair has a unique label but both completed rectangles fill the grid. -/
def bad : Finset (Bool × Bool × Bool) :=
  {(false,false,false), (false,true,true), (true,false,true), (true,true,false)}

/-- Observed-pair uniqueness and injectivity of both coordinates within every slice
do not imply the squared bound if crossed pairs may change the decoded label. -/
theorem observed_only_control :
    Set.InjOn (fun z : Bool × Bool × Bool => z.2) bad ∧
    (∀ c, Set.InjOn (fun z : Bool × Bool × Bool => z.2.1) (fiber bad Prod.fst c)) ∧
    (∀ c, Set.InjOn (fun z : Bool × Bool × Bool => z.2.2) (fiber bad Prod.fst c)) ∧
    (bad.image Prod.fst).card = 2 ∧
    bad.card ^ 2 > (bad.image (fun z => z.2.1)).card *
      (bad.image (fun z => z.2.2)).card * (bad.image Prod.fst).card := by
  decide

/-- An equality pattern has two labels and two matched records per label. -/
def tight : Finset (Bool × Bool × Bool) :=
  {(false,false,false), (false,true,true), (true,false,false), (true,true,true)}

/-- The completed-rectangle bound is sharp, including a decoder on genuinely crossed
inputs. Left encoder exposes label and private coordinate; right exposes its coordinate. -/
theorem equality_control :
    (∀ c x y : Bool, (fun (a : Bool × Bool) (b : Bool) => (a.1, a.2, b)) (c,x) y = (c,x,y)) ∧
    (∀ c, Set.InjOn (fun z : Bool × Bool × Bool => z.2.1) (fiber tight Prod.fst c)) ∧
    (∀ c, Set.InjOn (fun z : Bool × Bool × Bool => z.2.2) (fiber tight Prod.fst c)) ∧
    tight.card ^ 2 =
      (tight.image (fun z => (z.1,z.2.1))).card *
        (tight.image (fun z => z.2.2)).card * (tight.image Prod.fst).card := by
  decide

/-- The sharp finite matching pattern also instantiates the general decoder theorem. -/
example : tight.card ^ 2 ≤
    (tight.image (fun z => (z.1,z.2.1))).card *
      (tight.image (fun z => z.2.2)).card * (tight.image Prod.fst).card :=
  separate_encoder_bound tight (fun c x => (c,x)) (fun _ y => y)
    (fun a b => (a.1,a.2,b)) equality_control.1 equality_control.2.1 equality_control.2.2.1

end CompletedRectangle

#print axioms CompletedRectangle.sum_fiber_sq_le
#print axioms CompletedRectangle.card_sq_le_image_product
#print axioms CompletedRectangle.separate_encoder_bound
#print axioms CompletedRectangle.observed_only_control
#print axioms CompletedRectangle.equality_control
