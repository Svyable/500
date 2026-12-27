/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the repository LICENSE.
Authors: Sven Hardy Benson
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# All-colour blocker tariff

A finite sharpening of the bad-root gluing argument in Bernardo Quintero,
"One root neighbour suffices for powers of balanced trees", §2.1,
Hexagon 2612.08357v1; repository king-tero/balanced-tree-powers
at 2decedbd63dc8ffb0d23c3cb369e0a99a1cb4ea1 (Apache 2.0).
The donor recalls the gluing argument of Dong, Gao and Liu and its
prescribed bipartite form in Liu and Dai. Here we retain every colour class,
not just one independently marked class. The union-bound tariff is linear
in blocker budget, not exponential. No asymptotic extremal theorem is claimed.
-/

open Finset
open scoped BigOperators

namespace AllColorBlocker

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- All colourings that make two specified vertices equal in colour. -/
def pairColors (k : ℕ) (x y : V) : Finset (V → Fin k) :=
  univ.filter fun c => c x = c y

/-- All colourings that make three specified vertices equal in colour. -/
def tripleColors (k : ℕ) (x y z : V) : Finset (V → Fin k) :=
  univ.filter fun c => c x = c y ∧ c x = c z

private noncomputable def pairEquiv (k : ℕ) {x y : V} (hxy : x ≠ y) :
    (V → Fin k) ≃ {c : V → Fin k // c x = c y} × Fin k where
  toFun c := (⟨Function.update c y (c x), by simp [hxy]⟩, c y)
  invFun p := Function.update p.1.val y p.2
  left_inv c := by
    funext v
    by_cases h : v = y
    · subst v; simp
    · simp [h]
  right_inv p := by
    rcases p with ⟨⟨c, hc⟩, a⟩
    apply Prod.ext
    · apply Subtype.ext
      funext v
      by_cases h : v = y
      · subst v; simp [hxy, hc]
      · simp [h]
    · simp

private noncomputable def tripleEquiv (k : ℕ) {x y z : V}
    (hxz : x ≠ z) (hyz : y ≠ z) :
    {c : V → Fin k // c x = c y} ≃
      {c : V → Fin k // c x = c y ∧ c x = c z} × Fin k where
  toFun c := (⟨Function.update c.val z (c.val x), by
    constructor
    · simpa [hxz, hyz] using c.property
    · simp [hxz]⟩, c.val z)
  invFun p := ⟨Function.update p.1.val z p.2, by
    simpa [hxz, hyz] using p.1.property.1⟩
  left_inv c := by
    apply Subtype.ext
    funext v
    by_cases h : v = z
    · subst v; simp
    · simp [h]
  right_inv p := by
    rcases p with ⟨⟨c, hc⟩, a⟩
    apply Prod.ext
    · apply Subtype.ext
      funext v
      by_cases h : v = z
      · subst v; simp [hxz, hc.2]
      · simp [h]
    · simp

/-- Equal-colour pair probability has denominator exactly the palette size. -/
theorem pair_count (k : ℕ) {x y : V} (hxy : x ≠ y) :
    k * (pairColors k x y).card = Fintype.card (V → Fin k) := by
  have h := Fintype.card_congr (pairEquiv k hxy)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype] at h
  simpa [pairColors, Nat.mul_comm] using h.symm

/-- Conditional on a pair sharing a colour, a distinct blocker shares it
with exactly the same reciprocal-palette probability. -/
theorem triple_count (k : ℕ) {x y z : V} (hxz : x ≠ z) (hyz : y ≠ z) :
    k * (tripleColors k x y z).card = (pairColors k x y).card := by
  have h := Fintype.card_congr (tripleEquiv k hxz hyz)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype,
    Fintype.card_subtype] at h
  simpa [pairColors, tripleColors, Nat.mul_comm] using h.symm

/-- An edge is retained when its endpoints share a colour and no blocker of
its first endpoint shares that colour. -/
def Good {k : ℕ} (B : V → Finset V) (c : V → Fin k) (e : V × V) : Prop :=
  c e.1 = c e.2 ∧ ∀ z ∈ B e.1, c z ≠ c e.1

instance {k : ℕ} (B : V → Finset V) (c : V → Fin k) (e : V × V) :
    Decidable (Good B c e) := by unfold Good; infer_instance

/-- All colourings retaining one edge. -/
def goodColors (k : ℕ) (B : V → Finset V) (e : V × V) : Finset (V → Fin k) :=
  univ.filter fun c => Good B c e

omit [Fintype V] in
private theorem good_update {k : ℕ} {S : Finset V} {x y z : V}
    (hxz : x ≠ z) (hyz : y ≠ z) (hz : z ∉ S)
    {c : V → Fin k} (hc : Good (fun _ => S) c (x,y)) (a : Fin k) :
    Good (fun _ => S) (Function.update c z a) (x,y) := by
  refine ⟨by simpa [hxz, hyz] using hc.1, ?_⟩
  intro w hw
  have hwz : w ≠ z := fun h => hz (by simpa [← h] using hw)
  simpa [hwz, hxz] using hc.2 w hw

private noncomputable def pinnedEquiv (k : ℕ) {S : Finset V} {x y z : V}
    (hxz : x ≠ z) (hyz : y ≠ z) (hz : z ∉ S) :
    {c : V → Fin k // Good (fun _ => S) c (x,y)} ≃
      {c : V → Fin k // Good (fun _ => S) c (x,y) ∧ c z = c x} × Fin k where
  toFun c := (⟨Function.update c.val z (c.val x),
    ⟨good_update hxz hyz hz c.property _, by simp [hxz]⟩⟩, c.val z)
  invFun p := ⟨Function.update p.1.val z p.2,
    good_update hxz hyz hz p.1.property.1 _⟩
  left_inv c := by
    apply Subtype.ext
    funext v
    by_cases h : v = z
    · subst v; simp
    · simp [h]
  right_inv p := by
    rcases p with ⟨⟨c, hc⟩, a⟩
    apply Prod.ext
    · apply Subtype.ext
      funext v
      by_cases h : v = z
      · subst v; simp [hxz, hc.2]
      · simp [h]
    · simp

/-- The exact cost of adding a previously absent distinct blocker: it
subtracts precisely one colour from the independent fibre at that vertex. -/
theorem add_blocker_count (k : ℕ) {S : Finset V} {x y z : V}
    (hxz : x ≠ z) (hyz : y ≠ z) (hz : z ∉ S) :
    k * (goodColors k (fun _ => insert z S) (x,y)).card =
      (k-1) * (goodColors k (fun _ => S) (x,y)).card := by
  classical
  let old := goodColors k (fun _ => S) (x,y)
  let pinned := old.filter fun c => c z = c x
  let new := goodColors k (fun _ => insert z S) (x,y)
  have hp : k * pinned.card = old.card := by
    have h := Fintype.card_congr (pinnedEquiv k hxz hyz hz)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype,
      Fintype.card_subtype] at h
    simpa [pinned, old, goodColors, filter_filter, and_comm, Nat.mul_comm] using h.symm
  have he : old.filter (fun c => ¬ c z = c x) = new := by
    ext c
    change c ∈ (goodColors k (fun _ => S) (x,y)).filter (fun c => ¬ c z = c x) ↔
      c ∈ goodColors k (fun _ => insert z S) (x,y)
    simp only [goodColors, mem_filter, mem_univ, true_and]
    simp only [Good, forall_mem_insert]
    tauto
  have hs : pinned.card + new.card = old.card := by
    simpa only [pinned, he] using
      (card_filter_add_card_filter_not (s := old) (fun c => c z = c x))
  change k * new.card = (k-1)*old.card
  calc
    _ = k*old.card - k*pinned.card := by rw [← hs, Nat.mul_add]; omega
    _ = k*old.card - old.card := by rw [hp]
    _ = _ := by rw [Nat.sub_mul, one_mul]

/-- Exact independent-colour law for all listed blockers. It is uniform
over actual host graphs and does not require disjoint blocker sets for
different edges. -/
theorem exact_edge_tariff (k : ℕ) {S : Finset V} {x y : V}
    (hxy : x ≠ y) (hx : x ∉ S) (hy : y ∉ S) :
    k^(S.card+1) * (goodColors k (fun _ => S) (x,y)).card =
      (k-1)^S.card * Fintype.card (V → Fin k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa [goodColors, Good, pairColors] using pair_count k hxy
  | @insert z S hz ih =>
    have hxz : x ≠ z := fun h => hx (by simp [h])
    have hyz : y ≠ z := fun h => hy (by simp [h])
    have hx' : x ∉ S := fun h => hx (mem_insert_of_mem h)
    have hy' : y ∉ S := fun h => hy (mem_insert_of_mem h)
    rw [card_insert_of_notMem hz, pow_succ (k-1)]
    calc
      _ = k^(S.card+1)*(k*(goodColors k (fun _ => insert z S) (x,y)).card) := by
        rw [pow_succ]; ring
      _ = k^(S.card+1)*((k-1)*(goodColors k (fun _ => S) (x,y)).card) := by
        rw [add_blocker_count k hxz hyz hz]
      _ = (k-1)*(k^(S.card+1)*(goodColors k (fun _ => S) (x,y)).card) := by ring
      _ = _ := by rw [ih hx' hy']; ring

/-- Every colouring in a monochromatic pair class either retains the edge
or lies in at least one monochromatic blocker triple class. -/
theorem cover (k : ℕ) (B : V → Finset V) (e : V × V) :
    pairColors k e.1 e.2 ⊆ goodColors k B e ∪
      (B e.1).biUnion (tripleColors k e.1 e.2) := by
  classical
  intro c hc
  have hpair : c e.1 = c e.2 := by simpa [pairColors] using hc
  by_cases h : Good B c e
  · simp [goodColors, h]
  · have hz : ∃ z ∈ B e.1, c z = c e.1 := by
      simpa [Good, hpair] using h
    obtain ⟨z, hz, hcol⟩ := hz
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨z, hz, by simp [tripleColors, hpair, hcol]⟩)

/-- With palette 2b+1, at least (b+1)/(2b+1)^2 of all colourings retain any
non-blocker edge. Cross multiplication avoids rounding or division. -/
theorem edge_tariff (b : ℕ) (B : V → Finset V) (e : V × V)
    (hxy : e.1 ≠ e.2) (hx : e.1 ∉ B e.1) (hy : e.2 ∉ B e.1)
    (hb : (B e.1).card ≤ b) :
    (b+1) * Fintype.card (V → Fin (2*b+1)) ≤
      (2*b+1)^2 * (goodColors (2*b+1) B e).card := by
  classical
  let k := 2*b+1
  let P := (pairColors k e.1 e.2).card
  let G := (goodColors k B e).card
  let D (z : V) := (tripleColors k e.1 e.2 z).card
  have hp : k * P = Fintype.card (V → Fin k) := pair_count k hxy
  have hc : P ≤ G + ∑ z ∈ B e.1, D z :=
    (card_le_card (cover k B e)).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le G))
  have hd : k * (∑ z ∈ B e.1, D z) = (B e.1).card * P := by
    rw [Finset.mul_sum]
    calc
      (∑ z ∈ B e.1, k * D z) = ∑ _z ∈ B e.1, P := by
        apply sum_congr rfl
        intro z hz
        exact triple_count k (fun h => hx (by simpa [← h] using hz))
          (fun h => hy (by simpa [← h] using hz))
      _ = _ := by simp
  have hm := Nat.mul_le_mul_left k hc
  rw [Nat.mul_add, hd] at hm
  have hcut : (b+1)*P + b*P ≤ k*G + b*P := calc
    _ = k*P := by dsimp [k]; ring
    _ ≤ k*G + (B e.1).card*P := hm
    _ ≤ k*G + b*P := Nat.add_le_add_left (Nat.mul_le_mul_right P hb) _
  have hfin := Nat.mul_le_mul_left k (Nat.le_of_add_le_add_right hcut)
  change (b+1) * Fintype.card (V → Fin k) ≤ k^2 * G
  rw [← hp]
  calc
    _ = k*((b+1)*P) := by ring
    _ ≤ k*(k*G) := hfin
    _ = _ := by ring

/-- Retained directed edges in the original finite host. The union of all
colour classes is used, not a single chosen class. -/
def retained {k : ℕ} (B : V → Finset V) (E : Finset (V × V))
    (c : V → Fin k) : Finset (V × V) := E.filter fun e => Good B c e

/-- There exists one colouring preserving at least the linear-tariff fraction
of all non-blocker host edges. -/
theorem exists_retained (b : ℕ) (B : V → Finset V) (E : Finset (V × V))
    (h : ∀ e ∈ E, e.1 ≠ e.2 ∧ e.1 ∉ B e.1 ∧ e.2 ∉ B e.1 ∧
      (B e.1).card ≤ b) :
    ∃ c : V → Fin (2*b+1), (b+1)*E.card ≤
      (2*b+1)^2 * (retained B E c).card := by
  classical
  let k := 2*b+1
  let C : Finset (V → Fin k) := univ
  have hC : C.Nonempty := ⟨fun _ => ⟨0, by dsimp [k]; omega⟩, mem_univ _⟩
  obtain ⟨c, _, hc⟩ := exists_max_image C (fun c => (retained B E c).card) hC
  refine ⟨c, ?_⟩
  have hs : ∑ e ∈ E, (goodColors k B e).card =
      ∑ d ∈ C, (retained B E d).card := by
    dsimp [C]
    simp only [goodColors, retained, card_eq_sum_ones, sum_filter]
    exact sum_comm
  have hsum : ∑ e ∈ E, (b+1)*Fintype.card (V → Fin k) ≤
      ∑ e ∈ E, k^2 * (goodColors k B e).card := by
    apply sum_le_sum
    intro e he
    exact edge_tariff b B e (h e he).1 (h e he).2.1 (h e he).2.2.1 (h e he).2.2.2
  have hsum' : E.card * ((b+1)*Fintype.card (V → Fin k)) ≤
      k^2 * ∑ d ∈ C, (retained B E d).card := by
    calc
      _ = ∑ _e ∈ E, (b+1)*Fintype.card (V → Fin k) := by simp
      _ ≤ ∑ e ∈ E, k^2 * (goodColors k B e).card := hsum
      _ = _ := by rw [← hs, Finset.mul_sum]
  have hmax : ∑ d ∈ C, (retained B E d).card ≤
      C.card * (retained B E c).card := by
    calc
      _ ≤ ∑ _d ∈ C, (retained B E c).card := sum_le_sum fun d hd => hc d hd
      _ = _ := by simp
  have hpos : 0 < C.card := card_pos.mpr hC
  have hcancel : C.card*((b+1)*E.card) ≤ C.card*(k^2*(retained B E c).card) := calc
    _ = E.card*((b+1)*Fintype.card (V → Fin k)) := by
      simp only [C, card_univ]; ring
    _ ≤ k^2 * ∑ d ∈ C, (retained B E d).card := hsum'
    _ ≤ k^2 * (C.card * (retained B E c).card) := Nat.mul_le_mul_left _ hmax
    _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left hcancel hpos

/-- The sharper all-class tariff with b+1 colours: each non-blocker edge
survives with probability at least b^b/(b+1)^(b+1), which is the exact
probability when its blocker set has size b. -/
theorem exact_budget_tariff (b : ℕ) (B : V → Finset V) (e : V × V)
    (hxy : e.1 ≠ e.2) (hx : e.1 ∉ B e.1) (hy : e.2 ∉ B e.1)
    (hb : (B e.1).card ≤ b) :
    b^b * Fintype.card (V → Fin (b+1)) ≤
      (b+1)^(b+1) * (goodColors (b+1) B e).card := by
  let a := (B e.1).card
  let G := (goodColors (b+1) B e).card
  let N := Fintype.card (V → Fin (b+1))
  have he : (b+1)^(a+1)*G = b^a*N := by
    simpa [a, G, N, goodColors, Good] using
      (exact_edge_tariff (b+1) hxy hx hy)
  have ha : b-a+a = b := by dsimp [a]; omega
  have ha' : b-a+(a+1) = b+1 := by omega
  have hpow : b^(b-a) ≤ (b+1)^(b-a) := Nat.pow_le_pow_left (Nat.le_succ b) _
  change b^b*N ≤ (b+1)^(b+1)*G
  calc
    _ = b^(b-a+a)*N := congrArg (fun n => b^n*N) ha.symm
    _ = b^(b-a)*(b^a*N) := by rw [pow_add]; ring
    _ ≤ (b+1)^(b-a)*(b^a*N) := Nat.mul_le_mul_right _ hpow
    _ = (b+1)^(b-a)*((b+1)^(a+1)*G) := by rw [he]
    _ = _ := by rw [← Nat.mul_assoc, ← pow_add, ha']

/-- The sharper tariff holds simultaneously for the actual host's safe
edges, even with overlapping blocker sets between different sources. -/
theorem exists_retained_exact (b : ℕ) (B : V → Finset V)
    (E : Finset (V × V))
    (h : ∀ e ∈ E, e.1 ≠ e.2 ∧ e.1 ∉ B e.1 ∧ e.2 ∉ B e.1 ∧
      (B e.1).card ≤ b) :
    ∃ c : V → Fin (b+1), b^b*E.card ≤
      (b+1)^(b+1) * (retained B E c).card := by
  classical
  let k := b+1
  let C : Finset (V → Fin k) := univ
  have hC : C.Nonempty := ⟨fun _ => ⟨0, by dsimp [k]; omega⟩, mem_univ _⟩
  obtain ⟨c, _, hc⟩ := exists_max_image C (fun c => (retained B E c).card) hC
  refine ⟨c, ?_⟩
  have hs : ∑ e ∈ E, (goodColors k B e).card =
      ∑ d ∈ C, (retained B E d).card := by
    dsimp [C]
    simp only [goodColors, retained, card_eq_sum_ones, sum_filter]
    exact sum_comm
  have hsum : ∑ e ∈ E, b^b*Fintype.card (V → Fin k) ≤
      ∑ e ∈ E, k^k * (goodColors k B e).card := by
    apply sum_le_sum
    intro e he
    exact exact_budget_tariff b B e (h e he).1 (h e he).2.1 (h e he).2.2.1 (h e he).2.2.2
  have hsum' : E.card * (b^b*Fintype.card (V → Fin k)) ≤
      k^k * ∑ d ∈ C, (retained B E d).card := by
    calc
      _ = ∑ _e ∈ E, b^b*Fintype.card (V → Fin k) := by simp
      _ ≤ ∑ e ∈ E, k^k * (goodColors k B e).card := hsum
      _ = _ := by rw [← hs, Finset.mul_sum]
  have hmax : ∑ d ∈ C, (retained B E d).card ≤
      C.card * (retained B E c).card := by
    calc
      _ ≤ ∑ _d ∈ C, (retained B E c).card := sum_le_sum fun d hd => hc d hd
      _ = _ := by simp
  have hpos : 0 < C.card := card_pos.mpr hC
  have hcancel : C.card*(b^b*E.card) ≤ C.card*(k^k*(retained B E c).card) := calc
    _ = E.card*(b^b*Fintype.card (V → Fin k)) := by
      simp only [C, card_univ]; ring
    _ ≤ k^k * ∑ d ∈ C, (retained B E d).card := hsum'
    _ ≤ k^k * (C.card * (retained B E c).card) := Nat.mul_le_mul_left _ hmax
    _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left hcancel hpos

/-- In the whole loopless host, discarding edges to listed blockers costs at
most b times the number of possible source vertices. The retained graph still
contains the advertised fraction of the remaining original edges. -/
theorem whole_host_tariff (b : ℕ) (B : V → Finset V) (E : Finset (V × V))
    (hloop : ∀ e ∈ E, e.1 ≠ e.2)
    (hself : ∀ x, x ∉ B x) (hB : ∀ x, (B x).card ≤ b) :
    ∃ c : V → Fin (2*b+1), (b+1)*(E.card - Fintype.card V*b) ≤
      (2*b+1)^2 * (retained B E c).card := by
  classical
  let bad := E.filter fun e => e.2 ∈ B e.1
  let safe := E.filter fun e => e.2 ∉ B e.1
  have hb : bad.card ≤ Fintype.card V*b := by
    have hsub : bad ⊆ (univ : Finset V).biUnion
        (fun x => (B x).image fun y => (x,y)) := by
      intro e he
      exact mem_biUnion.mpr ⟨e.1, mem_univ _, mem_image.mpr
        ⟨e.2, (mem_filter.mp he).2, Prod.eta _⟩⟩
    refine (card_le_card hsub).trans ?_
    simpa only [card_univ] using
      (card_biUnion_le_card_mul (univ : Finset V)
        (fun x => (B x).image fun y => (x,y)) b
        (fun x _ => card_image_le.trans (hB x)))
  have hs : bad.card + safe.card = E.card :=
    card_filter_add_card_filter_not (s := E) _
  have hc : E.card - Fintype.card V*b ≤ safe.card := by omega
  obtain ⟨c, hz⟩ := exists_retained b B safe (fun e he =>
    ⟨hloop e (mem_filter.mp he).1, hself e.1, (mem_filter.mp he).2, hB e.1⟩)
  refine ⟨c, (Nat.mul_le_mul_left _ hc).trans (hz.trans ?_)⟩
  exact Nat.mul_le_mul_left _ (card_le_card fun e he =>
    mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp he).1).1, (mem_filter.mp he).2⟩)

/-- Retained edges cannot leave their monochromatic components, even along
an edge traversed in the opposite orientation. -/
theorem same_color_of_connected {k : ℕ} (B : V → Finset V)
    (E : Finset (V × V)) (c : V → Fin k) {x y : V}
    (h : Relation.ReflTransGen
      (fun a b => (a,b) ∈ retained B E c ∨ (b,a) ∈ retained B E c) x y) :
    c x = c y := by
  induction h with
  | refl => rfl
  | @tail a b _ hab ih =>
    rcases hab with hab | hba
    · exact ih.trans (mem_filter.mp hab).2.1
    · exact ih.trans (mem_filter.mp hba).2.1.symm

/-- Rooted-copy obstruction: if every connected copy from the bad root
contains a blocker, none can survive the retained host. The root is assumed
to have an incident outgoing retained edge, as in the designated side of the
bipartite gluing argument. -/
theorem no_connected_blocked_copy {k : ℕ} (B : V → Finset V)
    (E : Finset (V × V)) (c : V → Fin k) {r a z : V}
    (hra : (r,a) ∈ retained B E c) (hz : z ∈ B r)
    (hpath : Relation.ReflTransGen
      (fun x y => (x,y) ∈ retained B E c ∨ (y,x) ∈ retained B E c) r z) :
    False :=
  (mem_filter.mp hra).2.2 z hz (same_color_of_connected B E c hpath).symm

section Controls

/-- A tight one-blocker, three-colour witness: 6 of 27 assignments survive,
exactly the linear-tariff lower bound. -/
theorem sharp_one_blocker :
    (goodColors 3 (fun _ : Fin 3 => {2}) (0,1)).card = 6 := by decide

/-- Two blockers and three colours retain exactly 12 of 81 assignments,
attaining the sharper two-blocker tariff. -/
theorem sharp_two_blockers :
    (goodColors 3 (fun _ : Fin 4 => {2,3}) (0,1)).card = 12 := by decide

/-- If the endpoint itself is a blocker, no colouring can retain that edge. -/
theorem blocker_edge_control :
    (goodColors 3 (fun _ : Fin 3 => {1}) (0,1)).card = 0 := by decide

/-- Keeping all colour classes really does allow unlike-coloured components:
a 4-vertex matching can keep both edges with different endpoint colours. -/
theorem two_classes_control :
    (retained (fun _ : Fin 4 => ∅) {(0,1),(2,3)}
      (fun x => if x.val < 2 then (0 : Fin 2) else 1)).card = 2 := by decide

end Controls

end AllColorBlocker

#print axioms AllColorBlocker.pair_count
#print axioms AllColorBlocker.triple_count
#print axioms AllColorBlocker.add_blocker_count
#print axioms AllColorBlocker.exact_edge_tariff
#print axioms AllColorBlocker.edge_tariff
#print axioms AllColorBlocker.exists_retained
#print axioms AllColorBlocker.exact_budget_tariff
#print axioms AllColorBlocker.exists_retained_exact
#print axioms AllColorBlocker.whole_host_tariff
#print axioms AllColorBlocker.same_color_of_connected
#print axioms AllColorBlocker.no_connected_blocked_copy
#print axioms AllColorBlocker.sharp_one_blocker
#print axioms AllColorBlocker.sharp_two_blockers
#print axioms AllColorBlocker.blocker_edge_control
#print axioms AllColorBlocker.two_classes_control
