/-
Copyright 2026 Sven Hardy Benson.
SPDX-License-Identifier: Apache-2.0
-/
module

public import AnyCross
public import Clones
public import Common
public import Exchange
public import Gap
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Swap
public import Upper

@[expose] public section

/-!
# The threshold for mixed clique packing is within a polynomial of R(t,t)

Only one reserve is required. Its optional vertices handle every crossing
and its fixed part absorbs all unused optional vertices in a single pass.
The degree-eight factor is explicit and independent of the colouring.
-/

section Density

/-!
## Local edge density from an independence bound

Remove a minimum-degree vertex and its closed neighbourhood. The sum
of the closed degrees removed is at least the square of the number of
vertices removed. The independence bound on the remainder drops by one.
-/

namespace Erdos1015

open SimpleGraph Finset

variable {V : Type} [DecidableEq V]

private theorem combine_sizes {x y d k : ℕ} (h : x*x ≤ k*d) :
    (x+y)*(x+y) ≤ (k+1)*(d+y*y) := by
  by_cases hk : k = 0
  · subst k
    rw [Nat.zero_mul] at h
    nlinarith
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hk)
  nlinarith only [Nat.mul_le_mul_left (k+1) h, sq_nonneg ((x : ℤ) - (k : ℤ)*y)]

/-- A finite Turán inequality counting each edge twice. -/
theorem closed_density (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {k : ℕ}
    (hf : ¬ ∃ K ⊆ S, Gᶜ.IsNClique (k+1) K) :
    S.card * S.card ≤ k * ∑ x ∈ S, ((S.filter (G.Adj x)).card + 1) := by
  induction k generalizing S with
  | zero =>
    by_cases h : S.Nonempty
    · obtain ⟨x,hx⟩ := h
      exact (hf ⟨{x}, singleton_subset_iff.mpr hx, by simp⟩).elim
    · simp [not_nonempty_iff_eq_empty.mp h]
  | succ k ih =>
    by_cases h : S.Nonempty
    case neg => simp [not_nonempty_iff_eq_empty.mp h]
    let d (x : V) := (S.filter (G.Adj x)).card + 1
    obtain ⟨x,hx,hmin⟩ := exists_min_image S d h
    let A := insert x (S.filter (G.Adj x))
    let T := S \ A
    have hA : A ⊆ S := insert_subset hx (filter_subset _ _)
    have hsize : A.card = d x :=
      card_insert_of_notMem (fun hx' => (mem_filter.mp hx').2.ne rfl)
    have hT : T ⊆ S := sdiff_subset
    have ht (y) (hy : y ∈ T) : Gᶜ.Adj x y := by
      obtain ⟨hyS,hyA⟩ := mem_sdiff.mp hy
      exact (G.compl_adj x y).mpr
        ⟨fun he => hyA (he ▸ mem_insert_self ..),
          fun he => hyA (mem_insert_of_mem (mem_filter.mpr ⟨hyS,he⟩))⟩
    have hfree : ¬ ∃ K ⊆ T, Gᶜ.IsNClique (k+1) K := by
      rintro ⟨K,hK,hc⟩
      exact hf ⟨insert x K, insert_subset hx (hK.trans hT), hc.insert (fun y hy => ht y (hK hy))⟩
    have hsmall : T.card*T.card ≤ k * ∑ y ∈ T, d y :=
      (ih hfree).trans (Nat.mul_le_mul_left _ (sum_le_sum fun y _ =>
        Nat.add_le_add_right (card_le_card (filter_subset_filter (G.Adj y) hT)) 1))
    have hcost : A.card*A.card ≤ ∑ y ∈ A, d y := by
      calc
        _ = ∑ _y ∈ A, d x := by rw [sum_const, smul_eq_mul, hsize]
        _ ≤ _ := sum_le_sum fun y hy => hmin y (hA hy)
    have hpart : T.card + A.card = S.card := card_sdiff_add_card_eq_card hA
    calc
      _ = (T.card + A.card) * (T.card + A.card) := by rw [hpart]
      _ ≤ (k+1) * ((∑ y ∈ T, d y) + A.card * A.card) := combine_sizes hsmall
      _ ≤ (k+1) * ((∑ y ∈ T, d y) + ∑ y ∈ A, d y) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_left hcost _)
      _ = _ := by unfold T; rw [sum_sdiff hA]

theorem dense_of_free (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {t : ℕ}
    (ht : 1 ≤ t) (hs : 2*t ≤ S.card) (hf : ¬ ∃ K ⊆ S, Gᶜ.IsNClique t K) :
    S.card * S.card ≤ 2*t * ∑ x ∈ S, (S.filter (G.Adj x)).card := by
  have h := closed_density G (k := t-1) (S := S) (by rwa [Nat.sub_add_cancel ht])
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at h
  have h' := h.trans (Nat.mul_le_mul_right _ (Nat.sub_le t 1))
  nlinarith only [h', Nat.mul_le_mul_right S.card hs]

end Erdos1015

#print axioms Erdos1015.closed_density
#print axioms Erdos1015.dense_of_free

end Density

section Star

/-!
## A large neighborhood with few pairs of small codegree

Choose just one center. Across all neighborhoods each ordered bad pair
appears fewer than M times. Deleting all such pairs individually would be
too expensive. Instead we bound their density in one large neighborhood.
-/

namespace Erdos1015
open Finset SimpleGraph

/-- Each bad ordered pair contributes to at most M stars. -/
private theorem total_bad {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (M : ℕ) :
    ∑ x ∈ S, ∑ u ∈ S.filter (G.Adj x),
      ((S.filter (G.Adj x)).filter (fun v =>
        (S.filter (fun z => G.Adj u z ∧ G.Adj v z)).card < M)).card
      ≤ S.card * (S.card * M) := by
  classical
  let bad (u v : V) := (S.filter (fun z => G.Adj u z ∧ G.Adj v z)).card < M
  let R (x u v : V) := G.Adj x u ∧ G.Adj x v ∧ bad u v
  have expand (x : V) :
      ∑ u ∈ S.filter (G.Adj x), ((S.filter (G.Adj x)).filter (bad u)).card =
      ∑ u ∈ S, (S.filter (R x u)).card := by
    rw [sum_filter]
    refine sum_congr rfl fun u _ => ?_
    by_cases hu : G.Adj x u
    · rw [ite_eq_left hu, filter_filter]
      apply congrArg Finset.card
      exact filter_congr fun v _ => (and_iff_right hu).symm
    · simp [R,hu]
  have count (u : V) :
      ∑ x ∈ S, (S.filter (R x u)).card =
      ∑ v ∈ S, (S.filter (fun x => R x u v)).card := by
    simp only [card_filter]
    exact sum_comm
  have cost (u v : V) : (S.filter (fun x => R x u v)).card ≤ M := by
    by_cases h : bad u v
    · have inc : S.filter (fun x => R x u v) ⊆
          S.filter (fun z => G.Adj u z ∧ G.Adj v z) := by
        intro x hx
        obtain ⟨hx,hxu,hxv,_⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨hx,hxu.symm,hxv.symm⟩
      exact (card_le_card inc).trans (Nat.le_of_lt h)
    · simp [R,h]
  calc
    _ = ∑ x ∈ S, ∑ u ∈ S, (S.filter (R x u)).card :=
      sum_congr rfl fun x _ => expand x
    _ = ∑ u ∈ S, ∑ v ∈ S, (S.filter (fun x => R x u v)).card := by
      rw [sum_comm]
      exact sum_congr rfl fun u _ => count u
    _ ≤ ∑ _u ∈ S, ∑ _v ∈ S, M :=
      sum_le_sum fun u _ => sum_le_sum fun v _ => cost u v
    _ = _ := by simp only [sum_const,smul_eq_mul]

/-- In the absence of a good center, a small star is charged to n² and
a large star is charged to its bad pairs. -/
private theorem star_charge {n k d b : ℕ} (hn : 0 < n) (hk : 0 < k)
    (h : n ≤ 2*k*d → ¬ 16*b ≤ d^2) :
    2*k*n*d < n^2 + 64*k^2*b := by
  by_cases hd : n ≤ 2*k*d
  · have hb := Nat.lt_of_not_ge (h hd)
    have h₁ := Nat.mul_le_mul_right (2*k*d) hd
    have h₂ := Nat.mul_lt_mul_of_pos_left hb (show 0 < 4*k^2 by positivity)
    linarith only [h₁,h₂,Nat.zero_le (n^2)]
  · have h₁ := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_not_ge hd) hn
    linarith only [h₁,Nat.zero_le (64*k^2*b)]

/-- One vertex sample gives a neighborhood of size at least n/(4t)
in which at most one ordered pair in sixteen has codegree below M.
Codegrees are taken in the original set, and diagonals are counted. -/
theorem star {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) {t M : ℕ} (ht : 1 ≤ t) (hm : 1 ≤ M)
    (hs : 64 * (2*t)^2 * M ≤ S.card)
    (hf : ¬ ∃ K ⊆ S, Gᶜ.IsNClique t K) :
    ∃ A ⊆ S, S.card ≤ 4*t*A.card ∧
      16 * (∑ u ∈ A, (A.filter (fun v =>
        (S.filter (fun z => G.Adj u z ∧ G.Adj v z)).card < M)).card) ≤ A.card^2 := by
  classical
  let N (x : V) := S.filter (G.Adj x)
  let b (x : V) := ∑ u ∈ N x, ((N x).filter (fun v =>
    (S.filter (fun z => G.Adj u z ∧ G.Adj v z)).card < M)).card
  let k := 2*t
  have hk : 0 < k := by unfold k; omega
  have hkn : k ≤ S.card := by
    have hl : k ≤ 64 * k^2 := by nlinarith
    exact (hl.trans (Nat.le_mul_of_pos_right _ hm)).trans hs
  have hn := lt_of_lt_of_le hk hkn
  have hd : S.card * S.card ≤ k * ∑ x ∈ S, (N x).card := dense_of_free G ht hkn hf
  have hb : ∑ x ∈ S, b x ≤ S.card * (S.card * M) := total_bad G S M
  by_contra h
  have charge (x : V) (_hx : x ∈ S) :
      2*k*S.card*(N x).card < S.card^2 + 64*k^2*b x := by
    apply star_charge hn hk
    intro hbig hgood
    exact h ⟨N x,filter_subset _ _,by rwa [show 4*t = 2*k by unfold k; omega],hgood⟩
  have sum := sum_lt_sum_of_nonempty (card_pos.mp hn) charge
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,← mul_sum] at sum
  have h₁ := Nat.mul_le_mul_left (2*S.card) hd
  have h₂ := Nat.mul_le_mul_left (64*k^2) hb
  have h₃ := Nat.mul_le_mul_right (S.card*S.card) (show 64*k^2*M ≤ S.card from hs)
  linarith only [sum,h₁,h₂,h₃]

#print axioms star
end Erdos1015

end Star

section Prune

/-!
## Pruning vertices with many bad partners

For each retained vertex fewer than a quarter of the partners are
bad. Two lists of bad partners together with the two endpoints still
leave enough choices for the intermediate vertex.
-/

namespace Erdos1015

open Finset SimpleGraph

variable {V : Type} [DecidableEq V]

private theorem prune_relation (A : Finset V) (P : V → V → Prop) [DecidableRel P]
    {M : ℕ} (hm : 2 ≤ M) (ha : 4 * M ≤ A.card)
    (hb : 16 * (∑ u ∈ A, (A.filter (P u)).card) ≤ A.card * A.card) :
    ∃ U ⊆ A, M ≤ U.card ∧ ∀ u ∈ U, ∀ v ∈ U, u ≠ v →
      M ≤ (A.filter fun w => w ≠ u ∧ w ≠ v ∧ ¬ P u w ∧ ¬ P v w).card := by
  let B (u) := A.filter (P u)
  let D := A.filter fun u => A.card ≤ 4 * (B u).card
  have hD : D ⊆ A := filter_subset _ _
  have count : D.card * A.card ≤ 4 * (∑ u ∈ A, (B u).card) := by
    calc
      _ = ∑ _u ∈ D, A.card := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ u ∈ D, 4 * (B u).card := sum_le_sum fun _ h => (mem_filter.mp h).2
      _ ≤ ∑ u ∈ A, 4 * (B u).card := sum_le_sum_of_subset_of_nonneg hD (fun _ _ _ => Nat.zero_le _)
      _ = _ := (mul_sum ..).symm
  have hsmall : 4 * D.card ≤ A.card := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < A.card)
    rw [Nat.mul_assoc]
    have h := Nat.mul_le_mul_left 4 count
    rw [← Nat.mul_assoc 4 4] at h
    exact h.trans hb
  have hpart := card_sdiff_add_card_eq_card hD
  refine ⟨A \ D, sdiff_subset, by omega, ?_⟩
  intro u hu v hv _
  have good (x) (hx : x ∈ A \ D) : 4 * (B x).card < A.card :=
    lt_of_not_ge fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h⟩)
  let E := insert u (insert v (B u ∪ B v))
  have he : E.card ≤ (B u).card + (B v).card + 2 := by
    have h₁ := card_insert_le u (insert v (B u ∪ B v))
    have h₂ := card_insert_le v (B u ∪ B v)
    have h₃ := card_union_le (B u) (B v)
    unfold E
    omega
  have hbound : M ≤ (A \ E).card := by
    have hu' := good u hu
    have hv' := good v hv
    exact (show M ≤ A.card - E.card by omega).trans (le_card_sdiff E A)
  refine hbound.trans (card_le_card ?_)
  intro w hw
  obtain ⟨hwA,hout⟩ := mem_sdiff.mp hw
  simp only [E, mem_insert, mem_union, not_or] at hout
  exact mem_filter.mpr ⟨hwA, hout.1, hout.2.1, fun h => hout.2.2.1 (mem_filter.mpr ⟨hwA,h⟩),
    fun h => hout.2.2.2 (mem_filter.mpr ⟨hwA,h⟩)⟩

/-- Bad pairs are counted in both orders, possibly including the diagonal.
Common partners can always be chosen different from the two endpoints. -/
theorem prune (G : SimpleGraph V) [DecidableRel G.Adj] (T A : Finset V) {M : ℕ}
    (hm : 2 ≤ M) (ha : 4 * M ≤ A.card)
    (hb : 16 * ∑ u ∈ A, (A.filter (fun v =>
      (T.filter (fun z => G.Adj u z ∧ G.Adj v z)).card < M)).card ≤ A.card ^ 2) :
    ∃ U ⊆ A, M ≤ U.card ∧ ∀ u ∈ U, ∀ v ∈ U, u ≠ v →
      M ≤ (A.filter fun w => w ≠ u ∧ w ≠ v ∧
        M ≤ (T.filter fun z => G.Adj u z ∧ G.Adj w z).card ∧
        M ≤ (T.filter fun z => G.Adj v z ∧ G.Adj w z).card).card := by
  rw [pow_two] at hb
  obtain ⟨U,hU,hsize,h⟩ := prune_relation A
    (fun u v => (T.filter fun z => G.Adj u z ∧ G.Adj v z).card < M) hm ha hb
  refine ⟨U,hU,hsize,?_⟩
  intro u hu v hv hne
  refine (h u hu v hv hne).trans (card_le_card ?_)
  intro w hw
  obtain ⟨hwA,hwu,hwv,hu',hv'⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨hwA,hwu,hwv,le_of_not_gt hu',le_of_not_gt hv'⟩

end Erdos1015

#print axioms Erdos1015.prune

end Prune

section LinearLink

/-!
## Finding interchangeable vertices at polynomial cost

In a set avoiding a tile of one colour, many common neighbours in the
other colour suffice for a swap. A single neighbourhood with few bad
pairs yields many two-step paths in the swap graph after pruning.
-/

namespace Erdos1015

open Finset SimpleGraph

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {t L M : ℕ}
  {S T : Finset V}

private theorem swap_of_common (H : SimpleGraph V) [DecidableRel H.Adj]
    (ht : 3 ≤ t) (hT : T ⊆ S) (hf : ¬ ∃ K ⊆ T, Hᶜ.IsNClique t K)
    (hc : ∀ K, H.IsNClique t K → G.IsNClique t K ∨ Gᶜ.IsNClique t K)
    {u v : V} (hne : u ≠ v)
    (h : M + classicalRamsey t t ≤ (T.filter fun z => H.Adj u z ∧ H.Adj v z).card) :
    (swaps G t M S).Adj u v := by
  refine ⟨hne, ?_⟩
  intro Z hz
  let B := T.filter fun z => H.Adj u z ∧ H.Adj v z
  have hb : M + classicalRamsey t t ≤ B.card := h
  have he := card_sdiff_add_card_inter B Z
  have hi := card_le_card (show B ∩ Z ⊆ Z from inter_subset_right)
  have hB : B ⊆ T := filter_subset _ _
  rcases ramsey H (B \ Z) t t (by omega) with ⟨K,hK,hk⟩ | ⟨K,hK,hk⟩
  · obtain ⟨F,hF,heq⟩ := exists_subset_card_eq
      (show t-1 ≤ K.card by rw [hk.card_eq]; omega)
    obtain ⟨hfb, hd⟩ := subset_sdiff.mp (hF.trans hK)
    have tile (x : V) (hx : ∀ y ∈ F, H.Adj x y) : Tiles G t (insert x F) := by
      have hne' : x ∉ F := fun h' => (hx x h').ne rfl
      refine Tiles.single (hc _ ⟨?_, by rw [card_insert_of_notMem hne',heq]; omega⟩)
      rw [coe_insert]
      exact (hk.isClique.subset (coe_subset.mpr hF)).insert fun y hy _ => hx y hy
    exact ⟨F,hfb.trans (hB.trans hT),hd,heq,
      tile u (fun _ hy => (mem_filter.mp (hfb hy)).2.1),
      tile v (fun _ hy => (mem_filter.mp (hfb hy)).2.2)⟩
  exact (hf ⟨K, hK.trans (sdiff_subset.trans hB),hk⟩).elim

private theorem linked_in_free_set (H : SimpleGraph V) [DecidableRel H.Adj]
    (ht : 3 ≤ t) (hT : T ⊆ S) (hf : ¬ ∃ K ⊆ T, Hᶜ.IsNClique t K)
    (hc : ∀ K, H.IsNClique t K → G.IsNClique t K ∨ Gᶜ.IsNClique t K)
    (hl : L + t + 3 + classicalRamsey t t ≤ M)
    (hs : 64 * (2*t)^2 * M ≤ T.card) :
    ∃ U ⊆ S, M ≤ U.card ∧ Linked G t L U S := by
  classical
  obtain ⟨A,hA,ha,hbad⟩ := star H T (by omega : 1 ≤ t) (by omega : 1 ≤ M) hs hf
  have hbig : 4*M ≤ A.card := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*t by omega)
    calc
      _ = 16*t*M := by ring
      _ ≤ 64 * (2*t)^2 * M := Nat.mul_le_mul_right _ (by nlinarith)
      _ ≤ _ := hs.trans ha
  obtain ⟨U,hu,hu',h⟩ := prune H T A (by omega : 2 ≤ M) hbig hbad
  refine ⟨U,hu.trans (hA.trans hT),hu',linked_of_swaps (M := L+t+3) ht le_rfl ?_⟩
  intro u hU v hV huv
  refine (show L+t+3 ≤ M by omega).trans ((h u hU v hV huv).trans (card_le_card ?_))
  intro w hw
  obtain ⟨hwA,hwu,hwv,hu',hv'⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨hT (hA hwA),
    swap_of_common H ht hT hf hc hwu.symm (hl.trans hu'),
    swap_of_common H ht hT hf hc hwv.symm (hl.trans hv')⟩

/-- Linear in the requested pool size, with a quadratic factor in t. -/
theorem linked_linear (G : SimpleGraph V) (ht : 3 ≤ t)
    (hl : L + t + 3 + classicalRamsey t t ≤ M)
    (hs : 6 * (64 * (2*t)^2 * M + M) + 3 ≤ S.card) :
    ∃ U ⊆ S, M ≤ U.card ∧ Linked G t L U S := by
  classical
  let m := L+t+3
  have hm : m ≤ M := by unfold m; omega
  by_cases h : ∃ K ⊆ S, (swaps G t m S)ᶜ.IsNClique 3 K
  · obtain ⟨T,hT,hts,hn⟩ := free_triple ht
      (show 6 * (64 * (2*t)^2 * M + m) + 3 ≤ S.card by omega) h
    rcases hn with hred | hblue
    · have hf : ¬ ∃ K ⊆ T, Gᶜᶜ.IsNClique t K := by rwa [compl_compl]
      exact linked_in_free_set Gᶜ ht hT hf (fun _ => Or.inr) hl hts
    exact linked_in_free_set G ht hT hblue (fun _ => Or.inl) hl hts
  have hsize : (2^3-1)*M ≤ S.card := by
    have hmul : M ≤ 64 * (2*t)^2 * M := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  obtain ⟨U,hu,hu',hc⟩ := common (swaps G t m S) S (by decide : 1 ≤ 3)
    (by omega : 1 ≤ M) hsize h
  refine ⟨U,hu,hu',linked_of_swaps (M := m) ht le_rfl ?_⟩
  exact fun u hU v hV huv => hm.trans (hc u hU v hV huv)

end Erdos1015

#print axioms Erdos1015.linked_linear

end LinearLink

section Matrix

/-!
## Exchange through disjoint monochromatic tiles

The first tile marks a vertex b and leaves a set C of t−1 other
vertices. For each spare a, link the t vertices of a fresh tile to
C together with a, one pair at a time. In the default packing each link
uses its endpoint in the fresh tile. To switch b to a, keep this fresh
tile intact and move its links to C and a. All other rows stay fixed.
Only the diagonal Ramsey number is needed to find the tiles.
-/

open Finset SimpleGraph

namespace Erdos1015

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {t L : ℕ}
  {A B C U S Z : Finset V}

private theorem join_link {F R T : Finset V} {x : V}
    (hf : Tiles G t (insert x F)) (hr : Tiles G t (R ∪ T))
    (hd : Disjoint F (R ∪ T)) (hn : x ∉ R ∪ T) :
    Tiles G t ((F ∪ R) ∪ insert x T) := by
  rw [union_insert, union_assoc, ← insert_union]
  exact hf.union hr (disjoint_insert_left.mpr ⟨hn, hd⟩)

/-- A common private set can be tiled with either side of a bijection.
Each pair has its own exchange, avoiding the other exchanges. -/
theorem link_sides (link : Linked G t L U S) (hA : A ⊆ U) (hB : B ⊆ U)
    (hd : Disjoint A B) (hc : B.card = A.card) (ha : A ⊆ Z) (hb : B ⊆ Z)
    (hl : Z.card + A.card * (2*t) ≤ L) :
    ∃ F ⊆ S, Disjoint F Z ∧ F.card ≤ A.card * (2*t) ∧
      Tiles G t (F ∪ A) ∧ Tiles G t (F ∪ B) := by
  induction A using Finset.induction_on generalizing B Z with
  | empty =>
    have h : B = ∅ := card_eq_zero.mp hc
    subst B
    exact ⟨∅, empty_subset _, by simp, by simp, by rw [empty_union]; exact Tiles.empty,
      by rw [empty_union]; exact Tiles.empty⟩
  | @insert a A hn ih =>
    have ha' : a ∈ insert a A := mem_insert_self ..
    rw [card_insert_of_notMem hn] at hc hl ⊢
    rw [Nat.succ_mul] at hl ⊢
    obtain ⟨b, h⟩ := card_pos.mp (show 0 < B.card by omega)
    have hab : a ≠ b := fun e => disjoint_left.mp hd ha' (e.symm ▸ h)
    obtain ⟨F, hF, hf, cf, hfa, hfb⟩ := link a (hA ha') b (hB h) hab Z (by omega)
    have hbudget : (Z ∪ F).card + A.card * (2*t) ≤ L := by
      have := card_union_le Z F
      omega
    have h₁ : A ⊆ insert a A := subset_insert _ _
    have h₂ : B.erase b ⊆ B := erase_subset _ _
    obtain ⟨R,hR,hr,cr,hra,hrb⟩ :=
      ih (B := B.erase b) (Z := Z ∪ F) (h₁.trans hA) (h₂.trans hB) (hd.mono h₁ h₂)
        (by rw [card_erase_of_mem h]; omega)
        ((h₁.trans ha).trans subset_union_left) ((h₂.trans hb).trans subset_union_left) hbudget
    have hrz : Disjoint R Z := hr.mono_right subset_union_left
    have hfr : Disjoint F R := (hr.mono_right subset_union_right).symm
    refine ⟨F ∪ R, union_subset hF hR, disjoint_union_left.mpr ⟨hf,hrz⟩, ?_, ?_, ?_⟩
    · have := card_union_le F R
      omega
    · exact join_link hfa hra
        (disjoint_union_right.mpr ⟨hfr, hf.mono_right (h₁.trans ha)⟩)
        (fun hx => disjoint_left.mp hrz ((mem_union.mp hx).resolve_right hn) (ha ha'))
    · have ht' := join_link hfb hrb
        (disjoint_union_right.mpr ⟨hfr, hf.mono_right (h₂.trans hb)⟩)
        (fun hx => disjoint_left.mp hrz
          ((mem_union.mp hx).resolve_right (notMem_erase _ _)) (hb h))
      rwa [insert_erase h] at ht'

private theorem fresh_tile (G : SimpleGraph V)
    (hs : Z.card + classicalRamsey t t ≤ U.card) :
    ∃ K ⊆ U, Disjoint K Z ∧ K.card = t ∧ Tiles G t K := by
  have hroom : classicalRamsey t t ≤ (U \ Z).card := by
    rw [card_sdiff]
    have := card_le_card (show Z ∩ U ⊆ Z from inter_subset_left)
    omega
  rcases ramsey G (U \ Z) t t hroom with ⟨K,hK,h⟩ | ⟨K,hK,h⟩
  · exact ⟨K,(subset_sdiff.mp hK).1,(subset_sdiff.mp hK).2,h.card_eq,Tiles.single (Or.inl h)⟩
  · exact ⟨K,(subset_sdiff.mp hK).1,(subset_sdiff.mp hK).2,h.card_eq,Tiles.single (Or.inr h)⟩

private theorem row_cost (t : ℕ) : t + t * (2*t) ≤ (2*t+1)^2 := by
  have := Nat.mul_le_mul_right (2*t) (show t ≤ 2*t+1 by omega)
  rw [pow_two, Nat.mul_succ]
  omega

/-- A private row either tiles alone or absorbs a prescribed t-set. -/
theorem matrix_row (link : Linked G t L U S) (hu : U ⊆ S) (hA : A ⊆ U)
    (ha : A.card = t) (hz : A ⊆ Z)
    (hl : Z.card + (2*t+1)^2 ≤ L)
    (hs : Z.card + classicalRamsey t t ≤ U.card) :
    ∃ W ⊆ S, Disjoint W Z ∧ W.card ≤ (2*t+1)^2 ∧
      Tiles G t W ∧ Tiles G t (W ∪ A) := by
  obtain ⟨B,hB,hd,hb,hbt⟩ := fresh_tile G hs
  have cost := row_cost t
  have hbudget : (Z ∪ B).card + A.card * (2*t) ≤ L := by
    have := card_union_le Z B
    rw [ha]
    omega
  obtain ⟨F,hF,hf,cf,hfa,hfb⟩ := link_sides link hA hB (hd.symm.mono_left hz)
    (hb.trans ha.symm) (hz.trans subset_union_left) subset_union_right hbudget
  refine ⟨F ∪ B, union_subset hF (hB.trans hu),
    disjoint_union_left.mpr ⟨hf.mono_right subset_union_left, hd⟩, ?_, hfb, ?_⟩
  · have := card_union_le F B
    rw [ha] at cf
    omega
  · rw [union_assoc, union_comm B A, ← union_assoc]
    exact hfa.union hbt (disjoint_union_left.mpr
      ⟨hf.mono_right subset_union_right,hd.symm.mono_left hz⟩)

/-- One private row per replacement gives a common reserve for any single spare. -/
theorem matrix_rows (ht : 3 ≤ t) (link : Linked G t L U S)
    (hu : U ⊆ S) (hA : A ⊆ U) (hC : C ⊆ U) (hc : C.card = t-1)
    (hd : Disjoint A C) (hz : A ⊆ Z) (hcz : C ⊆ Z)
    (hl : Z.card + A.card * (2*t+1)^2 ≤ L)
    (hs : Z.card + classicalRamsey t t + A.card * (2*t+1)^2 ≤ U.card) :
    ∃ W ⊆ S, Disjoint W Z ∧ W.card ≤ A.card * (2*t+1)^2 ∧
      Tiles G t W ∧ ∀ a ∈ A, Tiles G t (W ∪ insert a C) := by
  induction A using Finset.induction_on with
  | empty => exact ⟨∅, empty_subset _, by simp, by simp, Tiles.empty, by simp⟩
  | @insert a A hn ih =>
    rw [card_insert_of_notMem hn, Nat.succ_mul] at hl hs ⊢
    have ha : a ∈ insert a A := mem_insert_self ..
    have h₁ : A ⊆ insert a A := subset_insert _ _
    obtain ⟨W,hW,hw,cw,hwt,hold⟩ := ih (h₁.trans hA) (hd.mono_left h₁) (h₁.trans hz)
      (by omega) (by omega)
    have h₀ := card_union_le Z W
    obtain ⟨R,hR,hr,cr,hrt,hnew⟩ := matrix_row link hu (insert_subset (hA ha) hC)
      (by rw [card_insert_of_notMem (disjoint_left.mp hd ha)]; omega)
      (show insert a C ⊆ Z ∪ W from (insert_subset (hz ha) hcz).trans subset_union_left)
      (by omega) (by omega)
    have hrz : Disjoint R Z := hr.mono_right subset_union_left
    have hrw : Disjoint R W := hr.mono_right subset_union_right
    refine ⟨W ∪ R, union_subset hW hR, disjoint_union_left.mpr ⟨hw,hrz⟩, ?_,
      hwt.union hrt hrw.symm, ?_⟩
    · have := card_union_le W R
      omega
    intro y hy
    have hyz : insert y C ⊆ Z := insert_subset (hz hy) hcz
    rcases mem_insert.mp hy with rfl | hy'
    · rw [union_assoc]
      exact hwt.union hnew (disjoint_union_right.mpr ⟨hrw.symm,hw.mono_right hyz⟩)
    · rw [union_assoc, union_comm R (insert y C), ← union_assoc]
      exact (hold y hy').union hrt
        (disjoint_union_left.mpr ⟨hrw.symm,hrz.symm.mono_left hyz⟩)

private theorem matrix_cost (t : ℕ) : t + (t-1) * (2*t+1)^2 ≤ (2*t+1)^3 := by
  have h₁ : t ≤ (2*t+1)^2 := by
    rw [pow_two]
    have h := Nat.mul_le_mul_left (2*t+1) (show 1 ≤ 2*t+1 by omega)
    rw [Nat.mul_one] at h
    omega
  have h₂ := Nat.mul_le_mul_right ((2*t+1)^2) (show t-1 ≤ 2*t by omega)
  rw [pow_succ (2*t+1) 2, Nat.mul_comm ((2*t+1)^2), Nat.succ_mul (2*t) ((2*t+1)^2)]
  omega

/-- One marked vertex can be replaced by any of the spares. The supply
bound uses the diagonal Ramsey number, with no larger clique parameter. -/
theorem matrix_gadget (ht : 3 ≤ t) (link : Linked G t L U S)
    (hu : U ⊆ S) (hA : A ⊆ U) (ha : A.card = t - 1) (hZ : A ⊆ Z)
    (hl : Z.card + (2*t+1)^3 ≤ L)
    (hs : Z.card + classicalRamsey t t + (2*t+1)^3 ≤ U.card) :
    ∃ b ∈ U, ∃ W ⊆ S, Disjoint (insert b W) Z ∧ b ∉ W ∧
      W.card + 1 ≤ (2*t+1)^3 ∧ ∀ x ∈ insert b A, Tiles G t (insert x W) := by
  obtain ⟨K,hK,hd,hk,hkt⟩ := fresh_tile G
    (show Z.card + classicalRamsey t t ≤ U.card by omega)
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < K.card by omega)
  have he : K.erase b ⊆ K := erase_subset _ _
  have cost := matrix_cost t
  have h₀ := card_union_le Z K
  obtain ⟨W,hW,hw,cw,hwt,hold⟩ :=
    matrix_rows ht link hu hA (he.trans hK) (by rw [card_erase_of_mem hb, hk])
      (hd.symm.mono hZ he) (show A ⊆ Z ∪ K from hZ.trans subset_union_left)
      (he.trans subset_union_right) (by rw [ha]; omega) (by rw [ha]; omega)
  have hwk : Disjoint W K := hw.mono_right subset_union_right
  refine ⟨b,hK hb,W ∪ K.erase b,union_subset hW (he.trans (hK.trans hu)),?_,?_,?_,?_⟩
  · rw [← union_insert,insert_erase hb]
    exact disjoint_union_left.mpr ⟨hw.mono_right subset_union_left,hd⟩
  · intro h
    exact disjoint_left.mp hwk ((mem_union.mp h).resolve_right (notMem_erase _ _)) hb
  · have h := card_union_le W (K.erase b)
    rw [card_erase_of_mem hb] at h
    rw [ha] at cw
    omega
  · intro x hx
    rw [← union_insert]
    rcases mem_insert.mp hx with rfl | hx
    · rw [insert_erase hb]
      exact hwt.union hkt hwk
    exact hold x hx

end Erdos1015

#print axioms Erdos1015.link_sides
#print axioms Erdos1015.matrix_row
#print axioms Erdos1015.matrix_rows
#print axioms Erdos1015.matrix_gadget

end Matrix

section Slots

/-!
## A reserve accepting an arbitrary full tile of terminals

Start with a bank of t−1 disjoint monochromatic tiles. Split their union
into t groups of size t−1 in any way. Each group can be matched to a
single terminal by switching one private row. If no group is used, pack
the bank by its original tiles. Otherwise match the groups bijectively
to the chosen t terminals. The chosen terminals need no common colour.
-/

open Finset SimpleGraph

namespace Erdos1015

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {t L : ℕ}
  {A C U S Z : Finset V}

/-- Size of the initial bank plus the budget for all t groups. -/
def slotCost (t : ℕ) : ℕ := t*(t-1) + t*(2*t*(2*t+1)^2)

private theorem slot_bank (G : SimpleGraph V) (n : ℕ)
    (hs : Z.card + classicalRamsey t t + n*t ≤ U.card) :
    ∃ C ⊆ U, Disjoint C Z ∧ C.card = n*t ∧ Tiles G t C := by
  induction n with
  | zero => exact ⟨∅, empty_subset _, by simp, by simp, Tiles.empty⟩
  | succ n ih =>
    rw [Nat.succ_mul] at hs ⊢
    obtain ⟨C,hC,hd,hc,htc⟩ := ih (by omega)
    have hroom : classicalRamsey t t ≤ (U \ (Z ∪ C)).card := by
      rw [card_sdiff]
      have := card_le_card (show (Z ∪ C) ∩ U ⊆ Z ∪ C from inter_subset_left)
      have := card_union_le Z C
      omega
    obtain ⟨K,hK,hk,htk⟩ : ∃ K ⊆ U \ (Z ∪ C), K.card = t ∧ Tiles G t K := by
      rcases ramsey G _ _ _ hroom with ⟨K,hK,h⟩ | ⟨K,hK,h⟩
      · exact ⟨K,hK,h.card_eq,Tiles.single (Or.inl h)⟩
      · exact ⟨K,hK,h.card_eq,Tiles.single (Or.inr h)⟩
    obtain ⟨hku,hkd⟩ := subset_sdiff.mp hK
    have hck : Disjoint C K := (hkd.mono_right subset_union_right).symm
    exact ⟨C ∪ K, union_subset hC hku,
      disjoint_union_left.mpr ⟨hd,hkd.mono_right subset_union_left⟩,
      by rw [card_union_of_disjoint hck,hc,hk], htc.union htk hck⟩

private theorem slot_groups (ht : 3 ≤ t) (link : Linked G t L U S)
    (hu : U ⊆ S) (hA : A ⊆ U) (ha : A.card ≤ 2*t) (hZ : A ⊆ Z)
    (m : ℕ) (hC : C ⊆ U) (hc : C.card = m*(t-1)) (hca : Disjoint C A) (hcz : C ⊆ Z)
    (hl : Z.card + m*(2*t*(2*t+1)^2) ≤ L)
    (hs : Z.card + classicalRamsey t t + m*(2*t*(2*t+1)^2) ≤ U.card) :
    ∃ D ⊆ S, Disjoint D Z ∧ D.card ≤ m*(2*t*(2*t+1)^2) ∧ Tiles G t D ∧
      ∀ X ⊆ A, X.card = m → Tiles G t (D ∪ (C ∪ X)) := by
  induction m generalizing C Z with
  | zero =>
    have he : C = ∅ := card_eq_zero.mp (by simpa using hc)
    refine ⟨∅, empty_subset _, by simp, by simp, Tiles.empty, ?_⟩
    intro X _ hx
    rw [he, card_eq_zero.mp hx, empty_union, empty_union]
    exact Tiles.empty
  | succ m ih =>
    rw [Nat.succ_mul] at hc hl hs ⊢
    obtain ⟨K,hK,hk⟩ := exists_subset_card_eq (show t-1 ≤ C.card by omega)
    have hold : (C \ K).card = m * (t-1) := by
      rw [card_sdiff_of_subset hK]
      omega
    have hcost := Nat.mul_le_mul_right ((2*t+1)^2) ha
    obtain ⟨W,hW,hw,cw,hwt,huse⟩ := matrix_rows ht link hu hA (hK.trans hC)
      hk (hca.symm.mono_right hK) hZ (hK.trans hcz) (by omega) (by omega)
    have h₀ := card_union_le Z W
    obtain ⟨Q,hQ,hq,cq,hqt,hrest⟩ := ih (C := C \ K) (Z := Z ∪ W)
      (hZ.trans subset_union_left) (sdiff_subset.trans hC) hold
      (hca.mono_left sdiff_subset) ((sdiff_subset.trans hcz).trans subset_union_left)
      (by omega) (by omega)
    have hqz : Disjoint Q Z := hq.mono_right subset_union_left
    have hwq : Disjoint W Q := (hq.mono_right subset_union_right).symm
    refine ⟨W ∪ Q, union_subset hW hQ, disjoint_union_left.mpr ⟨hw,hqz⟩,
      ?_, hwt.union hqt hwq, ?_⟩
    · have := card_union_le W Q
      omega
    intro X hX hx
    obtain ⟨x,hxX⟩ := card_pos.mp (show 0 < X.card by omega)
    have hxe : X.erase x ⊆ A := (erase_subset _ _).trans hX
    have hnew := huse x (hX hxX)
    have hprev := hrest _ hxe (by rw [card_erase_of_mem hxX,hx]; omega)
    have hd : Disjoint (W ∪ insert x K) (Q ∪ ((C \ K) ∪ X.erase x)) := by
      have htmp : Disjoint (insert x K) ((C \ K) ∪ X.erase x) := by
        rw [disjoint_insert_left,disjoint_union_right]
        refine ⟨?_,sdiff_disjoint.symm,hca.mono hK hxe⟩
        intro h
        rcases mem_union.mp h with h | h
        · exact disjoint_left.mp hca (mem_sdiff.mp h).1 (hX hxX)
        exact (mem_erase.mp h).1 rfl
      have h₁ : (C \ K) ∪ X.erase x ⊆ Z :=
        union_subset (sdiff_subset.trans hcz) (hxe.trans hZ)
      have h₂ : insert x K ⊆ Z := insert_subset (hZ (hX hxX)) (hK.trans hcz)
      exact disjoint_union_left.mpr
        ⟨disjoint_union_right.mpr ⟨hwq,hw.mono_right h₁⟩,
          disjoint_union_right.mpr ⟨hqz.symm.mono_left h₂,htmp⟩⟩
    have eq : (W ∪ Q) ∪ (C ∪ X) = (W ∪ insert x K) ∪ (Q ∪ ((C \ K) ∪ X.erase x)) := by
      calc
        _ = (W ∪ Q) ∪ (((C \ K) ∪ K) ∪ ({x} ∪ X.erase x)) := by
          rw [sdiff_union_of_subset hK, singleton_union, insert_erase hxX]
        _ = _ := by rw [← singleton_union]; ac_rfl
    rw [eq]
    exact hnew.union hprev hd

/-- One reserve can be tiled on its own or with any chosen t of at
most 2t terminals. -/
theorem slots (ht : 3 ≤ t) (link : Linked G t L U S)
    (hu : U ⊆ S) (hA : A ⊆ U) (ha : A.card ≤ 2*t) (hZ : A ⊆ Z)
    (hl : Z.card + slotCost t ≤ L)
    (hs : Z.card + classicalRamsey t t + slotCost t ≤ U.card) :
    ∃ W ⊆ S, Disjoint W Z ∧ W.card ≤ slotCost t ∧ Tiles G t W ∧
      ∀ X ⊆ A, X.card = t → Tiles G t (W ∪ X) := by
  unfold slotCost at hl hs ⊢
  obtain ⟨C,hC,hd,hc,hct⟩ := slot_bank G (t-1)
    (show Z.card + classicalRamsey t t + (t-1)*t ≤ U.card by rw [mul_comm (t-1)]; omega)
  rw [mul_comm (t-1)] at hc
  have h₀ := card_union_le Z C
  obtain ⟨D,hD,hdd,cd,hdt,pack⟩ := slot_groups ht link hu hA ha
    (show A ⊆ Z ∪ C from hZ.trans subset_union_left) t hC hc
    (hd.mono_right hZ) subset_union_right (by omega) (by omega)
  have hdc : Disjoint D C := hdd.mono_right subset_union_right
  refine ⟨D ∪ C,union_subset hD (hC.trans hu),
    disjoint_union_left.mpr ⟨hdd.mono_right subset_union_left, hd⟩,
    ?_,hdt.union hct hdc,?_⟩
  · rw [card_union_of_disjoint hdc]
    omega
  · intro X hX hx
    rw [union_assoc]
    exact pack X hX hx

end Erdos1015

#print axioms Erdos1015.slots

end Slots

section Chain

/-!
## A chain of reserves for arbitrary subsets

At each step the old remainder and the next optional vertex contribute
between zero and t vertices. If positive, complete them to t with fresh
vertices and absorb that group. In either case the new remainder lies in
the same prescribed set of t−1 fresh vertices. This lets the next reserve
be prepared before any choices are known.
-/

open Finset SimpleGraph

namespace Erdos1015

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {t L : ℕ}
  {U S B Z C M P W J : Finset V}

private theorem chain_step (hJ : J ⊆ M) (hP : J ⊆ P) (hj : J.card ≤ t)
    (hc : C.card = t-1) (hd : Disjoint C M) (hw : Disjoint W (M ∪ C))
    (old : Tiles G t (M \ J)) (idle : Tiles G t W)
    (use : ∀ X ⊆ P ∪ C, X.card = t → Tiles G t (W ∪ X)) :
    ∃ R ⊆ C, Tiles G t ((M ∪ C ∪ W) \ R) := by
  obtain ⟨D,hD,add⟩ : ∃ D ⊆ C, Tiles G t (W ∪ (J ∪ D)) := by
    by_cases h : J.card = 0
    · exact ⟨∅, empty_subset _, by simpa [card_eq_zero.mp h] using idle⟩
    obtain ⟨D,hD,he⟩ := exists_subset_card_eq (show t-J.card ≤ C.card by omega)
    exact ⟨D,hD,use _ (union_subset_union hP hD)
      (by rw [card_union_of_disjoint (hd.symm.mono hJ hD)]; omega)⟩
  have hmc : Disjoint M (C \ D) := hd.symm.mono_right sdiff_subset
  have hwc : Disjoint W (C \ D) := hw.mono_right (sdiff_subset.trans subset_union_right)
  have dis : Disjoint (M \ J) (W ∪ (J ∪ D)) :=
    disjoint_union_right.mpr ⟨hw.symm.mono_left (sdiff_subset.trans subset_union_left),
      disjoint_union_right.mpr ⟨sdiff_disjoint, hd.symm.mono sdiff_subset hD⟩⟩
  refine ⟨C \ D, sdiff_subset, ?_⟩
  rw [union_sdiff_distrib, union_sdiff_distrib, sdiff_eq_self_of_disjoint hmc,
    Finset.sdiff_sdiff_eq_self hD, sdiff_eq_self_of_disjoint hwc]
  have eq : M \ J ∪ (W ∪ (J ∪ D)) = M ∪ D ∪ W := by
    rw [union_comm W, ← union_assoc, ← union_assoc, sdiff_union_of_subset hJ]
  rw [← eq]
  exact old.union add dis

private theorem chain_aux
    (ht : 3 ≤ t) (link : Linked G t L U S) (hu : U ⊆ S)
    (hB : B ⊆ U) (hZ : B ⊆ Z)
    (hl : Z.card + B.card * (t-1 + slotCost t) ≤ L)
    (hs : Z.card + classicalRamsey t t + B.card * (t-1 + slotCost t) ≤ U.card) :
    ∃ W ⊆ S, Disjoint W Z ∧ W.card ≤ B.card * (t-1 + slotCost t) ∧
      ∃ P ⊆ W, P ⊆ U ∧ P.card ≤ t-1 ∧
      ∀ X ⊆ B, ∃ J ⊆ P, Tiles G t ((W ∪ X) \ J) := by
  induction B using Finset.induction_on with
  | empty =>
    refine ⟨∅, empty_subset _, by simp, by simp, ∅, empty_subset _, empty_subset _,
      by simp, ?_⟩
    intro X hX
    exact ⟨∅, empty_subset _, by simpa [subset_empty.mp hX] using (Tiles.empty (G := G) (t := t))⟩
  | @insert b B hn ih =>
    rw [card_insert_of_notMem hn, Nat.succ_mul] at hl hs ⊢
    have inc : B ⊆ insert b B := subset_insert ..
    obtain ⟨W,hW,hw,cw,P,hP,hpu,cp,pack⟩ := ih (inc.trans hB) (inc.trans hZ) (by omega) (by omega)
    have hz := card_union_le Z W
    obtain ⟨C,hC,hc⟩ := exists_subset_card_eq
      (show t-1 ≤ (U \ (Z ∪ W)).card from (show t-1 ≤ U.card - (Z ∪ W).card by omega).trans
        (le_card_sdiff _ _))
    obtain ⟨huC,hd⟩ := subset_sdiff.mp hC
    have hp : insert b P ⊆ Z ∪ W :=
      insert_subset (mem_union_left _ (hZ (mem_insert_self ..))) (hP.trans subset_union_right)
    have hcost := card_union_le (Z ∪ W) C
    have cap : (insert b P ∪ C).card ≤ 2*t := by
      have := card_insert_le b P
      have := card_union_le (insert b P) C
      omega
    obtain ⟨F,hF,hf,cf,idle,use⟩ := slots ht link hu
      (union_subset (insert_subset (hB (mem_insert_self ..)) hpu) huC) cap
      (union_subset_union hp (Subset.refl C)) (by omega) (by omega)
    refine ⟨W ∪ C ∪ F, union_subset (union_subset hW (huC.trans hu)) hF, ?_, ?_,
      C, subset_union_right.trans subset_union_left, huC, hc.le, ?_⟩
    · exact disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hw,hd.mono_right subset_union_left⟩,
        hf.mono_right (subset_union_left.trans subset_union_left)⟩
    · have := card_union_le W C
      have := card_union_le (W ∪ C) F
      omega
    intro X hX
    have hsX : W ∪ X ⊆ Z ∪ W := union_subset subset_union_right ((hX.trans hZ).trans subset_union_left)
    have hx : X.erase b ⊆ B := by
      intro x hx'
      exact (mem_insert.mp (hX (mem_erase.mp hx').2)).resolve_left (mem_erase.mp hx').1
    obtain ⟨J,hJ,old⟩ := pack _ hx
    let E := X ∩ {b}
    have hE : E ⊆ {b} := inter_subset_right
    have hj : J ∪ E ⊆ insert b P := by
      refine union_subset (hJ.trans (subset_insert ..)) ?_
      exact hE.trans (singleton_subset_iff.mpr (mem_insert_self ..))
    have hcost' : (J ∪ E).card ≤ t := by
      have := card_le_card hj
      have := card_insert_le b P
      omega
    have hwb : b ∉ W := fun h => disjoint_left.mp hw h (hZ (mem_insert_self ..))
    have eq : (W ∪ X) \ (J ∪ E) = (W ∪ X.erase b) \ J := by
      ext x
      by_cases e : x = b
      · subst x
        simp [E,hwb]
        exact fun h _ => h
      simp [E,e]
    rw [← eq] at old
    have hsub : J ∪ E ⊆ W ∪ X := union_subset_union (hJ.trans hP) inter_subset_left
    rw [union_right_comm (W ∪ C) F X, union_right_comm W C X]
    exact chain_step hsub hj hcost' hc (hd.mono_right hsX)
      (hf.mono_right (union_subset_union hsX (Subset.refl C))) old idle use

/-- One fixed reserve works for every subset of the optional vertices,
leaving at most t−1 vertices of the reserve and covering every choice. -/
theorem chain
    (ht : 3 ≤ t) (link : Linked G t L U S) (hu : U ⊆ S)
    (hB : B ⊆ U) (hZ : B ⊆ Z)
    (hl : Z.card + B.card * (t-1 + slotCost t) ≤ L)
    (hs : Z.card + classicalRamsey t t + B.card * (t-1 + slotCost t) ≤ U.card) :
    ∃ W ⊆ S, Disjoint W Z ∧ W.card ≤ B.card * (t-1 + slotCost t) ∧
      ∀ X ⊆ B, ∃ J ⊆ W, J.card ≤ t-1 ∧ Tiles G t ((W ∪ X) \ J) := by
  obtain ⟨W,hW,hw,cw,P,hP,_,cp,pack⟩ := chain_aux ht link hu hB hZ hl hs
  refine ⟨W,hW,hw,cw,?_⟩
  intro X hX
  obtain ⟨J,hJ,h⟩ := pack X hX
  exact ⟨J,hJ.trans hP,(card_le_card hJ).trans cp,h⟩

end Erdos1015

#print axioms Erdos1015.chain

end Chain

section CrossPack

/-!
## Repeated crossings of a disjoint reserve

Each tile meets the outside set. Removing a tile therefore decreases
the outside cardinality and costs fewer than t reserve vertices.
-/

namespace Erdos1015

open Finset SimpleGraph

/-- Pack monochromatic t-cliques meeting X until fewer than R(t,t−1)
vertices of X remain. Vertices of B need not all be covered. -/
theorem cross_pack {V : Type} [DecidableEq V] (G : SimpleGraph V) {t : ℕ}
    {X B : Finset V} (ht : 3 ≤ t)
    (hb : t^2 * classicalRamsey t t + X.card * t ≤ B.card) (hd : Disjoint X B) :
    ∃ P : Finset (Finset V), (P : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ K ∈ P, G.IsNClique t K ∨ Gᶜ.IsNClique t K) ∧ P.biUnion id ⊆ X ∪ B ∧
      (X \ P.biUnion id).card < classicalRamsey t (t-1) := by
  induction X using Finset.strongInductionOn generalizing B with
  | _ X ih =>
    by_cases few : X.card < classicalRamsey t (t-1)
    · exact ⟨∅, by simp, by simp, by simp, by simpa⟩
    obtain ⟨K,hK,hk,hcost⟩ := any_cross_ramsey (G := G) ht
      (show t^2 * classicalRamsey t t ≤ B.card by omega) (le_of_not_gt few) hd
    have hlt : X \ K ⊂ X := by
      refine ⟨sdiff_subset, fun h => ?_⟩
      have hKB : K ⊆ B := by
        intro x hx
        exact (mem_union.mp (hK hx)).resolve_right (fun hx' => (mem_sdiff.mp (h hx')).2 hx)
      have hsize := hk.elim (·.card_eq) (·.card_eq)
      rw [inter_eq_left.mpr hKB] at hcost
      omega
    have hnext : t^2 * classicalRamsey t t + (X \ K).card * t ≤ (B \ K).card := by
      have hpay := Nat.mul_le_mul_right t (Nat.succ_le_of_lt (card_lt_card hlt))
      rw [Nat.succ_mul] at hpay
      have hpart := card_sdiff_add_card_inter B K
      rw [inter_comm B K] at hpart
      omega
    obtain ⟨P,hP,hp,hsub,hsmall⟩ := ih (X \ K) hlt (B := B \ K) hnext (hd.mono sdiff_subset sdiff_subset)
    have hrem : P.biUnion id ⊆ (X ∪ B) \ K := by
      intro x hx
      rcases mem_union.mp (hsub hx) with h | h
      · exact mem_sdiff.mpr ⟨mem_union_left _ (mem_sdiff.mp h).1, (mem_sdiff.mp h).2⟩
      exact mem_sdiff.mpr ⟨mem_union_right _ (mem_sdiff.mp h).1, (mem_sdiff.mp h).2⟩
    obtain ⟨hu,hdis⟩ := subset_sdiff.mp hrem
    refine ⟨insert K P,?_,?_,?_,?_⟩
    · rw [coe_insert]
      refine hP.insert fun L hL _ => ?_
      exact hdis.symm.mono_right (fun _ hx => mem_biUnion.mpr ⟨L,hL,hx⟩)
    · intro L hL
      rcases mem_insert.mp hL with rfl | hL
      · exact hk
      exact hp L hL
    · rw [biUnion_insert,id_eq]
      exact union_subset (by rwa [union_comm]) hu
    rw [biUnion_insert,id_eq]
    refine lt_of_le_of_lt (card_le_card ?_) hsmall
    intro x hx
    obtain ⟨hx',hn⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hx',fun h => hn (mem_union_left _ h)⟩,
      fun h => hn (mem_union_right _ h)⟩

end Erdos1015

#print axioms Erdos1015.cross_pack

end CrossPack

section Absorb

/-!
## One reserve for all crossing tiles

Greedily pack the complement of W and B. Repeatedly use a few members
of B to shrink the outside remainder below R(t,t−1). Only now choose a
tiling of W that accommodates the surviving members of B.
-/

namespace Erdos1015

open Finset SimpleGraph

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {t : ℕ}
  {S B W : Finset V}

/-- B is a set of optional vertices. The reserve W works for every subset
of B simultaneously, so no prior knowledge of the greedy packing is needed. -/
theorem pack_one_reserve (ht : 3 ≤ t) (hB : B ⊆ S) (hW : W ⊆ S)
    (hd : Disjoint W B) (hb : (t^2 + 2*t) * classicalRamsey t t ≤ B.card)
    (repair : ∀ Y ⊆ B, ∃ J ⊆ W, J.card ≤ t-1 ∧ Tiles G t ((W ∪ Y) \ J)) :
    ∃ A ⊆ S, Tiles G t A ∧ S.card - A.card < classicalRamsey t (t-1) - 1 + t := by
  let C := S \ (W ∪ B)
  obtain ⟨P,hP,hp,hsub,hfew⟩ := pack_greedy G ht C
  let T := P.biUnion id
  have hT : T ⊆ C := hsub
  have htiled : Tiles G t T := ⟨P,hP,hp,rfl⟩
  let X := C \ T
  have gap := ramsey_gap ht
  have hx : X.card ≤ 2 * classicalRamsey t t := by
    unfold X
    rw [card_sdiff_of_subset hT]
    unfold T
    omega
  have budget : t^2 * classicalRamsey t t + X.card * t ≤ B.card := by
    refine (Nat.add_le_add_left (Nat.mul_le_mul_right t hx) _).trans ?_
    convert hb using 1
    ring
  have hcw : Disjoint C W := sdiff_disjoint.mono_right subset_union_left
  have hcb : Disjoint C B := sdiff_disjoint.mono_right subset_union_right
  obtain ⟨Q,hQ,hq,hQsub,hsmall⟩ := cross_pack G ht budget (hcb.mono_left sdiff_subset)
  let D := Q.biUnion id
  have hD : D ⊆ X ∪ B := hQsub
  have hdtiles : Tiles G t D := ⟨Q,hQ,hq,rfl⟩
  obtain ⟨J,_,hj,last⟩ := repair (B \ D) sdiff_subset
  let F := (W ∪ (B \ D)) \ J
  have hTC : T ⊆ S := hT.trans sdiff_subset
  have hXC : X ⊆ C := sdiff_subset
  have hDS : D ⊆ S := hD.trans (union_subset (hXC.trans sdiff_subset) hB)
  have hFS : F ⊆ S := sdiff_subset.trans (union_subset hW (sdiff_subset.trans hB))
  have htd : Disjoint T D :=
    (disjoint_union_right.mpr ⟨sdiff_disjoint.symm, hcb.mono_left hT⟩).mono_right hD
  have htf : Disjoint T F :=
    (disjoint_union_right.mpr ⟨hcw.mono_left hT, hcb.mono hT sdiff_subset⟩).mono_right
      sdiff_subset
  have hdw : Disjoint D W :=
    (disjoint_union_left.mpr ⟨hcw.mono_left hXC,hd.symm⟩).mono_left hD
  have hdf : Disjoint D F :=
    (disjoint_union_right.mpr ⟨hdw,sdiff_disjoint.symm⟩).mono_right sdiff_subset
  have hs : T ∪ D ∪ F ⊆ S := union_subset (union_subset hTC hDS) hFS
  refine ⟨_, hs, (htiled.union hdtiles htd).union last
    (disjoint_union_left.mpr ⟨htf,hdf⟩), ?_⟩
  have remain : S \ (T ∪ D ∪ F) ⊆ (X \ D) ∪ J := by
    intro x hx'
    obtain ⟨hxs,hn⟩ := mem_sdiff.mp hx'
    have hxt : x ∉ T := fun h => hn (mem_union_left _ (mem_union_left _ h))
    have hxd : x ∉ D := fun h => hn (mem_union_left _ (mem_union_right _ h))
    by_cases hj' : x ∈ J
    · exact mem_union_right _ hj'
    have hxc : x ∈ C := by
      refine mem_sdiff.mpr ⟨hxs, fun hw => hn (mem_union_right _ (mem_sdiff.mpr ⟨?_,hj'⟩))⟩
      rcases mem_union.mp hw with h | h
      · exact mem_union_left _ h
      exact mem_union_right _ (mem_sdiff.mpr ⟨h,hxd⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hxc,hxt⟩,hxd⟩)
  have bound := (card_le_card remain).trans (card_union_le ..)
  rw [card_sdiff_of_subset hs] at bound
  change (X \ D).card < classicalRamsey t (t-1) at hsmall
  omega

end Erdos1015

#print axioms Erdos1015.pack_one_reserve

end Absorb

section RamseyScale

open Finset SimpleGraph

namespace Erdos1015

variable {V : Type} [DecidableEq V] {t n : ℕ}

/-- Number of vertices budgeted per unit of the diagonal Ramsey number. -/
def chainFactor (t : ℕ) : ℕ := (t^2 + 2*t) * (t^2 + t*(2*t*(2*t+1)^2))

def packingFactor (t : ℕ) : ℕ :=
  6 * (64 * (2*t)^2 + 1) * (chainFactor t + t + 4) + 3

private theorem chain_budget (ht : 3 ≤ t) (d : ℕ) :
    (t^2 + 2*t)*d + (t^2 + 2*t)*d * (t-1 + slotCost t) = chainFactor t * d := by
  have h : 1 + (t-1 + slotCost t) = t^2 + t*(2*t*(2*t+1)^2) := by
    unfold slotCost
    rw [Nat.mul_sub, Nat.mul_one, ← pow_two]
    have : t ≤ t^2 := by nlinarith
    omega
  unfold chainFactor
  rw [← h]
  ring

theorem pack_ramsey_scale (G : SimpleGraph V) (ht : 3 ≤ t) (S : Finset V)
    (hs : packingFactor t * classicalRamsey t t ≤ S.card) :
    ∃ A ⊆ S, Tiles G t A ∧ S.card - A.card < classicalRamsey t (t-1) - 1 + t := by
  let d := classicalRamsey t t
  let L := chainFactor t * d
  let M := (chainFactor t + t + 4) * d
  have hd : 1 ≤ d := ramsey_pos t t (by omega) (by omega)
  have hl : L + t + 3 + d ≤ M := by
    calc
      _ ≤ L + (t+3)*d + d := Nat.add_le_add_right
        (by rw [add_assoc]; exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hd) _) _
      _ = M := by unfold L M; ring
  have hs' : 6 * (64 * (2*t)^2 * M + M) + 3 ≤ S.card := by
    calc
      _ ≤ 6 * (64 * (2*t)^2 * M + M) + 3*d :=
        Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hd) _
      _ = packingFactor t * d := by unfold packingFactor M; ring
      _ ≤ _ := hs
  obtain ⟨U,hU,size,link⟩ := linked_linear G ht hl (S := S) hs'
  have budget : (t^2 + 2*t)*d + (t^2 + 2*t)*d * (t-1 + slotCost t) = L :=
    chain_budget ht d
  obtain ⟨B,hB,hb⟩ := exists_subset_card_eq (show (t^2 + 2*t)*d ≤ U.card by omega)
  obtain ⟨W,hW,hdw,_,repair⟩ := chain ht link hU hB (Subset.refl B)
    (by rw [hb,budget]) (by change B.card + d + _ ≤ _; rw [hb, add_right_comm _ d, budget]; omega)
  exact pack_one_reserve ht (hB.trans hU) hW hdw hb.ge repair

/-- Quantitative version of the Burr–Erdős–Spencer formula. -/
theorem erdos_1015_ramsey_scale (ht : 3 ≤ t) (hn : packingFactor t * classicalRamsey t t ≤ n) :
    f t n = erdos_1015.answer t n := by
  have h : CanLeave t n (erdos_1015.answer t n) := by
    intro G
    obtain ⟨A,hA,⟨P,hP,hp,hcov⟩,small⟩ := pack_ramsey_scale G ht univ (by simpa using hn)
    have hc := card_le_card hA
    rw [card_fin] at small hc
    refine ⟨P,hP,hp,round_bound (by rwa [hcov]) ?_ (by rwa [hcov])⟩
    rw [packed_card hP hp]
    exact dvd_mul_left ..
  have hd : classicalRamsey t t ≤ n :=
    (Nat.le_mul_of_pos_left _ (by unfold packingFactor; omega : 0 < packingFactor t)).trans hn
  have gap := ramsey_gap ht
  exact le_antisymm (Nat.sInf_le (s := {b | CanLeave t n b}) h)
    (lower ht (by omega) (Nat.sInf_mem (s := {b | CanLeave t n b}) ⟨_, h⟩))

/-- A two-sided comparison at the actual diagonal Ramsey scale. -/
theorem onset_ramsey_scale (ht : 3 ≤ t) :
    classicalRamsey t t ≤ onset t ∧ onset t ≤ packingFactor t * classicalRamsey t t := by
  refine ⟨by simpa using onset_twins (j := 0) ht (by simpa using ramsey_gap ht), ?_⟩
  exact Nat.sInf_le (s := {n | ∀ m ≥ n, f t m = erdos_1015.answer t m})
    (fun _ hn => erdos_1015_ramsey_scale ht hn)

/-- Fully numerical corollary using the elementary Ramsey upper bound. -/
theorem onset_base_four (ht : 3 ≤ t) : onset t ≤ packingFactor t * 4^t := by
  refine (onset_ramsey_scale ht).2.trans (Nat.mul_le_mul_left _ ?_)
  have h := ramsey_le t t
  rwa [← two_mul, pow_mul, show (2 : ℕ)^2 = 4 by decide] at h

end Erdos1015

#print axioms Erdos1015.pack_ramsey_scale
#print axioms Erdos1015.erdos_1015_ramsey_scale
#print axioms Erdos1015.onset_ramsey_scale
#print axioms Erdos1015.onset_base_four

end RamseyScale
