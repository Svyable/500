import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Exact occupied-cluster probabilities on a finite graph

A finite simple graph `G` on `M = card V` cells.  An occupied set `O` determines the
*occupied clusters*: the vertex sets of connected components of the subgraph induced on `O`.
Here a cluster is encoded directly as a finset `S` that is `G`-connected, contained in `O`, and
whose outer vertex boundary `∂S` is disjoint from `O` (`IsCluster`).

Two random models are treated.

* **n uniform points.**  `ω : Fin n → V`, all `M ^ n` maps equally likely, `O = range ω`.
  By inclusion–exclusion over the cells of `S` that stay empty,
  `#{ω | S is a cluster} = ∑_{j ≤ |S|} (-1)^j C(|S|,j) (M - |∂S| - j)^n`
  (`card_isCluster_points`), so the expected number of clusters is the sum of these terms over
  connected `S` (`sum_numClusters_points`).
* **Bernoulli site model.**  Each cell is occupied independently with probability `p`.
  Then `P(S is a cluster) = p^|S| (1-p)^|∂S|` (`prob_isCluster_bernoulli`), and the expected
  number of clusters with more than `K` cells is at most `M p / (K+1)`
  (`expect_numBigClusters_le`), giving a two-sided truncation of the expected cluster count
  by the clusters of size `≤ K` (`truncation_bernoulli`).  The analogous tail bound `n/(K+1)`
  holds in the `n`-point model (`truncation_points`).

Classical ingredients: inclusion–exclusion (the sieve over empty cells), and the site-percolation
cluster expansion `E κ = ∑_{S connected} P(S is a cluster)` with the size-truncation argument
that disjoint clusters of size `> K` occupy at least `K+1` cells each.
-/

open Finset

namespace RandomCellComponents

open scoped Classical

noncomputable section

variable {V : Type*} [Fintype V]

/-- Outer vertex boundary of `S`: cells outside `S` adjacent to some cell of `S`. -/
def boundary (G : SimpleGraph V) (S : Finset V) : Finset V :=
  univ.filter fun w => w ∉ S ∧ ∃ v ∈ S, G.Adj v w

lemma disjoint_boundary (G : SimpleGraph V) (S : Finset V) : Disjoint S (boundary G S) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  simp only [boundary, mem_filter, mem_univ, true_and] at hb
  exact hb.1 ha

/-- `S` is an occupied cluster of the occupied set `O`. -/
def IsCluster (G : SimpleGraph V) (O S : Finset V) : Prop :=
  (G.induce (S : Set V)).Connected ∧ S ⊆ O ∧ Disjoint (boundary G S) O

/-- Number of occupied clusters of `O`. -/
def numClusters (G : SimpleGraph V) (O : Finset V) : ℕ :=
  (univ.filter fun S : Finset V => IsCluster G O S).card

/-- Number of occupied clusters of `O` with more than `K` cells. -/
def numBigClusters (G : SimpleGraph V) (K : ℕ) (O : Finset V) : ℕ :=
  (univ.filter fun S : Finset V => IsCluster G O S ∧ K < S.card).card

/-! ### Clusters are disjoint -/

/-- Walking inside `S` through occupied cells never leaves a set `T` whose boundary is empty. -/
lemma walk_mem {G : SimpleGraph V} {O S T : Finset V} (hSO : S ⊆ O)
    (hT : Disjoint (boundary G T) O) :
    ∀ {x y : (S : Set V)}, (G.induce (S : Set V)).Walk x y → (x : V) ∈ T → (y : V) ∈ T
  | _, _, .nil, h => h
  | x, _, .cons (v := z) hadj p, h => by
      apply walk_mem hSO hT p
      by_contra hz
      have hzO : (z : V) ∈ O := hSO (Finset.mem_coe.mp z.2)
      have hzB : (z : V) ∈ boundary G T := by
        simp only [boundary, mem_filter, mem_univ, true_and]
        exact ⟨hz, x, h, by simpa using hadj⟩
      exact Finset.disjoint_left.mp hT hzB hzO

lemma IsCluster.subset_of_mem {G : SimpleGraph V} {O S T : Finset V}
    (hS : IsCluster G O S) (hT : IsCluster G O T) {v : V} (hvS : v ∈ S) (hvT : v ∈ T) :
    S ⊆ T := by
  intro u hu
  obtain ⟨p⟩ := hS.1.preconnected ⟨v, by simpa using hvS⟩ ⟨u, by simpa using hu⟩
  exact walk_mem hS.2.1 hT.2.2 p hvT

lemma IsCluster.eq_of_mem {G : SimpleGraph V} {O S T : Finset V}
    (hS : IsCluster G O S) (hT : IsCluster G O T) {v : V} (hvS : v ∈ S) (hvT : v ∈ T) :
    S = T :=
  Finset.Subset.antisymm (hS.subset_of_mem hT hvS hvT) (hT.subset_of_mem hS hvT hvS)

lemma IsCluster.nonempty {G : SimpleGraph V} {O S : Finset V} (hS : IsCluster G O S) :
    S.Nonempty := by
  obtain ⟨⟨v, hv⟩⟩ := hS.1.nonempty
  exact ⟨v, by simpa using hv⟩

/-- Disjoint clusters with more than `K` cells each: `(K+1) · #big ≤ |O|`. -/
theorem succ_mul_numBigClusters_le (G : SimpleGraph V) (K : ℕ) (O : Finset V) :
    (K + 1) * numBigClusters G K O ≤ O.card := by
  set F := univ.filter fun S : Finset V => IsCluster G O S ∧ K < S.card
  have hdisj : (F : Set (Finset V)).PairwiseDisjoint id := by
    intro S hS T hT hne
    simp only [F, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hS hT
    rw [Function.onFun, id, id, Finset.disjoint_left]
    intro v hvS hvT
    exact hne (hS.1.eq_of_mem hT.1 hvS hvT)
  have hsub : F.biUnion id ⊆ O := by
    intro v hv
    simp only [mem_biUnion, id, F, mem_filter, mem_univ, true_and] at hv
    obtain ⟨S, ⟨hS, _⟩, hvS⟩ := hv
    exact hS.2.1 hvS
  calc (K + 1) * numBigClusters G K O = ∑ _S ∈ F, (K + 1) := by
        simp [numBigClusters, F, mul_comm]
    _ ≤ ∑ S ∈ F, S.card := by
        apply Finset.sum_le_sum
        intro S hS
        simp only [F, mem_filter, mem_univ, true_and] at hS
        exact hS.2
    _ = (F.biUnion id).card := (Finset.card_biUnion hdisj).symm
    _ ≤ O.card := Finset.card_le_card hsub

/-- Every cluster counted as big is a cluster: `numClusters = (small clusters) + numBig`. -/
lemma numClusters_eq (G : SimpleGraph V) (K : ℕ) (O : Finset V) :
    numClusters G O = (univ.filter fun S : Finset V => IsCluster G O S ∧ S.card ≤ K).card
      + numBigClusters G K O := by
  rw [numClusters, numBigClusters, ← Finset.card_union_of_disjoint]
  · congr 1
    ext S
    simp only [mem_filter, mem_univ, true_and, mem_union]
    constructor
    · intro h
      rcases le_or_gt S.card K with hk | hk
      · exact Or.inl ⟨h, hk⟩
      · exact Or.inr ⟨h, hk⟩
    · rintro (h | h) <;> exact h.1
  · rw [Finset.disjoint_left]
    intro S h1 h2
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    omega

/-! ### Inclusion–exclusion for `n` uniform points -/

section Points

variable (n : ℕ)

/-- Occupied set of a configuration of `n` points. -/
def occ (ω : Fin n → V) : Finset V := univ.image ω

lemma disjoint_occ_iff (C : Finset V) (ω : Fin n → V) :
    Disjoint C (occ n ω) ↔ ∀ i, ω i ∈ Cᶜ := by
  simp only [occ, Finset.disjoint_left, mem_image, mem_univ, true_and, mem_compl]
  constructor
  · intro h i hi
    exact h hi ⟨i, rfl⟩
  · rintro h a ha ⟨i, rfl⟩
    exact h i ha

/-- Configurations avoiding `C`: `(M - |C|)^n` of them. -/
lemma card_avoid (C : Finset V) :
    (univ.filter fun ω : Fin n → V => Disjoint C (occ n ω)).card
      = (Fintype.card V - C.card) ^ n := by
  have : (univ.filter fun ω : Fin n → V => Disjoint C (occ n ω))
      = Fintype.piFinset fun _ => Cᶜ := by
    ext ω
    simp [disjoint_occ_iff, Fintype.mem_piFinset]
  rw [this, Fintype.card_piFinset_const, card_compl]

omit [Fintype V] in
/-- Pointwise sieve: `[S ⊆ O] = ∑_{T ⊆ S} (-1)^|T| [T ∩ O = ∅]`. -/
lemma indicator_subset_eq (S O : Finset V) :
    (if S ⊆ O then (1 : ℤ) else 0)
      = ∑ T ∈ S.powerset, (-1) ^ T.card * (if Disjoint T O then (1 : ℤ) else 0) := by
  have h1 : (if S ⊆ O then (1 : ℤ) else 0) = ∏ a ∈ S, (if a ∈ O then (1 : ℤ) else 0) := by
    rw [Finset.prod_boole]
    rfl
  have h2 : ∀ a, (if a ∈ O then (1 : ℤ) else 0)
      = (-(if a ∉ O then (1 : ℤ) else 0)) + 1 := by
    intro a
    by_cases h : a ∈ O <;> simp [h]
  rw [h1, Finset.prod_congr rfl (fun a _ => h2 a), Finset.prod_add]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.prod_const_one, mul_one, Finset.prod_neg, Finset.prod_boole]
  congr 2
  simp [Finset.disjoint_left]

/-- **Exact cover/avoid count.**  For disjoint `S` and `B`, the number of configurations of
`n` points that occupy every cell of `S` and no cell of `B` is
`∑_{j ≤ |S|} (-1)^j C(|S|,j) (M - |B| - j)^n`. -/
theorem card_cover_avoid (S B : Finset V) (hSB : Disjoint S B) :
    ((univ.filter fun ω : Fin n → V => S ⊆ occ n ω ∧ Disjoint B (occ n ω)).card : ℤ)
      = ∑ j ∈ range (S.card + 1),
          (-1) ^ j * (S.card.choose j : ℤ) * ((Fintype.card V : ℤ) - B.card - j) ^ n := by
  rw [Finset.card_filter, Nat.cast_sum]
  have hpt : ∀ ω : Fin n → V,
      (((if S ⊆ occ n ω ∧ Disjoint B (occ n ω) then 1 else 0 : ℕ)) : ℤ)
        = ∑ T ∈ S.powerset,
            (-1) ^ T.card * (if Disjoint (B ∪ T) (occ n ω) then (1 : ℤ) else 0) := by
    intro ω
    by_cases hB : Disjoint B (occ n ω)
    · have : (((if S ⊆ occ n ω ∧ Disjoint B (occ n ω) then 1 else 0 : ℕ)) : ℤ)
          = if S ⊆ occ n ω then (1 : ℤ) else 0 := by
        by_cases hS : S ⊆ occ n ω <;> simp [hS, hB]
      rw [this, indicator_subset_eq]
      refine Finset.sum_congr rfl fun T _ => ?_
      simp [hB]
    · simp [hB]
  simp_rw [hpt]
  rw [Finset.sum_comm]
  have hT : ∀ T ∈ S.powerset,
      ∑ ω : Fin n → V, (-1) ^ T.card * (if Disjoint (B ∪ T) (occ n ω) then (1 : ℤ) else 0)
        = (-1) ^ T.card * ((Fintype.card V : ℤ) - B.card - T.card) ^ n := by
    intro T hTS
    rw [← Finset.mul_sum, Finset.sum_boole]
    congr 1
    have hdis : Disjoint B T :=
      (Finset.disjoint_of_subset_left (mem_powerset.mp hTS) hSB).symm
    have hcard : (B ∪ T).card = B.card + T.card := Finset.card_union_of_disjoint hdis
    have hle : B.card + T.card ≤ Fintype.card V := hcard ▸ Finset.card_le_univ _
    rw [card_avoid, hcard, Nat.cast_pow, Nat.cast_sub hle]
    push_cast
    ring
  rw [Finset.sum_congr rfl hT]
  rw [Finset.sum_powerset_apply_card
    (fun t => (-1 : ℤ) ^ t * ((Fintype.card V : ℤ) - B.card - t) ^ n)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [nsmul_eq_mul]
  ring

/-- **Exact cluster count, `n` uniform points.**  For a connected cell set `S` with outer
boundary of size `b`, the number of configurations of `n` points for which `S` is exactly an
occupied cluster is `∑_{j ≤ |S|} (-1)^j C(|S|,j) (M - b - j)^n`. -/
theorem card_isCluster_points (G : SimpleGraph V) (S : Finset V)
    (hS : (G.induce (S : Set V)).Connected) :
    ((univ.filter fun ω : Fin n → V => IsCluster G (occ n ω) S).card : ℤ)
      = ∑ j ∈ range (S.card + 1), (-1) ^ j * (S.card.choose j : ℤ)
          * ((Fintype.card V : ℤ) - (boundary G S).card - j) ^ n := by
  rw [← card_cover_avoid n S (boundary G S) (disjoint_boundary G S)]
  congr 3
  ext ω
  simp [IsCluster, hS]

/-- The same statement as a probability under the uniform law on `(Fin n → V)`:
`P(S is a cluster) = ∑_{j ≤ |S|} (-1)^j C(|S|,j) ((M - b - j)/M)^n`. -/
theorem prob_isCluster_points {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (G : SimpleGraph V)
    (S : Finset V) (hS : (G.induce (S : Set V)).Connected) :
    ((univ.filter fun ω : Fin n → V => IsCluster G (occ n ω) S).card : 𝕜)
        / (Fintype.card V : 𝕜) ^ n
      = ∑ j ∈ range (S.card + 1), (-1) ^ j * (S.card.choose j : 𝕜)
          * (((Fintype.card V : 𝕜) - (boundary G S).card - j) / Fintype.card V) ^ n := by
  have h := congrArg (Int.cast : ℤ → 𝕜) (card_isCluster_points n G S hS)
  push_cast at h
  rw [h, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [div_pow]
  ring

/-- **Cluster expansion, `n` uniform points.**  The total number of clusters over all `M^n`
configurations equals the sum over connected cell sets of the exact count above. -/
theorem sum_numClusters_points (G : SimpleGraph V) :
    ((∑ ω : Fin n → V, numClusters G (occ n ω) : ℕ) : ℤ)
      = ∑ S ∈ univ.filter (fun S : Finset V => (G.induce (S : Set V)).Connected),
          ∑ j ∈ range (S.card + 1), (-1) ^ j * (S.card.choose j : ℤ)
            * ((Fintype.card V : ℤ) - (boundary G S).card - j) ^ n := by
  have : (∑ ω : Fin n → V, numClusters G (occ n ω))
      = ∑ S ∈ univ.filter (fun S : Finset V => (G.induce (S : Set V)).Connected),
          (univ.filter fun ω : Fin n → V => IsCluster G (occ n ω) S).card := by
    simp only [numClusters, Finset.card_filter]
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hS : (G.induce (S : Set V)).Connected
    · simp [hS]
    · simp [hS, IsCluster]
  rw [this, Nat.cast_sum]
  exact Finset.sum_congr rfl fun S hS =>
    card_isCluster_points n G S (by simpa using hS)

/-- **Truncation, `n` uniform points.**  Summed over all `M^n` configurations, the clusters with
more than `K` cells number at most `n M^n / (K+1)`; i.e. `E[#clusters of size > K] ≤ n/(K+1)`. -/
theorem truncation_points (G : SimpleGraph V) (K : ℕ) :
    (K + 1) * ∑ ω : Fin n → V, numBigClusters G K (occ n ω) ≤ n * Fintype.card V ^ n := by
  rw [Finset.mul_sum]
  calc ∑ ω : Fin n → V, (K + 1) * numBigClusters G K (occ n ω)
      ≤ ∑ _ω : Fin n → V, n := by
        apply Finset.sum_le_sum
        intro ω _
        refine (succ_mul_numBigClusters_le G K _).trans ?_
        exact (Finset.card_image_le).trans (by simp)
    _ = n * Fintype.card V ^ n := by simp [mul_comm]

end Points

/-! ### Bernoulli site model -/

section Bernoulli

variable {𝕜 : Type*} [Field 𝕜]

/-- Probability of the occupied set `O` when each of the `M` cells is occupied independently
with probability `p`. -/
def weight (p : 𝕜) (O : Finset V) : 𝕜 := p ^ O.card * (1 - p) ^ (Fintype.card V - O.card)

lemma weight_nonneg [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] {p : 𝕜} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (O : Finset V) : 0 ≤ weight p O := by
  unfold weight
  have : 0 ≤ 1 - p := by linarith
  positivity

lemma sum_weight (p : 𝕜) : ∑ O : Finset V, weight p O = 1 := by
  unfold weight
  rw [Fintype.sum_pow_mul_eq_add_pow]
  simp

/-- **Cylinder probability.**  For disjoint `S` and `B`, `P(S ⊆ O, B ∩ O = ∅) = p^|S| (1-p)^|B|`. -/
theorem prob_cylinder (p : 𝕜) (S B : Finset V) (hSB : Disjoint S B) :
    ∑ O ∈ univ.filter (fun O : Finset V => S ⊆ O ∧ Disjoint B O), weight p O
      = p ^ S.card * (1 - p) ^ B.card := by
  set U := (S ∪ B)ᶜ
  have hU : U.card = Fintype.card V - S.card - B.card := by
    rw [card_compl, Finset.card_union_of_disjoint hSB, Nat.sub_sub]
  have hle : S.card + B.card ≤ Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hSB]; exact Finset.card_le_univ _
  have key : ∑ O ∈ univ.filter (fun O : Finset V => S ⊆ O ∧ Disjoint B O), weight p O
      = ∑ R ∈ U.powerset, weight p (S ∪ R) := by
    refine Finset.sum_bij' (fun O _ => O \ S) (fun R _ => S ∪ R) ?_ ?_ ?_ ?_ ?_
    · intro O hO
      simp only [mem_filter, mem_univ, true_and] at hO
      simp only [mem_powerset, U]
      intro x hx
      simp only [mem_sdiff] at hx
      simp only [mem_compl, mem_union, not_or]
      exact ⟨hx.2, fun hb => Finset.disjoint_left.mp hO.2 hb hx.1⟩
    · intro R hR
      simp only [mem_powerset, U] at hR
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨Finset.subset_union_left, ?_⟩
      rw [Finset.disjoint_union_right]
      refine ⟨hSB.symm, ?_⟩
      rw [Finset.disjoint_left]
      intro x hxB hxR
      have := hR hxR
      simp [hxB] at this
    · intro O hO
      simp only [mem_filter, mem_univ, true_and] at hO
      exact Finset.union_sdiff_of_subset hO.1
    · intro R hR
      simp only [mem_powerset, U] at hR
      ext x
      simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨hx | hx, hxS⟩
        · exact absurd hx hxS
        · exact hx
      · intro hx
        refine ⟨Or.inr hx, fun hxS => ?_⟩
        have := hR hx
        simp [hxS] at this
    · intro O hO
      simp only [mem_filter, mem_univ, true_and] at hO
      rw [Finset.union_sdiff_of_subset hO.1]
  rw [key]
  have hterm : ∀ R ∈ U.powerset, weight p (S ∪ R)
      = p ^ S.card * (1 - p) ^ B.card * (p ^ R.card * (1 - p) ^ (U.card - R.card)) := by
    intro R hR
    have hRU := mem_powerset.mp hR
    have hdis : Disjoint S R := by
      rw [Finset.disjoint_left]
      intro x hxS hxR
      have := hRU hxR
      simp [U, hxS] at this
    have hRc : R.card ≤ U.card := Finset.card_le_card hRU
    unfold weight
    rw [Finset.card_union_of_disjoint hdis]
    have hexp : Fintype.card V - (S.card + R.card) = B.card + (U.card - R.card) := by
      rw [hU] at hRc ⊢; omega
    rw [hexp, pow_add, pow_add]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_pow_mul_eq_add_pow]
  simp

/-- **Bernoulli cluster probability.**  For connected `S`,
`P(S is a cluster) = p^|S| (1-p)^|∂S|`. -/
theorem prob_isCluster_bernoulli (G : SimpleGraph V) (p : 𝕜) (S : Finset V)
    (hS : (G.induce (S : Set V)).Connected) :
    ∑ O ∈ univ.filter (fun O : Finset V => IsCluster G O S), weight p O
      = p ^ S.card * (1 - p) ^ (boundary G S).card := by
  rw [← prob_cylinder p S (boundary G S) (disjoint_boundary G S)]
  congr 1
  ext O
  simp [IsCluster, hS]

/-- Expected number of occupied cells is `M p`. -/
theorem expect_card (p : 𝕜) :
    ∑ O : Finset V, (O.card : 𝕜) * weight p O = Fintype.card V * p := by
  have h : ∀ O : Finset V, (O.card : 𝕜) * weight p O
      = ∑ v : V, if v ∈ O then weight p O else 0 := by
    intro O
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  simp_rw [h]
  rw [Finset.sum_comm]
  have hv : ∀ v : V, ∑ O : Finset V, (if v ∈ O then weight p O else 0) = p := by
    intro v
    rw [← Finset.sum_filter]
    have := prob_cylinder p {v} ∅ (Finset.disjoint_empty_right _)
    simp only [card_singleton, pow_one, card_empty, pow_zero, mul_one] at this
    refine Eq.trans ?_ this
    congr 1
    ext O
    simp
  simp [hv]

/-- Expected number of clusters (cluster expansion): `E κ = ∑_{S connected} p^|S| (1-p)^|∂S|`. -/
theorem expect_numClusters (G : SimpleGraph V) (p : 𝕜) :
    ∑ O : Finset V, (numClusters G O : 𝕜) * weight p O
      = ∑ S ∈ univ.filter (fun S : Finset V => (G.induce (S : Set V)).Connected),
          p ^ S.card * (1 - p) ^ (boundary G S).card := by
  have h : ∀ O : Finset V, (numClusters G O : 𝕜) * weight p O
      = ∑ S ∈ univ.filter (fun S : Finset V => (G.induce (S : Set V)).Connected),
          if IsCluster G O S then weight p O else 0 := by
    intro O
    rw [numClusters, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul, Finset.sum_filter,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hS : IsCluster G O S
    · simp [hS, hS.1]
    · simp only [hS, ite_false]
      split_ifs <;> simp
  simp_rw [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [← Finset.sum_filter]
  exact prob_isCluster_bernoulli G p S (by simpa using hS)

/-- **Size-`K` tail bound.**  `E[#clusters with more than K cells] ≤ M p / (K+1)`. -/
theorem expect_numBigClusters_le [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] (G : SimpleGraph V)
    {p : 𝕜} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    ∑ O : Finset V, (numBigClusters G k O : 𝕜) * weight p O
      ≤ Fintype.card V * p / (k + 1) := by
  rw [le_div_iff₀ (by positivity), ← expect_card p, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro O _
  have h := succ_mul_numBigClusters_le G k O
  have h' : ((numBigClusters G k O : 𝕜)) * (k + 1) ≤ O.card := by
    have : ((k + 1) * numBigClusters G k O : ℕ) ≤ O.card := h
    exact_mod_cast (by rw [mul_comm] at this; exact this)
  calc (numBigClusters G k O : 𝕜) * weight p O * (k + 1)
      = ((numBigClusters G k O : 𝕜) * (k + 1)) * weight p O := by ring
    _ ≤ O.card * weight p O :=
        mul_le_mul_of_nonneg_right h' (weight_nonneg hp0 hp1 O)

/-- **Two-sided truncation of the cluster expansion.**  Enumerating only connected cell sets
with at most `K` cells undercounts the expected number of clusters by at most `M p / (K+1)`:
`0 ≤ E κ - ∑_{S connected, |S| ≤ K} p^|S| (1-p)^|∂S| ≤ M p / (K+1)`. -/
theorem truncation_bernoulli [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] (G : SimpleGraph V)
    {p : 𝕜} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    0 ≤ (∑ O : Finset V, (numClusters G O : 𝕜) * weight p O)
        - ∑ S ∈ univ.filter (fun S : Finset V =>
            (G.induce (S : Set V)).Connected ∧ S.card ≤ k),
            p ^ S.card * (1 - p) ^ (boundary G S).card
    ∧ (∑ O : Finset V, (numClusters G O : 𝕜) * weight p O)
        - ∑ S ∈ univ.filter (fun S : Finset V =>
            (G.induce (S : Set V)).Connected ∧ S.card ≤ k),
            p ^ S.card * (1 - p) ^ (boundary G S).card
      ≤ Fintype.card V * p / (k + 1) := by
  have hsmall : ∑ S ∈ univ.filter (fun S : Finset V =>
        (G.induce (S : Set V)).Connected ∧ S.card ≤ k),
        p ^ S.card * (1 - p) ^ (boundary G S).card
      = ∑ O : Finset V,
          ((univ.filter fun S : Finset V => IsCluster G O S ∧ S.card ≤ k).card : 𝕜)
            * weight p O := by
    have h : ∀ O : Finset V,
        ((univ.filter fun S : Finset V => IsCluster G O S ∧ S.card ≤ k).card : 𝕜) * weight p O
        = ∑ S ∈ univ.filter (fun S : Finset V =>
            (G.induce (S : Set V)).Connected ∧ S.card ≤ k),
            if IsCluster G O S then weight p O else 0 := by
      intro O
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul, Finset.sum_filter,
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hS : IsCluster G O S
      · simp [hS, hS.1]
      · simp only [hS, false_and, ite_false]
        split_ifs <;> simp
    simp_rw [h]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [← Finset.sum_filter]
    simp only [mem_filter, mem_univ, true_and] at hS
    exact (prob_isCluster_bernoulli G p S hS.1).symm
  have hsplit : (∑ O : Finset V, (numClusters G O : 𝕜) * weight p O)
      - ∑ S ∈ univ.filter (fun S : Finset V =>
          (G.induce (S : Set V)).Connected ∧ S.card ≤ k),
          p ^ S.card * (1 - p) ^ (boundary G S).card
      = ∑ O : Finset V, (numBigClusters G k O : 𝕜) * weight p O := by
    rw [hsmall, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun O _ => ?_
    rw [numClusters_eq G k O]
    push_cast
    ring
  rw [hsplit]
  refine ⟨Finset.sum_nonneg fun O _ => ?_, expect_numBigClusters_le G hp0 hp1 k⟩
  exact mul_nonneg (Nat.cast_nonneg _) (weight_nonneg hp0 hp1 O)

end Bernoulli

end

end RandomCellComponents
