import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-!
# Capacity matching with heterogeneous resource degrees

Wu and Peng's two-phase Brown–Erdős–Sós construction motivates matching already
closed objects, without recursively merging their matches. The following finite
normalization lemma is independent of their particular clusters or certificate.
In particular, equal left row mass can follow from symmetry even when the right
degrees differ.
-/
open Finset
open scoped BigOperators

namespace NormalizedMatching

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

omit [DecidableEq A] in
/-- A nonnegative fractional allocation of one unit per left object, with at
most one unit per compatible right resource, implies an actual distinct
compatible matching. -/
theorem injective_of_fractional (N : A → Finset B) (w : A → B → ℝ)
    (hn : ∀ a b, 0 ≤ w a b) (hz : ∀ a b, b ∉ N a → w a b = 0)
    (hr : ∀ a, 1 ≤ ∑ b, w a b) (hc : ∀ b, ∑ a, w a b ≤ 1) :
    ∃ f : A → B, Function.Injective f ∧ ∀ a, f a ∈ N a := by
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp
  intro S
  have hrow : (S.card : ℝ) ≤ ∑ a ∈ S, ∑ b, w a b := by
    simpa using (Finset.sum_le_sum (s := S) fun a _ => hr a)
  have hcol (b : B) : (∑ a ∈ S, w a b) ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun a _ _ => hn a b)).trans
      (hc b)
  have hs : (∑ b ∈ S.biUnion N, ∑ a ∈ S, w a b) = ∑ b, ∑ a ∈ S, w a b := by
    apply Finset.sum_subset (subset_univ _)
    intro b _ hb
    apply Finset.sum_eq_zero
    intro a ha
    exact hz a b (fun h => hb (mem_biUnion.mpr ⟨a, ha, h⟩))
  have hsum : (∑ b ∈ S.biUnion N, ∑ a ∈ S, w a b) ≤ ((S.biUnion N).card : ℝ) := by
    simpa using (Finset.sum_le_sum (s := S.biUnion N) fun b _ => hcol b)
  rw [Finset.sum_comm, ← hs] at hrow
  exact_mod_cast hrow.trans hsum

variable (R : A → B → Prop) [DecidableRel R]

/-- Number of left objects compatible with a right resource. -/
def degree (b : B) : ℕ := (univ.filter fun a => R a b).card

/-- Every covered resource contributes precisely one unit of fractional
capacity, shared among its compatible objects. -/
noncomputable def normalizedWeight (a : A) (b : B) : ℝ :=
  if R a b then ((degree R b : ℕ) : ℝ)⁻¹ else 0

omit [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem normalizedWeight_nonneg (a : A) (b : B) :
    0 ≤ normalizedWeight R a b := by
  unfold normalizedWeight
  split <;> positivity

omit [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem column_sum (b : B) (hd : 0 < degree R b) :
    ∑ a, normalizedWeight R a b = 1 := by
  unfold normalizedWeight
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul]
  change (degree R b : ℝ) * (degree R b : ℝ)⁻¹ = 1
  exact mul_inv_cancel₀ (by exact_mod_cast hd.ne')

omit [DecidableEq A] in
/-- Exact normalized capacity budget. Uncovered resources may not be counted;
otherwise all columns contribute one unit, and constant row mass implies Hall
whenever the number of resources is at least the number of objects. -/
theorem matching_of_equal_normalized_rows (hcovered : ∀ b, 0 < degree R b)
    (heq : ∀ a a', (∑ b, normalizedWeight R a b) = ∑ b, normalizedWeight R a' b)
    (hcap : Fintype.card A ≤ Fintype.card B) :
    ∃ f : A → B, Function.Injective f ∧ ∀ a, R a (f a) := by
  have hsum : ∑ a : A, ∑ b : B, normalizedWeight R a b = (Fintype.card B : ℝ) := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ _ : B, (1 : ℝ) := Finset.sum_congr rfl (fun b _ => column_sum R b (hcovered b))
      _ = _ := by simp
  have hrow (a : A) : 1 ≤ ∑ b, normalizedWeight R a b := by
    have h : (Fintype.card A : ℝ) * (∑ b, normalizedWeight R a b) =
        (Fintype.card B : ℝ) := by
      rw [← hsum]
      calc
        _ = ∑ a' : A, ∑ b, normalizedWeight R a b := by simp
        _ = _ := Finset.sum_congr rfl (fun a' _ => heq a a')
    have hpos : 0 < (Fintype.card A : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨a⟩
    have hc : (Fintype.card A : ℝ) ≤ Fintype.card B := by exact_mod_cast hcap
    by_contra! hn
    have hlt := mul_lt_mul_of_pos_left hn hpos
    rw [mul_one, h] at hlt
    exact (not_lt_of_ge hc) hlt
  obtain ⟨f, hi, hf⟩ := injective_of_fractional
    (fun a => univ.filter (R a)) (normalizedWeight R)
    (normalizedWeight_nonneg R)
    (fun a b hb => by
      simp only [mem_filter, mem_univ, true_and] at hb
      simp [normalizedWeight, hb]) hrow
    (fun b => (column_sum R b (hcovered b)).le)
  exact ⟨f, hi, fun a => (mem_filter.mp (hf a)).2⟩

/-- Transitivity on the left is sufficient even though the right degrees can
be different: each compatible symmetry carries predecessor sets bijectively. -/
theorem matching_of_transitive_left (hcovered : ∀ b, 0 < degree R b)
    (htrans : ∀ a a', ∃ e : A ≃ A, ∃ g : B ≃ B,
      e a = a' ∧ ∀ x y, R (e x) (g y) ↔ R x y)
    (hcap : Fintype.card A ≤ Fintype.card B) :
    ∃ f : A → B, Function.Injective f ∧ ∀ a, R a (f a) := by
  apply matching_of_equal_normalized_rows R hcovered _ hcap
  intro a a'
  obtain ⟨e, g, he, hg⟩ := htrans a a'
  have hd (b : B) : degree R (g b) = degree R b := by
    unfold degree
    have hmap : (univ.filter fun x => R x b).map e.toEmbedding =
        univ.filter fun x => R x (g b) := by
      ext x
      simp only [mem_map, mem_filter, mem_univ, true_and, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact (hg y b).mpr hy
      · intro hx
        exact ⟨e.symm x, (hg (e.symm x) b).mp (by simpa using hx), e.apply_symm_apply x⟩
    rw [← hmap, Finset.card_map]
  calc
    _ = ∑ b : B, normalizedWeight R (e a) (g b) := by
      apply Finset.sum_congr rfl
      intro b _
      simp [normalizedWeight, hd, hg]
    _ = ∑ b : B, normalizedWeight R (e a) b := Equiv.sum_comp g _
    _ = _ := by rw [he]

/-- Global capacity is necessary as well as sufficient under the symmetry
and coverage interface. -/
theorem matching_iff_capacity (hcovered : ∀ b, 0 < degree R b)
    (htrans : ∀ a a', ∃ e : A ≃ A, ∃ g : B ≃ B,
      e a = a' ∧ ∀ x y, R (e x) (g y) ↔ R x y) :
    (∃ f : A → B, Function.Injective f ∧ ∀ a, R a (f a)) ↔
      Fintype.card A ≤ Fintype.card B := by
  constructor
  · rintro ⟨f, hi, _⟩
    exact Fintype.card_le_of_injective f hi
  · exact matching_of_transitive_left R hcovered htrans

/-! ## Small controls at the hypothesis boundary -/

def mixed (a : Fin 2) (b : Fin 3) : Prop :=
  b = 0 ∨ b.val = a.val + 1

instance : DecidableRel mixed := fun a b =>
  inferInstanceAs (Decidable (b = 0 ∨ b.val = a.val + 1))

/-- One column has degree two, the other two have degree one. Row transitivity
still certifies a matching, even though the resource side is not regular. -/
theorem mixed_control :
    degree mixed 0 = 2 ∧ degree mixed 1 = 1 ∧ degree mixed 2 = 1 ∧
      ∃ f : Fin 2 → Fin 3, Function.Injective f ∧ ∀ a, mixed a (f a) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  apply matching_of_transitive_left mixed (by decide) _ (by decide)
  intro a a'
  fin_cases a <;> fin_cases a' <;>
    first
    | exact ⟨Equiv.refl _, Equiv.refl _, by decide, by decide⟩
    | exact ⟨Equiv.swap 0 1, Equiv.swap 1 2, by decide, by decide⟩

def bottleneck (a b : Fin 3) : Prop :=
  (a.val < 2 ∧ b = 0) ∨ (a = 2 ∧ b ≠ 0)

instance : DecidableRel bottleneck := fun a b =>
  inferInstanceAs (Decidable ((a.val < 2 ∧ b = 0) ∨ (a = 2 ∧ b ≠ 0)))

/-- Equal totals and every object and resource locally covered are not enough:
the two-object family has only one shared compatible resource. -/
theorem bottleneck_control :
    (∀ a, ∃ b, bottleneck a b) ∧ (∀ b, 0 < degree bottleneck b) ∧
      ¬ ∃ f : Fin 3 → Fin 3, Function.Injective f ∧ ∀ a, bottleneck a (f a) := by
  refine ⟨by decide, by decide, ?_⟩
  rintro ⟨f, hi, hf⟩
  have h0 := hf 0
  have h1 := hf 1
  have he0 : f 0 = 0 := by simpa [bottleneck] using h0
  have he1 : f 1 = 0 := by simpa [bottleneck] using h1
  exact (by decide : (0 : Fin 3) ≠ 1) (hi (he0.trans he1.symm))

section UniformPackets

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

/-- A uniform collection of subsets of the same vertex region. -/
abbrev Pack (V : Type*) [DecidableEq V] (r : ℕ) :=
  {s : Finset V // s.card = r}

/-- The copies of different right-hand strata remain distinguishable through
their tags; each tag describes all subsets of its specified cardinality. -/
abbrev Resource (V : Type*) [DecidableEq V] (k : I → ℕ) :=
  (i : I) × Pack V (k i)

def packPerm (e : V ≃ V) (r : ℕ) : Pack V r ≃ Pack V r where
  toFun s := ⟨s.1.map e.toEmbedding, by simp [s.2]⟩
  invFun s := ⟨s.1.map e.symm.toEmbedding, by simp [s.2]⟩
  left_inv s := by
    apply Subtype.ext
    ext x
    simp
  right_inv s := by
    apply Subtype.ext
    ext x
    simp

theorem exists_packPerm (r : ℕ) (s t : Pack V r) :
    ∃ e : V ≃ V, packPerm e r s = t := by
  classical
  let es : (s.1 : Set V) ≃ (t.1 : Set V) :=
    Finset.equivOfCardEq (s.2.trans t.2.symm)
  have hc : Fintype.card {x : V // x ∈ s.1} = Fintype.card {x : V // x ∈ t.1} := by
    simp [Fintype.card_coe, s.2, t.2]
  let ec : ((↑s.1 : Set V)ᶜ : Set V) ≃ ((↑t.1 : Set V)ᶜ : Set V) :=
    Fintype.equivOfCardEq (Fintype.card_compl_eq_card_compl
      (fun x => x ∈ s.1) (fun x => x ∈ t.1) hc)
  let p := (Equiv.Set.compl es).symm ec
  refine ⟨p.1, ?_⟩
  apply Subtype.ext
  change s.1.map p.1.toEmbedding = t.1
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
    have h := p.2 ⟨y, hy⟩
    change p.1 y ∈ t.1
    rw [h]
    exact (es ⟨y, hy⟩).2
  · simp [s.2, t.2]

def resourcePerm (e : V ≃ V) (k : I → ℕ) : Resource V k ≃ Resource V k :=
  Equiv.sigmaCongrRight fun i => packPerm e (k i)

def compatible (r : ℕ) (k : I → ℕ) (s : Pack V r) (t : Resource V k) : Prop :=
  Disjoint s.1 t.2.1

instance (r : ℕ) (k : I → ℕ) : DecidableRel (compatible (V := V) r k) :=
  fun s t => inferInstanceAs (Decidable (Disjoint s.1 t.2.1))

/-- The cardinal capacities of disjoint-subset packet strata suffice. This
covers any collection of tagged uniform right layers, provided each packet
leaves enough free vertices for a left packet. No assumption of equal right
degrees or chosen witnesses is required. -/
theorem uniform_disjoint_matching_iff (r : ℕ) (k : I → ℕ)
    (hfit : ∀ i, r + k i ≤ Fintype.card V) :
    (∃ f : Pack V r → Resource V k, Function.Injective f ∧
      ∀ s, compatible r k s (f s)) ↔
      Nat.choose (Fintype.card V) r ≤ ∑ i, Nat.choose (Fintype.card V) (k i) := by
  classical
  have hleft : Fintype.card (Pack V r) = Nat.choose (Fintype.card V) r := by
    simp [Pack]
  rw [← hleft]
  have hcard : Fintype.card (Resource V k) =
      ∑ i, Nat.choose (Fintype.card V) (k i) := by
    simp [Resource, Pack]
  rw [← hcard]
  apply matching_iff_capacity (compatible r k)
  · intro b
    have hle : r ≤ b.2.1ᶜ.card := by
      rw [Finset.card_compl, b.2.2]
      have := hfit b.1
      omega
    obtain ⟨s, hs, hsize⟩ := Finset.exists_subset_card_eq hle
    apply Finset.card_pos.mpr
    refine ⟨⟨s, hsize⟩, ?_⟩
    apply Finset.mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    exact Finset.disjoint_left.mpr (fun x hx hy => (mem_compl.mp (hs hx)) hy)
  · intro a a'
    obtain ⟨e, he⟩ := exists_packPerm r a a'
    refine ⟨packPerm e r, resourcePerm e k, he, ?_⟩
    intro s t
    change Disjoint (s.1.map e.toEmbedding) (t.2.1.map e.toEmbedding) ↔ Disjoint s.1 t.2.1
    rw [Finset.disjoint_left, Finset.disjoint_left]
    constructor
    · intro h x hs ht
      exact h (mem_map.mpr ⟨x, hs, rfl⟩) (mem_map.mpr ⟨x, ht, rfl⟩)
    · intro h x hs ht
      obtain ⟨y, hy, rfl⟩ := mem_map.mp hs
      obtain ⟨z, hz, heq⟩ := mem_map.mp ht
      exact h hy ((e.injective heq) ▸ hz)

end UniformPackets

/-! ## Two-omission clique packet specialization

The omitted-point tags are actual nonempty subsets of two points, the centre
tags actual nonempty subsets of three points; their disjoint union is outside
the free vertex region. The size constraint cuts away impossible holes.
-/

abbrev CliqueTag (r : ℕ) :=
  {pc : Finset (Fin 2) × Finset (Fin 3) //
    pc.1.Nonempty ∧ pc.2.Nonempty ∧ pc.1.card + pc.2.card ≤ r}

def cliqueTail (r : ℕ) (i : CliqueTag r) : ℕ :=
  r - (i.1.1.card + i.1.2.card)

theorem clique_packet_matching_iff (r : ℕ) (hr : 3 ≤ r) :
    (∃ f : Pack (Fin (4*r-4)) r → Resource (Fin (4*r-4)) (cliqueTail r),
      Function.Injective f ∧ ∀ s, compatible r (cliqueTail r) s (f s)) ↔
    Nat.choose (4*r-4) r ≤ ∑ i : CliqueTag r, Nat.choose (4*r-4) (cliqueTail r i) := by
  have hfit (i : CliqueTag r) : r + cliqueTail r i ≤ Fintype.card (Fin (4*r-4)) := by
    simp [cliqueTail]
    omega
  simpa using uniform_disjoint_matching_iff (V := Fin (4*r-4)) r (cliqueTail r) hfit

/-- The rank-eight normalized clique has over three million escaping packets.
Its distinct compatible matching exists by the symmetry theorem, not by
 enumerating or storing those assignments. -/
theorem rank_eight_packet_matching :
    Nat.choose 28 8 = 3108105 ∧
    (∑ i : CliqueTag 8, Nat.choose 28 (cliqueTail 8 i)) = 3250611 ∧
    ∃ f : Pack (Fin 28) 8 → Resource (Fin 28) (cliqueTail 8),
      Function.Injective f ∧ ∀ s, compatible 8 (cliqueTail 8) s (f s) := by
  refine ⟨by decide, by decide +kernel, ?_⟩
  exact (clique_packet_matching_iff 8 (by decide)).mpr (by decide +kernel)



end NormalizedMatching

#print axioms NormalizedMatching.injective_of_fractional
#print axioms NormalizedMatching.column_sum
#print axioms NormalizedMatching.matching_of_equal_normalized_rows
#print axioms NormalizedMatching.matching_of_transitive_left
#print axioms NormalizedMatching.matching_iff_capacity
#print axioms NormalizedMatching.mixed_control
#print axioms NormalizedMatching.bottleneck_control

#print axioms NormalizedMatching.exists_packPerm
#print axioms NormalizedMatching.uniform_disjoint_matching_iff

#print axioms NormalizedMatching.clique_packet_matching_iff
#print axioms NormalizedMatching.rank_eight_packet_matching
