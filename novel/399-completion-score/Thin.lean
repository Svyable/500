module
public import Trifference
public import Retention

@[expose] public section

/-!
First-moment alteration for a test chosen separately in each outcome.
All expressions use integer weights. The keep probability is a / (a+b).
-/
namespace Trifference
open Finset
variable {m : ℕ}

theorem kept_words (S : Finset (Word m)) (a b : ℕ) :
    (a+b)^1 * (∑ R ∈ S.powerset, mass S a b R * R.card) =
      (a+b)^S.card * (a^1 * S.card) := by
  have h := configuration_mass S S (fun x => {x}) 1 a b
    (fun x hx => singleton_subset_iff.mpr hx) (fun _ _ => card_singleton _)
  rw [← h]
  congr 1
  refine sum_congr rfl fun R hR => ?_
  have hfilter : S.filter (fun x => ({x} : Finset _) ⊆ R) = R := by
    ext x
    rw [mem_filter, singleton_subset_iff, and_iff_right_of_imp (fun hx => mem_powerset.mp hR hx)]
  rw [hfilter]

theorem kept_pairs (S : Finset (Word m)) (p : Test m) (a b : ℕ) :
    (a+b)^2 * (∑ R ∈ S.powerset, mass S a b R * (pairs R p).card) =
      (a+b)^S.card * (a^2 * (pairs S p).card) := by
  let supp := fun x : Word m × Word m => ({x.1,x.2} : Finset (Word m))
  have h := configuration_mass S (pairs S p) supp 2 a b
    (by
      intro x hx
      obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp hx).1
      exact insert_subset h₁ (singleton_subset_iff.mpr h₂))
    (fun _ hx => card_pair (mem_filter.mp hx).2.1)
  rw [← h]
  congr 1
  refine sum_congr rfl fun R hR => ?_
  have sub := mem_powerset.mp hR
  have hfilter : (pairs S p).filter (fun x => supp x ⊆ R) = pairs R p := by
    ext x
    simp only [pairs, mem_filter, mem_product, supp, insert_subset_iff, singleton_subset_iff]
    exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨⟨sub h.1.1,sub h.1.2⟩,h.2⟩,h.1⟩⟩
  rw [hfilter]

theorem kept_triples (S : Finset (Word m)) (p : Test m) (a b : ℕ) :
    (a+b)^3 * (∑ R ∈ S.powerset, mass S a b R * (triples R p).card) =
      (a+b)^S.card * (a^3 * (triples S p).card) := by
  let supp := fun x : Word m × Word m × Word m => ({x.1,x.2.1,x.2.2} : Finset (Word m))
  have h := configuration_mass S (triples S p) supp 3 a b
    (by
      intro x hx
      obtain ⟨h₁,h₂₃⟩ := mem_product.mp (mem_filter.mp hx).1
      obtain ⟨h₂,h₃⟩ := mem_product.mp h₂₃
      exact insert_subset h₁ (insert_subset h₂ (singleton_subset_iff.mpr h₃)))
    (fun _ hx => card_triple_eq_three_iff.mpr (mem_filter.mp hx).2.1)
  rw [← h]
  congr 1
  refine sum_congr rfl fun R hR => ?_
  have sub := mem_powerset.mp hR
  have hfilter : (triples S p).filter (fun x => supp x ⊆ R) = triples R p := by
    ext x
    simp only [triples, mem_filter, mem_product, supp, insert_subset_iff, singleton_subset_iff]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,
      fun h => ⟨⟨⟨sub h.1.1,sub h.1.2.1,sub h.1.2.2⟩,h.2⟩,h.1⟩⟩
  rw [hfilter]

private theorem raise_power (d u v x y k : ℕ)
    (h : d^k * u = v * x) : d^(y+k) * u = v * (d^y * x) := by
  rw [pow_add, mul_assoc, h, mul_left_comm]

/-- If every trifferent code has size at most K, the first moments before
thinning satisfy the following inequality for every rational keep probability. -/
theorem thinning_bound (S : Finset (Word m)) (p : Test m) (a b K : ℕ)
    (hd : 0 < a+b)
    (cap : ∀ C : Finset (Codeword m), trifferent C → C.card ≤ K) :
    (a+b)^2 * (a * S.card) ≤
      (a+b)^3 * K + (a+b) * (a^2 * (pairs S p).card) + a^3 * (triples S p).card := by
  let d := a+b
  have hsum :
      (∑ R ∈ S.powerset, mass S a b R * R.card) ≤
      ∑ R ∈ S.powerset, mass S a b R * (K + (pairs R p).card + (triples R p).card) := by
    refine sum_le_sum fun R _ => Nat.mul_le_mul_left _ ?_
    obtain ⟨C,hC,hle⟩ := delete R p
    exact le_trans hle (Nat.add_le_add_right (Nat.add_le_add_right (cap C hC) _) _)
  simp only [Nat.mul_add, sum_add_distrib] at hsum
  rw [← sum_mul, mass_sum] at hsum
  have h := Nat.mul_le_mul_left (d^3) hsum
  have w := raise_power d _ _ _ 2 1 (kept_words S a b)
  have q := raise_power d _ _ _ 1 2 (kept_pairs S p a b)
  have c : d^3 * (d^S.card * K) = d^S.card * (d^3 * K) := mul_left_comm _ _ _
  change d^3 * _ = _ at w q
  rw [w, Nat.mul_add, Nat.mul_add, c, q, kept_triples S p a b, pow_one, pow_one] at h
  rw [← Nat.mul_add, ← Nat.mul_add] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.pow_pos hd)

/-- Exact finite reduction to the three *unthinned* moments. -/
theorem weighted_thinning {Ω : Type} (F : Finset Ω) (weight : Ω → ℕ)
    (S : Ω → Finset (Word m)) (p : Ω → Test m) (a b K : ℕ) (hd : 0 < a+b)
    (surplus : (∑ i ∈ F, weight i * ((a+b)^3 * K +
      (a+b) * (a^2 * (pairs (S i) (p i)).card) + a^3 * (triples (S i) (p i)).card)) <
      ∑ i ∈ F, weight i * ((a+b)^2 * (a * (S i).card))) :
    ∃ C : Finset (Codeword m), trifferent C ∧ K < C.card := by
  by_contra hno
  have cap : ∀ C : Finset (Codeword m), trifferent C → C.card ≤ K :=
    fun C hc => Nat.le_of_not_gt fun gt => hno ⟨C,hc,gt⟩
  exact (not_le.mpr surplus) (sum_le_sum fun i _ =>
    Nat.mul_le_mul_left _ (thinning_bound (S i) (p i) a b K hd cap))
end Trifference
