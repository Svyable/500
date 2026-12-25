/-
Copyright 2026 Sven Hardy Benson; AI-assisted.
SPDX-License-Identifier: Apache-2.0
Extracted from Svyable/500@09680b6cebe115952fc173a1ac83c20d59269446.
-/
module
public import Gadget
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Data.Nat.Nth

@[expose] public section

/-!
# Erdős #539 — from integer vectors to integer sets

Assign a distinct prime to each coordinate.  A vector `x` (shifted into
the nonnegative orthant) maps to `∏ pᵢ ^ (xᵢ + S)`, and the cofactor
`a / gcd (a, b)` is exactly the image of the positive difference
`(x - y)⁺`.  Hence a gadget with `m` points and `q` positive differences
gives a set of `m` positive integers with at most `q` cofactors.
-/

open Finset

namespace Erdos539Upper

/-- Cofactor set `Q(A) = {a / gcd (a, b) : a, b ∈ A}`, with the literal
natural-number division of Formal Conjectures (zero allowed). -/
def cofactors (A : Finset ℕ) : Finset ℕ :=
  (A ×ˢ A).image fun p => p.1 / Nat.gcd p.1 p.2

/-- `m` is a cofactor lower bound for `n` (Formal Conjectures definition,
reproduced verbatim in content). -/
def IsCofactorLowerBound (n m : ℕ) : Prop :=
  ∀ A : Finset ℕ, A.card = n → m ≤ (cofactors A).card

/-- The cofactor threshold `h(n)` (Formal Conjectures definition). -/
noncomputable def cofactorThreshold (n : ℕ) : ℕ :=
  sSup {m | IsCofactorLowerBound n m}

/-- Any concrete `n`-element set bounds the threshold from above. -/
theorem cofactorThreshold_le {n : ℕ} {A : Finset ℕ} (hA : A.card = n) :
    cofactorThreshold n ≤ (cofactors A).card := by
  apply csSup_le
  · exact ⟨0, fun B _ => Nat.zero_le _⟩
  · intro m hm
    exact hm A hA

theorem cofactors_mono {A B : Finset ℕ} (h : A ⊆ B) :
    cofactors A ⊆ cofactors B := by
  intro q hq
  simp only [cofactors, Finset.mem_image, Finset.mem_product] at hq ⊢
  obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩ := hq
  exact ⟨⟨a, b⟩, ⟨h ha, h hb⟩, rfl⟩

/-- Distinct primes for the coordinates of a finite index type. -/
theorem exists_prime_assignment {ι : Type} [Fintype ι] :
    ∃ p : ι → ℕ, (∀ i, Nat.Prime (p i)) ∧ Function.Injective p := by
  classical
  refine ⟨fun i => Nat.nth Nat.Prime (Fintype.equivFin ι i).val, fun i => ?_, ?_⟩
  · exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  · intro i j h
    have h1 : (Fintype.equivFin ι i).val = (Fintype.equivFin ι j).val :=
      Nat.nth_injective Nat.infinite_setOfPred_prime h
    have h2 : Fintype.equivFin ι i = Fintype.equivFin ι j := Fin.ext h1
    exact (Fintype.equivFin ι).injective h2

/-- Exponent vector of `ψ p u` as a finitely supported function. -/
noncomputable def expVec {ι : Type} [Fintype ι] (p : ι → ℕ) (u : ι → ℕ) : ℕ →₀ ℕ :=
  ∑ i, Finsupp.single (p i) (u i)

/-- The number with prime exponents `u` at the assigned primes. -/
noncomputable def psi {ι : Type} [Fintype ι] (p : ι → ℕ) (u : ι → ℕ) : ℕ :=
  (expVec p u).prod (· ^ ·)

theorem expVec_apply_at {ι : Type} [Fintype ι] {p : ι → ℕ} (hp : Function.Injective p)
    (u : ι → ℕ) (j : ι) : expVec p u (p j) = u j := by
  classical
  rw [expVec, Finset.sum_apply']
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    rw [Finsupp.single_apply, ite_eq_right]
    exact fun h => hij (hp h)
  · simp

theorem expVec_apply_of_not_mem {ι : Type} [Fintype ι] {p : ι → ℕ} (u : ι → ℕ)
    {q : ℕ} (hq : q ∉ Set.range p) : expVec p u q = 0 := by
  classical
  rw [expVec, Finset.sum_apply']
  apply Finset.sum_eq_zero
  intro i _
  rw [Finsupp.single_apply, ite_eq_right]
  exact fun h => hq ⟨i, h⟩

theorem psi_factorization {ι : Type} [Fintype ι] {p : ι → ℕ}
    (hprime : ∀ i, Nat.Prime (p i)) (u : ι → ℕ) :
    (psi p u).factorization = expVec p u := by
  apply Nat.factorization_prod_pow_eq_self
  intro q hq
  rw [expVec, Finsupp.mem_support_iff] at hq
  by_contra hnot
  apply hq
  -- if `q` is not prime it cannot be an assigned prime
  have hqrange : q ∉ Set.range p := by
    rintro ⟨i, rfl⟩
    exact hnot (hprime i)
  exact expVec_apply_of_not_mem u hqrange

theorem psi_pos {ι : Type} [Fintype ι] {p : ι → ℕ}
    (hprime : ∀ i, Nat.Prime (p i)) (u : ι → ℕ) : 0 < psi p u := by
  rw [psi, Finsupp.prod]
  apply Finset.prod_pos
  intro q _
  by_cases hq : q ∈ Set.range p
  · obtain ⟨i, rfl⟩ := hq
    exact pow_pos (hprime i).pos _
  · rw [expVec_apply_of_not_mem u hq]
    simp

theorem psi_injective {ι : Type} [Fintype ι] {p : ι → ℕ}
    (hprime : ∀ i, Nat.Prime (p i)) (hp : Function.Injective p) :
    Function.Injective (psi p) := by
  intro u v h
  funext j
  have h1 : (psi p u).factorization (p j) = (psi p v).factorization (p j) := by rw [h]
  rw [psi_factorization hprime, psi_factorization hprime,
    expVec_apply_at hp, expVec_apply_at hp] at h1
  exact h1

/-- The key bridge identity: the cofactor of two encoded vectors is the
encoding of their positive difference. -/
theorem psi_cofactor {ι : Type} [Fintype ι] {p : ι → ℕ}
    (hprime : ∀ i, Nat.Prime (p i)) (hp : Function.Injective p)
    (S : ℕ) (x y : ι → ℤ)
    (hx : ∀ i, 0 ≤ x i + S) (hy : ∀ i, 0 ≤ y i + S) :
    psi p (fun i => (x i + S).toNat) /
        Nat.gcd (psi p (fun i => (x i + S).toNat)) (psi p (fun i => (y i + S).toNat)) =
      psi p (fun i => (max (x i - y i) 0).toNat) := by
  set a := psi p (fun i => (x i + S).toNat) with ha
  set b := psi p (fun i => (y i + S).toNat) with hb
  set c := psi p (fun i => (max (x i - y i) 0).toNat) with hc
  have ha0 : a ≠ 0 := (psi_pos hprime _).ne'
  have hb0 : b ≠ 0 := (psi_pos hprime _).ne'
  have hc0 : c ≠ 0 := (psi_pos hprime _).ne'
  apply Nat.eq_of_factorization_eq (by
    exact (Nat.div_pos (Nat.le_of_dvd (psi_pos hprime _) (Nat.gcd_dvd_left a b))
      (Nat.gcd_pos_of_pos_left b (psi_pos hprime _))).ne') hc0
  intro q
  rw [Nat.factorization_div (Nat.gcd_dvd_left a b), Nat.factorization_gcd ha0 hb0]
  rw [ha, hb, hc, psi_factorization hprime, psi_factorization hprime,
    psi_factorization hprime]
  by_cases hq : q ∈ Set.range p
  · obtain ⟨j, rfl⟩ := hq
    rw [Finsupp.tsub_apply, Finsupp.inf_apply, expVec_apply_at hp, expVec_apply_at hp,
      expVec_apply_at hp]
    have hxj := hx j
    have hyj := hy j
    omega
  · rw [Finsupp.tsub_apply, Finsupp.inf_apply, expVec_apply_of_not_mem _ hq,
      expVec_apply_of_not_mem _ hq, expVec_apply_of_not_mem _ hq]
    simp

/-- A gadget gives a set of positive integers with the same cardinality
and no more cofactors than positive differences. -/
theorem exists_set_of_gadget {ι : Type} [DecidableEq ι] [Fintype ι] (F : Finset (ι → ℤ)) :
    ∃ A : Finset ℕ, A.card = F.card ∧ (cofactors A).card ≤ (posDiff F).card ∧
      ∀ a ∈ A, 0 < a := by
  classical
  obtain ⟨p, hprime, hp⟩ := exists_prime_assignment (ι := ι)
  -- shift into the nonnegative orthant
  obtain ⟨S, hS⟩ : ∃ S : ℕ, ∀ x ∈ F, ∀ i, 0 ≤ x i + S := by
    refine ⟨(∑ x ∈ F, ∑ i, (x i).natAbs), fun x hx i => ?_⟩
    have hterm : (x i).natAbs ≤ ∑ x ∈ F, ∑ i, (x i).natAbs := by
      refine le_trans (Finset.single_le_sum (s := Finset.univ)
        (f := fun i => (x i).natAbs) (fun i _ => Nat.zero_le _) (Finset.mem_univ i)) ?_
      exact Finset.single_le_sum (s := F)
        (f := fun x : ι → ℤ => ∑ i, (x i).natAbs) (fun x _ => Nat.zero_le _) hx
    have h1 : -(x i) ≤ ((∑ x ∈ F, ∑ i, (x i).natAbs : ℕ) : ℤ) := by
      have : -(x i) ≤ ((x i).natAbs : ℤ) := by
        rw [Int.natCast_natAbs]
        exact neg_le_abs _
      exact this.trans (by exact_mod_cast hterm)
    linarith
  set encode : (ι → ℤ) → ℕ := fun x => psi p (fun i => (x i + S).toNat) with hencode
  refine ⟨F.image encode, ?_, ?_, ?_⟩
  · apply Finset.card_image_of_injOn
    intro x hx y hy h
    have hpsi := psi_injective hprime hp h
    funext i
    have hi := congrFun hpsi i
    have hxS := hS x hx i
    have hyS := hS y hy i
    omega
  · -- cofactors are contained in the image of `posDiff F`
    have hsub : cofactors (F.image encode) ⊆
        (posDiff F).image (fun u => psi p (fun i => (u i).toNat)) := by
      intro q hq
      simp only [cofactors, Finset.mem_image, Finset.mem_product] at hq
      obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩ := hq
      obtain ⟨x, hx, hxa⟩ := ha
      obtain ⟨y, hy, hyb⟩ := hb
      refine Finset.mem_image.mpr ⟨fun i => max (x i - y i) 0,
        mem_posDiff.mpr ⟨x, hx, y, hy, rfl⟩, ?_⟩
      rw [← hxa, ← hyb]
      exact (psi_cofactor hprime hp S x y (hS x hx) (hS y hy)).symm
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  · intro a ha
    simp only [Finset.mem_image] at ha
    obtain ⟨x, _, rfl⟩ := ha
    exact psi_pos hprime _

end Erdos539Upper
