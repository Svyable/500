/-
Copyright 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ProductOptimizer
import Mathlib.Data.Nat.ChineseRemainder

open scoped BigOperators
open Erdos278.KraftPacking Erdos278.ProductOptimizer
namespace Erdos278.CapacityCRT

variable {κ ι : Type*} [DecidableEq κ] [DecidableEq ι]

/-- A finite product of pairwise-coprime factors: equality modulo the
product is precisely simultaneous equality modulo its factors. -/
theorem modEq_finset_prod (m : κ → ℕ) (s : Finset κ) (a b : ℕ)
    (hc : (s : Set κ).Pairwise (fun i j => (m i).Coprime (m j))) :
    a ≡ b [MOD ∏ k ∈ s, m k] ↔ ∀ k ∈ s, a ≡ b [MOD m k] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq,Nat.mod_one]
  | insert k s hk ih =>
    have hc' : (s : Set κ).Pairwise (fun i j => (m i).Coprime (m j)) := by
      intro i hi j hj hne
      exact hc (Finset.mem_insert_of_mem hi) (Finset.mem_insert_of_mem hj) hne
    have hp : (m k).Coprime (∏ i ∈ s, m i) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro j hj
      exact hc (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hj) (by
        intro h; subst j; exact hk hj)
    rw [Finset.prod_insert hk,← Nat.modEq_and_modEq_iff_modEq_mul hp,ih hc']
    simp only [Finset.mem_insert]
    aesop

variable [Fintype κ]

def crtMap (m : κ → ℕ) (hm : ∀ k, 0 < m k)
    (x : Fin (∏ k, m k)) (k : κ) : Fin (m k) :=
  ⟨x.val % m k,Nat.mod_lt _ (hm k)⟩

/-- Actual CRT bijection of finite periods; no abstract independence premise. -/
noncomputable def crtEquiv (m : κ → ℕ) (hm : ∀ k, 0 < m k)
    (hc : ∀ i j, i ≠ j → (m i).Coprime (m j)) :
    Fin (∏ k, m k) ≃ (∀ k, Fin (m k)) := by
  classical
  apply Equiv.ofBijective (crtMap m hm)
  constructor
  · intro x y hxy
    apply Fin.ext
    have hmEq : x.val ≡ y.val [MOD ∏ k, m k] :=
      (modEq_finset_prod m Finset.univ x.val y.val
        (fun i _ j _ h => hc i j h)).mpr (fun k _ => by
          exact congrArg Fin.val (congrFun hxy k))
    change x.val % (∏ k, m k) = y.val % (∏ k, m k) at hmEq
    rw [Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt y.isLt] at hmEq
    exact hmEq
  · intro y
    have hs : ∀ i ∈ (Finset.univ : Finset κ), m i ≠ 0 := fun i _ => ne_of_gt (hm i)
    have hpp : Set.Pairwise (Finset.univ : Finset κ) (Function.onFun Nat.Coprime m) :=
      fun i _ j _ h => hc i j h
    let z := Nat.chineseRemainderOfFinset (fun k => (y k).val) m Finset.univ hs hpp
    refine ⟨⟨z.val,Nat.chineseRemainderOfFinset_lt_prod _ _ hs hpp⟩,?_⟩
    funext k
    apply Fin.ext
    change z.val % m k = (y k).val
    have hz : z.val % m k = (y k).val % m k := z.property k (Finset.mem_univ _)
    exact hz.trans (Nat.mod_eq_of_lt (y k).isLt)

variable (p E : κ → ℕ) (active : κ → Finset ι)
  (e : κ → ℕ → ℕ) (rank : κ → ι → ℕ)

def period : ℕ := ∏ k, p k ^ E k

/-- The actual integer modulus of each event, given its coordinate exponents. -/
def modulus (i : ι) : ℕ :=
  ∏ k ∈ Finset.univ.filter (fun k => i ∈ active k), p k ^ e k (rank k i)

noncomputable def periodScore (events : Finset ι) (r : ι → Fin (period p E)) : ℕ := by
  classical
  exact ∑ x : Fin (period p E), if ∃ i ∈ events,
    x.val % modulus p active e rank i = (r i).val % modulus p active e rank i then 1 else 0

theorem periodScore_crt (events : Finset ι) (r : ι → Fin (period p E))
    (hp : ∀ k, 0 < p k) (hc : ∀ i j, i ≠ j → (p i).Coprime (p j))
    (he : ∀ k j, e k j ≤ E k) :
    periodScore p E active e rank events r =
      productScore events (primeCells p E active e rank
        (fun k i => crtMap (fun k => p k^E k) (fun k => pow_pos (hp k) _) (r i) k)) := by
  classical
  let m := fun k => p k ^ E k
  let hm : ∀ k, 0 < m k := fun k => pow_pos (hp k) _
  let co : ∀ i j, i ≠ j → (m i).Coprime (m j) :=
    fun i j h => (hc i j h).pow _ _
  unfold periodScore productScore
  apply Fintype.sum_equiv (crtEquiv m hm co)
  intro x
  have hh (i : ι) : x.val % modulus p active e rank i =
      (r i).val % modulus p active e rank i ↔
      ∀ k, crtMap m hm x k ∈ primeCells p E active e rank
        (fun k i => crtMap m hm (r i) k) k i := by
    change x.val ≡ (r i).val [MOD modulus p active e rank i] ↔ _
    unfold modulus
    rw [modEq_finset_prod _ _ _ _ (fun a _ b _ hab => (hc a b hab).pow _ _)]
    constructor
    · intro h k
      by_cases hk : i ∈ active k
      · have hd : p k ^ e k (rank k i) ∣ m k := pow_dvd_pow _ (he k _)
        have hloc := h k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩)
        simp only [primeCells,ite_eq_left hk,cell,Finset.mem_filter,Finset.mem_univ,true_and]
        change (x.val % m k) % p k ^ e k (rank k i) =
          ((r i).val % m k) % p k ^ e k (rank k i)
        rw [Nat.mod_mod_of_dvd _ hd,Nat.mod_mod_of_dvd _ hd]
        exact hloc
      · simp [primeCells,hk]
    · intro h k hk
      have hk' := (Finset.mem_filter.mp hk).2
      have hloc := h k
      simp only [primeCells,ite_eq_left hk',cell,Finset.mem_filter,Finset.mem_univ,true_and] at hloc
      change (x.val % m k) % p k ^ e k (rank k i) =
        ((r i).val % m k) % p k ^ e k (rank k i) at hloc
      have hd : p k ^ e k (rank k i) ∣ m k := pow_dvd_pow _ (he k _)
      rw [Nat.mod_mod_of_dvd _ hd,Nat.mod_mod_of_dvd _ hd] at hloc
      exact hloc
  change (if ∃ i ∈ events, x.val % modulus p active e rank i =
      (r i).val % modulus p active e rank i then (1:ℕ) else 0) =
    (if ∃ i ∈ events, ∀ k, crtMap m hm x k ∈ primeCells p E active e rank
      (fun k i => crtMap m hm (r i) k) k i then 1 else 0)
  simp only [hh]

/-- Actual integer residue optimization, not just an abstract product.
Under the local capacity criterion one fixed assignment maximizes coverage
in the full CRT period of the given prime-power-factorized moduli. -/
theorem integer_capacity_optimizer (events : Finset ι) (n : κ → ℕ)
    (hp : ∀ k, 0 < p k)
    (hc : ∀ i j, i ≠ j → (p i).Coprime (p j))
    (he : ∀ k j, e k j ≤ E k)
    (hm : ∀ k, Monotone (e k))
    (hrank : ∀ k i, i ∈ active k → rank k i < n k)
    (hinj : ∀ k, (active k : Set ι).InjOn (rank k))
    (hcap : ∀ k, (∑ j ∈ Finset.range (n k), p k ^ E k / p k ^ e k j) ≤ p k ^ E k) :
    ∃ r : ι → Fin (period p E), ∀ old : ι → Fin (period p E),
      periodScore p E active e rank events old ≤ periodScore p E active e rank events r := by
  classical
  obtain ⟨r,hr⟩ := prime_capacity_product p E active e rank events n hp he hm hrank hinj hcap
  let C := crtEquiv (fun k => p k^E k) (fun k => pow_pos (hp k) _)
    (fun i j h => (hc i j h).pow _ _)
  let opt := fun i => C.symm (fun k => r k i)
  refine ⟨opt,?_⟩
  intro old
  rw [periodScore_crt p E active e rank events old hp hc he,
      periodScore_crt p E active e rank events opt hp hc he]
  have hopt : (fun k i => crtMap (fun k => p k ^ E k)
      (fun k => pow_pos (hp k) _) (opt i) k) = r := by
    funext k i
    exact congrFun (C.apply_symm_apply (fun k => r k i)) k
  rw [hopt]
  exact hr _

omit [DecidableEq κ] in
/-- The score is literally the cardinality of the covered set in the
period, rather than an abstract weighted objective. -/
theorem periodScore_card (events : Finset ι) (r : ι → Fin (period p E)) :
    periodScore p E active e rank events r =
      (Finset.univ.filter fun x : Fin (period p E) => ∃ i ∈ events,
        x.val % modulus p active e rank i = (r i).val % modulus p active e rank i).card := by
  classical
  rw [Finset.card_filter]
  rfl

#print axioms periodScore_card
#print axioms modEq_finset_prod
#print axioms crtEquiv
#print axioms periodScore_crt
#print axioms integer_capacity_optimizer
end Erdos278.CapacityCRT
