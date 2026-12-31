/- Copyright 2026 Sven Hardy Benson
SPDX-License-Identifier: Apache-2.0 -/
module
public import Mathlib
@[expose] public section

/-! Collision energy at one endpoint. The Cauchy bound is classical.
The input labels are actual divisors of the translated owners, not assigned CRT masks.
No divergence conclusion follows without an arithmetic bound on collision energy. -/

open Finset
open scoped BigOperators

namespace FCReference.Erdos460

/-- The half-linear correction retains the diagonal term of the second moment. -/
theorem weighted_owner_packing {ι : Type*} (S : Finset ι)
    (w : ι → ℝ) (m : ι → ℕ) (F : ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hF : 2 * (∑ i ∈ S, w i) ≤ F) :
    (∑ i ∈ S, w i * (m i : ℝ)) ^ 2 ≤
      F * ((∑ i ∈ S, w i * ((m i : ℝ) ^ 2 - (m i : ℝ)) / 2) +
        (∑ i ∈ S, w i * (m i : ℝ)) / 2) := by
  let U := ∑ i ∈ S, w i * (m i : ℝ)
  let W := ∑ i ∈ S, w i * ((m i : ℝ) ^ 2 - (m i : ℝ)) / 2
  let E := ∑ i ∈ S, w i * (m i : ℝ) ^ 2
  change U ^ 2 ≤ F * (W + U / 2)
  have hcs : U ^ 2 ≤ (∑ i ∈ S, w i) * E := by
    dsimp only [U,E]
    exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S
      (r := fun i => w i * (m i : ℝ)) (f := w)
      (g := fun i => w i * (m i : ℝ) ^ 2)
      hw (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)) (by
        intro i _
        exact le_of_eq (by ring))
  have hE : 0 ≤ E := Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  have hsum : 2 * (W + U / 2) = E := by
    dsimp only [W,U,E]
    rw [mul_add, Finset.mul_sum]
    have hhalf : (2 : ℝ) * ((∑ i ∈ S, w i * (m i : ℝ)) / 2) =
        ∑ i ∈ S, w i * (m i : ℝ) := by ring
    rw [hhalf, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  calc
    _ ≤ (∑ i ∈ S, w i) * E := hcs
    _ = (2 * ∑ i ∈ S, w i) * (W + U / 2) := by rw [← hsum]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hF (by linarith)

/-- A label at a genuine selected owner rules out its later translate. -/
theorem actual_pack_rejects (n : ℕ) (A : Finset ℕ)
    (hpair : (A : Set ℕ).Pairwise
      (fun a d => Nat.Coprime (n-a) (n-d)))
    {a p : ℕ} (ha : a ∈ A) (hp : p.Prime)
    (hdiv : p ∣ n-a) : a+2*p ∉ A := by
  intro hd
  have hp2 := hp.two_le
  have hq : p ∣ n-(a+2*p) := by
    rw [show n-(a+2*p) = n-a-2*p by omega]
    exact Nat.dvd_sub hdiv (dvd_mul_left p 2)
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hdiv,hq⟩)
    (hpair ha hd (by omega))

/-- A selected owner is used at most once, at the scale given by X.
This is the disjoint-band instance, stated in positive offset coordinates.
P is the family of distinct prime labels at each owner. The source's selected
translated set gives A by applying m ↦ n-m; its pairwise coprimality supplies hpair.
The second conjunct makes the actual endpoint link explicit. -/
theorem actual_same_endpoint_collision (n : ℕ) (A S : Finset ℕ)
    (X : ℕ → ℕ) (P : ℕ → Finset ℕ) (hS : S ⊆ A)
    (hpair : (A : Set ℕ).Pairwise (fun a d => Nat.Coprime (n-a) (n-d)))
    (hband : ∀ a ∈ S, 0 < a ∧ 2*a ≤ X a ∧ X a ≤ 4*a)
    (hpack : ∀ a ∈ S, ∀ p ∈ P a,
      p.Prime ∧ X a ≤ p ∧ 4*p ≤ 5*X a ∧ p ∣ n-a ∧ a+2*p < n) :
    ((∑ a ∈ S, (1 / (X a : ℝ)) * ((P a).card : ℝ)) ^ 2 ≤
      (∑ a ∈ A, 1 / (a : ℝ)) *
       ((∑ a ∈ S, (1 / (X a : ℝ)) *
           (((P a).card : ℝ) ^ 2 - ((P a).card : ℝ)) / 2) +
          (∑ a ∈ S, (1 / (X a : ℝ)) * ((P a).card : ℝ)) / 2)) ∧
      ∀ a ∈ S, ∀ p ∈ P a, a+2*p ∉ A := by
  constructor
  · apply weighted_owner_packing S (fun a => 1/(X a : ℝ)) (fun a => (P a).card)
    · intro a _
      positivity
    · rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun a ha => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hS (fun a _ _ => by positivity))
      have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (hband a ha).1
      have hx : (2 : ℝ) * (a : ℝ) ≤ (X a : ℝ) := by
        exact_mod_cast (hband a ha).2.1
      have hx0 : (0 : ℝ) < (X a : ℝ) := by linarith
      calc
        2 * (1 / (X a : ℝ)) = 2 / (X a : ℝ) := by ring
        _ ≤ 1 / (a : ℝ) := (div_le_div_iff₀ hx0 ha0).mpr (by simpa using hx)
  · intro a ha p hp
    have h := hpack a ha p hp
    exact actual_pack_rejects n A hpair (hS ha) h.1 h.2.2.2.1

/-- The two packs at owners 5 and 65 pay every local gap and product cap
at the stated height, and use distinct genuine prime labels. -/
theorem two_shell_local_caps :
    Nat.Prime 17 ∧ Nat.Prime 19 ∧ Nat.Prime 263 ∧ Nat.Prime 269 ∧
    (17*19 : ℕ) ≤ 1048576-5 ∧ (263*269 : ℕ) ≤ 1048576-65 ∧
    (17 : ℕ) ∣ 39-5 ∧ (19 : ℕ) ∣ 43-5 ∧
    (263 : ℕ) ∣ 591-65 ∧ (269 : ℕ) ∣ 603-65 := by
  decide +kernel

/-- No common endpoint of the required height can realize both local packs.
This uses actual divisibility, not just a product upper bound. -/
theorem two_shell_crt_height (n : ℕ) (hlo : 65 ≤ n) (hhi : n ≤ 1048576)
    (h17 : 17 ∣ n-5) (h19 : 19 ∣ n-5)
    (h263 : 263 ∣ n-65) (h269 : 269 ∣ n-65) : False := by
  have h17' : n ≡ 22426864 [MOD 17] :=
    ((Nat.modEq_iff_dvd' (show 5 ≤ n by omega)).mpr h17).symm.trans (by decide)
  have h19' : n ≡ 22426864 [MOD 19] :=
    ((Nat.modEq_iff_dvd' (show 5 ≤ n by omega)).mpr h19).symm.trans (by decide)
  have h263' : n ≡ 22426864 [MOD 263] :=
    ((Nat.modEq_iff_dvd' hlo).mpr h263).symm.trans (by decide)
  have h269' : n ≡ 22426864 [MOD 269] :=
    ((Nat.modEq_iff_dvd' hlo).mpr h269).symm.trans (by decide)
  have hA := (Nat.modEq_and_modEq_iff_modEq_mul
    (by decide : Nat.Coprime 17 19)).mp ⟨h17',h19'⟩
  have hB := (Nat.modEq_and_modEq_iff_modEq_mul
    (by decide : Nat.Coprime 263 269)).mp ⟨h263',h269'⟩
  have h := (Nat.modEq_and_modEq_iff_modEq_mul
    (by decide : Nat.Coprime (17*19) (263*269))).mp ⟨hA,hB⟩
  change n % ((17*19)*(263*269)) = 22426864 % ((17*19)*(263*269)) at h
  rw [Nat.mod_eq_of_lt (show n < (17*19)*(263*269) by omega),
    Nat.mod_eq_of_lt (by decide : 22426864 < (17*19)*(263*269))] at h
  omega

/-- A single label has zero collision energy but positive demand. -/
theorem diagonal_essential : ¬ ((1 : ℝ) ^ 2 ≤ 2 * 0) := by norm_num

end FCReference.Erdos460

#print axioms FCReference.Erdos460.weighted_owner_packing
#print axioms FCReference.Erdos460.actual_pack_rejects
#print axioms FCReference.Erdos460.actual_same_endpoint_collision
#print axioms FCReference.Erdos460.two_shell_local_caps
#print axioms FCReference.Erdos460.two_shell_crt_height
#print axioms FCReference.Erdos460.diagonal_essential
