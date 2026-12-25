/-
Erdős #241 — the transfer certificate: any lower bound for the
autoconvolution energy of bounded admissible profiles gives the
`B₃` cube constant `2/c`, with no Fourier analysis and no γ-ledger.

Label: THEOREM (unconditional transfer) + three consumers +
certified ceiling + falsifier.

Classical ingredients, credited (not ours):
* Green's Lemma 16 (B. Green, Acta Arith. 100 (2001)): `#{a+b-c-d=x}
  ≤ 2|A|(1+r_{A-A}(x))` for `B₃` sets (landed as
  `GreenB3.green_lemma16_nat`);
* White's Corollaries 2–3 (E. P. White, Canad. Math. Bull. 67 (2024)
  108–121): the discrete energy of a smoothed `B₃` set dominates
  `μ₂² N³`, hence `σ₃ ≤ (2/μ₂²)^{1/3}`;
* the Sidon window bound (`k` Sidon points in a window of length
  `ℓ` give `k(k-1) ≤ 2ℓ`).

Exact statement (`greenWhiteInput_of_energy_lower`): for every
`c > 0`, if `c ≤ energy f` for every bounded admissible `f`
(`White241Mu2.Admissible`), then `GreenWhiteInput c`, i.e.
`f(N,3) ≤ ((2/c)^{1/3} + o(1)) N^{1/3}`.

Finite form (`transfer_bound`): for `B₃` `A ⊆ [1,N]`, `m = |A| ≥ 1`,
`u ≥ 1`, `D = #{(a,c) ∈ A² : |a-c| ≤ 2u}`:
`c m³ u ≤ 2 (N+u+1)(u + D)` and `D² ≤ 16 m² u`.

Consumers:
1. `greenWhiteInput_half` — `c = 1/2` (Cauchy–Schwarz floor,
   `half_le_energy`), unconditional: cube constant `4` by a route
   independent of Green's Fourier argument.
2. `fc_white_of_energy_lower` — White's published lower bound,
   stated on the bounded class, gives the FC White variant directly;
   the γ-ledger and the bounded/unbounded identification wall are no
   longer needed (White's theorem covers all of his class, which
   contains every bounded admissible `f`).
3. `greenWhiteInput_of_ultra_lower` + `ultra_constant_lt_white` —
   the 128-digit enclosure of the same infimum (A. Rechnitzer,
   arXiv:2602.07292, Feb 2026: `ν₂² = 0.5746396071515…`), stated on
   the bounded class, gives cube root `(2/0.574639607151)^{1/3}`,
   strictly below White's `(2/0.574636066)^{1/3}`.  The enclosure is
   a hypothesis here, not a Lean theorem.

Certified ceiling (`transfer_ceiling`): no `c` usable in the
transfer exceeds the landed decic witness energy `≈ 0.5775046`, so
this route never certifies a cube constant below `2/0.5775047`.

Falsifier (`b3_load_bearing`): without `B₃` the counting conclusion
fails already at `A = {1,2,3}`.
-/
import WhiteTransferStep
import GreenLemma16
import WhiteMu2Decic
import Mathlib.Algebra.Order.Chebyshev

open Finset Filter Asymptotics
open scoped Topology
open White241Mu2 Erdos241Counting

namespace White241Transfer

/-! ## Grid cells of a smoothed set -/

/-- Position of the cell `(a, i)`: `a + i`. -/
def pos (x : ℕ × ℕ) : ℕ := x.1 + x.2

/-- Cells `A × [0,u)` of the smoothed set `A + [0,u)`. -/
def cells (A : Finset ℕ) (u : ℕ) : Finset (ℕ × ℕ) := A ×ˢ range u

/-- Additive quadruple count of the cells. -/
def Qnat (A : Finset ℕ) (u : ℕ) : ℕ :=
  #{x ∈ cells A u ×ˢ cells A u ×ˢ cells A u ×ˢ cells A u |
    pos x.1 + pos x.2.1 = pos x.2.2.1 + pos x.2.2.2}

theorem quadEnergy_cells (A : Finset ℕ) (u : ℕ) :
    quadEnergy (cells A u) pos = (Qnat A u : ℝ) := by
  rw [Qnat, ← Finset.sum_boole]
  simp only [Finset.sum_product, quadEnergy]

/-- Shift offset `j + j' - i - i'` of an index quadruple. -/
def shiftOf (t : ℕ × ℕ × ℕ × ℕ) : ℤ :=
  (t.2.2.1 : ℤ) + t.2.2.2 - t.1 - t.2.1

/-- Quadruples of shifts. -/
def shifts (u : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  range u ×ˢ range u ×ˢ range u ×ˢ range u

theorem card_shifts (u : ℕ) : #(shifts u) = u ^ 4 := by
  simp [shifts, card_product]; ring

/-- The cast image of `A` in `ℤ`. -/
def castSet (A : Finset ℕ) : Finset ℤ := A.image fun n : ℕ => (n : ℤ)

theorem Qnat_eq_card (A : Finset ℕ) (u : ℕ) :
    Qnat A u = #{z ∈ shifts u ×ˢ (castSet A ×ˢ castSet A ×ˢ castSet A ×ˢ castSet A) |
      z.2.1 + z.2.2.1 - z.2.2.2.1 - z.2.2.2.2 = shiftOf z.1} := by
  classical
  unfold Qnat
  refine card_nbij'
    (fun x => ((x.1.2, x.2.1.2, x.2.2.1.2, x.2.2.2.2),
      ((x.1.1 : ℤ), (x.2.1.1 : ℤ), (x.2.2.1.1 : ℤ), (x.2.2.2.1 : ℤ))))
    (fun z => ((z.2.1.toNat, z.1.1), (z.2.2.1.toNat, z.1.2.1),
      (z.2.2.2.1.toNat, z.1.2.2.1), (z.2.2.2.2.toNat, z.1.2.2.2))) ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_coe, Finset.mem_filter] at hx
    rw [Finset.mem_coe, Finset.mem_filter]
    obtain ⟨⟨a, i⟩, ⟨b, i'⟩, ⟨c, j⟩, ⟨d, j'⟩⟩ := x
    simp only [Finset.mem_product, cells, shifts, castSet, Finset.mem_image,
      Finset.mem_range, pos, shiftOf] at hx ⊢
    obtain ⟨⟨⟨ha, hi⟩, ⟨hb, hi'⟩, ⟨hc, hj⟩, ⟨hd, hj'⟩⟩, heq⟩ := hx
    refine ⟨⟨⟨hi, hi', hj, hj'⟩, ⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, ⟨c, hc, rfl⟩, ⟨d, hd, rfl⟩⟩, ?_⟩
    omega
  · intro z hz
    rw [Finset.mem_coe, Finset.mem_filter] at hz
    rw [Finset.mem_coe, Finset.mem_filter]
    obtain ⟨⟨i, i', j, j'⟩, ⟨w1, w2, w3, w4⟩⟩ := z
    simp only [Finset.mem_product, cells, shifts, castSet, Finset.mem_image,
      Finset.mem_range, pos, shiftOf] at hz ⊢
    obtain ⟨⟨⟨hi, hi', hj, hj'⟩, ⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, ⟨c, hc, rfl⟩, ⟨d, hd, rfl⟩⟩,
      heq⟩ := hz
    simp only [Int.toNat_natCast]
    refine ⟨⟨⟨ha, hi⟩, ⟨hb, hi'⟩, ⟨hc, hj⟩, ⟨hd, hj'⟩⟩, ?_⟩
    omega
  · intro x _
    obtain ⟨⟨a, i⟩, ⟨b, i'⟩, ⟨c, j⟩, ⟨d, j'⟩⟩ := x
    simp
  · intro z hz
    rw [Finset.mem_coe, Finset.mem_filter] at hz
    obtain ⟨⟨i, i', j, j'⟩, ⟨w1, w2, w3, w4⟩⟩ := z
    simp only [Finset.mem_product, castSet, Finset.mem_image] at hz
    obtain ⟨⟨-, ⟨a, -, rfl⟩, ⟨b, -, rfl⟩, ⟨c, -, rfl⟩, ⟨d, -, rfl⟩⟩, -⟩ := hz
    simp

theorem Qnat_eq_sum (A : Finset ℕ) (u : ℕ) :
    Qnat A u = ∑ t ∈ shifts u, GreenB3.quadCount (castSet A) (shiftOf t) := by
  classical
  rw [Qnat_eq_card, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [GreenB3.quadCount, Finset.card_filter]

/-! ## Counting: Lemma 16 and the shift fibres -/

/-- Pairs of `A` at distance at most `2u`. -/
def nearPairs (A : Finset ℕ) (u : ℕ) : ℕ :=
  #{q ∈ A ×ˢ A | |(q.1 : ℤ) - q.2| ≤ 2 * u}

theorem shiftOf_abs_le {u : ℕ} {t : ℕ × ℕ × ℕ × ℕ} (ht : t ∈ shifts u) :
    |shiftOf t| ≤ 2 * u := by
  simp only [shifts, mem_product, mem_range] at ht
  obtain ⟨h1, h2, h3, h4⟩ := ht
  rw [abs_le, shiftOf]
  constructor <;> omega

theorem fibre_card_le (u : ℕ) (x : ℤ) :
    #{t ∈ shifts u | x = shiftOf t} ≤ (if |x| ≤ 2 * u then u ^ 3 else 0) := by
  classical
  split_ifs with hx
  · have : #(range u ×ˢ range u ×ˢ range u) = u ^ 3 := by
      simp [card_product]; ring
    rw [← this]
    refine card_le_card_of_injOn (fun t => (t.1, t.2.1, t.2.2.1)) ?_ ?_
    · intro t ht
      rw [Finset.mem_coe, Finset.mem_filter] at ht
      rw [Finset.mem_coe]
      simp only [shifts, Finset.mem_product] at ht ⊢
      exact ⟨ht.1.1, ht.1.2.1, ht.1.2.2.1⟩
    · intro t ht t' ht' heq
      rw [Finset.mem_coe, Finset.mem_filter] at ht ht'
      obtain ⟨_, ht⟩ := ht
      obtain ⟨_, ht'⟩ := ht'
      simp only [shiftOf] at ht ht'
      simp only [Prod.mk.injEq] at heq
      obtain ⟨e1, e2, e3⟩ := heq
      obtain ⟨t1, t2, t3, t4⟩ := t
      obtain ⟨s1, s2, s3, s4⟩ := t'
      simp only at e1 e2 e3 ht ht'
      subst e1 e2 e3
      have : t4 = s4 := by omega
      subst this; rfl
  · rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t ht heq
    exact hx (heq ▸ shiftOf_abs_le ht)

theorem sum_diffCount_le (A : Finset ℕ) (u : ℕ) :
    ∑ t ∈ shifts u, diffCount A (shiftOf t) ≤ u ^ 3 * nearPairs A u := by
  classical
  have h1 : ∑ t ∈ shifts u, diffCount A (shiftOf t)
      = ∑ q ∈ A ×ˢ A, #{t ∈ shifts u | ((q.1 : ℤ) - q.2) = shiftOf t} := by
    simp only [diffCount, Finset.card_filter]
    exact Finset.sum_comm
  rw [h1]
  calc ∑ q ∈ A ×ˢ A, #{t ∈ shifts u | ((q.1 : ℤ) - q.2) = shiftOf t}
      ≤ ∑ q ∈ A ×ˢ A, (if |(q.1 : ℤ) - q.2| ≤ 2 * u then u ^ 3 else 0) :=
        Finset.sum_le_sum fun _ _ => fibre_card_le u _
    _ = u ^ 3 * nearPairs A u := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
          nearPairs, mul_comm]

theorem Qnat_le {A : Finset ℕ} (hB : IsBr 3 A) (u : ℕ) :
    Qnat A u ≤ 2 * A.card * (u ^ 4 + u ^ 3 * nearPairs A u) := by
  rw [Qnat_eq_sum]
  calc ∑ t ∈ shifts u, GreenB3.quadCount (castSet A) (shiftOf t)
      ≤ ∑ t ∈ shifts u, 2 * A.card * (1 + diffCount A (shiftOf t)) :=
        Finset.sum_le_sum fun _ _ => GreenB3.green_lemma16_nat hB _
    _ = 2 * A.card * (u ^ 4 + ∑ t ∈ shifts u, diffCount A (shiftOf t)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, card_shifts,
          smul_eq_mul, mul_one]
    _ ≤ 2 * A.card * (u ^ 4 + u ^ 3 * nearPairs A u) := by
        gcongr; exact sum_diffCount_le A u

/-! ## Sidon window bound -/

theorem window_card {A : Finset ℕ} (hB : IsBr 3 A) (u : ℕ) (a : ℕ) (ha : a ∈ A) :
    let k := #{c ∈ A | |(a : ℤ) - ((c : ℕ) : ℤ)| ≤ 2 * u}
    k * k - k ≤ 8 * u := by
  classical
  intro k
  have hB2 : IsBr 2 A := isBr_of_succ ⟨a, ha⟩ hB
  set B := A.filter (fun c => |(a : ℤ) - ((c : ℕ) : ℤ)| ≤ 2 * u) with hBdef
  have hoff : B.offDiag.card = k * k - k := Finset.offDiag_card B
  have hT : #((Icc (-(4 * u : ℤ)) (4 * u)).erase 0) = 8 * u := by
    rw [Finset.card_erase_of_mem (by simp), Int.card_Icc]
    omega
  rw [← hoff, ← hT]
  refine card_le_card_of_injOn (fun q => (q.1 : ℤ) - q.2) ?_ ?_
  · intro q hq
    rw [Finset.mem_coe, Finset.mem_offDiag, hBdef, Finset.mem_filter,
      Finset.mem_filter] at hq
    obtain ⟨⟨_, h1⟩, ⟨_, h2⟩, hne⟩ := hq
    rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_Icc]
    dsimp only
    rw [abs_le] at h1 h2
    refine ⟨?_, ?_, ?_⟩
    · intro h; apply hne; omega
    · omega
    · omega
  · intro q hq r hr heq
    rw [Finset.mem_coe, Finset.mem_offDiag, hBdef, Finset.mem_filter,
      Finset.mem_filter] at hq hr
    simp only at heq
    have hx : (q.1 : ℤ) - q.2 ≠ 0 := by
      intro h; apply hq.2.2; omega
    have h1 := diffCount_le_one_of_isB2 hB2 hx
    rw [diffCount, Finset.card_le_one] at h1
    exact h1 q (by simp [hq.1.1, hq.2.1.1]) r (by simp [hr.1.1, hr.2.1.1, heq])

theorem window_sq {A : Finset ℕ} (hB : IsBr 3 A) {u : ℕ} (hu : 1 ≤ u) (a : ℕ) (ha : a ∈ A) :
    #{c ∈ A | |(a : ℤ) - ((c : ℕ) : ℤ)| ≤ 2 * u} ^ 2 ≤ 16 * u := by
  have h := window_card hB u a ha
  set k := #{c ∈ A | |(a : ℤ) - ((c : ℕ) : ℤ)| ≤ 2 * u}
  have hk : k ≤ k * k := Nat.le_mul_self k
  have h' : k * k - k + k = k * k := Nat.sub_add_cancel hk
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · interval_cases k <;> omega
  · nlinarith

theorem nearPairs_eq_sum (A : Finset ℕ) (u : ℕ) :
    nearPairs A u = ∑ a ∈ A, #{c ∈ A | |(a : ℤ) - ((c : ℕ) : ℤ)| ≤ 2 * u} := by
  classical
  rw [nearPairs, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.card_filter]

theorem nearPairs_sq {A : Finset ℕ} (hB : IsBr 3 A) {u : ℕ} (hu : 1 ≤ u) :
    nearPairs A u ^ 2 ≤ 16 * A.card ^ 2 * u := by
  rw [nearPairs_eq_sum]
  calc (∑ a ∈ A, #{c ∈ A | |(a : ℤ) - ((c : ℕ) : ℤ)| ≤ 2 * u}) ^ 2
      ≤ #A * ∑ a ∈ A, #{c ∈ A | |(a : ℤ) - ((c : ℕ) : ℤ)| ≤ 2 * u} ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ #A * ∑ _a ∈ A, 16 * u := by
        gcongr with a ha; exact window_sq hB hu a ha
    _ = 16 * A.card ^ 2 * u := by rw [Finset.sum_const, smul_eq_mul]; ring

/-! ## The finite transfer bound -/

/-- **Transfer certificate, finite form.** -/
theorem transfer_bound_of_quad_lower {c : ℝ}
    {N u : ℕ} {A : Finset ℕ} (hB : IsBr 3 A) (hu : 1 ≤ u)
    (hm : A.Nonempty)
    (h1 : c * ((cells A u).card:ℝ)^4 ≤ ((N:ℝ)+u+1)*quadEnergy (cells A u) pos) :
    c * (A.card : ℝ) ^ 3 * u ≤ 2 * ((N : ℝ) + u + 1) * (u + nearPairs A u) := by
  have hcard : (cells A u).card = A.card * u := by simp [cells, card_product]
  rw [quadEnergy_cells, hcard] at h1
  push_cast at h1
  have hQ : (Qnat A u : ℝ) ≤ 2 * A.card * (u ^ 4 + u ^ 3 * nearPairs A u) := by
    exact_mod_cast Qnat_le hB u
  have hmr : (0 : ℝ) < A.card := by exact_mod_cast hm.card_pos
  have hur : (0 : ℝ) < u := by exact_mod_cast hu
  have h2 : c * ((A.card : ℝ) * u) ^ 4 ≤
      ((N : ℝ) + u + 1) * (2 * A.card * (u ^ 4 + u ^ 3 * nearPairs A u)) :=
    h1.trans (mul_le_mul_of_nonneg_left hQ (by positivity))
  have key : (c * (A.card : ℝ) ^ 3 * u) * ((A.card : ℝ) * u ^ 3) ≤
      (2 * ((N : ℝ) + u + 1) * (u + nearPairs A u)) * ((A.card : ℝ) * u ^ 3) := by
    calc (c * (A.card : ℝ) ^ 3 * u) * ((A.card : ℝ) * u ^ 3)
        = c * ((A.card : ℝ) * u) ^ 4 := by ring
      _ ≤ ((N : ℝ) + u + 1) * (2 * A.card * (u ^ 4 + u ^ 3 * nearPairs A u)) := h2
      _ = (2 * ((N : ℝ) + u + 1) * (u + nearPairs A u)) * ((A.card : ℝ) * u ^ 3) := by
        ring
  exact le_of_mul_le_mul_right key (by positivity)

theorem transfer_bound {c : ℝ} (hE : ∀ f, Admissible f → c ≤ energy f)
    {N u : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 N) (hB : IsBr 3 A) (hu : 1 ≤ u)
    (hm : A.Nonempty) :
    c * (A.card : ℝ) ^ 3 * u ≤ 2 * ((N : ℝ) + u + 1) * (u + nearPairs A u) := by
  set L : ℕ := N + u + 1
  have hL : 0 < L := by omega
  have hP : (cells A u).Nonempty := hm.product ⟨0, by simp; omega⟩
  have hσ : ∀ p ∈ cells A u, pos p + 1 ≤ L := by
    intro p hp
    simp only [cells, mem_product, mem_range] at hp
    have := (mem_Icc.1 (hA hp.1)).2
    simp only [pos, L]; omega
  have h1 := (hE _ (stepF_admissible hL hP hσ)).trans (energy_stepF_le hL hP hσ)
  have hpos : (0:ℝ) < ((cells A u).card:ℝ)^4 := by positivity
  rw [le_div_iff₀ hpos] at h1
  exact transfer_bound_of_quad_lower hB hu hm (by simpa [L, Nat.cast_add] using h1)

/-! ## Asymptotics -/

/-- The asymptotic packaging only needs the finite counting transfer for
    sufficiently large N. The analytic consumer below remains unchanged. -/
theorem eventually_cube_of_transfer_at {c : ℝ} (Nmin : ℕ)
    (hTransfer : ∀ {N u : ℕ} {A : Finset ℕ}, Nmin ≤ N →
      A ⊆ Icc 1 N → IsBr 3 A → 1 ≤ u → A.Nonempty →
      c * (A.card : ℝ) ^ 3 * u ≤ 2 * ((N : ℝ) + u + 1) * (u + nearPairs A u))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∀ᶠ N : ℕ in atTop, ∀ A ⊆ Icc 1 N, IsBr 3 A →
      c * (A.card : ℝ) ^ 3 ≤ 2 * (1 + δ) * N := by
  set θ : ℝ := δ / 8 with hθ
  set η : ℝ := δ / 4 with hη
  have hθ0 : 0 < θ := by positivity
  have hη0 : 0 < η := by positivity
  obtain ⟨N0, hN0⟩ := exists_nat_ge (max (2 / θ) (4096 * 324 / (η ^ 6 * θ ^ 3)) + 1)
  rw [eventually_atTop]
  refine ⟨max N0 Nmin, fun N hN A hA hB => ?_⟩
  have hNr : (N0 : ℝ) ≤ N := by
    exact_mod_cast (le_trans (le_max_left N0 Nmin) hN)
  have hNmin : Nmin ≤ N := le_trans (le_max_right N0 Nmin) hN
  have hN1 : (1 : ℝ) ≤ N := by
    have := le_max_left (2 / θ) (4096 * 324 / (η ^ 6 * θ ^ 3))
    have : 0 < 2 / θ := by positivity
    linarith
  have hNθ : 2 / θ ≤ N := by
    have := le_max_left (2 / θ) (4096 * 324 / (η ^ 6 * θ ^ 3)); linarith
  have hNbig : 4096 * 324 / (η ^ 6 * θ ^ 3) ≤ N := by
    have := le_max_right (2 / θ) (4096 * 324 / (η ^ 6 * θ ^ 3)); linarith
  rcases A.eq_empty_or_nonempty with hAe | hm
  · subst hAe; simp; positivity
  set u : ℕ := ⌊θ * N⌋₊ + 1 with hu_def
  have hu : 1 ≤ u := by omega
  have hθN : 0 ≤ θ * N := by positivity
  have hu_ge : θ * N ≤ u := by
    rw [hu_def]; push_cast; exact (Nat.lt_floor_add_one _).le
  have hu_le : (u : ℝ) ≤ θ * N + 1 := by
    rw [hu_def]; push_cast; linarith [Nat.floor_le hθN]
  have hT := hTransfer hNmin hA hB hu hm
  have hcube : ((A.card : ℕ) : ℝ) ^ 3 ≤ 18 * (N : ℝ) := by
    exact_mod_cast cube_le hA hB
  have hDsq : ((nearPairs A u : ℕ) : ℝ) ^ 2 ≤ 16 * ((A.card : ℕ) : ℝ) ^ 2 * (u : ℝ) := by
    exact_mod_cast nearPairs_sq hB hu
  set m : ℝ := (A.card : ℝ)
  set D : ℝ := (nearPairs A u : ℝ)
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  have hur : (0 : ℝ) < u := by exact_mod_cast hu
  -- `D ≤ η u`
  have hDle : D ≤ η * u := by
    by_contra hcon
    rw [not_le] at hcon
    have h1 : (η * u) ^ 2 < D ^ 2 := by
      exact pow_lt_pow_left₀ hcon (by positivity) (by norm_num)
    have h2 : η ^ 2 * u < 16 * m ^ 2 := by
      have : η ^ 2 * u * u < 16 * m ^ 2 * u := by nlinarith
      exact lt_of_mul_lt_mul_right this hur.le
    have h3 : (η ^ 2 * u) ^ 3 < (16 * m ^ 2) ^ 3 :=
      pow_lt_pow_left₀ h2 (by positivity) (by norm_num)
    have h4 : (16 * m ^ 2) ^ 3 ≤ 4096 * (18 * N) ^ 2 := by
      have : (m ^ 3) ^ 2 ≤ (18 * N) ^ 2 := pow_le_pow_left₀ (by positivity) hcube 2
      nlinarith
    have h5 : η ^ 6 * (θ * N) ^ 3 ≤ (η ^ 2 * u) ^ 3 := by
      have : (θ * N) ^ 3 ≤ (u : ℝ) ^ 3 := pow_le_pow_left₀ hθN hu_ge 3
      calc η ^ 6 * (θ * N) ^ 3 ≤ η ^ 6 * (u : ℝ) ^ 3 :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = (η ^ 2 * u) ^ 3 := by ring
    have h6 : η ^ 6 * θ ^ 3 * N ^ 3 < 4096 * 324 * N ^ 2 := by
      have := h5.trans_lt (h3.trans_le h4); nlinarith
    have hN0' : 0 < (N : ℝ) := by linarith
    have h7 : η ^ 6 * θ ^ 3 * N < 4096 * 324 := by
      have : (η ^ 6 * θ ^ 3 * N) * N ^ 2 < 4096 * 324 * N ^ 2 := by nlinarith
      exact lt_of_mul_lt_mul_right this (by positivity)
    have h8 : 4096 * 324 ≤ η ^ 6 * θ ^ 3 * N := by
      have hpos : 0 < η ^ 6 * θ ^ 3 := by positivity
      rw [div_le_iff₀ hpos] at hNbig; linarith
    linarith
  -- divide by `u`
  have hT' : c * m ^ 3 * u ≤ (2 * ((N : ℝ) + u + 1) * (1 + η)) * u := by
    calc c * m ^ 3 * u ≤ 2 * ((N : ℝ) + u + 1) * (u + D) := hT
      _ ≤ 2 * ((N : ℝ) + u + 1) * (u + η * u) := by
          gcongr
      _ = (2 * ((N : ℝ) + u + 1) * (1 + η)) * u := by ring
  have hT'' : c * m ^ 3 ≤ 2 * ((N : ℝ) + u + 1) * (1 + η) :=
    le_of_mul_le_mul_right hT' hur
  have hL : (N : ℝ) + u + 1 ≤ N * (1 + 2 * θ) := by
    have : 2 ≤ θ * N := by
      rw [div_le_iff₀ hθ0] at hNθ; linarith
    nlinarith
  calc c * m ^ 3 ≤ 2 * ((N : ℝ) + u + 1) * (1 + η) := hT''
    _ ≤ 2 * (N * (1 + 2 * θ)) * (1 + η) := by gcongr
    _ ≤ 2 * (1 + δ) * N := by
        rw [hθ, hη]
        have hN0' : 0 ≤ (N : ℝ) := by linarith
        nlinarith [mul_nonneg hN0' (mul_nonneg hδ.le (by linarith : (0 : ℝ) ≤ 8 - δ))]

theorem eventually_cube_of_transfer {c : ℝ}
    (hTransfer : ∀ {N u : ℕ} {A : Finset ℕ}, 1000 ≤ N →
      A ⊆ Icc 1 N → IsBr 3 A → 1 ≤ u → A.Nonempty →
      c * (A.card : ℝ) ^ 3 * u ≤ 2 * ((N : ℝ) + u + 1) * (u + nearPairs A u))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∀ᶠ N : ℕ in atTop, ∀ A ⊆ Icc 1 N, IsBr 3 A →
      c * (A.card : ℝ) ^ 3 ≤ 2 * (1 + δ) * N :=
  eventually_cube_of_transfer_at 1000 hTransfer hδ hδ1

theorem eventually_cube {c : ℝ} (hE : ∀ f, Admissible f → c ≤ energy f)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∀ᶠ N : ℕ in atTop, ∀ A ⊆ Icc 1 N, IsBr 3 A →
      c * (A.card : ℝ) ^ 3 ≤ 2 * (1 + δ) * N :=
  eventually_cube_of_transfer (fun _ hA hB hu hm => transfer_bound hE hA hB hu hm) hδ hδ1

/-- Packaging: eventual cube bounds for every `δ` give `GreenWhiteInput c`. -/
theorem greenWhiteInput_of_eventually {c : ℝ} (hc : 0 < c)
    (H : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ᶠ N : ℕ in atTop, ∀ A ⊆ Icc 1 N, IsBr 3 A →
      c * (A.card : ℝ) ^ 3 ≤ 2 * (1 + δ) * N) :
    GreenWhiteInput c := by
  set K : ℝ := (2 / c) ^ ((1 : ℝ) / 3) with hK
  have hK0 : 0 < K := Real.rpow_pos_of_pos (by positivity) _
  set ε : ℕ → ℝ := fun N => max 0 ((f N 3 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3) - K)
  refine ⟨ε, ?_, ?_⟩
  · rw [Asymptotics.isLittleO_one_iff ℝ]
    refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun N => ?_, fun a ha => ?_⟩
    · exact lt_of_lt_of_le ha (le_max_left _ _)
    · set δ : ℝ := min 1 (a / (2 * K)) with hδ
      have hδ0 : 0 < δ := lt_min one_pos (by positivity)
      have hδ1 : δ ≤ 1 := min_le_left _ _
      have hKδ : K * δ < a := by
        have : δ ≤ a / (2 * K) := min_le_right _ _
        have : K * δ ≤ K * (a / (2 * K)) := mul_le_mul_of_nonneg_left this hK0.le
        have : K * (a / (2 * K)) = a / 2 := by field_simp
        linarith
      filter_upwards [H δ hδ0 hδ1, eventually_ge_atTop 1] with N hN hN1
      obtain ⟨A, hA, hB, hcard⟩ := exists_maximizer N 3
      have hc3 := hN A hA hB
      rw [hcard] at hc3
      have hNr : (0 : ℝ) < N := by exact_mod_cast hN1
      set F : ℝ := (f N 3 : ℝ)
      have hF0 : 0 ≤ F := Nat.cast_nonneg _
      have hr : 0 < (N : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hNr _
      have hF3 : F ^ 3 ≤ (2 / c) * ((1 + δ) * N) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith
      have hexp : ((1 : ℝ) / 3) = ((3 : ℕ) : ℝ)⁻¹ := by norm_num
      have hFle : F ≤ K * ((1 + δ) ^ ((1 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 3)) := by
        have h1 : F = (F ^ 3) ^ ((1 : ℝ) / 3) := by
          rw [hexp, Real.pow_rpow_inv_natCast hF0 (by norm_num)]
        rw [h1, hK, ← Real.mul_rpow (by positivity) (by positivity),
          ← Real.mul_rpow (by positivity) (by positivity)]
        exact Real.rpow_le_rpow (by positivity) hF3 (by norm_num)
      have hδpow : (1 + δ) ^ ((1 : ℝ) / 3) ≤ 1 + δ := by
        calc (1 + δ) ^ ((1 : ℝ) / 3) ≤ (1 + δ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ = 1 + δ := Real.rpow_one _
      have hratio : F / (N : ℝ) ^ ((1 : ℝ) / 3) - K ≤ K * δ := by
        have : F ≤ K * (1 + δ) * (N : ℝ) ^ ((1 : ℝ) / 3) := by
          calc F ≤ K * ((1 + δ) ^ ((1 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 3)) := hFle
            _ ≤ K * ((1 + δ) * (N : ℝ) ^ ((1 : ℝ) / 3)) := by gcongr
            _ = K * (1 + δ) * (N : ℝ) ^ ((1 : ℝ) / 3) := by ring
        have h2 : F / (N : ℝ) ^ ((1 : ℝ) / 3) ≤ K * (1 + δ) := by
          rw [div_le_iff₀ hr]; exact this
        linarith
      exact max_lt ha (lt_of_le_of_lt hratio hKδ)
  · filter_upwards [eventually_ge_atTop 1] with N hN1
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN1
    have hr : 0 < (N : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hNr _
    have h1 : (f N 3 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3) ≤ K + ε N := by
      have := le_max_right (0 : ℝ) ((f N 3 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3) - K)
      simp only [ε]; linarith
    rwa [div_le_iff₀ hr] at h1

/-! ## Main theorem and consumers -/

/-- **Transfer certificate.**  An energy lower bound `c` on bounded
admissible profiles gives the `B₃` cube constant `2/c`. -/
theorem greenWhiteInput_of_energy_lower {c : ℝ} (hc : 0 < c)
    (hE : ∀ f, Admissible f → c ≤ energy f) : GreenWhiteInput c :=
  greenWhiteInput_of_eventually hc fun _ hδ hδ1 => eventually_cube hE hδ hδ1

/-- Consumer 1 (unconditional): the Cauchy–Schwarz floor `1/2`. -/
theorem greenWhiteInput_half : GreenWhiteInput (1 / 2) :=
  greenWhiteInput_of_energy_lower (by norm_num) fun _ hf => half_le_energy hf

/-- Consumer 2: White's published lower bound, on the bounded class,
gives the FC White variant directly (no γ-ledger). -/
theorem fc_white_of_energy_lower
    (hW : ∀ f, Admissible f → (0.574636066 : ℝ) ≤ energy f) :
    ∃ ε : ℕ → ℝ, ε =o[atTop] (fun _ ↦ (1 : ℝ)) ∧
      ∀ᶠ N in atTop, (f N 3 : ℝ) ≤
        ((2 / 0.574636066 : ℝ) ^ ((1 : ℝ) / 3) + ε N) * (N : ℝ) ^ ((1 : ℝ) / 3) :=
  fc_white_of_input (greenWhiteInput_of_energy_lower (by norm_num) hW)

/-- Consumer 3: the 128-digit enclosure of the same infimum
(rounded down to 12 digits), stated on the bounded class. -/
theorem greenWhiteInput_of_ultra_lower
    (hR : ∀ f, Admissible f → (0.574639607151 : ℝ) ≤ energy f) :
    GreenWhiteInput 0.574639607151 :=
  greenWhiteInput_of_energy_lower (by norm_num) hR

/-- The consumer-3 cube root is strictly below White's. -/
theorem ultra_constant_lt_white :
    (2 / 0.574639607151 : ℝ) ^ ((1 : ℝ) / 3) < (2 / 0.574636066 : ℝ) ^ ((1 : ℝ) / 3) :=
  Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)

/-- Consumer-3 cube root, numerically: below `1.51547`. -/
theorem ultra_constant_cube_lt : (2 / 0.574639607151 : ℝ) < (1.51547 : ℝ) ^ 3 := by
  norm_num

/-- **Certified ceiling**: every `c` usable in the transfer is at most
the decic witness energy, so the route never certifies a cube
constant below `2 / 0.5775047`. -/
theorem transfer_ceiling {c : ℝ} (hE : ∀ f, Admissible f → c ≤ energy f) :
    c ≤ 59498424346652682120390662899 / 103026745486901486250000000000 := by
  have := hE _ White241Mu2Decic.admissible_decicF
  rwa [White241Mu2Decic.energy_decicF] at this

theorem transfer_ceiling_cube {c : ℝ} (hc : 0 < c) (hE : ∀ f, Admissible f → c ≤ energy f) :
    (3.4631 : ℝ) < 2 / c := by
  have h := transfer_ceiling hE
  rw [lt_div_iff₀ hc]
  nlinarith

/-- **Falsifier**: `B₃` is load-bearing — for `A = {1,2,3}` (not `B₃`)
the counting conclusion with `c = 1/2`, `δ = 1` fails at `N = 3`. -/
theorem b3_load_bearing :
    ¬ ((1 / 2 : ℝ) * ((Icc 1 3 : Finset ℕ).card : ℝ) ^ 3 ≤ 2 * (1 + 1) * (3 : ℕ)) := by
  simp; norm_num

theorem b3_load_bearing_not_b3 : ¬ IsBr 3 (Icc 1 3 : Finset ℕ) := by
  have : (Icc 1 3 : Finset ℕ) = {1, 2, 3} := by decide
  rw [this]; exact not_isB3_123

end White241Transfer

#print axioms White241Transfer.energy_stepF_le
#print axioms White241Transfer.transfer_bound
#print axioms White241Transfer.greenWhiteInput_of_energy_lower
#print axioms White241Transfer.greenWhiteInput_half
#print axioms White241Transfer.fc_white_of_energy_lower
#print axioms White241Transfer.greenWhiteInput_of_ultra_lower
#print axioms White241Transfer.ultra_constant_lt_white
#print axioms White241Transfer.transfer_ceiling_cube
#print axioms White241Transfer.b3_load_bearing
