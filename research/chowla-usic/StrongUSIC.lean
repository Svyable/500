/-
Copyright 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

The entropy cover and even-correlation concentration are imported from
Norm90732/sarnak-lean, proof/SarnakBlocks.lean, Apache-2.0, exact commit
50f62eae6f99e85ae5559a69323e3c0a991c9a47. See its ATTRIBUTION.md.
The strong uniform short-interval convergence endpoint is classical
Sarnak/MOMO mathematics, not a claim of new mathematical priority.
-/
import SarnakBlocks

namespace Svyable.StrongUSIC

open Filter Topology ArithmeticFunction
open scoped BigOperators

/-- A local Möbius block begun at an arbitrary orbit point.
The starting convention includes n+1 rather than n. -/
def block {X : Type} (T : X → X) (g : X → ℝ) (n L : ℕ) (x : X) : ℝ :=
  |∑ i ∈ Finset.range L, (moebius (n+1+i) : ℝ) * g (T^[i] x)|

theorem block_close {X : Type} (T : X → X) (g : X → ℝ) (x z : X)
    (n L : ℕ) (e : ℝ) (h : ∀ i < L, |g (T^[i] x) - g (T^[i] z)| ≤ e) :
    block T g n L x ≤ block T g n L z + e * L := by
  let u (i : ℕ) := (moebius (n+1+i) : ℝ) * g (T^[i] x)
  let v (i : ℕ) := (moebius (n+1+i) : ℝ) * g (T^[i] z)
  have herr : |(∑ i ∈ Finset.range L, u i) - ∑ i ∈ Finset.range L, v i| ≤ e * L := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ Finset.range L, e := by
        refine Finset.sum_le_sum fun i hi => ?_
        dsimp only [u, v]
        rw [← mul_sub, abs_mul]
        have hm : |(moebius (n+1+i) : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := n+1+i))
        exact (mul_le_of_le_one_left (abs_nonneg _) hm).trans (h i (Finset.mem_range.mp hi))
      _ = _ := by simp [mul_comm]
  exact sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub _ _).trans herr)

/-- One fixed short length, chosen before the averaging cutoffs, gives a
single nonnegative envelope for all possible starting orbit points.
The shared exceptional budget is paid only once. -/
theorem common_envelope (conc : SarnakBlocks.Concentration)
    (X : Type) [MetricSpace X] [CompactSpace X] (T : X → X)
    (hT : Continuous T) (ht : Dynamics.coverEntropy T Set.univ = 0)
    (g : X → ℝ) (hg : Continuous g) (hgb : ∀ y, |g y| ≤ 1)
    (e : ℝ) (he : 0 < e) (he1 : e ≤ 1) :
    ∃ L : ℕ, 0 < L ∧ ∃ B : ℕ → ℕ → ℝ,
      (∀ M n, 0 ≤ B M n) ∧
      (∀ M n x, block T g n L x ≤ B M n) ∧
      ∀ᶠ M : ℕ in atTop, ∑ n ∈ Finset.range M, B M n ≤ 4 * e * M * L := by
  classical
  obtain ⟨d, hd, lengths⟩ := conc e he he1
  obtain ⟨M, hM⟩ := eventually_atTop.mp (SarnakBlocks.orbit_cover X T hT ht g hg e d he hd)
  obtain ⟨L, hL, b, hbnon, hb, hw⟩ := lengths (max M 1)
  have hp : 0 < L := by omega
  obtain ⟨C, hc, hnet⟩ := hM L (by omega)
  let r (N n : ℕ) (z : X) := max 0 (block T g n L z - e * L - b N n)
  let B (N n : ℕ) := 2*e*L + b N n + ∑ z ∈ C, r N n z
  have hnon (N n : ℕ) : 0 ≤ B N n := by
    dsimp only [B]
    exact add_nonneg (add_nonneg (by positivity) (hbnon N n))
      (Finset.sum_nonneg fun z _ => le_max_left _ _)
  have hdom (N n : ℕ) (x : X) : block T g n L x ≤ B N n := by
    obtain ⟨z, hz, hnear⟩ := hnet x
    have ha := block_close T g x z n L e hnear
    have hr : block T g n L z - e * L - b N n ≤ ∑ j ∈ C, r N n j :=
      (le_max_right 0 _).trans (Finset.single_le_sum
        (f := fun j => r N n j) (fun j _ => le_max_left _ _) hz)
    dsimp only [B]
    linarith only [ha,hr]
  refine ⟨L,hp,B,hnon,hdom,?_⟩
  have hs : ∀ᶠ N : ℕ in atTop, ∀ z ∈ C,
      ∑ n ∈ Finset.range N, r N n z ≤ e * N * L / Real.exp (d * L) := by
    apply (eventually_all_finset C).mpr
    intro z _
    exact hw (fun i => g (T^[i] z)) (fun i _ => hgb _)
  filter_upwards [hb,hs] with N hbN hsN
  have htotal : (∑ n ∈ Finset.range N, ∑ z ∈ C, r N n z) ≤ e*N*L := by
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _z ∈ C, e*N*L / Real.exp (d * L) := Finset.sum_le_sum hsN
      _ = (C.card : ℝ) * (e*N*L / Real.exp (d * L)) := by
        rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ Real.exp (d*L) * (e*N*L / Real.exp (d*L)) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by rw [mul_div_cancel₀ _ (Real.exp_pos _).ne']
  dsimp only [B]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  linarith only [hbN,htotal]

/-- The finite averaging ledger: each diagonal is paid at most H times.
The larger cutoff M is fixed before any orbit assignments are selected. -/
theorem diagonal_sum_bound (B : ℕ → ℝ) (hB : ∀ n, 0 ≤ B n)
    (S N H M : ℕ) (hM : S+N+H ≤ M) :
    (∑ j ∈ Finset.range N, ∑ t ∈ Finset.range H, B (S+j+t)) ≤
      (H : ℝ) * ∑ m ∈ Finset.range M, B m := by
  classical
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _t ∈ Finset.range H, ∑ m ∈ Finset.range M, B m := by
      apply Finset.sum_le_sum
      intro t ht
      let f (j : ℕ) := S+j+t
      have hinj : Function.Injective f := by
        intro a b h
        dsimp [f] at h
        omega
      have hsub : (Finset.range N).image f ⊆ Finset.range M := by
        intro m hm
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hm
        exact Finset.mem_range.mpr (by dsimp [f]; have := Finset.mem_range.mp hj; have := Finset.mem_range.mp ht; omega)
      calc
        _ = ∑ m ∈ (Finset.range N).image f, B m := (Finset.sum_image hinj.injOn).symm
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => hB m)
    _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]

/-- The donor sliding inequality transported to an arbitrary local orbit.
This is not a pointwise assertion that every starting interval cancels. -/
theorem local_slide_to_envelope {X : Type} (T : X → X) (g : X → ℝ)
    (hgb : ∀ y, |g y| ≤ 1) (B : ℕ → ℝ) (n H L : ℕ) (x : X)
    (hB : ∀ m y, block T g m L y ≤ B m) :
    (L : ℝ)*block T g n H x ≤ (∑ t ∈ Finset.range H, B (n+t)) + 2*(L : ℝ)*L := by
  let a (i : ℕ) := (moebius (n+1+i) : ℝ) * g (T^[i] x)
  have ha (i : ℕ) : |a i| ≤ 1 := by
    unfold a
    rw [abs_mul]
    have hm : |(moebius (n+1+i) : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := n+1+i))
    exact (mul_le_of_le_one_left (abs_nonneg _) hm).trans (hgb _)
  have hv (j : ℕ) : |∑ i ∈ Finset.range L, a (j+i)| ≤ B (n+j) := by
    have heq : (∑ i ∈ Finset.range L, a (j+i)) =
        ∑ i ∈ Finset.range L, (moebius (n+j+1+i) : ℝ) * g (T^[i] (T^[j] x)) := by
      apply Finset.sum_congr rfl
      intro i _
      unfold a
      rw [show n+1+(j+i) = n+j+1+i by omega,Nat.add_comm j i,Function.iterate_add_apply]
    rw [heq]
    exact hB _ _
  exact (SarnakBlocks.slide_bound a ha H L).trans
    (add_le_add_right (Finset.sum_le_sum fun j _ => hv j) _)

/-- Strong uniform short-interval cancellation, for bounded real observables.
The eventual threshold is outside the quantifier over all independently
selected starting points, and H may grow arbitrarily slowly. -/
theorem strong_usic_real (conc : SarnakBlocks.Concentration)
    (X : Type) [MetricSpace X] [CompactSpace X] (T : X → X)
    (hT : Continuous T) (ht : Dynamics.coverEntropy T Set.univ = 0)
    (g : X → ℝ) (hg : Continuous g) (hgb : ∀ y, |g y| ≤ 1)
    (H : ℕ → ℕ) (hH : Tendsto H atTop atTop) (hle : ∀ᶠ N in atTop, H N ≤ N) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ x : ℕ → X,
      ∑ j ∈ Finset.range N, block T g (N+j) (H N) (x j) ≤ ε*(N : ℝ)*H N := by
  intro ε hε
  let e : ℝ := min (ε/24) (1/2)
  have he : 0 < e := lt_min (by positivity) (by norm_num)
  have he1 : e ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have he2 : 12*e ≤ ε/2 := by
    have hh : e ≤ ε/24 := min_le_left _ _
    linarith
  obtain ⟨L,hL,B,hBnon,hB,hBsum⟩ := common_envelope conc X T hT ht g hg hgb e he he1
  have hLpos : (0:ℝ) < L := by exact_mod_cast hL
  obtain ⟨K,hK⟩ := eventually_atTop.mp hBsum
  obtain ⟨W,hW⟩ := exists_nat_ge (4*(L:ℝ)/ε)
  filter_upwards [(tendsto_atTop.mp hH) W,hle,eventually_ge_atTop K] with N hWN hHN hKN
  intro x
  have hcost : 2*(L:ℝ) ≤ (ε/2)*(H N : ℝ) := by
    have hw : 4*(L:ℝ)/ε ≤ (H N : ℝ) := hW.trans (by exact_mod_cast hWN)
    have hh := (div_le_iff₀ hε).mp hw
    nlinarith only [hh]
  have hsB := hK (3*N) (by omega)
  have hdiag := diagonal_sum_bound (B (3*N)) (hBnon (3*N)) N N (H N) (3*N) (by omega)
  have hsum : (L:ℝ)*(∑ j ∈ Finset.range N, block T g (N+j) (H N) (x j)) ≤
      (∑ j ∈ Finset.range N, ∑ t ∈ Finset.range (H N), B (3*N) (N+j+t)) +
        (N:ℝ)*(2*(L:ℝ)*L) := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ j ∈ Finset.range N, ((∑ t ∈ Finset.range (H N), B (3*N) (N+j+t)) + 2*(L:ℝ)*L) :=
        Finset.sum_le_sum fun j _ => local_slide_to_envelope T g hgb (B (3*N)) (N+j)
          (H N) L (x j) (hB (3*N))
      _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hsB' := mul_le_mul_of_nonneg_left hsB (show 0 ≤ (H N : ℝ) by positivity)
  push_cast at hsB'
  have hcoef := mul_le_mul_of_nonneg_right he2 (show 0≤(N:ℝ)*(H N:ℝ)*(L:ℝ) by positivity)
  have herror := mul_le_mul_of_nonneg_right hcost (show 0≤(N:ℝ)*(L:ℝ) by positivity)
  apply le_of_mul_le_mul_left _ hLpos
  nlinarith only [hsum,hdiag,hsB',hcoef,herror]

/-- Exact strong USIC transport from the explicit even-correlation premise
proved by the arithmetic donor. The endpoint concerns any continuous
complex observable, and simultaneous independent initial point choices.
It does not move the quantifier over window starts outside the average. -/
theorem strong_usic_of_even
    (hc : ∀ s : Finset ℕ, s.Nonempty → Even s.card →
      Tendsto (fun N : ℕ =>
        (∑ n ∈ Finset.range N, ∏ i ∈ s, (moebius (n+i+1) : ℝ))/(N:ℝ))
        atTop (𝓝 0))
    (X : Type) [MetricSpace X] [CompactSpace X] (T : X → X)
    (hT : Continuous T) (ht : Dynamics.coverEntropy T Set.univ = 0)
    (f : X → ℂ) (hf : Continuous f)
    (H : ℕ → ℕ) (hH : Tendsto H atTop atTop) (hle : ∀ᶠ N in atTop, H N ≤ N) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ x : ℕ → X,
      (∑ j ∈ Finset.range N,
        ‖∑ i ∈ Finset.range (H N), (moebius (N+j+1+i) : ℂ) * f (T^[i] (x j))‖) /
        ((N : ℝ)*(H N : ℝ)) ≤ ε := by
  intro ε hε
  obtain ⟨B,hB⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ hf.continuousOn
  let K : ℝ := max B 0 + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hfK (y : X) : ‖f y‖ ≤ K := (hB y (Set.mem_univ y)).trans (by dsimp [K]; linarith [le_max_left B 0])
  let g₁ : X → ℝ := fun y => (f y).re / K
  let g₂ : X → ℝ := fun y => (f y).im / K
  have hg₁ : Continuous g₁ := (Complex.continuous_re.comp hf).div_const K
  have hg₂ : Continuous g₂ := (Complex.continuous_im.comp hf).div_const K
  have hb₁ (y : X) : |g₁ y| ≤ 1 := by
    dsimp [g₁]
    rw [abs_div,abs_of_pos hK,div_le_one hK]
    exact (Complex.abs_re_le_norm _).trans (hfK y)
  have hb₂ (y : X) : |g₂ y| ≤ 1 := by
    dsimp [g₂]
    rw [abs_div,abs_of_pos hK,div_le_one hK]
    exact (Complex.abs_im_le_norm _).trans (hfK y)
  let θ : ℝ := ε/(2*K)
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hscale : K*θ = ε/2 := by dsimp [θ]; field_simp; ring
  have hconc := SarnakBlocks.concentration_of_even hc
  have h1 := strong_usic_real hconc X T hT ht g₁ hg₁ hb₁ H hH hle θ hθ
  have h2 := strong_usic_real hconc X T hT ht g₂ hg₂ hb₂ H hH hle θ hθ
  filter_upwards [h1,h2,eventually_gt_atTop (0:ℕ),(tendsto_atTop.mp hH) 1] with N hN1 hN2 hN hHN
  intro x
  have hnorm (j : ℕ) :
      ‖∑ i ∈ Finset.range (H N), (moebius (N+j+1+i) : ℂ) * f (T^[i] (x j))‖ ≤
        K*block T g₁ (N+j) (H N) (x j) + K*block T g₂ (N+j) (H N) (x j) := by
    let S : ℂ := ∑ i ∈ Finset.range (H N), (moebius (N+j+1+i) : ℂ) * f (T^[i] (x j))
    have hre : S.re = K * ∑ i ∈ Finset.range (H N),
        (moebius (N+j+1+i) : ℝ) * g₁ (T^[i] (x j)) := by
      dsimp only [S]
      rw [Complex.re_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [g₁]
      simp only [Complex.mul_re,Complex.intCast_re,Complex.intCast_im,zero_mul,sub_zero]
      field_simp
    have him : S.im = K * ∑ i ∈ Finset.range (H N),
        (moebius (N+j+1+i) : ℝ) * g₂ (T^[i] (x j)) := by
      dsimp only [S]
      rw [Complex.im_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [g₂]
      simp only [Complex.mul_im,Complex.intCast_re,Complex.intCast_im,zero_mul,add_zero]
      field_simp
    change ‖S‖ ≤ _
    refine (Complex.norm_le_abs_re_add_abs_im S).trans ?_
    rw [hre,him,abs_mul,abs_mul,abs_of_pos hK]
    rfl
  have hall :
      (∑ j ∈ Finset.range N, ‖∑ i ∈ Finset.range (H N),
        (moebius (N+j+1+i) : ℂ) * f (T^[i] (x j))‖) ≤
        K*(∑ j ∈ Finset.range N, block T g₁ (N+j) (H N) (x j)) +
        K*(∑ j ∈ Finset.range N, block T g₂ (N+j) (H N) (x j)) := by
    calc
      _ ≤ ∑ j ∈ Finset.range N, (K*block T g₁ (N+j) (H N) (x j) +
          K*block T g₂ (N+j) (H N) (x j)) := Finset.sum_le_sum fun j _ => hnorm j
      _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  have hscaleN : K*(θ*(N:ℝ)*H N) = (ε/2)*(N:ℝ)*H N := by
    calc
      _ = (K*θ)*(N:ℝ)*H N := by ring
      _ = _ := by rw [hscale]
  have H1 := mul_le_mul_of_nonneg_left (hN1 x) hK.le
  have H2 := mul_le_mul_of_nonneg_left (hN2 x) hK.le
  rw [hscaleN] at H1 H2
  have hnpos : (0:ℝ) < N := by exact_mod_cast hN
  have hhpos : (0:ℝ) < H N := by exact_mod_cast (show 0 < H N by omega)
  apply (div_le_iff₀ (mul_pos hnpos hhpos)).mpr
  linarith only [hall,H1,H2]

/-- Dropping the entropy-cover restriction and permitting arbitrary adaptive
weights at every individual position destroys cancellation, even on a block
of signs. -/
theorem unrestricted_sign_weights (L : ℕ) (u : ℕ → ℝ)
    (hu : ∀ i ∈ Finset.range L, |u i| = 1) :
    ∃ w : ℕ → ℝ, (∀ i ∈ Finset.range L, |w i| ≤ 1) ∧
      (∑ i ∈ Finset.range L, u i * w i) = (L:ℝ) := by
  refine ⟨u,fun i hi => (hu i hi).le,?_⟩
  calc
    _ = ∑ _i ∈ Finset.range L, (1:ℝ) := Finset.sum_congr rfl fun i hi => by
      have hh := sq_abs (u i)
      rw [hu i hi] at hh
      nlinarith
    _ = _ := by simp

#print axioms unrestricted_sign_weights
#print axioms block_close
#print axioms common_envelope
#print axioms diagonal_sum_bound
#print axioms local_slide_to_envelope
#print axioms strong_usic_real
#print axioms strong_usic_of_even

end Svyable.StrongUSIC
