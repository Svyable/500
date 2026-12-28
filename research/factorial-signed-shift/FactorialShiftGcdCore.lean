/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Apache-2.0 wrapper; consumes the credited Henriksson and #528 proof interfaces.
-/
module

public import FactorialShiftSharpCore
import Mathlib.Tactic

@[expose] public section

noncomputable section
namespace FactorialShift
open FactorialHeights Filter OAI.NumberTheory.ABC
open scoped Topology

/-- The primitive shift charge keeps the common divisor's actual logarithm and
only the radical of the remaining shift. -/
def primitiveTariff (n : ℕ) (r : ℤ) : ℝ :=
  let g := n.factorial.gcd r.natAbs
  ℓ g + R (r.natAbs/g)

/-- ABC after dividing out the exact common divisor. In contrast to the coarse
difference estimate, all three quotient radicals remain visible. -/
theorem divided_triangle (abc : Conjecture) {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0≤C ∧ ∀ a b c : ℕ, 0<a → 0<b → 0<c → a+b=c →
      let g := a.gcd b
      ℓ c ≤ C+ℓ g+(1+ε)*(R (a/g)+R (b/g)+R (c/g)) := by
  obtain ⟨K,hK,h⟩ := abc ε hε
  refine ⟨max 0 (Real.log K),le_max_left _ _,?_⟩
  intro a b c ha hb hc he
  let g := a.gcd b
  change ℓ c ≤ max 0 (Real.log K)+ℓ g+(1+ε)*(R (a/g)+R (b/g)+R (c/g))
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ ha
  have ga : g∣a := Nat.gcd_dvd_left _ _
  have gb : g∣b := Nat.gcd_dvd_right _ _
  have gc : g∣c := he ▸ dvd_add ga gb
  have ap : 0<a/g := Nat.div_pos (Nat.le_of_dvd ha ga) gp
  have bp : 0<b/g := Nat.div_pos (Nat.le_of_dvd hb gb) gp
  have cp : 0<c/g := Nat.div_pos (Nat.le_of_dvd hc gc) gp
  have eq : a/g+b/g=c/g := by rw [←Nat.add_div_of_dvd_right ga,he]
  have habc := h _ _ _ ap bp cp eq (Nat.coprime_div_gcd_div_gcd gp)
  have hr : (0:ℝ)<radical (a/g*(b/g)*(c/g)) := Nat.cast_pos.mpr (rad_pos _)
  have hl := Real.log_le_log (Nat.cast_pos.mpr cp) habc
  rw [Real.log_mul hK.ne' (Real.rpow_pos_of_pos hr _).ne',Real.log_rpow hr] at hl
  change ℓ (c/g) ≤ Real.log K+(1+ε)*R (a/g*(b/g)*(c/g)) at hl
  have hs : R (a/g*(b/g)*(c/g)) ≤ R (a/g)+R (b/g)+R (c/g) := by
    linarith [R_mul (Nat.mul_pos ap bp) cp,R_mul ap bp]
  have hcLog := ℓ_mul cp gp
  rw [Nat.div_mul_cancel gc] at hcLog
  linarith [le_max_right (0:ℝ) (Real.log K),
    mul_le_mul_of_nonneg_left hs (show 0≤1+ε by linarith)]

/-- One uniform exact quotient-radical estimate across all three triangle
orientations, including the case where the signed shift is larger than both
absolute values. -/
theorem divided_three_orientations (abc : Conjecture) {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0≤C ∧ ∀ x y d : ℕ, 0<x → 0<y → 0<d →
      (x+y=d ∨ y+d=x ∨ x+d=y) →
      let g := x.gcd d
      ℓ x ≤ C+ℓ g+(1+ε)*(R (x/g)+R (y/g)+R (d/g)) := by
  obtain ⟨C,hC,h⟩ := divided_triangle abc hε
  refine ⟨C,hC,?_⟩
  intro x y d hx hy hd hs
  rcases hs with h₀|h₁|h₂
  · have hg : x.gcd y=x.gcd d := by rw [←h₀,Nat.gcd_self_add_right]
    have h' := h x y d hx hy hd h₀
    dsimp only at h'
    rw [hg] at h'
    exact (ℓ_mono (by omega : x≤d)).trans h'
  · have hg : y.gcd d=x.gcd d := by rw [←h₁,Nat.gcd_add_self_left]
    have h' := h y d x hy hd hx h₁
    dsimp only at h'
    rw [hg] at h'
    dsimp only
    linarith
  · have h' := h x d y hx hd hy h₂
    dsimp only at h' ⊢
    linarith [ℓ_mono (by omega : x≤y)]

/-- The improved cost never exceeds the old full logarithmic shift tariff. -/
theorem primitiveTariff_le (n : ℕ) {r : ℤ} (hr : r≠0) :
    primitiveTariff n r ≤ ℓ r.natAbs := by
  let g := n.factorial.gcd r.natAbs
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ (Nat.factorial_pos n)
  have gd : g∣r.natAbs := Nat.gcd_dvd_right _ _
  have dp : 0<r.natAbs/g := Nat.div_pos (Nat.le_of_dvd (Int.natAbs_pos.mpr hr) gd) gp
  have h := ℓ_mul dp gp
  rw [Nat.div_mul_cancel gd] at h
  change ℓ g+R (r.natAbs/g) ≤ _
  linarith [R_le dp]

/-- The zero shift is excluded by the theorem, but its charge is exactly L n. -/
theorem primitiveTariff_zero (n : ℕ) : primitiveTariff n 0 = L n := by
  simp [primitiveTariff,L,R,OAI.NumberTheory.ABC.radical]

/-- The other degenerate shift, -n!, also spends the entire factorial logarithm. -/
theorem primitiveTariff_zero_value {n : ℕ} {r : ℤ} (h : shift n r=0) :
    primitiveTariff n r=L n := by
  have e : r=-(n.factorial:ℤ) := by unfold shift at h; omega
  rw [e,primitiveTariff,Int.natAbs_neg,Int.natAbs_natCast,Nat.gcd_self,Nat.div_self (Nat.factorial_pos n)]
  simp [L,R,OAI.NumberTheory.ABC.radical]

/-- The signed factorial budget: a primitive shift pays only its residual
radical and the actual common-divisor logarithm. -/
theorem primitive_shift_budget (abc : Conjecture) {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0≤C ∧ ∀ (n : ℕ) (r : ℤ), r≠0 → shift n r≠0 →
      L n ≤ C+(1+ε)*((n:ℝ)*ℓ 4+R (shift n r)+primitiveTariff n r) := by
  obtain ⟨C,hC,h⟩ := divided_three_orientations abc hε
  refine ⟨C,hC,?_⟩
  intro n r hr hs
  let x := n.factorial
  let y := shift n r
  let d := r.natAbs
  let g := x.gcd d
  have xp : 0<x := Nat.factorial_pos n
  have yp : 0<y := Nat.pos_of_ne_zero hs
  have dp : 0<d := Int.natAbs_pos.mpr hr
  have cases : x+y=d ∨ y+d=x ∨ x+d=y := by
    dsimp [x,y,d,shift]
    omega
  have gx : g∣x := Nat.gcd_dvd_left _ _
  have gd : g∣d := Nat.gcd_dvd_right _ _
  have gy : g∣y := by
    rcases cases with h₀|h₁|h₂
    · have e : y=d-x := by omega
      rw [e]
      exact Nat.dvd_sub gd gx
    · have e : y=x-d := by omega
      rw [e]
      exact Nat.dvd_sub gx gd
    · exact h₂ ▸ dvd_add gx gd
  have hb := h x y d xp yp dp cases
  change ℓ x ≤ C+ℓ g+(1+ε)*(R (x/g)+R (y/g)+R (d/g)) at hb
  have hR : R (x/g) ≤ (n:ℝ)*ℓ 4 :=
    (R_dvd (Nat.div_dvd_of_dvd gx) xp).trans (factorial_radical_le n)
  have hY := R_dvd (Nat.div_dvd_of_dvd gy) yp
  change ℓ x ≤ C+(1+ε)*((n:ℝ)*ℓ 4+R y+(ℓ g+R (d/g)))
  linarith [mul_le_mul_of_nonneg_left (show
    R (x/g)+R (y/g)+R (d/g) ≤ (n:ℝ)*ℓ 4+R y+R (d/g) by linarith)
    (show 0≤1+ε by linarith),mul_nonneg hε.le (ℓ_nonneg g)]

/-- Prime-power shifts using a prime larger than n have a charge independent
of the exponent, for either sign. -/
theorem primitiveTariff_prime_pow {n p k : ℕ} {r : ℤ}
    (hp : p.Prime) (hn : n<p) (hr : r.natAbs=p^k) :
    primitiveTariff n r ≤ ℓ p := by
  have hg : n.factorial.gcd (p^k)=1 := Nat.gcd_pow_right_of_gcd_eq_one
    (hp.coprime_factorial_of_lt hn).symm
  have hrad : radical (p^k) ∣ p := by
    apply (Nat.prod_primeFactors_dvd_iff hp.ne_zero).mpr
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hdp := hqp.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hq)
    exact hqp.mem_primeFactors hdp hp.ne_zero
  have hR : R (p^k) ≤ ℓ p := ℓ_mono (Nat.le_of_dvd hp.pos hrad)
  simpa [primitiveTariff,hr,hg] using hR

/-- Gcd cost is load-bearing: a half-factorial shift remains n-smooth,
even though the undivided radical of the shift costs only O(n). -/
theorem half_factorial_control (n : ℕ) (hn : 2≤n) :
    ∃ r : ℤ, r≠0 ∧ shift n r=n.factorial/2 ∧
      R r.natAbs ≤ (n:ℝ)*ℓ 4 ∧ Nat.maxPrimeFac (shift n r)≤n ∧
      primitiveTariff n r=ℓ (n.factorial/2) := by
  let q := n.factorial/2
  have hdiv : 2∣n.factorial := Nat.prime_two.dvd_factorial.mpr hn
  have he : q*2=n.factorial := Nat.div_mul_cancel hdiv
  have qp : 0<q := by have := Nat.factorial_pos n; omega
  have qdiv : q∣n.factorial := ⟨2,he.symm⟩
  let r : ℤ := -(q:ℤ)
  have hr : r.natAbs=q := by simp [r]
  have hs : shift n r=q := by unfold shift r; omega
  refine ⟨r,by dsimp [r]; omega,hs,?_,?_,?_⟩
  · rw [hr]
    exact (R_dvd qdiv (Nat.factorial_pos _)).trans (factorial_radical_le n)
  · rw [hs]
    by_cases hq : 1<q
    · exact (Nat.prime_maxPrimeFac_of_one_lt hq).dvd_factorial.mp (Nat.maxPrimeFac_dvd.trans qdiv)
    · exact (Nat.maxPrimeFac_le : q.maxPrimeFac≤q).trans (by omega)
  · rw [primitiveTariff,hr,Nat.gcd_eq_right qdiv,Nat.div_self qp]
    simp [q,R,OAI.NumberTheory.ABC.radical]

/-- Keep the coefficient 1−θ from the actual primorial PNT, replacing only
the shift-size hypothesis by the cheaper primitive tariff. -/
theorem uniform_prime_primitive (abc : Conjecture)
    {θ c : ℝ} (hθ : 0≤θ) (hc : 0<c) (hgap : θ+c<1) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℤ, r≠0 →
      primitiveTariff n r≤θ*L n →
      c*(n:ℝ)*ℓ n < Nat.maxPrimeFac (shift n r) := by
  let A : ℝ := 1+(1-θ-c)/(2*c)
  have hA : 1<A := by
    dsimp [A]
    linarith [div_pos (show 0<1-θ-c by linarith) (show 0<2*c by positivity)]
  have hAeq : 2*c*A=2*c+(1-θ-c) := by
    dsimp [A]
    field_simp
  have hgap' : θ+c*A<1 := by linarith
  let ε := (1-θ-c*A)/2
  have hε : 0<ε := by dsimp [ε]; linarith
  let a := 1-(1+ε)*(θ+c*A)
  have ha : 0<a := by
    have hb := mul_le_mul_of_nonneg_left (show θ+c*A≤1 by linarith) hε.le
    dsimp [a,ε] at *
    nlinarith
  obtain ⟨D,hD,hprim⟩ := primorial_linear_tariff A hA
  obtain ⟨C,hC,hbudget⟩ := primitive_shift_budget abc hε
  let Q := C+(1+ε)*(ℓ 4+D+c*A)
  have Q0 : 0≤Q := by
    dsimp [Q]
    exact add_nonneg hC (mul_nonneg (by linarith)
      (add_nonneg (add_nonneg (ℓ_nonneg 4) hD) (mul_nonneg hc.le (by linarith))))
  have log_unbounded : Tendsto ℓ atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [log_unbounded.eventually_gt_atTop (1+Q/a),
    eventually_ge_atTop (1:ℕ)] with n hn hn1
  have n1 : (1:ℝ)≤n := by exact_mod_cast hn1
  have np : 0<(n:ℝ) := by linarith
  have hlog := (factorial_log_bounds n (by omega)).1
  have hq : Q<(ℓ n-1)*a := (div_lt_iff₀ ha).mp (by linarith)
  have large : (n:ℝ)*Q<a*L n := calc
    _ < (n:ℝ)*((ℓ n-1)*a) := mul_lt_mul_of_pos_left hq np
    _ = a*((n:ℝ)*ℓ n-n) := by ring
    _ ≤ a*L n := mul_le_mul_of_nonneg_left hlog ha.le
  have Lpos : 0<L n := by
    by_contra! h
    linarith [mul_nonneg np.le Q0,mul_nonpos_of_nonneg_of_nonpos ha.le h]
  intro r hr hcost
  have nz : shift n r≠0 := by
    intro he
    rw [primitiveTariff_zero_value he] at hcost
    nlinarith [mul_pos (show 0<1-θ by linarith) Lpos]
  have hrad := (radical_le_prime_cap (shift n r)).trans (hprim _)
  by_contra! hmax
  have hY : R (shift n r) ≤ D+A*(c*(n:ℝ)*ℓ n) := by
    linarith [mul_le_mul_of_nonneg_left hmax (show 0≤A by linarith)]
  have hY' : R (shift n r) ≤ D+A*c*(L n+n) := by
    refine hY.trans ?_
    have hh := mul_le_mul_of_nonneg_left (show (n:ℝ)*ℓ n≤L n+n by linarith)
      (mul_nonneg (show 0≤A by linarith) hc.le)
    linarith
  have hB := hbudget n r hr nz
  have hS := mul_le_mul_of_nonneg_left
    (show (n:ℝ)*ℓ 4+R (shift n r)+primitiveTariff n r ≤
      (n:ℝ)*ℓ 4+D+A*c*(L n+n)+θ*L n by linarith)
    (show 0≤1+ε by linarith)
  have hsmall : a*L n≤C+(1+ε)*((n:ℝ)*ℓ 4+D+A*c*n) := by
    dsimp [a]
    nlinarith
  have hupper : C+(1+ε)*((n:ℝ)*ℓ 4+D+A*c*n) ≤ (n:ℝ)*Q := by
    have h1 := mul_nonneg hC (sub_nonneg.mpr n1)
    have h2 := mul_nonneg hD (sub_nonneg.mpr n1)
    have h3 := mul_nonneg (show 0≤1+ε by linarith) h2
    dsimp [Q]
    nlinarith
  linarith

end FactorialShift
