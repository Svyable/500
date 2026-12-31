module

public import C24.MoreAssembly

/-!
# Direct Clifford word encodings and the exact simultaneous-bias body

The base PSD/trace identities, sign sums and general decoding sufficiency
are imported from Brett Kuprel's Apache-2.0 C24 formalization (pinned
d1830acbfd0310c01cd5891875596ade60c889b3), crediting R. B. Rødgaard.
Unlike the flagged counterexample, the direct encoder requires only
the Clifford summand. It applies when the squared separate-bias
coordinates sum to at most one, including arbitrary anisotropy,
coordinates above one half, and two- or three-bit one-qubit codes.
The converse bounds the actual average biases of every word POVM, hence
also any coordinatewise pointwise guarantee.
-/

open Matrix
open scoped ComplexOrder

@[expose] public noncomputable section

namespace Svyable.Quantum.Direct
open C24

variable {n : ℕ} {d : Type*} [Fintype d] [DecidableEq d]

/-- Density matrix for every input word, with no auxiliary flag. -/
def state (Γ : Fin n → Matrix d d ℂ) (b : Fin n → ℝ) (x : Fin n → Bool) :
    Matrix d d ℂ :=
  (1 / (Fintype.card d : ℝ)) • bloch Γ (fun i => b i * sgn (x i))

theorem state_density {Γ : Fin n → Matrix d d ℂ} (hΓ : IsClifford Γ)
    (hD : 0 < Fintype.card d) {b : Fin n → ℝ} (hb : ∑ i, b i ^ 2 ≤ 1)
    (x : Fin n → Bool) : (state Γ b x).PosSemidef ∧ (state Γ b x).trace = 1 := by
  constructor
  · exact (bloch_posSemidef hΓ (by simpa only [mul_pow,sgn_sq,mul_one] using hb :
      ∑ i, (b i * sgn (x i)) ^ 2 ≤ 1)).smul (by positivity)
  · have hD' : (Fintype.card d : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
    rw [state, trace_smul, trace_bloch hΓ, Complex.real_smul]
    push_cast
    field_simp

/-- Separate readout for bit i is the binary Clifford observable. -/
def test (Γ : Fin n → Matrix d d ℂ) (i : Fin n) (c : Bool) : Matrix d d ℂ :=
  (1/2 : ℝ) • bloch Γ (Pi.single i (sgn c))

theorem test_povm {Γ : Fin n → Matrix d d ℂ} (hΓ : IsClifford Γ) (i : Fin n) :
    IsPOVM (test Γ i) := by
  constructor
  · intro c
    apply (bloch_posSemidef hΓ (v := Pi.single i (sgn c)) ?_).smul (by norm_num)
    simp [Pi.single_apply, ite_pow, sgn_sq]
  · simp only [test, ← Finset.smul_sum]
    rw [sum_bloch (v := fun c => Pi.single i (sgn c)) (by
      intro j
      rw [Fintype.sum_bool]
      by_cases e : j=i
      · subst e; simp
      · simp [e])]
    simp [smul_smul]

theorem test_probability {Γ : Fin n → Matrix d d ℂ} (hΓ : IsClifford Γ)
    (hD : 0 < Fintype.card d) (b : Fin n → ℝ) (x : Fin n → Bool) (i : Fin n) (c : Bool) :
    (test Γ i c * state Γ b x).trace.re = (1 + sgn c * (b i * sgn (x i))) / 2 := by
  have hD' : (Fintype.card d : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [test,state,smul_mul_smul_comm,trace_smul,Complex.smul_re,trace_bloch_mul hΓ,
    Complex.ofReal_re]
  have h : ∑ j, (Pi.single i (sgn c) : Fin n → ℝ) j * (b j * sgn (x j)) =
      sgn c * (b i * sgn (x i)) := by
    simp [Pi.single_apply]
  rw [h]
  simp only [smul_eq_mul]
  field_simp

theorem test_bias {Γ : Fin n → Matrix d d ℂ} (hΓ : IsClifford Γ)
    (hD : 0 < Fintype.card d) (b : Fin n → ℝ) (x : Fin n → Bool) (i : Fin n) :
    (test Γ i (x i) * state Γ b x).trace.re -
      (test Γ i (!x i) * state Γ b x).trace.re = b i := by
  rw [test_probability hΓ hD,test_probability hΓ hD,sgn_not]
  calc
    _ = b i * (sgn (x i))^2 := by ring
    _ = b i := by rw [sgn_sq,mul_one]

/-- The normalized Clifford moment of any word measurement, before
multiplication by the state's separate biases. -/
def moment (Γ : Fin n → Matrix d d ℂ) (Q : (Fin n → Bool) → Matrix d d ℂ)
    (i : Fin n) : ℝ :=
  (∑ y, sgn (y i) * (Q y * Γ i).trace.re) / Fintype.card d

private theorem trace_total {Q : (Fin n → Bool) → Matrix d d ℂ} (hQ : IsPOVM Q) :
    ∑ y, (Q y).trace.re = Fintype.card d := by
  rw [← Complex.re_sum, ← trace_sum, hQ.sum_eq_one, trace_one]
  simp

/-- A single word POVM cannot put its normalized Clifford moments
outside the Euclidean unit ball, even when some moments are negative. -/
theorem moment_ball {Γ : Fin n → Matrix d d ℂ} (hΓ : IsClifford Γ)
    (hD : 0 < Fintype.card d) {Q : (Fin n → Bool) → Matrix d d ℂ} (hQ : IsPOVM Q) :
    ∑ i, moment Γ Q i ^ 2 ≤ 1 := by
  have hD' : (0 : ℝ) < Fintype.card d := by exact_mod_cast hD
  let v := moment Γ Q
  set S := ∑ j, v j ^ 2 with hS
  change S ≤ 1
  have h7 : ∀ y, ∑ j, (v j * sgn (y j)) * (Q y * Γ j).trace.re ≤
      √S * (Q y).trace.re := by
    intro y
    have h8 := trace_mul_sum_le hΓ (hQ.posSemidef y) fun j => v j * sgn (y j)
    simpa only [mul_pow, sgn_sq, mul_one,hS] using h8
  have h9 : S ≤ √S := by
    calc S = ∑ j, v j * v j := by simp only [hS, sq]
      _ = ∑ j, v j * ((∑ y, sgn (y j) * (Q y * Γ j).trace.re) / Fintype.card d) := rfl
      _ = (∑ y, ∑ j, (v j * sgn (y j)) * (Q y * Γ j).trace.re) / Fintype.card d := by
          simp only [Finset.sum_div, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun j _ => by ring
      _ ≤ (∑ y, √S * (Q y).trace.re) / Fintype.card d :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ => h7 y) hD'.le
      _ = √S := by
          rw [← Finset.mul_sum, trace_total hQ]
          field_simp
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hsq := Real.sq_sqrt hS0
  have hr := Real.sqrt_nonneg S
  nlinarith

private theorem signed_trace_sum (Γ : Fin n → Matrix d d ℂ) (b : Fin n → ℝ)
    (F : Matrix d d ℂ) (j : Fin n) :
    ∑ x : Fin n → Bool, sgn (x j) * (F * state Γ b x).trace.re =
      (1 / (Fintype.card d : ℝ)) * (2 ^ n * (b j * (F * Γ j).trace.re)) := by
  calc
    _ = (1 / (Fintype.card d : ℝ)) * (∑ x : Fin n → Bool,
          (sgn (x j) * F.trace.re + ∑ i, (sgn (x j) * sgn (x i)) *
            (b i * (F * Γ i).trace.re))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [state,Matrix.mul_smul,trace_smul,Complex.smul_re,trace_mul_bloch_re,smul_eq_mul]
      -- Distribute the common sign through the Bloch expansion.
      have eq : ∑ i, sgn (x j) * (b i * sgn (x i) * (F * Γ i).trace.re) =
          ∑ i, (sgn (x j) * sgn (x i)) * (b i * (F * Γ i).trace.re) := by
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [← eq, ← Finset.mul_sum]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_mul, sum_sgn_n,zero_mul,zero_add,
        Finset.sum_comm]
      simp_rw [← Finset.sum_mul,sum_sgn_mul_sgn_n]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ h
        simp [Ne.symm h]
      · simp

/-- Exact uniform-input average of the actual word-decoding bias. -/
theorem average_bias {Γ : Fin n → Matrix d d ℂ} (hΓ : IsClifford Γ)
    (hD : 0 < Fintype.card d) {b : Fin n → ℝ} (hb : ∑ i, b i ^ 2 ≤ 1)
    {Q : (Fin n → Bool) → Matrix d d ℂ} (hQ : IsPOVM Q) (j : Fin n) :
    (∑ x, bias Q (state Γ b) x j) / (2 ^ n : ℝ) = b j * moment Γ Q j := by
  have hD' : (Fintype.card d : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have h2 : (2 ^ n : ℝ) ≠ 0 := by positivity
  have s : ∑ x, bias Q (state Γ b) x j =
      ∑ y, sgn (y j) * ∑ x, sgn (x j) * (Q y * state Γ b x).trace.re := by
    simp_rw [bias_eq_sum hQ.sum_eq_one (state_density hΓ hD hb _).2]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [s]
  simp_rw [signed_trace_sum]
  rw [moment]
  simp only [Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro y _
  field_simp

/-- On this direct family only, every coordinatewise uniform-input
average is attainable pointwise, without losing anything, even if the
original moment was negative. This is not a claim for all QRACs. -/
theorem equalize_average {Γ : Fin n → Matrix d d ℂ} (hΓ : IsClifford Γ)
    (hD : 0 < Fintype.card d) {b : Fin n → ℝ} (hb : ∑ i,b i^2≤1)
    {Q : (Fin n → Bool) → Matrix d d ℂ} (hQ : IsPOVM Q) :
    ∃ Q' : (Fin n → Bool) → Matrix d d ℂ, IsPOVM Q' ∧
      ∀ x i, bias Q' (state Γ b) x i=
        (∑ z,bias Q (state Γ b) z i)/(2^n:ℝ) := by
  obtain ⟨Q',hQ',heq⟩ := sufficiency (fun x=>(state_density hΓ hD hb x).2)
    (fun i=>test_povm hΓ i) (moment_ball hΓ hD hQ)
  refine ⟨Q',hQ',fun x i=>?_⟩
  rw [heq,test_bias hΓ hD,average_bias hΓ hD hb hQ]
  ring

/-- Every nonnegative coordinatewise guarantee is bounded by the
unit-ball budget, and zero separate-bias coordinates must have
zero simultaneous target. Division by zero in Lean is not used to hide
the latter requirement. -/
theorem converse {Γ : Fin n → Matrix d d ℂ} (hΓ : IsClifford Γ)
    (hD : 0 < Fintype.card d) {b t : Fin n → ℝ} (hb0 : ∀ i,0≤b i)
    (hb : ∑ i, b i ^ 2 ≤ 1) (ht : ∀ i,0≤t i)
    {Q : (Fin n → Bool) → Matrix d d ℂ} (hQ : IsPOVM Q)
    (hQt : ∀ x i,t i ≤ bias Q (state Γ b) x i) :
    (∀ i,b i=0 → t i=0) ∧ ∑ i,(t i / b i)^2≤1 := by
  have avg (i : Fin n) : t i≤b i * moment Γ Q i := by
    have h := Finset.sum_le_sum (fun x (_ : x∈Finset.univ) => hQt x i)
    simp at h
    have p : (0 : ℝ)<2^n := by positivity
    have k := (le_div_iff₀ p).2 (show t i*(2^n:ℝ)≤∑ x,bias Q (state Γ b) x i by
      simpa [mul_comm] using h)
    rwa [average_bias hΓ hD hb hQ] at k
  constructor
  · intro i hi
    have h := avg i
    rw [hi,zero_mul] at h
    linarith [ht i]
  · calc
      _ ≤ ∑ i,moment Γ Q i ^ 2 := Finset.sum_le_sum fun i _ => by
        by_cases z : b i=0
        · simp [z,sq_nonneg]
        have pos : 0<b i := lt_of_le_of_ne (hb0 i) (Ne.symm z)
        have k : t i / b i ≤  moment Γ Q i := (div_le_iff₀ pos).2 (by simpa [mul_comm] using avg i)
        exact sq_le_sq' (by linarith [div_nonneg (ht i) (hb0 i)]) k
      _ ≤ 1 := moment_ball hΓ hD hQ

/-- Conversely every such budget vector is attained on every input,
using the *same* word measurement. -/
theorem attainable {Γ : Fin n → Matrix d d ℂ} (hΓ : IsClifford Γ)
    (hD : 0 < Fintype.card d) {b t : Fin n → ℝ} (hb : ∑ i,b i^2≤1)
    (hz : ∀ i,b i=0 → t i=0) (hS : ∑ i,(t i/b i)^2≤1) :
    ∃ Q : (Fin n → Bool) → Matrix d d ℂ, IsPOVM Q ∧
      ∀ x i, bias Q (state Γ b) x i=t i := by
  obtain ⟨Q,hQ,heq⟩ := sufficiency (fun x => (state_density hΓ hD hb x).2)
    (fun i=>test_povm hΓ i) hS
  refine ⟨Q,hQ,fun x i=>?_⟩
  rw [heq,test_bias hΓ hD]
  by_cases z : b i=0
  · simp [z,hz i z]
  field_simp

/-- Exact pointwise simultaneous-bias region of the single direct encoder. -/
theorem exact_region {Γ : Fin n → Matrix d d ℂ} (hΓ : IsClifford Γ)
    (hD : 0 < Fintype.card d) {b t : Fin n → ℝ} (hb0 : ∀ i,0≤b i)
    (hb : ∑ i,b i^2≤1) (ht : ∀ i,0≤t i) :
    (∃ Q : (Fin n → Bool) → Matrix d d ℂ, IsPOVM Q ∧
      ∀ x i,t i≤bias Q (state Γ b) x i) ↔
    (∀ i,b i=0 → t i=0) ∧ ∑ i,(t i/b i)^2≤1 := by
  constructor
  · rintro ⟨Q,hQ,hQt⟩
    exact converse hΓ hD hb0 hb ht hQ hQt
  · rintro ⟨hz,hS⟩
    obtain ⟨Q,hQ,hQt⟩ := attainable hΓ hD hb hz hS
    exact ⟨Q,hQ,fun x i=>le_of_eq (hQt x i).symm⟩

/-- The realizing code fits in floor(n/2) qubits for every n≥2,
not n−1 qubits. Zero coordinates remain genuine constraints. -/
theorem half_qubit_encoder {n : ℕ} (hn : 2≤n)
    {b : Fin n → ℝ} (hb0 : ∀ i,0≤b i) (hb : ∑ i,b i^2≤1) :
    ∃ ρ : (Fin n → Bool) → Matrix (Fin (n/2) → Bool) (Fin (n/2) → Bool) ℂ,
      HasSeparateBiases n (n/2) b ρ ∧
      ∀ t : Fin n → ℝ, (∀ i,0≤t i) →
        ((∃ Q : (Fin n → Bool) → Matrix (Fin (n/2) → Bool) (Fin (n/2) → Bool) ℂ,
          IsPOVM Q ∧ ∀ x i,t i≤bias Q ρ x i) ↔
          (∀ i,b i=0 → t i=0) ∧ ∑ i,(t i/b i)^2≤1) := by
  obtain ⟨Γ,hΓ⟩ := exists_clifford_n hn
  let e : (Fin (n/2) → Bool) ≃ Fin (2^(n/2)) :=
    Fintype.equivOfCardEq (by simp)
  let A := fun i=> (Γ i).submatrix e e
  have hA : IsClifford A := hΓ.reindex e
  have hD : 0<Fintype.card (Fin (n/2) → Bool) := by simp
  refine ⟨state A b,⟨fun x=>state_density hA hD hb x,fun i=>?_⟩,fun t ht=>?_⟩
  · exact ⟨test A i,test_povm hA i,fun x=>le_of_eq (test_bias hA hD b x i).symm⟩
  · exact exact_region hA hD hb0 hb ht

/-- Therefore the universal guarantee is exact already at this smaller
budget for strictly positive b, by the donor's general sufficiency. -/
theorem guaranteed_half_qubits {n : ℕ} (hn : 2≤n) {b t : Fin n → ℝ}
    (hb : ∀ i,0<b i) (hnorm : ∑ i,b i^2≤1) (ht : ∀ i,0≤t i) :
    GuaranteedOn n (n/2) b t ↔ ∑ i,(t i/b i)^2≤1 := by
  constructor
  · intro h
    obtain ⟨ρ,hρ,region⟩ := half_qubit_encoder hn (fun i=>(hb i).le) hnorm
    exact ((region t ht).1 (h ρ hρ)).2
  · exact guaranteedOn_of_sum_le hb ht

/-- The universal guarantee, including inactive coordinates where b=0.
The support clause is necessary independently of Lean's total division. -/
theorem guaranteed_half_qubits_with_zeros {n : ℕ} (hn : 2≤n)
    {b t : Fin n → ℝ} (hb0 : ∀ i,0≤b i) (hnorm : ∑ i,b i^2≤1) (ht : ∀ i,0≤t i) :
    GuaranteedOn n (n/2) b t ↔
      (∀ i,b i=0 → t i=0) ∧ ∑ i,(t i/b i)^2≤1 := by
  constructor
  · intro h
    obtain ⟨ρ,hρ,region⟩ := half_qubit_encoder hn hb0 hnorm
    exact (region t ht).1 (h ρ hρ)
  · rintro ⟨hz,hS⟩ ρ hρ
    choose M hM hMb using hρ.decodable
    obtain ⟨Q,hQ,heq⟩ := sufficiency (fun x=>(hρ.density x).2) hM hS
    refine ⟨Q,hQ,fun x i=>?_⟩
    rw [heq]
    by_cases z : b i=0
    · simp [z,hz i z]
    calc
      t i = (t i/b i)*b i := by field_simp
      _ ≤ (t i/b i)*((M i (x i)*ρ x).trace.re-(M i (!x i)*ρ x).trace.re) :=
        mul_le_mul_of_nonneg_left (hMb i x) (div_nonneg (ht i) (hb0 i))

/-- On one qubit, a unit-length encoding Bloch vector is a pure density
operator in the algebraic sense: trace one and matrix idempotence. -/
theorem one_qubit_pure {Γ : Fin n → Matrix d d ℂ} (hΓ : IsClifford Γ)
    (hD : Fintype.card d=2) {b : Fin n → ℝ} (hb : ∑ i,b i^2=1)
    (x : Fin n → Bool) :
    state Γ b x * state Γ b x = state Γ b x := by
  let H := ∑ i, (b i * sgn (x i)) • Γ i
  have hsq : H*H=1 := by
    change (∑ i, (b i*sgn (x i)) • Γ i)*(∑ i, (b i*sgn (x i)) • Γ i)=1
    rw [hΓ.sq]
    simp only [mul_pow,sgn_sq,mul_one,hb,one_smul]
  change (1/(Fintype.card d:ℝ)) • (1+H) *
    ((1/(Fintype.card d:ℝ)) • (1+H)) =
    (1/(Fintype.card d:ℝ)) • (1+H)
  rw [hD, smul_mul_smul_comm,add_mul,mul_add,mul_add,
    Matrix.one_mul,Matrix.mul_one,Matrix.one_mul,hsq]
  module

/-- Actual one-qubit pure-state QRACs for n=2 or 3 and a unit
Bloch-vector length realize the exact anisotropic simultaneous region. -/
theorem pure_one_qubit_region {n : ℕ} (hn : 2≤n) (hn3 : n≤3)
    {b : Fin n → ℝ} (hb0 : ∀ i,0≤b i) (hb : ∑ i,b i^2=1) :
    ∃ ρ : (Fin n → Bool) → Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ,
      HasSeparateBiases n 1 b ρ ∧ (∀ x,ρ x*ρ x=ρ x) ∧
      ∀ t : Fin n → ℝ, (∀ i,0≤t i) →
        ((∃ Q : (Fin n → Bool) → Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ,
          IsPOVM Q ∧ ∀ x i,t i ≤ bias Q ρ x i) ↔
          (∀ i,b i=0 → t i=0) ∧ ∑ i,(t i/b i)^2≤1) := by
  have hhalf : n/2=1 := by omega
  obtain ⟨Γ,hΓ⟩ := exists_clifford_n hn
  let e : (Fin 1 → Bool) ≃ Fin (2^(n/2)) :=
    Fintype.equivOfCardEq (by simp [hhalf])
  let A := fun i=> (Γ i).submatrix e e
  have hA : IsClifford A := hΓ.reindex e
  have hD : 0<Fintype.card (Fin 1 → Bool) := by simp
  have hd : Fintype.card (Fin 1 → Bool)=2 := by simp
  refine ⟨state A b,⟨fun x=>state_density hA hD hb.le x,fun i=>?_⟩,
    fun x=>one_qubit_pure hA hd hb x,fun t ht=>?_⟩
  · exact ⟨test A i,test_povm hA i,fun x=>le_of_eq (test_bias hA hD b x i).symm⟩
  · exact exact_region hA hD hb0 hb.le ht

/-- The exact one-qubit anisotropic two-bit client lies outside both
the donor's small-bias box and the pairwise-sum-at-most-one domain. -/
theorem two_bit_anisotropic :
    ¬ GuaranteedOn 2 1 ![(3/5 : ℝ),(4/5 : ℝ)] ![(9/20 : ℝ),(3/5 : ℝ)] ∧
      GuaranteedOn 2 1 ![(3/5 : ℝ),(4/5 : ℝ)] ![(21/50 : ℝ),(14/25 : ℝ)] := by
  have hb (i : Fin 2) : 0<(![(3/5 : ℝ),(4/5 : ℝ)] : Fin 2→ℝ) i := by
    fin_cases i <;> norm_num
  have hn : ∑ i, (![(3/5 : ℝ),(4/5 : ℝ)] : Fin 2→ℝ) i ^ 2≤1 := by
    norm_num [Fin.sum_univ_two]
  constructor
  · rw [guaranteed_half_qubits (n:=2) (by decide) hb hn
      (by intro i; fin_cases i <;> norm_num)]
    norm_num [Fin.sum_univ_two]
  · rw [guaranteed_half_qubits (n:=2) (by decide) hb hn
      (by intro i; fin_cases i <;> norm_num)]
    norm_num [Fin.sum_univ_two]

end Svyable.Quantum.Direct

#print axioms Svyable.Quantum.Direct.state_density
#print axioms Svyable.Quantum.Direct.test_povm
#print axioms Svyable.Quantum.Direct.test_bias
#print axioms Svyable.Quantum.Direct.moment_ball
#print axioms Svyable.Quantum.Direct.average_bias
#print axioms Svyable.Quantum.Direct.equalize_average
#print axioms Svyable.Quantum.Direct.converse
#print axioms Svyable.Quantum.Direct.attainable
#print axioms Svyable.Quantum.Direct.exact_region
#print axioms Svyable.Quantum.Direct.half_qubit_encoder
#print axioms Svyable.Quantum.Direct.guaranteed_half_qubits
#print axioms Svyable.Quantum.Direct.guaranteed_half_qubits_with_zeros
#print axioms Svyable.Quantum.Direct.one_qubit_pure
#print axioms Svyable.Quantum.Direct.pure_one_qubit_region
#print axioms Svyable.Quantum.Direct.two_bit_anisotropic
