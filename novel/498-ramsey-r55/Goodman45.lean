import Ramsey498

/-!
# Atlas #498 — Goodman dichotomy split for the order-3 orbit family at 45

Exact labels (read first):

* **PURE (Lean, this file):** the arithmetic dichotomy at `n = 45`
  (`goodman_dichotomy`): given 45 degrees and 990 monochromatic
  codegrees satisfying Goodman's identity
  `2 * Σc = 19800 + 3 * Σ(d - 22)(d - 22)`, either some codegree is `≥ 11`
  or every degree is `22` and every codegree is `10` (the conference
  parameters `srg(45,22,10,11)`).  Also the orbit-family formulas:
  phase-independent degree (`redDeg_eq_orbitDeg`), the internal-pair
  codegree formula (`internalCodeg_eq`), and the summed cross-pair
  identity (`cross_sum_eq`, equation ★ in the README).  Core Lean
  only, no Mathlib, no admissions, no native decision procedure.
* **Classical / imported (hypotheses, never Lean premises smuggled
  in):** Goodman's identity itself (Goodman 1959; the dichotomy
  formulation is Proposition 3.1 of spectral_interlacer,
  "Local structure of a hypothetical (5,5)-good conference graph on
  45 vertices", rStation 2026, unrefereed — credited, not ours);
  `R(4,5) = 25` (degree window `[20,24]`, search pruning only);
  `R(3,5) = 14` (codegree `≤ 13`, search pruning only).
* **Computational (README / `goodman_sat.py` / `cert_goodman.json`):**
  the split SAT search.  A timeout is UNKNOWN, never UNSAT.
  `R(5,5)` is **not** solved by this file; the published window
  `43 ≤ R(5,5) ≤ 46` (Exoo; Angeltveit–McKay) is unchanged unless a
  (5,5)-good coloring at 43–45 is exhibited and kernel-checked.
-/

namespace Ramsey498

/-! ## List-sum helpers (core Lean) -/

theorem length_succ_mul (n : Nat) (b : Int) :
    ((n + 1 : Nat) : Int) * b = n * b + b := by
  have hc : ((n + 1 : Nat) : Int) = n + 1 := by simp
  rw [hc, Int.add_mul, Int.one_mul]

theorem sum_le_length_mul {l : List Int} {b : Int}
    (h : ∀ x ∈ l, x ≤ b) : l.sum ≤ l.length * b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [List.sum_cons, List.length_cons]
    have h2 := ih h.2
    rw [length_succ_mul]
    omega

theorem eq_of_sum_eq_length_mul {l : List Int} {b : Int}
    (h : ∀ x ∈ l, x ≤ b) (hsum : l.sum = l.length * b) :
    ∀ x ∈ l, x = b := by
  induction l with
  | nil => intro x hx; simp at hx
  | cons a l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [List.sum_cons, List.length_cons] at hsum
    rw [length_succ_mul] at hsum
    have hle := sum_le_length_mul h.2
    have ha : a = b := by omega
    have hl : l.sum = l.length * b := by omega
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ha
    · exact ih h.2 hl x hx

theorem sum_nonneg_of_nonneg {l : List Int}
    (h : ∀ x ∈ l, 0 ≤ x) : 0 ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [List.sum_cons]
    have := ih h.2
    omega

theorem sum_eq_zero_of_nonneg {l : List Int}
    (h : ∀ x ∈ l, 0 ≤ x) (hsum : l.sum = 0) :
    ∀ x ∈ l, x = 0 := by
  induction l with
  | nil => intro x hx; simp at hx
  | cons a l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [List.sum_cons] at hsum
    have htail := sum_nonneg_of_nonneg h.2
    have ha : a = 0 := by omega
    have hl : l.sum = 0 := by omega
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ha
    · exact ih h.2 hl x hx

theorem mul_self_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have h2 : 0 ≤ (-x) * (-x) := Int.mul_nonneg (by omega) (by omega)
    rwa [Int.neg_mul_neg] at h2

theorem one_le_mul_self {x : Int} (h : x ≠ 0) : 1 ≤ x * x := by
  rcases Int.lt_or_lt_of_ne h with h1 | h1
  · have h3 : (1 : Int) ≤ (-x) * (-x) := by
      have h4 : (-x) * 1 ≤ (-x) * (-x) :=
        Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    rwa [Int.neg_mul_neg] at h3
  · have h4 : x * 1 ≤ x * x :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega

/-! ## The Goodman dichotomy at 45 (arithmetic core)

Goodman's identity, in the form used here: for a red/blue coloring
of `K₄₅` with red degrees `dᵥ` and monochromatic codegrees `c`
(one per pair; common red neighbours for a red pair, common blue
neighbours for a blue pair),

  `Σ_pairs c = 3 * T`,  `T = C(45,3) - ½ Σ dᵥ(44 - dᵥ)
                        = 3300 + ½ Σ (dᵥ - 22)²`,

so `2 * Σc = 19800 + 3 * Σ (dᵥ - 22)(dᵥ - 22)`.  The identity is the
classical input (hypothesis `hid` below); what Lean proves is the
dichotomy it forces. -/

/-- **Goodman dichotomy (PURE arithmetic).**  Given 45 degrees and
990 codegrees satisfying Goodman's identity, either some codegree
is at least 11 (the witness branch: then `11 ≤ c ≤ 13` in a
(5,5)-good coloring, by the imported `R(3,5) = 14`), or every
degree is 22 and every codegree is 10 (the conference branch). -/
theorem goodman_dichotomy {ds cs : List Int}
    (_hds : ds.length = 45) (hcs : cs.length = 990)
    (hid : 2 * cs.sum = 19800 + 3 * (ds.map (fun d => (d - 22) * (d - 22))).sum) :
    (∃ c ∈ cs, 11 ≤ c) ∨
      ((∀ d ∈ ds, d = 22) ∧ (∀ c ∈ cs, c = 10)) := by
  by_cases hw : ∃ c ∈ cs, 11 ≤ c
  · exact Or.inl hw
  · right
    have hcle : ∀ c ∈ cs, c ≤ 10 := by
      intro c hc
      by_cases hc11 : 11 ≤ c
      · exact absurd ⟨c, hc, hc11⟩ hw
      · omega
    have hsum_le : cs.sum ≤ 9900 := by
      have h := sum_le_length_mul hcle
      rw [hcs] at h
      omega
    have hsq_nonneg : ∀ x ∈ ds.map (fun d => (d - 22) * (d - 22)), 0 ≤ x := by
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨d, _, rfl⟩ := hx
      exact mul_self_nonneg _
    have hsq_sum_nonneg : 0 ≤ (ds.map (fun d => (d - 22) * (d - 22))).sum :=
      sum_nonneg_of_nonneg hsq_nonneg
    have hcs_sum : cs.sum = 9900 := by omega
    have hsq_sum : (ds.map (fun d => (d - 22) * (d - 22))).sum = 0 := by omega
    constructor
    · intro d hd
      have h0 := sum_eq_zero_of_nonneg hsq_nonneg hsq_sum ((d - 22) * (d - 22))
        (List.mem_map.mpr ⟨d, hd, rfl⟩)
      have : d - 22 = 0 := by
        by_cases hne : d - 22 = 0
        · exact hne
        · have h1 : 1 ≤ (d - 22) * (d - 22) := one_le_mul_self hne
          omega
      omega
    · have h := eq_of_sum_eq_length_mul hcle (by rw [hcs]; omega)
      exact h

/-! ## Orbit-family formulas

Vertices are `(orbit, phase)`, encoded `3 * i + p`, `i < 15`,
`p < 3`, as in `Ramsey498.lean`.  `bitN cert k` is the `k`-th
certificate bit as a natural number. -/

/-- Certificate bit as a natural number (`1` = red). -/
def bitN (cert k : Nat) : Nat := if cert.testBit k then 1 else 0

theorem bitN_le_one (cert k : Nat) : bitN cert k ≤ 1 := by
  unfold bitN
  split <;> omega

/-- Pattern bit: color of the edge `(i,0) — (j,d)`.  For `i ≠ j`
the three values `d = 0,1,2` are the three phase-difference
classes between orbits `i` and `j`. -/
def pat (cert i j d : Nat) : Nat := bitN cert (orbitVar (3 * i) (3 * j + d))

/-- Internal-triangle bit of orbit `i`. -/
def zBit (cert i : Nat) : Nat := bitN cert i

/-- `sᵢⱼ`: number of red phase-difference classes between orbits
`i ≠ j`, in `[0,3]`. -/
def sPat (cert i j : Nat) : Nat :=
  pat cert i j 0 + pat cert i j 1 + pat cert i j 2

theorem sPat_le_three (cert i j : Nat) : sPat cert i j ≤ 3 := by
  unfold sPat
  have h0 := bitN_le_one cert (orbitVar (3 * i) (3 * j + 0))
  have h1 := bitN_le_one cert (orbitVar (3 * i) (3 * j + 1))
  have h2 := bitN_le_one cert (orbitVar (3 * i) (3 * j + 2))
  unfold pat
  omega

theorem perm_sum_map {f : Nat → Nat} {l₁ l₂ : List Nat}
    (h : List.Perm l₁ l₂) : (l₁.map f).sum = (l₂.map f).sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp [Nat.add_left_comm]
  | trans _ _ ih₁ ih₂ => rw [ih₁, ih₂]

theorem sum_flatMap_map (f : Nat → Nat) (g : Nat → List Nat) (l : List Nat) :
    ((l.flatMap g).map f).sum = (l.map (fun x => ((g x).map f).sum)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons]
    rw [ih]

theorem sum_map_congr {f g : Nat → Nat} {l : List Nat}
    (h : ∀ x ∈ l, f x = g x) : (l.map f).sum = (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [List.map_cons, List.sum_cons]
    rw [h.1, ih h.2]

/-- Red degree of vertex `v` in the orbit coloring. -/
def redDeg (cert v : Nat) : Nat :=
  (((List.range 45).filter (fun w => w != v)).map
    (fun w => bitN cert (orbitVar v w))).sum

/-- Orbit degree formula value: `2zᵢ + Σ_{j≠i} sᵢⱼ`. -/
def orbitDeg (cert i : Nat) : Nat :=
  2 * zBit cert i +
    (((List.range 15).filter (fun j => j != i)).map
      (fun j => sPat cert i j)).sum

/-- **Degree formula (PURE).**  Every vertex of orbit `i` has red
degree `2zᵢ + Σ_{j≠i} sᵢⱼ`, independent of phase.  The index lists
are permutations, checked by kernel `decide` on the 45 concrete
cases; no certificate bits are evaluated. -/
theorem redDeg_eq_orbitDeg {cert i p : Nat} (hi : i < 15) (hp : p < 3) :
    redDeg cert (3 * i + p) = orbitDeg cert i := by
  have hperm : ∀ i : Nat, i < 15 → ∀ p : Nat, p < 3 →
      List.Perm
        (((List.range 45).filter (fun w => w != 3 * i + p)).map
          (fun w => orbitVar (3 * i + p) w))
        ([i, i] ++ ((List.range 15).filter (fun j => j != i)).flatMap
          (fun j => [orbitVar (3 * i) (3 * j + 0),
                     orbitVar (3 * i) (3 * j + 1),
                     orbitVar (3 * i) (3 * j + 2)])) := by
    decide
  unfold redDeg orbitDeg zBit sPat pat
  rw [show (((List.range 45).filter (fun w => w != 3 * i + p)).map
        (fun w => bitN cert (orbitVar (3 * i + p) w)))
      = ((((List.range 45).filter (fun w => w != 3 * i + p)).map
          (fun w => orbitVar (3 * i + p) w)).map (bitN cert)) from by
    rw [List.map_map]; rfl]
  rw [perm_sum_map (hperm i hi p hp)]
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  rw [sum_flatMap_map]
  congr 1
  · omega
  · apply sum_map_congr
    intro j _
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega


/-! ## Codegree formulas -/

/-- Monochromatic codegree of the pair `{u,v}`: common neighbours
in the colour of the edge `uv`. -/
def monoCodeg (cert u v : Nat) : Nat :=
  ((List.range 45).map (fun w =>
    if w = u ∨ w = v then 0
    else if orbitRed cert u w = orbitRed cert u v ∧
        orbitRed cert v w = orbitRed cert u v then 1 else 0)).sum

/-- Common red neighbours of `u` and `v`. -/
def commonRed (cert u v : Nat) : Nat :=
  ((List.range 45).map (fun w =>
    if w = u ∨ w = v then 0
    else bitN cert (orbitVar u w) * bitN cert (orbitVar v w))).sum

/-- Adjacent-pair count of a 3-bit pattern: `xy + yz + zx`, which
for bits is `C(s,2)` where `s = x + y + z`. -/
def pairCount (x y z : Nat) : Nat := x * y + y * z + z * x

theorem sum_add_map {f g : Nat → Nat} {l : List Nat} :
    (l.map f).sum + (l.map g).sum = (l.map (fun x => f x + g x)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    omega

theorem range45_grouped :
    List.range 45 = (List.range 15).flatMap
      (fun j => [3 * j + 0, 3 * j + 1, 3 * j + 2]) := by decide

theorem sum_range15_split {f : Nat → Nat} {i : Nat} (hi : i < 15) :
    ((List.range 15).map f).sum
      = f i + (((List.range 15).filter (fun j => j != i)).map f).sum := by
  have hperm : ∀ i : Nat, i < 15 →
      List.Perm (List.range 15)
        (i :: (List.range 15).filter (fun j => j != i)) := by decide
  rw [perm_sum_map (hperm i hi)]
  simp

theorem orbitVar_internal {i p q : Nat} (hp : p < 3) (hq : q < 3) :
    orbitVar (3 * i + p) (3 * i + q) = i := by
  unfold orbitVar
  have h1 : (3 * i + p) / 3 = i := by omega
  have h2 : (3 * i + q) / 3 = i := by omega
  simp [h1, h2]

theorem orbitRed_internal {cert i p q : Nat} (hp : p < 3) (hq : q < 3) :
    orbitRed cert (3 * i + p) (3 * i + q) = cert.testBit i := by
  unfold orbitRed
  rw [orbitVar_internal hp hq]

/-- **Internal codegree formula (PURE).**  For the internal pair
`{(i,0),(i,1)}`, the monochromatic codegree is `1` (the third
vertex of the orbit) plus, over each other orbit `j`, the
adjacent-pair count of the pattern `eᵢⱼ·` if `zᵢ` is red, or of
its complement if `zᵢ` is blue.  In particular a witness internal
pair (`c ≥ 11`) forces the pair-count sum to be at least `10`,
and the conference case (`c = 10`) forces it to be exactly `9`. -/
theorem internalCodeg_eq {cert i : Nat} (hi : i < 15) :
    monoCodeg cert (3 * i) (3 * i + 1)
      = 1 + (((List.range 15).filter (fun j => j != i)).map (fun j =>
          if zBit cert i = 1
          then pairCount (pat cert i j 0) (pat cert i j 1) (pat cert i j 2)
          else pairCount (1 - pat cert i j 0) (1 - pat cert i j 1)
            (1 - pat cert i j 2))).sum := by
  have hshift : ∀ i : Nat, i < 15 → ∀ j : Nat, j < 15 → ∀ q : Nat, q < 3 →
      orbitVar (3 * i + 1) (3 * j + q)
        = orbitVar (3 * i) (3 * j + (q + 2) % 3) := by decide
  unfold monoCodeg
  rw [range45_grouped, sum_flatMap_map, sum_range15_split hi]
  congr 1
  · -- orbit i itself: only the third vertex contributes, with value 1
    have hzi : orbitRed cert (3 * i) (3 * i + 1) = cert.testBit i := by
      have h := orbitRed_internal (cert := cert) (i := i) (p := 0) (q := 1)
        (by omega) (by omega)
      simpa using h
    have hz1 : orbitRed cert (3 * i) (3 * i + 2) = cert.testBit i := by
      have h := orbitRed_internal (cert := cert) (i := i) (p := 0) (q := 2)
        (by omega) (by omega)
      simpa using h
    have hz2 : orbitRed cert (3 * i + 1) (3 * i + 2) = cert.testBit i :=
      orbitRed_internal (by omega) (by omega)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [hzi, hz1, hz2]
    simp
  · apply sum_map_congr
    intro j hj
    simp only [List.mem_filter, List.mem_range] at hj
    have hj15 : j < 15 := hj.1
    have hji : j ≠ i := by
      have h := hj.2
      simp only [bne_iff_ne] at h
      exact h
    have e0 : 3 * j + 0 ≠ 3 * i ∧ 3 * j + 0 ≠ 3 * i + 1 := by omega
    have e1 : 3 * j + 1 ≠ 3 * i ∧ 3 * j + 1 ≠ 3 * i + 1 := by omega
    have e2 : 3 * j + 2 ≠ 3 * i ∧ 3 * j + 2 ≠ 3 * i + 1 := by omega
    have hzi : orbitRed cert (3 * i) (3 * i + 1) = cert.testBit i := by
      have h := orbitRed_internal (cert := cert) (i := i) (p := 0) (q := 1)
        (by omega) (by omega)
      simpa using h
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [hzi]
    unfold orbitRed
    rw [hshift i hi j hj15 0 (by omega),
      hshift i hi j hj15 1 (by omega),
      hshift i hi j hj15 2 (by omega)]
    simp only [show (0 + 2) % 3 = 2 from rfl, show (1 + 2) % 3 = 0 from rfl,
      show (2 + 2) % 3 = 1 from rfl]
    unfold zBit pat bitN pairCount
    simp only [e0.1, e0.2, e1.1, e1.2, e2.1, e2.2, or_self, ite_false]
    cases hz : cert.testBit i <;>
      cases h0 : cert.testBit (orbitVar (3 * i) (3 * j + 0)) <;>
      cases h1 : cert.testBit (orbitVar (3 * i) (3 * j + 1)) <;>
      cases h2 : cert.testBit (orbitVar (3 * i) (3 * j + 2)) <;>
      simp


theorem sum_range15_split2 {f : Nat → Nat} {i j : Nat}
    (hi : i < 15) (hj : j < 15) (hij : i ≠ j) :
    ((List.range 15).map f).sum
      = f i + f j
        + (((List.range 15).filter (fun k => k != i && k != j)).map f).sum := by
  have hperm : ∀ i : Nat, i < 15 → ∀ j : Nat, j < 15 → (i != j) = true →
      List.Perm (List.range 15)
        (i :: j :: (List.range 15).filter (fun k => k != i && k != j)) := by
    decide
  have hij' : (i != j) = true := by
    simp only [bne_iff_ne]
    exact hij
  rw [perm_sum_map (hperm i hi j hj hij')]
  simp
  omega

/-- **Summed cross-pair identity ★ (PURE).**  For distinct orbits
`i, j`, summing the common red neighbourhood count over the three
phase-difference classes gives
`2(zᵢ + zⱼ)sᵢⱼ + Σ_{k≠i,j} sᵢₖsⱼₖ`.
In the conference branch each summand is `11 - eᵢⱼ,𝒹`, so ★ becomes
the Diophantine equation `2(zᵢ+zⱼ)sᵢⱼ + Σ_{k≠i,j} sᵢₖsⱼₖ + sᵢⱼ = 33`
(`conf_cross_eq` below); in a witness branch it constrains the
`s`-matrix independently of the phases. -/
theorem cross_sum_eq {cert i j : Nat} (hi : i < 15) (hj : j < 15)
    (hij : i ≠ j) :
    commonRed cert (3 * i) (3 * j + 0)
        + commonRed cert (3 * i) (3 * j + 1)
        + commonRed cert (3 * i) (3 * j + 2)
      = 2 * (zBit cert i + zBit cert j) * sPat cert i j
        + (((List.range 15).filter (fun k => k != i && k != j)).map
            (fun k => sPat cert i k * sPat cert j k)).sum := by
  have hshift1 : ∀ i : Nat, i < 15 → ∀ j : Nat, j < 15 → ∀ d : Nat, d < 3 →
      orbitVar (3 * j + d) (3 * i + 1)
        = orbitVar (3 * i) (3 * j + (d + 2) % 3) := by decide
  have hshift2 : ∀ i : Nat, i < 15 → ∀ j : Nat, j < 15 → ∀ d : Nat, d < 3 →
      orbitVar (3 * j + d) (3 * i + 2)
        = orbitVar (3 * i) (3 * j + (d + 1) % 3) := by decide
  have hshift3 : ∀ j : Nat, j < 15 → ∀ k : Nat, k < 15 →
      ∀ d : Nat, d < 3 → ∀ q : Nat, q < 3 →
      orbitVar (3 * j + d) (3 * k + q)
        = orbitVar (3 * j) (3 * k + (q + 3 - d) % 3) := by decide
  have hzi1 : orbitVar (3 * i) (3 * i + 1) = i := by
    have h := orbitVar_internal (i := i) (p := 0) (q := 1) (by omega) (by omega)
    simpa using h
  have hzi2 : orbitVar (3 * i) (3 * i + 2) = i := by
    have h := orbitVar_internal (i := i) (p := 0) (q := 2) (by omega) (by omega)
    simpa using h
  unfold commonRed
  rw [range45_grouped, sum_flatMap_map, sum_flatMap_map, sum_flatMap_map,
    sum_add_map, sum_add_map, sum_range15_split2 hi hj hij]
  have hFi : (([3 * i + 0, 3 * i + 1, 3 * i + 2].map (fun w =>
        if w = 3 * i ∨ w = 3 * j + 0 then 0
        else bitN cert (orbitVar (3 * i) w)
          * bitN cert (orbitVar (3 * j + 0) w))).sum
      + ([3 * i + 0, 3 * i + 1, 3 * i + 2].map (fun w =>
        if w = 3 * i ∨ w = 3 * j + 1 then 0
        else bitN cert (orbitVar (3 * i) w)
          * bitN cert (orbitVar (3 * j + 1) w))).sum
      + ([3 * i + 0, 3 * i + 1, 3 * i + 2].map (fun w =>
        if w = 3 * i ∨ w = 3 * j + 2 then 0
        else bitN cert (orbitVar (3 * i) w)
          * bitN cert (orbitVar (3 * j + 2) w))).sum)
      = 2 * zBit cert i * sPat cert i j := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [hzi1, hzi2, hshift1 i hi j hj 0 (by omega),
      hshift1 i hi j hj 1 (by omega), hshift1 i hi j hj 2 (by omega),
      hshift2 i hi j hj 0 (by omega), hshift2 i hi j hj 1 (by omega),
      hshift2 i hi j hj 2 (by omega)]
    have n1 : ¬ (3 * i + 1 = 3 * i ∨ 3 * i + 1 = 3 * j + 0) := by omega
    have n2 : ¬ (3 * i + 1 = 3 * i ∨ 3 * i + 1 = 3 * j + 1) := by omega
    have n3 : ¬ (3 * i + 1 = 3 * i ∨ 3 * i + 1 = 3 * j + 2) := by omega
    have n4 : ¬ (3 * i + 2 = 3 * i ∨ 3 * i + 2 = 3 * j + 0) := by omega
    have n5 : ¬ (3 * i + 2 = 3 * i ∨ 3 * i + 2 = 3 * j + 1) := by omega
    have n6 : ¬ (3 * i + 2 = 3 * i ∨ 3 * i + 2 = 3 * j + 2) := by omega
    simp only [n1, n2, n3, n4, n5, n6, ite_false,
      show (3 * i + 0 = 3 * i ∨ 3 * i + 0 = 3 * j + 0) from Or.inl (by omega),
      show (3 * i + 0 = 3 * i ∨ 3 * i + 0 = 3 * j + 1) from Or.inl (by omega),
      show (3 * i + 0 = 3 * i ∨ 3 * i + 0 = 3 * j + 2) from Or.inl (by omega),
      ite_true]
    unfold zBit sPat pat bitN
    cases hz : cert.testBit i <;>
      cases h0 : cert.testBit (orbitVar (3 * i) (3 * j + 0)) <;>
      cases h1 : cert.testBit (orbitVar (3 * i) (3 * j + 1)) <;>
      cases h2 : cert.testBit (orbitVar (3 * i) (3 * j + 2)) <;>
      simp <;> omega
  have hFj : (([3 * j + 0, 3 * j + 1, 3 * j + 2].map (fun w =>
        if w = 3 * i ∨ w = 3 * j + 0 then 0
        else bitN cert (orbitVar (3 * i) w)
          * bitN cert (orbitVar (3 * j + 0) w))).sum
      + ([3 * j + 0, 3 * j + 1, 3 * j + 2].map (fun w =>
        if w = 3 * i ∨ w = 3 * j + 1 then 0
        else bitN cert (orbitVar (3 * i) w)
          * bitN cert (orbitVar (3 * j + 1) w))).sum
      + ([3 * j + 0, 3 * j + 1, 3 * j + 2].map (fun w =>
        if w = 3 * i ∨ w = 3 * j + 2 then 0
        else bitN cert (orbitVar (3 * i) w)
          * bitN cert (orbitVar (3 * j + 2) w))).sum)
      = 2 * zBit cert j * sPat cert i j := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have hzj : ∀ d q : Nat, d < 3 → q < 3 →
        orbitVar (3 * j + d) (3 * j + q) = j := by
      intro d q hd hq
      exact orbitVar_internal hd hq
    rw [hzj 0 1 (by omega) (by omega), hzj 0 2 (by omega) (by omega),
      hzj 1 0 (by omega) (by omega), hzj 1 2 (by omega) (by omega),
      hzj 2 0 (by omega) (by omega), hzj 2 1 (by omega) (by omega)]
    have n1 : ¬ (3 * j + 1 = 3 * i ∨ 3 * j + 1 = 3 * j + 0) := by omega
    have n2 : ¬ (3 * j + 2 = 3 * i ∨ 3 * j + 2 = 3 * j + 0) := by omega
    have n3 : ¬ (3 * j + 0 = 3 * i ∨ 3 * j + 0 = 3 * j + 1) := by omega
    have n4 : ¬ (3 * j + 2 = 3 * i ∨ 3 * j + 2 = 3 * j + 1) := by omega
    have n5 : ¬ (3 * j + 0 = 3 * i ∨ 3 * j + 0 = 3 * j + 2) := by omega
    have n6 : ¬ (3 * j + 1 = 3 * i ∨ 3 * j + 1 = 3 * j + 2) := by omega
    simp only [n1, n2, n3, n4, n5, n6, ite_false]
    unfold zBit sPat pat bitN
    cases hz : cert.testBit j <;>
      cases h0 : cert.testBit (orbitVar (3 * i) (3 * j + 0)) <;>
      cases h1 : cert.testBit (orbitVar (3 * i) (3 * j + 1)) <;>
      cases h2 : cert.testBit (orbitVar (3 * i) (3 * j + 2)) <;>
      simp <;> omega
  have hFr : (((List.range 15).filter (fun k => k != i && k != j)).map
        (fun k => (([3 * k + 0, 3 * k + 1, 3 * k + 2].map (fun w =>
            if w = 3 * i ∨ w = 3 * j + 0 then 0
            else bitN cert (orbitVar (3 * i) w)
              * bitN cert (orbitVar (3 * j + 0) w))).sum
          + ([3 * k + 0, 3 * k + 1, 3 * k + 2].map (fun w =>
            if w = 3 * i ∨ w = 3 * j + 1 then 0
            else bitN cert (orbitVar (3 * i) w)
              * bitN cert (orbitVar (3 * j + 1) w))).sum
          + ([3 * k + 0, 3 * k + 1, 3 * k + 2].map (fun w =>
            if w = 3 * i ∨ w = 3 * j + 2 then 0
            else bitN cert (orbitVar (3 * i) w)
              * bitN cert (orbitVar (3 * j + 2) w))).sum))).sum
      = (((List.range 15).filter (fun k => k != i && k != j)).map
          (fun k => sPat cert i k * sPat cert j k)).sum := by
    apply sum_map_congr
    intro k hk
    simp only [List.mem_filter, List.mem_range] at hk
    have hk15 : k < 15 := hk.1
    have hki : k ≠ i := by
      have h := hk.2
      simp only [Bool.and_eq_true, bne_iff_ne] at h
      exact h.1
    have hkj : k ≠ j := by
      have h := hk.2
      simp only [Bool.and_eq_true, bne_iff_ne] at h
      exact h.2
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [hshift3 j hj k hk15 0 (by omega) 0 (by omega),
      hshift3 j hj k hk15 0 (by omega) 1 (by omega),
      hshift3 j hj k hk15 0 (by omega) 2 (by omega),
      hshift3 j hj k hk15 1 (by omega) 0 (by omega),
      hshift3 j hj k hk15 1 (by omega) 1 (by omega),
      hshift3 j hj k hk15 1 (by omega) 2 (by omega),
      hshift3 j hj k hk15 2 (by omega) 0 (by omega),
      hshift3 j hj k hk15 2 (by omega) 1 (by omega),
      hshift3 j hj k hk15 2 (by omega) 2 (by omega)]
    have nn : ∀ q d : Nat, q < 3 → d < 3 →
        ¬ (3 * k + q = 3 * i ∨ 3 * k + q = 3 * j + d) := by
      intro q d hq hd
      omega
    simp only [nn 0 0 (by omega) (by omega), nn 1 0 (by omega) (by omega),
      nn 2 0 (by omega) (by omega), nn 0 1 (by omega) (by omega),
      nn 1 1 (by omega) (by omega), nn 2 1 (by omega) (by omega),
      nn 0 2 (by omega) (by omega), nn 1 2 (by omega) (by omega),
      nn 2 2 (by omega) (by omega), ite_false]
    unfold sPat pat bitN
    cases a0 : cert.testBit (orbitVar (3 * i) (3 * k + 0)) <;>
      cases a1 : cert.testBit (orbitVar (3 * i) (3 * k + 1)) <;>
      cases a2 : cert.testBit (orbitVar (3 * i) (3 * k + 2)) <;>
      cases b0 : cert.testBit (orbitVar (3 * j) (3 * k + 0)) <;>
      cases b1 : cert.testBit (orbitVar (3 * j) (3 * k + 1)) <;>
      cases b2 : cert.testBit (orbitVar (3 * j) (3 * k + 2)) <;>
      simp <;> omega
  rw [hFi, hFj, hFr]
  have hdist : 2 * (zBit cert i + zBit cert j) * sPat cert i j
      = 2 * zBit cert i * sPat cert i j
        + 2 * zBit cert j * sPat cert i j := by
    rw [Nat.mul_add, Nat.add_mul]
  omega

/-- **Conference cross equation (PURE corollary of ★).**  If the
three cross pairs between orbits `i, j` have conference codegrees
(`commonRed + edge bit = 11`, i.e. mono codegree `10`), then
`2(zᵢ+zⱼ)sᵢⱼ + Σ_{k≠i,j} sᵢₖsⱼₖ + sᵢⱼ = 33`. -/
theorem conf_cross_eq {cert i j : Nat} (hi : i < 15) (hj : j < 15)
    (hij : i ≠ j)
    (h0 : commonRed cert (3 * i) (3 * j + 0) + pat cert i j 0 = 11)
    (h1 : commonRed cert (3 * i) (3 * j + 1) + pat cert i j 1 = 11)
    (h2 : commonRed cert (3 * i) (3 * j + 2) + pat cert i j 2 = 11) :
    2 * (zBit cert i + zBit cert j) * sPat cert i j
        + (((List.range 15).filter (fun k => k != i && k != j)).map
            (fun k => sPat cert i k * sPat cert j k)).sum
        + sPat cert i j = 33 := by
  have h := cross_sum_eq (cert := cert) hi hj hij
  unfold sPat at *
  omega

#print axioms goodman_dichotomy
#print axioms redDeg_eq_orbitDeg
#print axioms internalCodeg_eq
#print axioms cross_sum_eq
#print axioms conf_cross_eq

end Ramsey498
