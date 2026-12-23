module
public import QuenchCerts.Mirror
@[expose] public section
namespace QuenchCerts
set_option maxHeartbeats 1600000

def flipU (x : V2048) : V2048 := (xor8 x.1 1, x.2)
theorem twice (x : V2048) : flipU (flipU x) = x := by
  have key : ∀ a : Fin 8, xor8 (xor8 a 1) 1 = a := by decide
  simp [flipU,key]

def mirrorU : Equiv.Perm (Fin 2048) :=
  (idxEquiv.trans (Equiv.mk flipU flipU twice twice)).trans idxEquiv.symm

theorem shiftU (i : Fin 2048) : idxEquiv (mirrorU i) = flipU (idxEquiv i) :=
  idxEquiv.apply_symm_apply _

theorem base_invariant (i j : Fin 2048) : W89c (mirrorU i) (mirrorU j) = W89c i j := by
  have key : ∀ a b : Fin 8, xor8 (xor8 a 1) (xor8 b 1) = xor8 a b := by decide
  simp only [W89c,shiftU,W89cPair,flipU,key]

def center : ℚ := 43365011308756315294660538927963841758465082378510 / 10^50
structure OddTable where
  val : V2048 → V2048 → ℚ
  symmetric : ∀ x y, val x y = val y x
  odd : ∀ x y, val (flipU x) (flipU y) = -val x y
  unit : ∀ x y, |val x y| ≤ 1

def tilted (A : OddTable) (r : ℚ) (i j : Fin 2048) : ℚ :=
  if W89c i j = center then center + r*A.val (idxEquiv i) (idxEquiv j) else W89c i j

theorem tilted_symm (A : OddTable) (r : ℚ) (i j : Fin 2048) :
    tilted A r i j = tilted A r j i := by
  unfold tilted
  rw [W89c_symm i j, A.symmetric (idxEquiv i) (idxEquiv j)]

theorem tilted_unit (A : OddTable) {r : ℚ} (hr : 0 ≤ r) (cap : r ≤ 2/5)
    (i j : Fin 2048) : 0 ≤ tilted A r i j ∧ tilted A r i j ≤ 1 := by
  unfold tilted
  split
  · have h := abs_le.mp (A.unit (idxEquiv i) (idxEquiv j))
    have l := mul_le_mul_of_nonneg_left h.1 hr
    have u := mul_le_mul_of_nonneg_left h.2 hr
    unfold center
    constructor <;> linarith
  · exact ⟨W89c_nonneg _ _, W89c_le_one _ _⟩

theorem tilted_bound (A : OddTable) {r : ℚ} (hr : 0 ≤ r) (cap : r ≤ 2/5) :
    graphonK6Density (tilted A r) ≤ graphonK6Density W89c + 210*r^2 := by
  refine mirrorDensity (by decide) _ _ mirrorU r hr (tilted_unit A hr cap)
    (fun _ _ => ⟨W89c_nonneg _ _, W89c_le_one _ _⟩) ?_ ?_
  · intro i j
    unfold tilted
    rw [base_invariant,shiftU,shiftU,A.odd]
    split <;> linarith
  · intro i j
    unfold tilted
    split
    · next h =>
      rw [h,add_sub_cancel_left,abs_mul,abs_of_nonneg hr]
      exact mul_le_of_le_one_right hr (A.unit _ _)
    · simpa using hr

-- Two different Walsh characters, symmetrized across the two endpoints.
def signBit (u : Fin 8) (mask : ℕ) : ℚ := if u.val &&& mask == 0 then 1 else -1
def mixed (u v : Fin 8) : ℚ :=
  (signBit u 1 * signBit v 2 + signBit v 1 * signBit u 2)/2

def interaction : OddTable where
  val x y := mixed x.1 y.1
  symmetric := by intro x y; unfold mixed; rw [add_comm]
  odd := by
    have h : ∀ u v : Fin 8, mixed (xor8 u 1) (xor8 v 1) = -mixed u v := by decide +kernel
    exact fun x y => h x.1 y.1
  unit := by
    have h : ∀ u v : Fin 8, -1 ≤ mixed u v ∧ mixed u v ≤ 1 := by decide +kernel
    exact fun x y => abs_le.mpr (h x.1 y.1)

def leftU (u : Fin 8) := idxEquiv.symm (u,0,0,false)
def rightU (u : Fin 8) := idxEquiv.symm (u,1,0,true)
def entry (r : ℚ) (u v : Fin 8) := tilted interaction r (leftU u) (rightU v)

private theorem value (r : ℚ) (u v : Fin 8) : entry r u v = center + r*mixed u v := by
  have h : W89cPair (u,0,0,false) (v,1,0,true) = center := by
    norm_num [W89cPair, xor8, xor16, Q4, F4, psi4, center]
  simp only [entry,tilted,W89c,leftU,rightU,Equiv.apply_symm_apply,h,ite_true,interaction]

/-- Nonzero mixed difference excludes every additive row plus column table.
The two diagonal entries also distinguish equal XOR differences. -/
theorem genuine (r : ℚ) :
    entry r 0 0 - entry r 1 0 - entry r 0 2 + entry r 1 2 = 2*r ∧
    entry r 0 0 - entry r 1 1 = 2*r := by
  simp only [value]
  constructor <;> norm_num [mixed,signBit] <;> ring

#print axioms tilted_symm
#print axioms tilted_bound
#print axioms genuine
end QuenchCerts
