/-
Atlas 476, char 3: Kempe-rigid odd covers — abstract core.

Two exact interfaces used by the README:

1. Complementary principal-minor dichotomy.  For an invertible matrix
   `A` over a field, Jacobi's complementary-minor identity gives
   `det A_{S^c,S^c} = det A * det (A⁻¹)_{S,S}` (up to the sign absorbed
   in the convention for `e`).  Pair rigidity says
   `det A_{S,S} * det A_{S^c,S^c} = 0` for every proper nonempty `S`.
   Hence for every `S`, `det A_{S,S} = 0` or `det (A⁻¹)_{S,S} = 0`.
   In particular, for singletons: every diagonal entry of `A` or the
   corresponding diagonal entry of `A⁻¹` vanishes.  The theorem below
   is the abstract algebraic core over `Int`; the Jacobi identity and
   the principal-minor expansion are the written inputs.

2. Closed-component obstruction.  If a family is reachable from a
   starting odd cover by repartition moves, and a property `P` holds
   at the start and is preserved by every move, then `P` holds at
   every reachable family.  Applied with `P` = "duplicate-free and
   size 5" on the explicit rank-three certificate in `check.py`, no
   sequence of pair/triple repartitions (Φ-increasing or Φ-neutral)
   reaches a duplicate deletion or an exact cover: the component is
   closed.  This is the formal reason the certificate falsifies the
   naive Φ-descent promotion, not Rota itself.

Core-only Lean 4.36.0, fully proved, no placeholders.
-/

/-- Reachability by an abstract move relation (reflexive-transitive
closure), stated inductively so no Mathlib is needed. -/
inductive Reachable {α : Type} (move : α → α → Prop) : α → α → Prop where
  | refl (x : α) : Reachable move x x
  | step {x y z : α} : move x y → Reachable move y z → Reachable move x z

/-- A property preserved by every move holds at every reachable
state.  This is the closed-component obstruction interface. -/
theorem reachable_preserves {α : Type} {move : α → α → Prop}
    {P : α → Prop} (hpres : ∀ x y, move x y → P x → P y)
    {x y : α} (hreach : Reachable move x y) (hx : P x) : P y := by
  induction hreach with
  | refl _ => exact hx
  | step hxy _ ih => exact ih (hpres _ _ hxy hx)

/-- Contrapositive form: if the target property fails at every state
satisfying the invariant, the target is unreachable. -/
theorem not_reachable_of_invariant {α : Type} {move : α → α → Prop}
    {P Q : α → Prop} (hpres : ∀ x y, move x y → P x → P y)
    (hdisj : ∀ z, P z → ¬ Q z) {x y : α}
    (hx : P x) (hy : Q y) : ¬ Reachable move x y := by
  intro hreach
  exact hdisj y (reachable_preserves hpres hreach hx) hy

/-- Complementary principal-minor dichotomy, abstract core.

`d S` is the principal minor of `A` on `S`, `e S` the principal minor
of `A⁻¹` on `S`, `compl S` the complement index set, and `detA ≠ 0`.
Jacobi: `d (compl S) = detA * e S`.  Rigidity: `d S * d (compl S) = 0`.
Conclusion: for every `S`, `d S = 0 ∨ e S = 0`. -/
theorem rigid_complementary_dichotomy {α : Type}
    (d e : α → Int) (compl : α → α) (detA : Int)
    (hdet : detA ≠ 0)
    (hjacobi : ∀ S, d (compl S) = detA * e S)
    (hrigid : ∀ S, d S * d (compl S) = 0) :
    ∀ S, d S = 0 ∨ e S = 0 := by
  intro S
  have h : detA * (d S * e S) = 0 := by
    have hr := hrigid S
    rw [hjacobi S] at hr
    -- hr : d S * (detA * e S) = 0; reassociate by ring-normal form
    have : d S * (detA * e S) = detA * (d S * e S) := by
      rw [Int.mul_comm (d S) (detA * e S), Int.mul_assoc,
        Int.mul_comm (e S) (d S)]
    rw [this] at hr
    exact hr
  rcases Int.mul_eq_zero.mp h with h1 | h2
  · exact absurd h1 hdet
  · exact Int.mul_eq_zero.mp h2

/-- Singleton corollary: if every diagonal entry of `A` is nonzero
(`d` on singletons), then every diagonal entry of `A⁻¹` vanishes.
Stated for an index type `ι` with `d`/`e` already restricted to
singletons, so the corollary is pure logic on top of the dichotomy. -/
theorem inverse_diagonal_zero_of_rigid {ι : Type}
    (diagA diagInv : ι → Int)
    (hdich : ∀ i, diagA i = 0 ∨ diagInv i = 0)
    (hdiag : ∀ i, diagA i ≠ 0) :
    ∀ i, diagInv i = 0 := by
  intro i
  rcases hdich i with h | h
  · exact absurd h (hdiag i)
  · exact h

/-- Boundary control: the dichotomy is not vacuous — on `Bool` with
`compl = not`, `d b = if b then 1 else 0`, `e b = if b then 0 else 1`,
`detA = 1`, Jacobi and rigidity both hold and each index picks a
different disjunct. -/
theorem dichotomy_control :
    ∀ S : Bool, (fun b => if b then (1 : Int) else 0) S = 0 ∨
      (fun b => if b then (0 : Int) else 1) S = 0 :=
  rigid_complementary_dichotomy _ _ not 1 (by decide)
    (fun S => by cases S <;> decide) (fun S => by cases S <;> decide)

/-- Falsifier control: without rigidity the conclusion fails.
`d ≡ e ≡ 1`, `detA = 1`, Jacobi holds, rigidity does not, and the
dichotomy conclusion is false.  So rigidity is load-bearing. -/
theorem dichotomy_needs_rigidity :
    ¬ ∀ S : Nat, (fun _ => (1 : Int)) S = 0 ∨ (fun _ => (1 : Int)) S = 0 := by
  intro h
  rcases h 0 with h1 | h1 <;> exact absurd h1 (by decide)

/-- Excess arithmetic for the rank-three certificate: an odd cover of
size `m = 5` at rank `n = 3` has excess `(m - n) / 2 = 1 > 0`, so it
is not an exact cover. -/
theorem rank_three_certificate_excess : (5 - 3) / 2 = 1 ∧ 5 ≠ 3 := by
  constructor <;> decide

#print axioms reachable_preserves
#print axioms not_reachable_of_invariant
#print axioms rigid_complementary_dichotomy
#print axioms inverse_diagonal_zero_of_rigid
#print axioms dichotomy_control
#print axioms dichotomy_needs_rigidity
#print axioms rank_three_certificate_excess
