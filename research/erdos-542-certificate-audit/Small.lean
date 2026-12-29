module
public import Erdos542.Cert

@[expose] public section
namespace Erdos542.Cert.Audit

/-- Exact finite-state continuation; no native evaluation or external certificate. -/
def runChunks {S : Type} (step : Nat → S → Option S) :
    Nat → Nat → S → Option S
  | 0, _, s => some s
  | n + 1, p, s => (step p s).bind (runChunks step n (p + 1))

/-- Splitting a deterministic sweep at a checkpoint preserves its result. -/
theorem runChunks_append {S : Type} (step : Nat → S → Option S)
    (a b p : Nat) (s : S) :
    runChunks step (a + b) p s =
      (runChunks step a p s).bind (runChunks step b (p + a)) := by
  induction a generalizing p s with
  | zero => simp [runChunks]
  | succ a ih =>
    simp only [Nat.succ_add, runChunks]
    cases h : step p s with
    | none => simp [h]
    | some t =>
      simp [h, ih, Nat.add_assoc, Nat.add_comm 1 a]

/-- Scalar guards at the exact production Mertens constants. -/
theorem production_sieve_parameters :
    1600 * 1600 ≥ 2500000 ∧
    4 * 762123384787 ≤ 3 * (1 <<< 40 : Nat) ∧
    762123384785 < 762123384787 := by decide

/-- Exact donor sweep on a small independent sieve (not the full-size array). -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem small_mertens_prefix :
    sieveMertensLoop (sievePrimes 64 16) (1 <<< 40)
      762123384785 762123384787 62 2 (1 <<< 40) (1 <<< 40) = true := by decide

/-- The exact scalar guards for the first production DE tier, conditional on
its independently checked harmonic tuple. No traversal is assumed proved. -/
theorem first_DE_harmonic_scalar_guards :
    let s := (1 <<< 40 : Nat)
    let aLo := intFloorDiv (-(1500 : Int) * (-1352378506080)) (1 <<< 12)
    let aHi := intCeilDiv (-(1500 : Int) * (-1352378506993)) (1 <<< 12)
    0 < aLo ∧ aLo ≤ aHi ∧ aHi < Int.ofNat s ∧
      (456 : Int) * Int.ofNat s + aHi ≤ 459 * Int.ofNat s ∧
      (459 : Int) * Int.ofNat s ≤ 459 * Int.ofNat s := by decide

end Erdos542.Cert.Audit
