module
public import Erdos542.Cert.Small

@[expose] public section
namespace Erdos542.Cert.Audit

abbrev MuState := Int × Int × Nat × Nat

/-- Candidate continuation state for the donor's exact harmonic accumulator.
The correspondence theorem below establishes that this is not a replacement
checker: its output agrees with the pinned source on every input. -/
def muStep (mu : Array Int) (S d : Nat) (s : MuState) : Option MuState :=
  let md := mu.getD d 0
  if md == 1 then
    some (s.1 + Int.ofNat (S / d), s.2.1 + Int.ofNat (ceilDiv S d),
      s.2.2.1 + 1, s.2.2.2)
  else if md == -1 then
    some (s.1 - Int.ofNat (ceilDiv S d), s.2.1 - Int.ofNat (S / d),
      s.2.2.1, s.2.2.2 + 1)
  else if md == 0 then some s
  else none

/-- Candidate projection onto the actual donor recursion, preserving the
integer signs, both rounding directions and positivity/negativity counts. -/
theorem muStep_projection (mu : Array Int) (S n d : Nat)
    (lo hi : Int) (cp cn : Nat) :
    runChunks (muStep mu S) n d (lo, hi, cp, cn) =
      accumMuHarm mu S n d lo hi cp cn := by
  induction n generalizing d lo hi cp cn with
  | zero => rfl
  | succ n ih =>
    simp only [runChunks, muStep, accumMuHarm]
    split <;> simp_all
    all_goals split <;> simp_all
    all_goals split <;> simp_all

/-- Only rows actually queried by a sweep matter: unstored or unrelated
rows do not introduce a new computational assumption. -/
theorem runChunks_congr_interval {S : Type} (f g : Nat → S → Option S)
    (n d : Nat) (s : S)
    (h : ∀ k, k < n → ∀ x, f (d + k) x = g (d + k) x) :
    runChunks f n d s = runChunks g n d s := by
  induction n generalizing d s with
  | zero => rfl
  | succ n ih =>
    have h0 : f d s = g d s := by
      simpa using h 0 (Nat.zero_lt_succ n) s
    simp only [runChunks]
    rw [h0]
    cases g d s with
    | none => rfl
    | some t =>
      change runChunks f n (d + 1) t = runChunks g n (d + 1) t
      apply ih
      intro k hk x
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using h (k + 1) (Nat.succ_lt_succ hk) x

/-- Candidate table produced by independent prime factorization, NOT asserted to equal
the donor's `buildMu 1500`. This additional equality is the remaining sieve wall. -/
def mu1500Table : Array Int := #[
  1, 1, -1, -1, 0, -1, 1, -1, 0, 0, 1, -1, 0, -1, 1, 1, 0, -1, 0, -1, 0, 1, 1, -1, 0, 0, 1, 0, 0, -1, -1, -1, 0, 1, 1,
  1, 0, -1, 1, 1, 0, -1, -1, -1, 0, 0, 1, -1, 0, 0, 0, 1, 0, -1, 0, 1, 0, 1, 1, -1, 0, -1, 1, 0, 0, 1, -1, -1, 0, 1,
  -1, -1, 0, -1, 1, 0, 0, 1, -1, -1, 0, 0, 1, -1, 0, 1, 1, 1, 0, -1, 0, 1, 0, 1, 1, 1, 0, -1, 0, 0, 0, -1, -1, -1, 0,
  -1, 1, -1, 0, -1, -1, 1, 0, -1, -1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, -1, 0, 1, -1, -1, 0, 1, 1, 0, 0, -1, -1, -1,
  0, 1, 1, 1, 0, 1, 1, 0, 0, -1, 0, -1, 0, 0, -1, 1, 0, -1, 1, 1, 0, 1, 0, -1, 0, -1, 1, -1, 0, 0, -1, 0, 0, -1, -1,
  0, 0, 1, 1, -1, 0, -1, -1, 1, 0, 1, -1, 1, 0, 0, -1, -1, 0, -1, 1, -1, 0, -1, 0, -1, 0, 1, 1, 1, 0, 1, 1, 0, 0, 1,
  1, -1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, -1, -1, 0, 0, 1, -1, 0, -1, -1, -1, 0, -1, 0, 1, 0, 1, -1, -1, 0, -1, 0, 0, 0,
  0, -1, 1, 0, 1, 0, -1, 0, 1, 1, -1, 0, -1, -1, 1, 0, 0, 1, -1, 0, 1, -1, 1, 0, -1, 0, -1, 0, -1, 1, 0, 0, -1, 1, 0,
  0, -1, -1, -1, 0, -1, -1, 1, 0, 0, -1, 1, 0, -1, 0, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, -1, 0, 1, -1, -1, 0, -1, 1,
  0, 0, -1, -1, 1, 0, 1, -1, 1, 0, 0, 1, 1, 0, 1, 1, -1, 0, 0, 1, 1, 0, -1, 0, 1, 0, 1, 0, 0, 0, -1, 1, -1, 0, -1,
  0, 0, 0, -1, -1, 1, 0, -1, 1, -1, 0, 0, 1, 0, 0, 1, -1, -1, 0, 0, -1, 1, 0, -1, -1, 0, 0, 1, 0, -1, 0, 1, 1, -1, 0,
  -1, 1, 0, 0, -1, 1, 1, 0, 1, 1, 1, 0, -1, 1, -1, 0, -1, -1, 1, 0, 0, -1, 1, 0, -1, -1, 1, 0, 1, 0, 1, 0, 1, -1, -1,
  0, -1, 1, 0, 0, 0, -1, 1, 0, -1, -1, -1, 0, -1, -1, -1, 0, 1, -1, -1, 0, 0, -1, -1, 0, 1, 1, 1, 0, -1, 0, 1, 0, 1, 1,
  -1, 0, -1, 1, 0, 0, -1, 1, -1, 0, -1, 1, -1, 0, 1, -1, 1, 0, 1, -1, 0, 0, 0, 1, -1, 0, 1, 1, -1, 0, 1, 0, -1, 0, 1,
  0, -1, 0, 1, -1, 0, 0, 1, -1, -1, 0, 1, 1, -1, 0, 1, -1, 0, 0, -1, 1, 1, 0, 0, 1, 1, 0, 1, -1, 1, 0, -1, 0, -1, 0,
  0, 1, 1, 0, 0, -1, 0, 0, 1, -1, 1, 0, 1, 1, 0, 0, -1, 1, 1, 0, 1, 1, -1, 0, 0, 0, 1, 0, 1, 1, -1, 0, -1, 0, 1,
  0, -1, 1, -1, 0, 1, 1, 0, 0, -1, 1, -1, 0, 1, -1, 0, 0, -1, 0, 1, 0, 1, -1, 1, 0, 0, 1, -1, 0, 1, -1, 1, 0, -1, 0,
  -1, 0, 1, -1, -1, 0, -1, -1, 0, 0, 0, -1, -1, 0, -1, -1, 1, 0, -1, 1, -1, 0, -1, -1, -1, 0, 0, 1, 1, 0, 0, 1, -1, 0, 1,
  0, -1, 0, 1, 1, 1, 0, 0, -1, 0, 0, -1, -1, -1, 0, -1, -1, -1, 0, 1, 0, -1, 0, -1, -1, 1, 0, 0, -1, -1, 0, -1, 1, -1, 0,
  -1, 0, 1, 0, 1, -1, 1, 0, -1, 1, 0, 0, -1, -1, 1, 0, 1, -1, -1, 0, 1, 0, 1, 0, 1, 1, -1, 0, 0, 1, 1, 0, 1, 1, 1,
  0, -1, 0, 1, 0, -1, 1, 1, 0, -1, -1, 0, 0, 1, 1, -1, 0, 1, 1, -1, 0, 1, 0, 1, 0, 0, 0, -1, 0, 0, -1, 1, 0, -1, 1,
  0, 0, 1, 0, -1, 0, -1, -1, -1, 0, 1, 1, 0, 0, 1, 0, -1, 0, 1, -1, 1, 0, -1, 1, -1, 0, -1, -1, 1, 0, 0, 1, 1, 0, -1,
  1, 1, 0, -1, 0, 0, 0, -1, 1, 1, 0, 1, -1, 0, 0, 1, -1, -1, 0, 1, -1, 1, 0, 1, 1, -1, 0, -1, 1, 1, 0, 0, 1, 1, 0,
  -1, -1, 1, 0, -1, 0, -1, 0, 1, -1, 1, 0, 1, 1, 0, 0, -1, -1, -1, 0, 0, -1, -1, 0, -1, -1, 1, 0, 0, -1, 1, 0, 0, 1, -1,
  0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, -1, -1, 0, 0, -1, 1, -1, 0, -1, 1, -1, 0, 1, 1, 0, 0, 1, 1, 1, 0, 0, -1,
  0, 0, -1, 1, 1, 0, -1, 0, -1, 0, -1, 1, -1, 0, 1, -1, 0, 0, 1, -1, 1, 0, -1, 1, 1, 0, 1, -1, -1, 0, 1, -1, -1, 0, 0,
  1, -1, 0, 1, 1, -1, 0, 1, 0, -1, 0, 1, 1, 1, 0, 0, 1, 0, 0, -1, 1, 0, 0, 1, 1, -1, 0, -1, -1, 1, 0, -1, -1, 1, 0,
  0, -1, -1, 0, 1, 0, 1, 0, -1, 0, 1, 0, -1, 1, 1, 0, 0, -1, 0, 0, 1, 1, -1, 0, -1, -1, -1, 0, 1, 1, 0, 0, -1, -1, 1,
  0, 0, 1, -1, 0, 1, -1, -1, 0, 1, 0, -1, 0, 1, -1, 1, 0, -1, 1, 0, 0, -1, -1, 1, 0, -1, 1, 1, 0, -1, -1, 1, 0, -1, 0,
  -1, 0, 0, 1, -1, 0, -1, -1, -1, 0, 0, 0, 1, 0, 0, -1, -1, 0, -1, -1, 0, 0, 1, -1, -1, 0, 1, 1, 1, 0, -1, 1, 1, 0, -1,
  0, -1, 0, 0, -1, 1, 0, 1, 0, 1, 0, -1, 0, -1, 0, -1, -1, 1, 0, -1, -1, 0, 0, 1, -1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0,
  -1, -1, -1, 0, 0, -1, -1, 0, -1, 1, -1, 0, -1, 0, 1, 0, 1, -1, -1, 0, -1, -1, 0, 0, -1, 1, 1, 0, -1, 1, 1, 0, -1, -1, 1,
  0, 1, 1, -1, 0, 0, 1, 0, 0, -1, -1, -1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 0, 0, 1, -1, 1, 0, 1, 0, -1, 0, -1, 1,
  1, 0, 1, -1, 1, 0, 0, -1, -1, 0, 1, -1, 1, 0, 1, 0, -1, 0, -1, 1, 0, 0, 1, -1, 0, 0, -1, -1, 0, 0, -1, 1, -1, 0, 1,
  1, 1, 0, -1, -1, 1, 0, 0, 1, 1, 0, -1, 1, 1, 0, 1, 0, 1, 0, -1, 0, 1, 0, -1, 1, 0, 0, -1, 1, 1, 0, -1, -1, -1, 0,
  0, 1, 1, 0, -1, 1, -1, 0, 0, 1, -1, 0, -1, 1, -1, 0, 1, 0, 1, 0, -1, -1, 1, 0, -1, 0, 0, 0, 1, 1, 1, 0, 1, -1, -1,
  0, 1, 1, 1, 0, -1, -1, 1, 0, 0, -1, 1, 0, 1, 0, 0, 0, -1, 0, -1, 0, -1, 1, -1, 0, 1, 1, 0, 0, -1, 1, -1, 0, 1, 1,
  -1, 0, -1, -1, 1, 0, -1, 1, -1, 0, 0, 1, -1, 0, -1, -1, -1, 0, 1, 0, 1, 0, 1, 1, -1, 0, -1, 1, 0, 0, 0, 1, -1, 0, 1,
  1, 0, 0, 1, -1, -1, 0, 1, -1, 1, 0, 0, -1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, -1, 1, 1, 0, 1, -1, 0, 0, -1, -1, 1, 0,
  1, 1, -1, 0, 0, -1, 1, 0, -1, -1, 0, 0, 0, -1, 1, 0, -1, 1, 1, 0, 1, 0, 1, 0, 1, -1, 1, 0, 1, -1, 0, 0, 1, -1, -1,
  0, 1, 1, 1, 0, 1, -1, -1, 0, -1, 1, 1, 0, 0, -1, 1, 0, 1, 1, -1, 0, 0, 0, -1, 0, 0, -1, -1, 0, -1, 1, 0, 0, -1, -1,
  -1, 0, 1, 1, -1, 0, 1, -1, -1, 0, 0, -1, -1, 0, 0, 0, -1, 0, -1, 1, -1, 0, 1, 0, -1, 0, 1, -1, -1, 0, 1, 1, 0, 0, 1,
  0, -1, 0, 1, -1, 0, 0, 1, 1, -1, 0, -1, 1, -1, 0, 0, 1, -1, 0, -1, -1, -1, 0, -1, 0, -1, 0, 1, -1, -1, 0
]

/-- The production harmonic scale used by checkDE. -/
def harmonicScale : Nat := 1 <<< 52

section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem harmonicChunk00 :
    runChunks (muStep mu1500Table harmonicScale) 100 1 (0, 0, 0, 0) =
      some (140203962801020, 140203962801079, 31, 30) := by decide

theorem harmonicChunk01 :
    runChunks (muStep mu1500Table harmonicScale) 100 101 (140203962801020, 140203962801079, 31, 30) =
      some (-138553975259116, -138553975258996, 57, 65) := by decide

theorem harmonicChunk02 :
    runChunks (muStep mu1500Table harmonicScale) 100 201 (-138553975259116, -138553975258996, 57, 65) =
      some (-47332862644837, -47332862644656, 89, 94) := by decide

theorem harmonicChunk03 :
    runChunks (muStep mu1500Table harmonicScale) 100 301 (-47332862644837, -47332862644656, 89, 94) =
      some (35237884051797, 35237884052038, 122, 121) := by decide

theorem harmonicChunk04 :
    runChunks (muStep mu1500Table harmonicScale) 100 401 (35237884051797, 35237884052038, 122, 121) =
      some (-38374526400666, -38374526400362, 150, 156) := by decide

theorem harmonicChunk05 :
    runChunks (muStep mu1500Table harmonicScale) 100 501 (-38374526400666, -38374526400362, 150, 156) =
      some (47768743388463, 47768743388827, 185, 181) := by decide

theorem harmonicChunk06 :
    runChunks (muStep mu1500Table harmonicScale) 100 601 (47768743388463, 47768743388827, 185, 181) =
      some (-13785860363003, -13785860362577, 212, 216) := by decide

theorem harmonicChunk07 :
    runChunks (muStep mu1500Table harmonicScale) 100 701 (-13785860363003, -13785860362577, 212, 216) =
      some (15593517105217, 15593517105704, 245, 244) := by decide

theorem harmonicChunk08 :
    runChunks (muStep mu1500Table harmonicScale) 100 801 (15593517105217, 15593517105704, 245, 244) =
      some (14787274124601, 14787274125146, 274, 273) := by decide

theorem harmonicChunk09 :
    runChunks (muStep mu1500Table harmonicScale) 100 901 (14787274124601, 14787274125146, 274, 273) =
      some (19869295059938, 19869295060544, 305, 303) := by decide

theorem harmonicChunk10 :
    runChunks (muStep mu1500Table harmonicScale) 100 1001 (19869295059938, 19869295060544, 305, 303) =
      some (-36211976282741, -36211976282076, 328, 339) := by decide

theorem harmonicChunk11 :
    runChunks (muStep mu1500Table harmonicScale) 100 1101 (-36211976282741, -36211976282076, 328, 339) =
      some (-9106279235672, -9106279234944, 363, 367) := by decide

theorem harmonicChunk12 :
    runChunks (muStep mu1500Table harmonicScale) 100 1201 (-9106279235672, -9106279234944, 363, 367) =
      some (5645825610000, 5645825610790, 396, 396) := by decide

theorem harmonicChunk13 :
    runChunks (muStep mu1500Table harmonicScale) 100 1301 (5645825610000, 5645825610790, 396, 396) =
      some (32159507914601, 32159507915453, 431, 423) := by decide

theorem harmonicChunk14 :
    runChunks (muStep mu1500Table harmonicScale) 99 1401 (32159507914601, 32159507915453, 431, 423) =
      some (-1352378506993, -1352378506080, 456, 459) := by decide

/-- Compose all checked states, without reducing the full sweep in one tactic. -/
theorem mu1500Table_chunks :
    runChunks (muStep mu1500Table harmonicScale) 1499 1 (0, 0, 0, 0) =
      some (-1352378506993, -1352378506080, 456, 459) := by
  calc
    runChunks (muStep mu1500Table harmonicScale) 1499 1 (0, 0, 0, 0) =
      runChunks (muStep mu1500Table harmonicScale) 1399 101 (140203962801020, 140203962801079, 31, 30) := by
        change runChunks (muStep mu1500Table harmonicScale) (100 + 1399) 1 (0, 0, 0, 0) = _
        rw [runChunks_append, harmonicChunk00] <;> rfl
    _ =
      runChunks (muStep mu1500Table harmonicScale) 1299 201 (-138553975259116, -138553975258996, 57, 65) := by
        change runChunks (muStep mu1500Table harmonicScale) (100 + 1299) 101 (140203962801020, 140203962801079, 31, 30) = _
        rw [runChunks_append, harmonicChunk01] <;> rfl
    _ =
      runChunks (muStep mu1500Table harmonicScale) 1199 301 (-47332862644837, -47332862644656, 89, 94) := by
        change runChunks (muStep mu1500Table harmonicScale) (100 + 1199) 201 (-138553975259116, -138553975258996, 57, 65) = _
        rw [runChunks_append, harmonicChunk02] <;> rfl
    _ =
      runChunks (muStep mu1500Table harmonicScale) 1099 401 (35237884051797, 35237884052038, 122, 121) := by
        change runChunks (muStep mu1500Table harmonicScale) (100 + 1099) 301 (-47332862644837, -47332862644656, 89, 94) = _
        rw [runChunks_append, harmonicChunk03] <;> rfl
    _ =
      runChunks (muStep mu1500Table harmonicScale) 999 501 (-38374526400666, -38374526400362, 150, 156) := by
        change runChunks (muStep mu1500Table harmonicScale) (100 + 999) 401 (35237884051797, 35237884052038, 122, 121) = _
        rw [runChunks_append, harmonicChunk04] <;> rfl
    _ =
      runChunks (muStep mu1500Table harmonicScale) 899 601 (47768743388463, 47768743388827, 185, 181) := by
        change runChunks (muStep mu1500Table harmonicScale) (100 + 899) 501 (-38374526400666, -38374526400362, 150, 156) = _
        rw [runChunks_append, harmonicChunk05] <;> rfl
    _ =
      runChunks (muStep mu1500Table harmonicScale) 799 701 (-13785860363003, -13785860362577, 212, 216) := by
        change runChunks (muStep mu1500Table harmonicScale) (100 + 799) 601 (47768743388463, 47768743388827, 185, 181) = _
        rw [runChunks_append, harmonicChunk06] <;> rfl
    _ =
      runChunks (muStep mu1500Table harmonicScale) 699 801 (15593517105217, 15593517105704, 245, 244) := by
        change runChunks (muStep mu1500Table harmonicScale) (100 + 699) 701 (-13785860363003, -13785860362577, 212, 216) = _
        rw [runChunks_append, harmonicChunk07] <;> rfl
    _ =
      runChunks (muStep mu1500Table harmonicScale) 599 901 (14787274124601, 14787274125146, 274, 273) := by
        change runChunks (muStep mu1500Table harmonicScale) (100 + 599) 801 (15593517105217, 15593517105704, 245, 244) = _
        rw [runChunks_append, harmonicChunk08] <;> rfl
    _ =
      runChunks (muStep mu1500Table harmonicScale) 499 1001 (19869295059938, 19869295060544, 305, 303) := by
        change runChunks (muStep mu1500Table harmonicScale) (100 + 499) 901 (14787274124601, 14787274125146, 274, 273) = _
        rw [runChunks_append, harmonicChunk09] <;> rfl
    _ =
      runChunks (muStep mu1500Table harmonicScale) 399 1101 (-36211976282741, -36211976282076, 328, 339) := by
        change runChunks (muStep mu1500Table harmonicScale) (100 + 399) 1001 (19869295059938, 19869295060544, 305, 303) = _
        rw [runChunks_append, harmonicChunk10] <;> rfl
    _ =
      runChunks (muStep mu1500Table harmonicScale) 299 1201 (-9106279235672, -9106279234944, 363, 367) := by
        change runChunks (muStep mu1500Table harmonicScale) (100 + 299) 1101 (-36211976282741, -36211976282076, 328, 339) = _
        rw [runChunks_append, harmonicChunk11] <;> rfl
    _ =
      runChunks (muStep mu1500Table harmonicScale) 199 1301 (5645825610000, 5645825610790, 396, 396) := by
        change runChunks (muStep mu1500Table harmonicScale) (100 + 199) 1201 (-9106279235672, -9106279234944, 363, 367) = _
        rw [runChunks_append, harmonicChunk12] <;> rfl
    _ =
      runChunks (muStep mu1500Table harmonicScale) 99 1401 (32159507914601, 32159507915453, 431, 423) := by
        change runChunks (muStep mu1500Table harmonicScale) (100 + 99) 1301 (5645825610000, 5645825610790, 396, 396) = _
        rw [runChunks_append, harmonicChunk13] <;> rfl
    _ =
      runChunks (muStep mu1500Table harmonicScale) 0 1500 (-1352378506993, -1352378506080, 456, 459) := by
        change runChunks (muStep mu1500Table harmonicScale) (99 + 0) 1401 (32159507914601, 32159507915453, 431, 423) = _
        rw [runChunks_append, harmonicChunk14] <;> rfl
    _ = some (-1352378506993, -1352378506080, 456, 459) := rfl
end

/-- Actual donor accumulator on the explicit independently computed table. -/
theorem mu1500Table_native :
    accumMuHarm mu1500Table (1 <<< 52) 1499 1 0 0 0 0 =
      some (-1352378506993, -1352378506080, 456, 459) := by
  exact (muStep_projection mu1500Table harmonicScale 1499 1 0 0 0 0).symm.trans mu1500Table_chunks

/-- Exact production accumulator conditional only on the queried Möbius rows:
there is no claim that this condition has yet been discharged. -/
theorem first_DE_harmonic_of_rows
    (h : ∀ k, k < 1499 → (buildMu 1500).getD (1 + k) 0 =
      mu1500Table.getD (1 + k) 0) :
    accumMuHarm (buildMu 1500) (1 <<< 52) 1499 1 0 0 0 0 =
      some (-1352378506993, -1352378506080, 456, 459) := by
  have eq := runChunks_congr_interval
    (muStep (buildMu 1500) harmonicScale) (muStep mu1500Table harmonicScale)
    1499 1 (0, 0, 0, 0) (by
      intro k hk s
      simp only [muStep, h k hk])
  exact (muStep_projection (buildMu 1500) harmonicScale 1499 1 0 0 0 0).symm.trans
    (eq.trans mu1500Table_chunks)

end Erdos542.Cert.Audit
