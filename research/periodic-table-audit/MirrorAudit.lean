import Std

/-! Arithmetic audit of the proposed 12-floor table and XOR decay score.
Indices start at zero. Physical existence and decay rates are outside this model. -/
namespace MirrorAudit

def capacity (i : Nat) := 2 * ((i + 3) / 2)^2
def folded (i : Nat) := capacity (min i (11 - i))

theorem mirror (i : Nat) (hi : i < 12) :
    11 - (11 - i) = i ∧ folded (11 - i) = folded i := by
  unfold folded
  rw [show 11 - (11 - i) = i by omega, Nat.min_comm]
  exact ⟨rfl, rfl⟩

theorem table :
    (List.range 12).map folded = [2,8,8,18,18,32,32,18,18,8,8,2] ∧
    ((List.range 6).map capacity).sum = 86 ∧
    ((List.range 12).map folded).sum = 172 ∧
    capacity 7 = 50 ∧ folded 7 = 18 ∧ capacity 12 ≠ 0 := by decide

theorem product :
    8 * 12 * 5 * 24 * 40 * 60 * 120 = 2^16 * 3^4 * 5^4 ∧
    2^16 * 3^4 * 5^4 = 57600^2 ∧ 57600 = 240^2 := by decide

def wt (n : Nat) : Nat :=
  if n = 0 then 0 else n % 2 + wt (n / 2)
termination_by n
decreasing_by omega

def tfi (z : Nat) := wt (z ^^^ (z - 2))
def borrow (m : Nat) := wt (m ^^^ (m - 1))

private theorem step (a b : Nat) :
    wt (a ^^^ b) = (if a % 2 = b % 2 then 0 else 1) + wt (a / 2 ^^^ b / 2) := by
  have h := Nat.xor_mod_two_eq_one (a := a) (b := b)
  have e : (a ^^^ b) % 2 = if a % 2 = b % 2 then 0 else 1 := by
    split <;> omega
  rw [← Nat.xor_div_two, ← e]
  generalize a ^^^ b = n
  by_cases hn : n = 0
  · subst n
    simp
  · rw [wt, ite_eq_right hn]

theorem reduction (z : Nat) (hz : 2 ≤ z) : tfi z = borrow (z / 2) := by
  unfold tfi borrow
  rw [step, show (z - 2) / 2 = z / 2 - 1 by omega]
  rw [ite_eq_left (by omega), Nat.zero_add]

theorem paired (m : Nat) (hm : 0 < m) : tfi (2*m) = tfi (2*m+1) := by
  rw [reduction _ (by omega), reduction _ (by omega), show (2*m+1)/2 = 2*m/2 by omega]

private theorem even (m : Nat) (hm : 0 < m) :
    borrow (2*m) = 1 + borrow m := by
  unfold borrow
  rw [step, ite_eq_right (by omega), show 2*m/2 = m by omega,
      show (2*m-1)/2 = m-1 by omega]

private theorem odd (m : Nat) : borrow (2*m+1) = 1 := by
  unfold borrow
  rw [step, ite_eq_right (by omega), show (2*m+1)/2 = m by omega,
      show (2*m+1-1)/2 = m by omega, Nat.xor_self]
  rw [wt]; rfl

theorem threshold (z k : Nat) (hz : 2 ≤ z) :
    k < tfi z ↔ 2^k ∣ z / 2 := by
  rw [reduction _ hz]
  have hm : 0 < z / 2 := by omega
  generalize z / 2 = m at *
  clear hz
  induction k generalizing m with
  | zero =>
    have h : m = 2*(m/2) ∨ m = 2*(m/2)+1 := by omega
    rcases h with h|h
    · rw [h, even _ (by omega)]
      simp; omega
    · rw [h, odd]
      simp
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2^k)]
    have h : m = 2*(m/2) ∨ m = 2*(m/2)+1 := by omega
    rcases h with h|h
    · rw [h, even _ (by omega), Nat.mul_dvd_mul_iff_left (by decide)]
      have ht := ih (m/2) (by omega)
      omega
    · rw [h, odd]
      have hn : ¬ 2 * 2^k ∣ 2*(m/2)+1 := by
        rintro ⟨d, hd⟩
        rw [Nat.mul_assoc] at hd
        omega
      simp [hn]

theorem residue (z k : Nat) (hz : 2 ≤ z) :
    k < tfi z ↔ z % (2^(k+1)) < 2 := by
  rw [threshold _ _ hz, Nat.pow_succ, Nat.mul_comm (2^k), Nat.dvd_iff_mod_eq_zero,
      ← Nat.mod_mul_right_div_self]
  omega

theorem examples :
    tfi 112 = 4 ∧ tfi 104 = 3 ∧ tfi 88 = 3 ∧ tfi 87 = 1 ∧
    tfi 96 = 5 ∧ tfi 128 = 7 ∧ tfi 172 = 2 ∧ tfi 173 = 2 := by
  have exactScore (z k : Nat) (hz : 2 ≤ z)
      (lo : 2^k ∣ z/2) (hi : ¬ 2^(k+1) ∣ z/2) : tfi z = k+1 := by
    have a := (threshold z k hz).mpr lo
    have b := mt (threshold z (k+1) hz).mp hi
    omega
  repeat' first | constructor | (apply exactScore <;> decide)

end MirrorAudit

namespace MirrorAudit

theorem highScores (z : Nat) (lo : 82 ≤ z) (hi : z ≤ 120) :
    (4 ≤ tfi z ↔ z = 96 ∨ z = 97 ∨ z = 112 ∨ z = 113) ∧
    (5 ≤ tfi z ↔ z = 96 ∨ z = 97) ∧ tfi z ≤ 5 := by
  have a := residue z 3 (by omega)
  have b := residue z 4 (by omega)
  have c := residue z 5 (by omega)
  simp only [Nat.reduceAdd, Nat.reducePow] at a b c
  omega

#print axioms mirror
#print axioms table
#print axioms product
#print axioms paired
#print axioms threshold
#print axioms residue
#print axioms examples
#print axioms highScores
end MirrorAudit

namespace MirrorAudit

/-- A deterministic label can be recovered from a feature exactly when it
is constant on every fiber. No probability or causal interpretation. -/
theorem recoverable {X : Type} (feature : X → Nat) (label : X → Prop) :
    (∃ rule : Nat → Prop, ∀ x, rule (feature x) ↔ label x) ↔
    (∀ x y, feature x = feature y → (label x ↔ label y)) := by
  constructor
  · rintro ⟨rule, h⟩ x y he
    rw [← h x, ← h y, he]
  · intro h
    refine ⟨fun n => ∃ x, feature x = n ∧ label x, fun y => ?_⟩
    exact ⟨fun ⟨x, he, hx⟩ => (h x y he).mp hx, fun hy => ⟨y, rfl, hy⟩⟩

/-- External ground-state observations enter as explicit premises.
The arguments of sfMajority are atomic number and mass number.
Rf-256: https://stem-tools.jlab.org/itselemental/iso104
Rf-257: https://www.nndc.bnl.gov/ensnds/257/Rf/adopted.pdf -/
theorem rfObstruction (sfMajority : Nat → Nat → Prop)
    (h256 : sfMajority 104 256) (h257 : ¬ sfMajority 104 257)
    (feature : Nat → Nat) :
    ¬ ∃ rule : Nat → Prop, ∀ a, a = 256 ∨ a = 257 →
      (rule (feature 104) ↔ sfMajority 104 a) := by
  rintro ⟨rule, h⟩
  exact h257 ((h 257 (.inr rfl)).mp ((h 256 (.inl rfl)).mpr h256))

#print axioms recoverable
#print axioms rfObstruction
end MirrorAudit

namespace MirrorAudit

/-- Even an arbitrary postprocessing of the XOR score cannot mark this cutoff. -/
theorem noScoreCutoff :
    ¬ ∃ rule : Nat → Prop, ∀ z : Nat, 2 ≤ z → (rule (tfi z) ↔ z ≤ 172) := by
  rintro ⟨rule, h⟩
  have yes := (h 172 (by decide)).mpr (by decide)
  have same : tfi 172 = tfi 173 := paired 86 (by decide)
  rw [same] at yes
  exact (by decide : ¬ (173 : Nat) ≤ 172) ((h 173 (by decide)).mp yes)

/-- The hex digit D also occurs at Z = 13, long before the proposed cutoff. -/
theorem noNibbleCutoff :
    ¬ ∃ rule : Nat → Prop, ∀ z : Nat, 2 ≤ z → (rule (z % 16) ↔ z ≤ 172) := by
  rintro ⟨rule, h⟩
  have yes := (h 13 (by decide)).mpr (by decide)
  exact (by decide : ¬ (173 : Nat) ≤ 172) ((h 173 (by decide)).mp yes)

#print axioms noScoreCutoff
#print axioms noNibbleCutoff
end MirrorAudit
