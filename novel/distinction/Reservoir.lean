import Balance
set_option autoImplicit false
namespace Distinction

-- The store must compensate for the entire cumulative imbalance.
def drift (S p : Nat → Int) (i : Nat) := total p i - S i

theorem ledger_iff (S E p : Nat → Int) :
    balances S E p ↔ ∃ a : Int, ∀ i, E i = a + drift S p i := by
  constructor
  · intro h
    refine ⟨S 0 + E 0,fun i => ?_⟩
    have q := integrate_flux p (fun j => S j + E j) i (by
      intro j _
      have e := h j
      dsimp only
      omega)
    unfold drift
    omega
  · rintro ⟨a,h⟩ i
    rw [h (i+1),h i]
    unfold drift
    rw [total]
    omega

-- For an infinite schedule, a one-sided bound guarantees that some integer
-- time achieves the minimum drift, by descent in the natural numbers.
theorem min_drift (f : Nat → Int) (lo : Int) (bound : ∀ i, lo ≤ f i) :
    ∃ j, ∀ i, f j ≤ f i := by
  have aux : ∀ n : Nat, ∀ j, (f j - lo).toNat = n → ∃ t, ∀ i, f t ≤ f i := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro j e
      by_cases h : ∃ i, f i < f j
      · obtain ⟨i,p⟩ := h
        have z := bound i
        exact ih (f i - lo).toNat (by omega) i rfl
      · exact ⟨j, fun i => by by_cases q : f i < f j; exact False.elim (h ⟨i,q⟩); omega⟩
  exact aux _ 0 rfl

theorem capacity_iff (S p : Nat → Int) (C : Int) :
    (∃ E, balances S E p ∧ ∀ i, 0 ≤ E i ∧ E i ≤ C) ↔
    ∀ i j, drift S p i - drift S p j ≤ C := by
  constructor
  · rintro ⟨E,h,b⟩ i j
    obtain ⟨a,e⟩ := (ledger_iff S E p).mp h
    have x := b i
    have y := b j
    rw [e] at x y
    omega
  · intro h
    obtain ⟨j,m⟩ := min_drift (drift S p) (drift S p 0 - C) (by
      intro i; have a := h 0 i; omega)
    refine ⟨fun i => -drift S p j + drift S p i,
      (ledger_iff _ _ _).mpr ⟨_,fun _ => rfl⟩, ?_⟩
    intro i
    have a := h i j
    have b := m i
    dsimp only
    omega

-- A zero net change does not guarantee feasibility inside a cycle.
def pulse (i : Nat) : Int := if i = 1 then 7 else 0

theorem pulse_threshold (C : Int) :
    (∃ E, balances pulse E (fun _ => 0) ∧ ∀ i, 0 ≤ E i ∧ E i ≤ C) ↔ 7 ≤ C := by
  rw [capacity_iff]
  have zero (i : Nat) : total (fun _ => 0) i = 0 := by
    induction i with
    | zero => rfl
    | succ _ ih => simp [total, ih]
  simp only [drift,zero,pulse]
  constructor
  · intro h; simpa using h 0 1
  · intro h i j; split <;> split <;> omega
end Distinction
