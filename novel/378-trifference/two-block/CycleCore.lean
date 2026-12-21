import Std

namespace TriffCycleCore

def Apart {W K : Type} (c : W → K) (x y z : W) : Prop :=
  c x ≠ c y ∧ c x ≠ c z ∧ c y ≠ c z

/-- In a simple bipartite edge model, the rainbow paths of length three
are precisely the triples that need the third coordinate. -/
theorem separates_iff_rainbow_paths {W A B K : Type}
    (a : W → A) (b : W → B) (c : W → K)
    (simple : ∀ x y, a x = a y → b x = b y → x = y) :
    (∀ x y z, x ≠ y → x ≠ z → y ≠ z →
      Apart a x y z ∨ Apart b x y z ∨ Apart c x y z) ↔
    (∀ x y z, x ≠ y → x ≠ z → y ≠ z →
      a x = a y → b y = b z → Apart c x y z) := by
  constructor
  · intro h x y z hxy hxz hyz ha hb
    exact ((h x y z hxy hxz hyz).resolve_left
      (fun h => h.1 ha)).resolve_left (fun h => h.2.2 hb)
  · intro h x y z hxy hxz hyz
    classical
    by_cases ha : Apart a x y z
    · exact Or.inl ha
    by_cases hb : Apart b x y z
    · exact Or.inr (Or.inl hb)
    refine Or.inr (Or.inr ?_)
    have xa : a x = a y ∨ a x = a z ∨ a y = a z := by
      grind [Apart]
    have xb : b x = b y ∨ b x = b z ∨ b y = b z := by
      grind [Apart]
    rcases xa with e|e|e <;> rcases xb with f|f|f
    · exact (hxy (simple x y e f)).elim
    · have q := h y x z hxy.symm hyz hxz e.symm f
      exact ⟨q.1.symm, q.2.2, q.2.1⟩
    · exact h x y z hxy hxz hyz e f
    · have q := h z x y hxz.symm hyz.symm hxy e.symm f
      exact ⟨q.2.2, q.1.symm, q.2.1.symm⟩
    · exact (hxz (simple x z e f)).elim
    · have q := h x z y hxz hxy hyz.symm e f.symm
      exact ⟨q.2.1, q.1, q.2.2.symm⟩
    · have q := h z y x hyz.symm hxz.symm hxy.symm e.symm f.symm
      exact ⟨q.2.2.symm, q.2.1.symm, q.1.symm⟩
    · have q := h y z x hyz hxy.symm hxz.symm e f.symm
      exact ⟨q.2.1.symm, q.2.2.symm, q.1⟩
    · exact (hyz (simple y z e f)).elim

/-- Any fourth edge in a locally rainbow ternary path repeats the first color. -/
theorem rainbow_window_forces_period_three (a b c d : Fin 3)
    (x : a ≠ b ∧ a ≠ c ∧ b ≠ c)
    (y : b ≠ c ∧ b ≠ d ∧ c ≠ d) : a = d := by
  have h : ∀ a b c d : Fin 3,
    (a ≠ b ∧ a ≠ c ∧ b ≠ c) →
    (b ≠ c ∧ b ≠ d ∧ c ≠ d) → a = d := by decide
  exact h a b c d x y

/-- The period of a ternary sequence whose consecutive triples are
rainbow is a multiple of three. This applies to every cycle separately. -/
theorem cycle_length_dvd_three (f : Nat → Fin 3) (length : Nat)
    (hp : ∀ n, f (n+length) = f n)
    (hr : ∀ n, f n ≠ f (n+1) ∧ f n ≠ f (n+2) ∧ f (n+1) ≠ f (n+2)) :
    3 ∣ length := by
  have step (n : Nat) : f (n+3) = f n := by
    apply Eq.symm
    exact rainbow_window_forces_period_three _ _ _ _ (hr n) (hr (n+1))
  have stepN (k r : Nat) : f (3*k+r) = f r := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 3*(k+1)+r = (3*k+r)+3 by omega, step, ih]
  have h : f (length % 3) = f 0 := by
    rw [← stepN (length / 3)]
    have e : 3*(length/3)+length%3 = 0+length := by omega
    rw [e, hp]
  have h0 := hr 0
  have ans : length % 3 = 0 := by
    rcases (show length%3=0 ∨ length%3=1 ∨ length%3=2 by omega) with q|q|q
    · exact q
    · exact (h0.1 ((q ▸ h).symm)).elim
    · exact (h0.2.1 ((q ▸ h).symm)).elim
  omega

#print axioms cycle_length_dvd_three
#print axioms separates_iff_rainbow_paths
#print axioms rainbow_window_forces_period_three

end TriffCycleCore
