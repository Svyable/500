/-! Double counting for binary incidence rectangles. No code hypotheses. -/
namespace Atlas.Rect

abbrev IDs := List Nat
abbrev Mask := Nat → Nat → Bool
def total (R : IDs) (f : Nat → Nat) := (R.map f).sum
def hits (B : Mask) (I : IDs) (r : Nat) := I.countP (B r)
def miss (B : Mask) (R : IDs) (i : Nat) := R.filter fun r => !(B r i)

theorem add (R : IDs) (f g : Nat → Nat) :
    total R (fun r => f r + g r) = total R f + total R g := by
  induction R with
  | nil => rfl
  | cons x l ih =>
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem const (R : IDs) (k : Nat) : total R (fun _ => k) = R.length * k := by
  induction R with
  | nil => simp [total]
  | cons x l ih =>
    simp only [total, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul] at ih ⊢
    omega

theorem swap (R I : IDs) (f : Nat → Nat → Nat) :
    total I (fun i => total R (fun r => f i r)) =
    total R (fun r => total I (fun i => f i r)) := by
  induction I with
  | nil => simpa [total] using (const R 0).symm
  | cons i l ih =>
    change total R (f i) + total l _ = total R (fun r => f i r + total l (fun j => f j r))
    rw [ih, add]

theorem same (R : IDs) {f g : Nat → Nat} (h : ∀ r ∈ R, f r = g r) :
    total R f = total R g := by
  unfold total
  rw [List.map_congr_left h]

theorem sum_hits (B : Mask) (R I : IDs) (k : Nat)
    (h : ∀ i ∈ I, R.countP (fun r => B r i) = k) :
    total R (hits B I) = I.length * k := by
  have count (l : IDs) (p : Nat → Bool) :
      total l (fun i => if p i then 1 else 0) = l.countP p := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      simp only [total, List.map_cons, List.sum_cons, List.countP_cons] at ih ⊢
      omega
  have e := swap R I (fun i r => if B r i then 1 else 0)
  simp only [count] at e
  unfold hits
  rw [← e, ← const I k]
  exact same _ h

theorem sum_sq (B : Mask) (R I : IDs) (k : Nat)
    (h : ∀ i ∈ I, total (miss B R i) (hits B I) = k) :
    total R (fun r => hits B I r * hits B I r) + I.length * k =
    I.length * total R (hits B I) := by
  let f := hits B I
  have filt (l : IDs) (i : Nat) :
      total l (fun r => if B r i then 0 else f r) = total (miss B l i) f := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      cases b : B x i <;> simp [total, miss, b] at ih ⊢ <;> omega
  have row (l : IDs) (r : Nat) :
      l.countP (B r) * f r + total l (fun i => if B r i then 0 else f r) =
      l.length * f r := by
    induction l with
    | nil => simp [total]
    | cons x l ih =>
      cases b : B r x <;> simp [total, b, Nat.succ_mul] at ih ⊢ <;> omega
  have scale (l : IDs) :
      total l (fun r => I.length * f r) = I.length * total l f := by
    induction l with
    | nil => simp [total]
    | cons x l ih => simp [total, Nat.mul_add] at ih ⊢; omega
  have e := swap R I (fun i r => if B r i then 0 else f r)
  simp only [filt] at e
  have hk : total I (fun i => total (miss B R i) f) = total I (fun _ => k) := same I h
  rw [hk, const] at e
  change total R (fun r => f r * f r) + I.length * k = I.length * total R f
  rw [e, ← add, ← scale]
  exact same R (fun r _ => row I r)

theorem rigid (R : IDs) (f : Nat → Nat)
    (h : total R (fun r => f r * f r) + 12 * R.length = 7 * total R f) :
    ∀ r ∈ R, f r = 3 ∨ f r = 4 := by
  have point (a : Nat) : 7*a ≤ a*a+12 ∧ (a*a+12 = 7*a → a=3 ∨ a=4) := by
    by_cases ha : 7 ≤ a
    · have := Nat.mul_le_mul_right a ha
      omega
    have : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
    rcases this with h0|h0|h0|h0|h0|h0|h0 <;> subst a <;> decide
  have lower (l : IDs) : 7 * total l f ≤ total l (fun r => f r * f r) + 12 * l.length := by
    induction l with
    | nil => simp [total]
    | cons x l ih =>
      have hx := (point (f x)).1
      simp only [total, List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add] at ih ⊢
      omega
  induction R with
  | nil => simp
  | cons x l ih =>
    have hl := lower l
    have hx := (point (f x)).1
    simp only [total, List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add] at h hl ih
    intro r hr
    rcases List.mem_cons.mp hr with he|he
    · subst r; exact (point (f x)).2 (by omega)
    exact ih (by omega) r he

theorem mod56 (R : IDs) (f : Nat → Nat)
    (h : ∀ r ∈ R, f r = 3 ∨ f r = 4 ∨ f r = 11) :
    (total R (fun r => f r * f r) + 12 * R.length) % 56 = (7 * total R f) % 56 := by
  induction R with
  | nil => rfl
  | cons x l ih =>
    have e := ih fun r hr => h r (List.mem_cons_of_mem x hr)
    have a := h x (by simp)
    simp only [total, List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add] at e ⊢
    rcases a with a|a|a <;> rw [a] <;> omega

end Atlas.Rect
