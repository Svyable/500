import Init
set_option autoImplicit false

namespace Distinction
variable {X : Type}

def orbit (T : X → X) (x : X) : Nat → X
  | 0 => x
  | n+1 => T (orbit T x n)

-- 1. No equivariant polar choice from a symmetric state.
theorem fixed_history (T g : X → X) (comm : ∀ x, g (T x) = T (g x))
    (x : X) (h : g x = x) (n : Nat) : g (orbit T x n) = orbit T x n := by
  induction n with
  | zero => exact h
  | succ n ih => simp only [orbit, comm, ih]

theorem no_pole (T g : X → X) (comm : ∀ x, g (T x) = T (g x))
    (x : X) (h : g x = x) (n : Nat) (read : X → Bool)
    (flip : ∀ y, read (g y) = !(read y)) : False := by
  have e := flip (orbit T x n)
  rw [fixed_history T g comm x h n] at e
  cases he : read (orbit T x n) <;> simp [he] at e

theorem distinct_but_swappable :
    false ≠ true ∧ (∀ x y : Bool, (!x = !y) ↔ x = y) ∧ (!false) = true := by
  decide

-- A strict comparison selects a pole. Swapping input labels swaps the answer.
def pick (a b : Nat) : Bool := decide (a < b)
theorem polar_choice (a b : Nat) (hne : a ≠ b) : pick b a = !(pick a b) := by
  by_cases h : a < b
  · have k : ¬ b < a := by omega
    simp [pick, h, k]
  · have k : b < a := by omega
    simp [pick, h, k]

-- 4. An arbitrary stream in a finite list repeats. No decidable equality needed.
theorem repeats (l : List X) (s : Nat → X) (cover : ∀ n, s n ∈ l) :
    ∃ i j, i < j ∧ s i = s j := by
  induction l generalizing s with
  | nil => simpa using cover 0
  | cons x xs ih =>
    by_cases h : ∃ n, s n = x
    · obtain ⟨n, hn⟩ := h
      by_cases k : ∃ m, n < m ∧ s m = x
      · obtain ⟨m, hm, e⟩ := k
        exact ⟨n, m, hm, hn.trans e.symm⟩
      · obtain ⟨i,j,lt,e⟩ := ih (fun t => s (n+1+t)) (by
          intro t
          exact (List.mem_cons.mp (cover _)).resolve_left
            (fun eq => k ⟨n+1+t, by omega, eq⟩))
        exact ⟨n+1+i,n+1+j,by omega,e⟩
    · exact ih s (fun n => (List.mem_cons.mp (cover n)).resolve_left (fun e => h ⟨n,e⟩))

theorem locks (T : X → X) (x : X) (i j : Nat)
    (e : orbit T x i = orbit T x j) (k : Nat) :
    orbit T x (i+k) = orbit T x (j+k) := by
  induction k with
  | zero => exact e
  | succ k ih => exact congrArg T ih

-- 3. Irreflexive transitive comparisons include strict real entropy.
theorem no_strict {Y : Type} (l : List X) (s : Nat → X) (cover : ∀ n, s n ∈ l)
    (S : X → Y) (R : Y → Y → Prop) (irr : ∀ y, ¬ R y y)
    (tr : ∀ a b c, R a b → R b c → R a c)
    (grow : ∀ n, R (S (s n)) (S (s (n+1)))) : False := by
  obtain ⟨i,j,h,e⟩ := repeats l s cover
  have chain : ∀ d, R (S (s i)) (S (s (i+1+d))) := by
    intro d
    induction d with
    | zero => exact grow i
    | succ d ih => exact tr _ _ _ ih (grow _)
  have a := chain (j-(i+1))
  rw [show i+1+(j-(i+1)) = j by omega, e] at a
  exact irr _ a

-- Strict progress at every genuine change forces eventual rest.
theorem settles {Y : Type} (l : List X) (T : X → X) (x : X)
    (cover : ∀ n, orbit T x n ∈ l)
    (S : X → Y) (R : Y → Y → Prop) (irr : ∀ y, ¬ R y y)
    (tr : ∀ a b c, R a b → R b c → R a c)
    (grow : ∀ y, y ≠ T y → R (S y) (S (T y))) :
    ∃ n, ∀ k, orbit T x (n+k) = orbit T x n := by
  have ex : ∃ n, orbit T x n = orbit T x (n+1) := by
    apply Classical.byContradiction
    intro h
    exact no_strict l _ cover S R irr tr (fun n => grow _ (fun e => h ⟨n,e⟩))
  obtain ⟨n,hn⟩ := ex
  refine ⟨n, ?_⟩
  intro k
  induction k with
  | zero => rfl
  | succ k ih => exact (congrArg T ih).trans hn.symm

-- A bounded rational observable n/(n+1), expressed by cross multiplication.
theorem bounded_progress (n : Nat) :
    n < n+1 ∧ n*(n+2) < (n+1)*(n+1) := by
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
  omega

-- Exact rational progress encoded in the order on denominator indices.
theorem clock_escape (n : Nat) : orbit Nat.succ 0 n = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

private theorem minimum (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  obtain ⟨n,hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : ∃ m, m < n ∧ P m
    · obtain ⟨m,lt,hm⟩ := e
      exact ih m lt hm
    · exact ⟨n,hn,fun m hm => by
        apply Nat.le_of_not_gt
        exact fun lt => e ⟨m,lt,hm⟩⟩

theorem shift (T : X → X) (x : X) (n : Nat) :
    orbit T (T x) n = orbit T x (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg T ih

-- Exact characterization. A decreasing remaining-time rank is equivalent
-- to a strict entropy arrow on changes (use reverse order).
theorem rank_iff (T : X → X) :
    (∃ d : X → Nat, ∀ x, x ≠ T x → d (T x) + 1 = d x) ↔
    (∀ x, ∃ n, orbit T x n = orbit T x (n+1)) := by
  constructor
  · rintro ⟨d,hd⟩ x
    have aux : ∀ k, ∀ y, d y = k → ∃ n, orbit T y n = orbit T y (n+1) := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        intro y hy
        by_cases e : y = T y
        · exact ⟨0,e⟩
        · have a := hd y e
          obtain ⟨n,hn⟩ := ih (d (T y)) (by omega) (T y) rfl
          exact ⟨n+1, by simpa only [shift] using hn⟩
    exact aux _ x rfl
  · intro h
    let d := fun x => Classical.choose (minimum _ (h x))
    have spec (x : X) : orbit T x (d x) = orbit T x (d x+1) ∧
        ∀ m, orbit T x m = orbit T x (m+1) → d x ≤ m :=
      Classical.choose_spec (minimum _ (h x))
    refine ⟨d, ?_⟩
    intro x ne
    have b := (spec (T x)).1
    simp only [shift] at b
    have up := (spec x).2 _ b
    have a := (spec x).1
    cases e : d x with
    | zero =>
      rw [e] at a
      exact False.elim (ne a)
    | succ n =>
      rw [e] at a
      have low := (spec (T x)).2 n (by simpa only [shift] using a)
      omega

theorem reversible_static (T : X → X) (inj : ∀ a b, T a = T b → a = b)
    (x : X) (rest : ∃ n, orbit T x n = orbit T x (n+1)) : x = T x := by
  obtain ⟨n,hn⟩ := rest
  induction n with
  | zero => exact hn
  | succ n ih => exact ih (inj _ _ hn)

end Distinction

namespace Distinction
variable {X : Type}

-- The combined obstruction includes arbitrary strictly ordered observables.
theorem finite_arrow_iff (states : List X) (T : X → X) (all : ∀ x, x ∈ states) :
    (∃ R : X → X → Prop, (∀ x, ¬ R x x) ∧
      (∀ x y z, R x y → R y z → R x z) ∧ (∀ x, x ≠ T x → R x (T x))) ↔
    (∃ d : X → Nat, ∀ x, x ≠ T x → d (T x) + 1 = d x) := by
  constructor
  · rintro ⟨R,irr,tr,grow⟩
    apply (rank_iff T).mpr
    intro x
    obtain ⟨n,h⟩ := settles states T x (fun _ => all _) id R irr tr grow
    exact ⟨n,(h 1).symm⟩
  · rintro ⟨d,hd⟩
    refine ⟨fun x y => d y < d x, fun x => Nat.lt_irrefl _, ?_, ?_⟩
    · exact fun _ _ _ a b => Nat.lt_trans b a
    · intro x h
      exact Nat.lt_of_succ_le (Nat.le_of_eq (hd x h))

-- A weak monotone observable stabilizes even if the state keeps moving.
theorem plateau (states : List X) (T : X → X) (x : X)
    (cover : ∀ n, orbit T x n ∈ states) (s : X → Nat)
    (weak : ∀ y, s y ≤ s (T y)) :
    ∃ n, ∀ k, s (orbit T x (n+k)) = s (orbit T x n) := by
  obtain ⟨i,j,lt,e⟩ := repeats states _ cover
  have mono : ∀ a b, a ≤ b → s (orbit T x a) ≤ s (orbit T x b) := by
    intro a b ab
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ab
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih => exact Nat.le_trans (ih (by omega)) (weak _)
  refine ⟨i, ?_⟩
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    have lo := mono i (i+(k+1)) (by omega)
    have hi := mono (i+(k+1)) (j+k) (by omega)
    rw [← locks T x i j e k, ih] at hi
    exact Nat.le_antisymm hi lo

theorem moving_plateau :
    (∀ b : Bool, b ≠ (!b)) ∧
    (∀ b : Bool, (fun _ : Bool => (0 : Nat)) b = (fun _ : Bool => (0 : Nat)) (!b)) := by
  decide
end Distinction
