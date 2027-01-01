import HigherMoments
import NineAdaptive

/-!
# Transporting obstructions to larger rectangles

Zero extension preserves each measured moment on the original lines. A probe
outside the original rectangle has a known answer, so a decision tree there
can be simulated at the same depth on any nonempty smaller rectangle.
The six signed permutations thereby obstruct three fixed readings and two
adaptive readings for every pair of side lengths at least nine.
-/

namespace MomentTomography

variable {u v m n d : ℕ}

/-- Zero extension of a binary grid at the same coordinate origin. -/
def padGrid (P : Grid u v) : Grid m n := fun i j =>
  if hi : i.val < u then
    if hj : j.val < v then P ⟨i.val, hi⟩ ⟨j.val, hj⟩ else false
  else false

theorem padGrid_injective (hm : u ≤ m) (hn : v ≤ n) :
    Function.Injective (padGrid : Grid u v → Grid m n) := by
  intro P Q h
  funext i j
  have e := congrFun (congrFun h (Fin.castLE hm i)) (Fin.castLE hn j)
  simpa [padGrid, Fin.castLE] using e

private theorem pad_zero (hm : u ≤ m) (x : Fin u → ℤ) (h : ZeroMoments x) :
    ZeroMoments (padTo x : Fin m → ℤ) := by
  unfold ZeroMoments
  rw [moment_padTo hm, moment_padTo hm, moment_padTo hm]
  exact h

/-- All old rows and columns retain their reports. New lines are zero. -/
theorem sameReports_padGrid (hm : u ≤ m) (hn : v ≤ n) {P Q : Grid u v}
    (h : SameReports P Q) : SameReports (padGrid P : Grid m n) (padGrid Q) := by
  constructor
  · intro i
    by_cases hi : i.val < u
    · have eq : diff (padGrid P : Grid m n) (padGrid Q) i =
          padTo (diff P Q ⟨i.val, hi⟩) := by
        funext j
        by_cases hj : j.val < v <;> simp [padGrid, diff, padTo, hi, hj]
      rw [eq]
      exact pad_zero hn _ (h.1 _)
    · have eq : diff (padGrid P : Grid m n) (padGrid Q) i = 0 := by
        funext j
        simp [diff, padGrid, hi]
      rw [eq]
      exact ⟨moment_zero _ _, moment_zero _ _, moment_zero _ _⟩
  · intro j
    by_cases hj : j.val < v
    · have eq : (fun i => diff (padGrid P : Grid m n) (padGrid Q) i j) =
          padTo (fun k => diff P Q k ⟨j.val, hj⟩) := by
        funext i
        by_cases hi : i.val < u <;> simp [padGrid, diff, padTo, hi, hj]
      rw [eq]
      exact pad_zero hm _ (h.2 _)
    · have eq : (fun i => diff (padGrid P : Grid m n) (padGrid Q) i j) = 0 := by
        funext i
        by_cases hi : i.val < u <;> simp [diff, padGrid, hi, hj]
      rw [eq]
      exact ⟨moment_zero _ _, moment_zero _ _, moment_zero _ _⟩

/-- A depth-d binary tree labels its leaves by integers below 2^d. -/
private theorem leaf_code {S : Grid m n → Prop} (h : Resolves d S) :
    ∃ code : Grid m n → ℕ, (∀ P, code P < 2^d) ∧
      ∀ P Q, S P → S Q → code P = code Q → P = Q := by
  induction d generalizing S with
  | zero => exact ⟨fun _ => 0, fun _ => by simp, fun P Q hp hq _ => h P Q hp hq⟩
  | succ d ih =>
    obtain ⟨i, j, nextTree⟩ := h
    obtain ⟨f, hf, ef⟩ := ih (nextTree false)
    obtain ⟨t, ht, et⟩ := ih (nextTree true)
    refine ⟨fun P => if P i j then 2^d + t P else f P, ?_, ?_⟩
    · intro P
      have hfP := hf P
      have htP := ht P
      rw [pow_succ]
      cases p : P i j <;> simp only [p, ite_true, Bool.false_eq_true, ite_false] <;> omega
    · intro P Q hp hq e
      cases a : P i j <;> cases b : Q i j <;> simp only [a, b, ite_true, Bool.false_eq_true,
        ite_false] at e
      · exact ef P Q ⟨hp, a⟩ ⟨hq, b⟩ e
      · have := hf P
        omega
      · have := hf Q
        omega
      · exact et P Q ⟨hp, a⟩ ⟨hq, b⟩ (Nat.add_left_cancel e)

/-- An adaptive tree needs enough leaves for any injectively indexed
subfamily of its candidate set. -/
theorem card_le_of_resolves {α : Type} [Fintype α] {S : Grid m n → Prop}
    (h : Resolves d S) (f : α → Grid m n) (hf : Function.Injective f)
    (hs : ∀ a, S (f a)) : Fintype.card α ≤ 2^d := by
  obtain ⟨code, bound, sep⟩ := leaf_code h
  let g : α → Fin (2^d) := fun a => ⟨code (f a), bound (f a)⟩
  have inj : Function.Injective g :=
    fun {x y} e => hf (sep _ _ (hs x) (hs y) (congrArg Fin.val e))
  simpa using Fintype.card_le_of_injective g inj

private def projectCell (hu : 0 < u) (hv : 0 < v)
    (c : Fin m × Fin n) : Fin u × Fin v :=
  (if hi : c.1.val < u then ⟨c.1.val, hi⟩ else ⟨0, hu⟩,
   if hj : c.2.val < v then ⟨c.2.val, hj⟩ else ⟨0, hv⟩)

private def answer (u v : ℕ) (c : Fin m × Fin n) (b : Bool) : Bool :=
  if c.1.val < u ∧ c.2.val < v then b else false

private theorem pad_read (hu : 0 < u) (hv : 0 < v) (P : Grid u v) (c : Fin m × Fin n) :
    (padGrid P : Grid m n) c.1 c.2 =
      answer u v c (P (projectCell hu hv c).1 (projectCell hu hv c).2) := by
  by_cases hi : c.1.val < u <;> by_cases hj : c.2.val < v <;>
    simp [padGrid, answer, projectCell, hi, hj]

private theorem simulate (hu : 0 < u) (hv : 0 < v) (hm : u ≤ m) (hn : v ≤ n)
    {S : Grid u v → Prop} {T : Grid m n → Prop}
    (sub : ∀ P, S P → T (padGrid P)) (h : Resolves d T) : Resolves d S := by
  induction d generalizing S T with
  | zero =>
    exact fun P Q hp hq => padGrid_injective hm hn (h _ _ (sub P hp) (sub Q hq))
  | succ d ih =>
    obtain ⟨i, j, children⟩ := h
    let c := projectCell hu hv (i,j)
    refine ⟨c.1, c.2, fun b => ih ?_ (children (answer u v (i,j) b))⟩
    rintro P ⟨hp, e⟩
    exact ⟨sub P hp, (pad_read hu hv P (i,j)).trans (congrArg (answer u v (i,j)) e)⟩

/-- Restrict a larger tree to the smaller report fibre at no query cost.
A probe in the added border is simulated by a dummy read followed by the
known false branch, which explains the nonempty-axis hypotheses. -/
theorem resolves_of_padGrid (hu : 0 < u) (hv : 0 < v) (hm : u ≤ m) (hn : v ≤ n)
    (R : Grid u v) (h : Resolves d (SameReports (padGrid R : Grid m n))) :
    Resolves d (SameReports R) :=
  simulate hu hv hm hn (fun _ e => sameReports_padGrid hm hn e) h

/-- Six distinct padded signed permutations occupy one common report fibre. -/
theorem padded_six (hm : 9 ≤ m) (hn : 9 ≤ n) :
    Function.Injective (fun p => (padGrid (sample9 p) : Grid m n)) ∧
      ∀ p q, SameReports (padGrid (sample9 p) : Grid m n) (padGrid (sample9 q)) :=
  ⟨(padGrid_injective hm hn).comp sample9_injective,
    fun p q => sameReports_padGrid hm hn (sample9_reports p q)⟩

/-- There is a single report for which every triple of fixed readings
fails, even if chosen after learning the report. -/
theorem padded_three_fixed_fail (hm : 9 ≤ m) (hn : 9 ≤ n) (a b c : Fin m × Fin n) :
    ∃ P Q : Grid m n, SameReports (padGrid (sample9 0)) P ∧
      SameReports (padGrid (sample9 0)) Q ∧ P ≠ Q ∧ P a.1 a.2 = Q a.1 a.2 ∧
      P b.1 b.2 = Q b.1 b.2 ∧ P c.1 c.2 = Q c.1 c.2 := by
  let proj : Fin m × Fin n → Fin 9 × Fin 9 := projectCell (by decide) (by decide)
  obtain ⟨p, q, ne, ea, eb, ec⟩ := three_fixed_fail (proj a) (proj b) (proj c)
  have agree (x : Fin m × Fin n)
      (e : sample9 p (proj x).1 (proj x).2 = sample9 q (proj x).1 (proj x).2) :
      (padGrid (sample9 p) : Grid m n) x.1 x.2 = (padGrid (sample9 q) : Grid m n) x.1 x.2 :=
    (pad_read (by decide) (by decide) (sample9 p) x).trans
      ((congrArg (answer 9 9 x) e).trans (pad_read (by decide) (by decide) (sample9 q) x).symm)
  obtain ⟨inj, common⟩ := padded_six hm hn
  exact ⟨_, _, common 0 p, common 0 q, fun e => ne (inj e), agree a ea, agree b eb, agree c ec⟩

/-- The same report defeats every two-step decision tree. -/
theorem padded_two_adaptive_fail (hm : 9 ≤ m) (hn : 9 ≤ n) :
    ¬ Resolves 2 (SameReports (padGrid (sample9 0) : Grid m n)) :=
  fun h => two_adaptive_fail (resolves_of_padGrid (by decide) (by decide) hm hn _ h)

#print axioms padGrid_injective
#print axioms sameReports_padGrid
#print axioms card_le_of_resolves
#print axioms resolves_of_padGrid
#print axioms padded_six
#print axioms padded_three_fixed_fail
#print axioms padded_two_adaptive_fail

end MomentTomography
