/- All binomial counts scaled by six. Variables are integers for exact subtraction. -/
namespace Kleitman
def B (n : Int) := n*(n-1)*(n-2)
def U (n t : Int) := max (B (3*t+2)) (B n - B (n-t))
def T (n l : Int) := B n - B (n-l+1)

def Main (s l : Int) : Prop :=
  let n := 4*s-l
  U n (s-1) = B n - B (n-s+1) ∧
  U n (l-1) = T n l ∧
  (if l = 4 then
    U n (s-1) + 6*n < T n l + B (n-9) ∧
    U n (s-1) + 3*n*(n+1) < T n l + B (n-5)
  else U n (s-1) + 3*n*(n+1) < T n l + B (n-3*l+3))

def Long (s l : Int) : Prop :=
  let n := 4*s-l
  U n (s-1) < T n l + B (n-3*l-1)

theorem line2 (x : Int) (hx : 0 ≤ x) : Main (x+9) 2 ∧ Long (x+9) 2 := by
  have h2 := Int.mul_nonneg hx hx
  have h3 := Int.mul_nonneg h2 hx
  simp [Main, Long, U, B, T, Int.max_def]
  grind
theorem line3 (x : Int) (hx : 0 ≤ x) : Main (x+12) 3 ∧ Long (x+12) 3 := by
  have h2 := Int.mul_nonneg hx hx
  have h3 := Int.mul_nonneg h2 hx
  simp [Main, Long, U, B, T, Int.max_def]
  grind
theorem line4 (x : Int) (hx : 0 ≤ x) : Main (x+15) 4 ∧ Long (x+15) 4 := by
  have h2 := Int.mul_nonneg hx hx
  have h3 := Int.mul_nonneg h2 hx
  simp [Main, Long, U, B, T, Int.max_def]
  grind

/- In all eight intervening cases blocks have one or two points in H.
   C(h,1)*C(m,3) and C(h,2)*C(m,2) bound the two incidences. -/
def Cross (s l : Int) : Prop :=
  let n := 4*s-l
  let h := if s=14 then 12 else 9
  let r := s-l
  let m := 4*r-h
  let rhs := T n l + B (n-3*l-1)
  let gap := U n (s-1) - rhs
  r ≤ h ∧ h < 2*r ∧
  U n (l + h/3 - 1) < rhs ∧
  gap*(2*r-h) < h * B m ∧
  (h=r ∨ 2*gap*(h-r) < 3*h*(h-1)*m*(m-1))

def Good (s l : Int) := Main s l ∧ (Long s l ∨ Cross s l)

theorem margins (s l : Int) (range : (l=2 ∧ 9≤s) ∨ (l=3 ∧ 9≤s) ∨ (l=4 ∧ 10≤s)) :
    Good s l := by
  rcases range with ⟨rfl,hs⟩ | ⟨rfl,hs⟩ | ⟨rfl,hs⟩
  · obtain ⟨a,b⟩ := line2 (s-9) (by omega)
    rw [Int.sub_add_cancel] at a b
    exact ⟨a,.inl b⟩
  · by_cases h : 12 ≤ s
    · obtain ⟨a,b⟩ := line3 (s-12) (by omega)
      rw [Int.sub_add_cancel] at a b
      exact ⟨a,.inl b⟩
    have : s = 9 ∨ s = 10 ∨ s = 11 := by omega
    rcases this with rfl|rfl|rfl <;> refine ⟨?_,.inr ?_⟩ <;>
      simp only [Main, Cross] <;> decide
  · by_cases h : 15 ≤ s
    · obtain ⟨a,b⟩ := line4 (s-15) (by omega)
      rw [Int.sub_add_cancel] at a b
      exact ⟨a,.inl b⟩
    have : s = 10 ∨ s = 11 ∨ s = 12 ∨ s = 13 ∨ s = 14 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl <;> refine ⟨?_,.inr ?_⟩ <;>
      simp only [Main, Cross] <;> decide

#print axioms margins
end Kleitman
