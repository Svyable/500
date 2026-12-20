import Bounds
namespace TopTwo
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

/-- Arbitrary directed weights on the triangle and a regular tournament of
uniform edge weight on the other five candidates. No cross-block ballots. -/
def mix (a b c d e f g : Nat) : Profile :=
  List.replicate a (0,1) ++ List.replicate b (0,2) ++
  List.replicate c (1,0) ++ List.replicate d (1,2) ++
  List.replicate e (2,0) ++ List.replicate f (2,1) ++
  ((five 3 4 5 6 7).flatMap fun x => List.replicate g x)

def Good (P : Profile) (S : Committee) : Prop :=
  S ∈ triples 8 ∧ ∀ x < 8, hit S x = false →
    10 * P.length ≤ 19 * score P S x

private theorem copies (n : Nat) (x : Ballot) (p : Ballot → Bool) :
    ((List.replicate n x).filter p).length = if p x then n else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases h : p x <;> simp [List.replicate_succ, List.filter_cons, h, ih]

private theorem size (a b c d e f g : Nat) :
    (mix a b c d e f g).length = a+b+c+d+e+f+10*g := by
  simp [mix,five]
  omega

private theorem pick0 (a b c d e f g : Nat)
    (h : 10*(a+b+c+d+e+f) ≤ 33*g) :
    Good (mix a b c d e f g) (3,4,5) := by
  refine ⟨(triples_spec _ _ _ _).mpr (by decide), ?_⟩
  intro x hx ho
  rw [size]
  have casesX : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 6 ∨ x = 7 := by
    simp [hit] at ho
    omega
  rcases casesX with rfl | rfl | rfl | rfl | rfl <;>
    simp only [score, mix, five, List.flatMap_cons, List.flatMap_nil, List.filter_append,
      List.length_append, copies, List.filter_nil, List.length_nil] <;>
    simp [forced, hit] <;> omega

private theorem pick1 (a b c d e f g : Nat)
    (h : 10*(a+b+c+d+e+f) + 100*g ≤ 19*(a+b+7*g)) (l : 10*(a+b+c+d+e+f)+100*g ≤ 19*(a+b+c+e+6*g)) :
    Good (mix a b c d e f g) (0,3,5) := by
  refine ⟨(triples_spec _ _ _ _).mpr (by decide), ?_⟩
  intro x hx ho
  rw [size]
  have casesX : x = 1 ∨ x = 2 ∨ x = 4 ∨ x = 6 ∨ x = 7 := by
    simp [hit] at ho
    omega
  rcases casesX with rfl | rfl | rfl | rfl | rfl <;>
    simp only [score, mix, five, List.flatMap_cons, List.flatMap_nil, List.filter_append,
      List.length_append, copies, List.filter_nil, List.length_nil] <;>
    simp [forced, hit] <;> omega

private theorem pick2 (a b c d e f g : Nat)
    (h : 10*(a+b+c+d+e+f) + 100*g ≤ 19*(c+d+7*g)) (l : 10*(a+b+c+d+e+f)+100*g ≤ 19*(c+d+a+f+6*g)) :
    Good (mix a b c d e f g) (1,3,5) := by
  refine ⟨(triples_spec _ _ _ _).mpr (by decide), ?_⟩
  intro x hx ho
  rw [size]
  have casesX : x = 0 ∨ x = 2 ∨ x = 4 ∨ x = 6 ∨ x = 7 := by
    simp [hit] at ho
    omega
  rcases casesX with rfl | rfl | rfl | rfl | rfl <;>
    simp only [score, mix, five, List.flatMap_cons, List.flatMap_nil, List.filter_append,
      List.length_append, copies, List.filter_nil, List.length_nil] <;>
    simp [forced, hit] <;> omega

private theorem pick3 (a b c d e f g : Nat)
    (h : 10*(a+b+c+d+e+f) + 100*g ≤ 19*(e+f+7*g)) (l : 10*(a+b+c+d+e+f)+100*g ≤ 19*(e+f+b+d+6*g)) :
    Good (mix a b c d e f g) (2,3,5) := by
  refine ⟨(triples_spec _ _ _ _).mpr (by decide), ?_⟩
  intro x hx ho
  rw [size]
  have casesX : x = 0 ∨ x = 1 ∨ x = 4 ∨ x = 6 ∨ x = 7 := by
    simp [hit] at ho
    omega
  rcases casesX with rfl | rfl | rfl | rfl | rfl <;>
    simp only [score, mix, five, List.flatMap_cons, List.flatMap_nil, List.filter_append,
      List.length_append, copies, List.filter_nil, List.length_nil] <;>
    simp [forced, hit] <;> omega

private theorem pick4 (a b c d e f g : Nat)
    (h : 10*(a+b+c+d+e+f)+100*g ≤ 19*(c+d+e+f+4*g)) (l : 10*(a+b+c+d+e+f)+100*g ≤ 19*((a+b+c+d+e+f)+3*g)) :
    Good (mix a b c d e f g) (1,2,3) := by
  refine ⟨(triples_spec _ _ _ _).mpr (by decide), ?_⟩
  intro x hx ho
  rw [size]
  have casesX : x = 0 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by
    simp [hit] at ho
    omega
  rcases casesX with rfl | rfl | rfl | rfl | rfl <;>
    simp only [score, mix, five, List.flatMap_cons, List.flatMap_nil, List.filter_append,
      List.length_append, copies, List.filter_nil, List.length_nil] <;>
    simp [forced, hit] <;> omega

private theorem pick5 (a b c d e f g : Nat)
    (h : 10*(a+b+c+d+e+f)+100*g ≤ 19*(a+b+e+f+4*g)) (l : 10*(a+b+c+d+e+f)+100*g ≤ 19*((a+b+c+d+e+f)+3*g)) :
    Good (mix a b c d e f g) (0,2,3) := by
  refine ⟨(triples_spec _ _ _ _).mpr (by decide), ?_⟩
  intro x hx ho
  rw [size]
  have casesX : x = 1 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by
    simp [hit] at ho
    omega
  rcases casesX with rfl | rfl | rfl | rfl | rfl <;>
    simp only [score, mix, five, List.flatMap_cons, List.flatMap_nil, List.filter_append,
      List.length_append, copies, List.filter_nil, List.length_nil] <;>
    simp [forced, hit] <;> omega

private theorem pick6 (a b c d e f g : Nat)
    (h : 10*(a+b+c+d+e+f)+100*g ≤ 19*(a+b+c+d+4*g)) (l : 10*(a+b+c+d+e+f)+100*g ≤ 19*((a+b+c+d+e+f)+3*g)) :
    Good (mix a b c d e f g) (0,1,3) := by
  refine ⟨(triples_spec _ _ _ _).mpr (by decide), ?_⟩
  intro x hx ho
  rw [size]
  have casesX : x = 2 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by
    simp [hit] at ho
    omega
  rcases casesX with rfl | rfl | rfl | rfl | rfl <;>
    simp only [score, mix, five, List.flatMap_cons, List.flatMap_nil, List.filter_append,
      List.length_append, copies, List.filter_nil, List.length_nil] <;>
    simp [forced, hit] <;> omega

/-- No restrictions on the relative sizes or orientations of the six triangle weights. -/
theorem triangle_pentagon (a b c d e f g : Nat) :
    ∃ S, Good (mix a b c d e f g) S := by
  by_cases small : 10*(a+b+c+d+e+f) ≤ 33*g
  · exact ⟨_, pick0 a b c d e f g small⟩
  by_cases large : 43*g ≤ 9*(a+b+c+d+e+f)
  · have l : 10*(a+b+c+d+e+f)+100*g ≤ 19*((a+b+c+d+e+f)+3*g) := by omega
    by_cases h0 : 10*(a+b+c+d+e+f)+100*g ≤ 19*(c+d+e+f+4*g)
    · exact ⟨_, pick4 a b c d e f g h0 l⟩
    by_cases h1 : 10*(a+b+c+d+e+f)+100*g ≤ 19*(a+b+e+f+4*g)
    · exact ⟨_, pick5 a b c d e f g h1 l⟩
    by_cases h2 : 10*(a+b+c+d+e+f)+100*g ≤ 19*(a+b+c+d+4*g)
    · exact ⟨_, pick6 a b c d e f g h2 l⟩
    have high : 9*(a+b+c+d+e+f) < 81*g := by omega
    by_cases m0 : 2*(a+b+c+d+e+f) ≤ 3*(a+b+c+e)
    · exact ⟨_, pick1 a b c d e f g (by omega) (by omega)⟩
    by_cases m1 : 2*(a+b+c+d+e+f) ≤ 3*(c+d+a+f)
    · exact ⟨_, pick2 a b c d e f g (by omega) (by omega)⟩
    by_cases m2 : 2*(a+b+c+d+e+f) ≤ 3*(e+f+b+d)
    · exact ⟨_, pick3 a b c d e f g (by omega) (by omega)⟩
    omega
  by_cases big0 : 10*(a+b+c+d+e+f)+100*g ≤ 19*(a+b+6*g)
  · exact ⟨_, pick1 a b c d e f g (by omega) (by omega)⟩
  by_cases big1 : 10*(a+b+c+d+e+f)+100*g ≤ 19*(c+d+6*g)
  · exact ⟨_, pick2 a b c d e f g (by omega) (by omega)⟩
  by_cases big2 : 10*(a+b+c+d+e+f)+100*g ≤ 19*(e+f+6*g)
  · exact ⟨_, pick3 a b c d e f g (by omega) (by omega)⟩
  by_cases m0 : 2*(a+b+c+d+e+f) ≤ 3*(a+b+c+e)
  · exact ⟨_, pick1 a b c d e f g (by omega) (by omega)⟩
  by_cases m1 : 2*(a+b+c+d+e+f) ≤ 3*(c+d+a+f)
  · exact ⟨_, pick2 a b c d e f g (by omega) (by omega)⟩
  by_cases m2 : 2*(a+b+c+d+e+f) ≤ 3*(e+f+b+d)
  · exact ⟨_, pick3 a b c d e f g (by omega) (by omega)⟩
  omega

#print axioms triangle_pentagon
end TopTwo

