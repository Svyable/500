import Ramsey498
import Chunk42_0
import Chunk42_1
import Chunk42_2
import Chunk42_3
import Chunk42_4
import Chunk42_5
import Chunk42_6
import Chunk41_0
import Chunk41_1
import Chunk41_2
import Chunk41_3
import Chunk41_4
import Chunk41_5
import Chunk41_6

/-!
# Atlas #498 — assembled certificates

`cert42_check` / `cert41_check` assemble the seven kernel-decided
chunks each.  The 42-vertex coloring is classical (Exoo 1989, via
McKay's `r55_42some.g6`); this file formalizes the known lower bound
R(5,5) ≥ 43 in the packed-certificate encoding.  It does not
determine R(5,5): the published upper bound is 46
(Angeltveit–McKay), so the exact value remains open.
-/

namespace Ramsey498

theorem cert42_check : check cert42 42 = true := by
  unfold check
  rw [show (42 : Nat) = 6 + 36 from rfl, loopA_append,
    show (36 : Nat) = 6 + 30 from rfl, loopA_append,
    show (30 : Nat) = 6 + 24 from rfl, loopA_append,
    show (24 : Nat) = 6 + 18 from rfl, loopA_append,
    show (18 : Nat) = 6 + 12 from rfl, loopA_append,
    show (12 : Nat) = 6 + 6 from rfl, loopA_append,
    chunk42_0, chunk42_1, chunk42_2, chunk42_3, chunk42_4, chunk42_5,
    chunk42_6]
  rfl

theorem cert41_check : check cert41 41 = true := by
  unfold check
  rw [show (41 : Nat) = 6 + 35 from rfl, loopA_append,
    show (35 : Nat) = 6 + 29 from rfl, loopA_append,
    show (29 : Nat) = 6 + 23 from rfl, loopA_append,
    show (23 : Nat) = 6 + 17 from rfl, loopA_append,
    show (17 : Nat) = 6 + 11 from rfl, loopA_append,
    show (11 : Nat) = 6 + 5 from rfl, loopA_append,
    chunk41_0, chunk41_1, chunk41_2, chunk41_3, chunk41_4, chunk41_5,
    chunk41_6]
  rfl

/-- The classical 42-vertex coloring has no monochromatic K5. -/
theorem cert42_noMono :
    ∀ a b c d e : Nat, a < b → b < c → c < d → d < e → e < 42 →
      ¬(redEdge cert42 42 a b = true ∧ redEdge cert42 42 a c = true ∧
        redEdge cert42 42 a d = true ∧ redEdge cert42 42 a e = true ∧
        redEdge cert42 42 b c = true ∧ redEdge cert42 42 b d = true ∧
        redEdge cert42 42 b e = true ∧ redEdge cert42 42 c d = true ∧
        redEdge cert42 42 c e = true ∧ redEdge cert42 42 d e = true) ∧
      ¬(redEdge cert42 42 a b = false ∧ redEdge cert42 42 a c = false ∧
        redEdge cert42 42 a d = false ∧ redEdge cert42 42 a e = false ∧
        redEdge cert42 42 b c = false ∧ redEdge cert42 42 b d = false ∧
        redEdge cert42 42 b e = false ∧ redEdge cert42 42 c d = false ∧
        redEdge cert42 42 c e = false ∧ redEdge cert42 42 d e = false) :=
  check_sound cert42_check

/-- The circulant 41-vertex coloring has no monochromatic K5. -/
theorem cert41_noMono :
    ∀ a b c d e : Nat, a < b → b < c → c < d → d < e → e < 41 →
      ¬(redEdge cert41 41 a b = true ∧ redEdge cert41 41 a c = true ∧
        redEdge cert41 41 a d = true ∧ redEdge cert41 41 a e = true ∧
        redEdge cert41 41 b c = true ∧ redEdge cert41 41 b d = true ∧
        redEdge cert41 41 b e = true ∧ redEdge cert41 41 c d = true ∧
        redEdge cert41 41 c e = true ∧ redEdge cert41 41 d e = true) ∧
      ¬(redEdge cert41 41 a b = false ∧ redEdge cert41 41 a c = false ∧
        redEdge cert41 41 a d = false ∧ redEdge cert41 41 a e = false ∧
        redEdge cert41 41 b c = false ∧ redEdge cert41 41 b d = false ∧
        redEdge cert41 41 b e = false ∧ redEdge cert41 41 c d = false ∧
        redEdge cert41 41 c e = false ∧ redEdge cert41 41 d e = false) :=
  check_sound cert41_check

/-- Lower-bound statement in this encoding: it is false that every
42-vertex coloring contains a monochromatic K5.  Equivalently
R(5,5) ≥ 43.  Classical (Exoo 1989); formalized here. -/
theorem ramsey55_lower_43 :
    ¬ ∀ cert : Nat, ∃ a b c d e : Nat,
      a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < 42 ∧
      ((redEdge cert 42 a b = true ∧ redEdge cert 42 a c = true ∧
        redEdge cert 42 a d = true ∧ redEdge cert 42 a e = true ∧
        redEdge cert 42 b c = true ∧ redEdge cert 42 b d = true ∧
        redEdge cert 42 b e = true ∧ redEdge cert 42 c d = true ∧
        redEdge cert 42 c e = true ∧ redEdge cert 42 d e = true) ∨
       (redEdge cert 42 a b = false ∧ redEdge cert 42 a c = false ∧
        redEdge cert 42 a d = false ∧ redEdge cert 42 a e = false ∧
        redEdge cert 42 b c = false ∧ redEdge cert 42 b d = false ∧
        redEdge cert 42 b e = false ∧ redEdge cert 42 c d = false ∧
        redEdge cert 42 c e = false ∧ redEdge cert 42 d e = false)) := by
  intro h
  obtain ⟨a, b, c, d, e, hab, hbc, hcd, hde, hen, hm⟩ := h cert42
  rcases hm with hm | hm
  · exact (cert42_noMono a b c d e hab hbc hcd hde hen).1 hm
  · exact (cert42_noMono a b c d e hab hbc hcd hde hen).2 hm

#print axioms cert42_check
#print axioms cert41_check
#print axioms cert42_noMono
#print axioms ramsey55_lower_43

end Ramsey498
