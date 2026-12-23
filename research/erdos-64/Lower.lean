import Cap20
namespace Grow
open Eight

/-- No hexagon in a counterexample of order at most 40.
This excludes both roots without distinguishing the fourth block. -/
theorem noHex {n} (G : Graph n) (sm : n ≤ 20) (h4 : ¬ Cycle G 4) (h8 : ¬ Cycle G 8)
    (h16 : ¬ Cycle G 16) : ¬ Cycle G 6 := by
  intro h
  obtain ⟨p,c,r⟩ := seed (by omega) h
  obtain ⟨f,t,ok⟩ := done20
  exact sound ⟨h4,h8,h16⟩ sm (by decide) r f t ok

theorem order42 {n} (G : Graph n) (hn : 0 < n) (h4 : ¬ Cycle G 4) (h8 : ¬ Cycle G 8)
    (h16 : ¬ Cycle G 16) : 42 ≤ 2*n :=
  bound (by decide : 20 ≤ 50) done20 G hn ⟨h4,h8,h16⟩
end Grow
#print axioms Grow.noHex
#print axioms Grow.order42
