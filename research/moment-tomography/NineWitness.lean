import MomentTomography

/-!
# A six-grid fibre defeating every three fixed cell probes

Give indices 1, 4, 7 negative signs and the rest positive signs. The three
groups {0,1,5}, {2,4,6}, {3,7,8} have identical signed moments (1,4,24).
Lift each three-by-three permutation matrix to its nine blocks, flipping
the bit where the two signs differ. Every row and column then has moments
independent of the permutation.

A cell query is a permutation-matrix entry up to a fixed bit flip, so three
queries reduce to just 9³ ordered triples, including repeats. In counting
terms each unflipped query has two ones across the six permutations. Six
distinct three-bit words would need at least seven ones in total.
-/

namespace MomentTomography

private def group9 (i : Fin 9) : Fin 3 :=
  if i = 0 ∨ i = 1 ∨ i = 5 then 0 else if i = 2 ∨ i = 4 ∨ i = 6 then 1 else 2

private def neg9 (i : Fin 9) : Bool := i == 1 || i == 4 || i == 7

/-- Three rotations and three reflections. -/
private def perm9 (p : Fin 6) (i : Fin 3) : Fin 3 :=
  let k : Fin 3 := ⟨p.val % 3, Nat.mod_lt _ (by decide)⟩
  if p.val < 3 then k + i else k - i

private def line9 (g : Fin 3) (s : Bool) (j : Fin 9) : Bool :=
  (g == group9 j) ^^ (s ^^ neg9 j)

/-- Pull a permutation matrix back along the group map and flip unlike signs. -/
def sample9 (p : Fin 6) : Grid 9 9 :=
  fun i => line9 (perm9 p (group9 i)) (neg9 i)

theorem sample9_injective : Function.Injective sample9 := by
  have h : ∀ p q : Fin 6, (∀ i j : Fin 3, (perm9 p i == j) = (perm9 q i == j)) → p = q := by
    decide +kernel
  have rep : ∀ g : Fin 3, ∃ i : Fin 9, group9 i = g ∧ neg9 i = false := by decide
  intro p q hpq
  apply h
  intro i j
  obtain ⟨x, rfl, hx⟩ := rep i
  obtain ⟨y, rfl, hy⟩ := rep j
  simpa [sample9, line9, hx, hy] using congrFun (congrFun hpq x) y

private theorem line9_zero :
    ∀ g h : Fin 3, ∀ s : Bool,
      ZeroMoments (fun j => bit (line9 g s j) - bit (line9 h s j)) := by
  unfold ZeroMoments
  decide +kernel

private theorem col9 (p : Fin 6) (j : Fin 9) :
    ∃ g : Fin 3, (fun i => sample9 p i j) = line9 g (neg9 j) := by
  have inv : ∀ p : Fin 6, ∀ k : Fin 3, ∃ g : Fin 3, ∀ i : Fin 3,
      (perm9 p i == k) = (g == i) := by decide +kernel
  obtain ⟨g, hg⟩ := inv p (group9 j)
  refine ⟨g, ?_⟩
  funext i
  unfold sample9 line9
  rw [hg, Bool.xor_comm (neg9 i)]

theorem sample9_reports (p q : Fin 6) : SameReports (sample9 p) (sample9 q) := by
  constructor
  · intro i
    exact line9_zero (perm9 p (group9 i)) (perm9 q (group9 i)) (neg9 i)
  · intro j
    obtain ⟨g, hg⟩ := col9 p j
    obtain ⟨h, hh⟩ := col9 q j
    change ZeroMoments (fun i => bit ((fun k => sample9 p k j) i) -
      bit ((fun k => sample9 q k j) i))
    rw [hg, hh]
    exact line9_zero g h (neg9 j)

private def entry9 (p : Fin 6) (a : Fin 3 × Fin 3) : Bool := perm9 p a.1 == a.2

set_option maxHeartbeats 4000000 in
private theorem three_entries :
    ∀ a b c : Fin 3 × Fin 3, ∃ p q : Fin 6, p ≠ q ∧
      entry9 p a = entry9 q a ∧ entry9 p b = entry9 q b ∧ entry9 p c = entry9 q c := by
  rintro ⟨i, j⟩ ⟨k, l⟩ ⟨m, n⟩
  revert i j k l m n
  decide +kernel

/-- Even after the reports are known, no choice of three fixed probes
distinguishes the six grids. -/
theorem three_fixed_fail (a b c : Fin 9 × Fin 9) :
    ∃ p q : Fin 6, p ≠ q ∧ sample9 p a.1 a.2 = sample9 q a.1 a.2 ∧
      sample9 p b.1 b.2 = sample9 q b.1 b.2 ∧ sample9 p c.1 c.2 = sample9 q c.1 c.2 := by
  let project (x : Fin 9 × Fin 9) := (group9 x.1, group9 x.2)
  obtain ⟨p, q, hpq, ha, hb, hc⟩ := three_entries (project a) (project b) (project c)
  have lift (x : Fin 9 × Fin 9) (h : entry9 p (project x) = entry9 q (project x)) :
      sample9 p x.1 x.2 = sample9 q x.1 x.2 :=
    congrArg (fun v => v ^^ (neg9 x.1 ^^ neg9 x.2)) h
  exact ⟨p, q, hpq, lift a ha, lift b hb, lift c hc⟩

#print axioms sample9_injective
#print axioms sample9_reports
#print axioms three_fixed_fail

end MomentTomography
