import NineAdaptive

/-!
# Adaptive recovery at side ten

Positions 1, 4 and 7 constitute a residue class modulo three.
Their sum modulo three is fixed by the first and second moments.
Within each residue the bits are all equal, one-hot or complemented one-hot.
This permits the same three-probe strategy as at nine with a different panel.
-/

namespace MomentTomography

private def vals10 : List Int := [-1, 0, 1]

private def tail10 (p q r s t : Int) : Prop :=
  let x := -(p + 6*q + 10*r + 21*s + 28*t)
  let y := 3*p + 15*q + 24*r + 48*s + 63*t
  let z := -(3*p + 10*q + 15*r + 28*s + 36*t)
  (-1 ≤ x ∧ x ≤ 1) → y = 0 → (-1 ≤ z ∧ z ≤ 1) →
    x = 0 ∧ z = 0 ∧ p = 0 ∧ q = 0 ∧ r = 0 ∧ s = 0 ∧ t = 0

private instance (p q r s t : Int) : Decidable (tail10 p q r s t) := by
  unfold tail10
  infer_instance

set_option maxHeartbeats 800000 in
private theorem check10 :
    ∀ p ∈ vals10, ∀ q ∈ vals10, ∀ r ∈ vals10, ∀ s ∈ vals10, ∀ t ∈ vals10,
      tail10 p q r s t := by
  decide +kernel

/-- The three marked entries form a complete residue class modulo three. -/
theorem residue10 (v : Fin 10 → ℤ) (hz : ZeroMoments v) :
    (v 1 + v 4 + v 7) % 3 = 0 := by
  obtain ⟨_, h1, h2⟩ := hz
  norm_num [moment, Fin.sum_univ_succ] at h1 h2
  have e : v 1 + v 4 + v 7 =
      -3 * (v 2 + 2*v 3 + 3*v 4 + 5*v 5 + 7*v 6 + 9*v 7 + 12*v 8 + 15*v 9) := by omega
  omega

/-- Only 243 tails remain after imposing the three zeros and eliminating
the first three unknowns using the moment equations. -/
theorem axis_pair10 (v : Fin 10 → ℤ) (ht : Ternary v) (hz : ZeroMoments v)
    (a : v 1 = 0) (b : v 4 = 0) : v = 0 := by
  have h := residue10 v hz
  have c : v 7 = 0 := by have := ht 7; omega
  have mem (i : Fin 10) : v i ∈ vals10 := by
    have hi := ht i
    simp only [vals10, List.mem_cons, List.not_mem_nil, or_false]
    omega
  have check := check10 _ (mem 3) _ (mem 5) _ (mem 6) _ (mem 8) _ (mem 9)
  rcases hz with ⟨h0, h1, h2⟩
  norm_num [moment, Fin.sum_univ_succ] at h0 h1 h2
  have hx : -(v 3 + 6*v 5 + 10*v 6 + 21*v 8 + 28*v 9) = v 0 := by omega
  have hy : 3*v 3 + 15*v 5 + 24*v 6 + 48*v 8 + 63*v 9 = 0 := by omega
  have hu : -(3*v 3 + 10*v 5 + 15*v 6 + 28*v 8 + 36*v 9) = v 2 := by omega
  simp only [tail10, hx, hu] at check
  obtain ⟨e0,e2,e3,e5,e6,e8,e9⟩ := check (ht 0) hy (ht 2)
  funext i
  fin_cases i <;> assumption

private def wt (a b c : Bool) : ℤ := (bit a + bit b + bit c) % 3

private def pick (j : Fin 3) (a b c : Bool) : Bool :=
  if j = 0 then a else if j = 1 then b else c

private def mark (j : Fin 3) : Fin 10 := if j = 0 then 1 else if j = 1 then 4 else 7

private theorem read_mark (v : Fin 10 → Bool) (j : Fin 3) :
    v (mark j) = pick j (v 1) (v 4) (v 7) := by
  fin_cases j <;> rfl

private theorem marked_weight (u v : Fin 10 → Bool)
    (h : ZeroMoments (fun i => bit (u i) - bit (v i))) :
    wt (u 1) (u 4) (u 7) = wt (v 1) (v 4) (v 7) := by
  have hr := residue10 _ h
  unfold wt
  omega

private theorem force10 : ∀ a b c : Bool, ∃ x y : Bool,
    ∀ p q r : Bool, wt p q r = wt a b c → p ≠ x → q = y := by decide +kernel

set_option maxHeartbeats 800000 in
set_option synthInstance.maxSize 4096 in
private theorem split10 : ∀ a b c : Bool, ∃ j k : Fin 3,
    (∀ p q r : Bool, wt p q r = wt a b c →
       (pick j p q r = pick j a b c ↔ (p,q) = (a,b))) ∧
    (∀ p q r x y z : Bool, wt p q r = wt x y z →
       pick j p q r = pick j x y z → pick k p q r = pick k x y z → (p,q) = (x,y)) := by
  decide +kernel

private theorem recover10 {P Q : Grid 10 10} (h : SameReports P Q)
    (e11 : P 1 1 = Q 1 1) (e14 : P 1 4 = Q 1 4)
    (e41 : P 4 1 = Q 4 1) (e44 : P 4 4 = Q 4 4) : P = Q := by
  have row (i : Fin 10) (a : P i 1 = Q i 1) (b : P i 4 = Q i 4) : diff P Q i = 0 :=
    axis_pair10 _ (diff_ternary P Q i) (h.1 i)
      ((diff_cell_zero _ _ _ _).2 a) ((diff_cell_zero _ _ _ _).2 b)
  apply (diff_zero_iff P Q).1
  funext i j
  exact congrFun (axis_pair10 _ (fun k => diff_ternary P Q k j) (h.2 j)
    (congrFun (row 1 e11 e14) j) (congrFun (row 4 e41 e44) j)) i

theorem common_reports {R P Q : Grid m n} (hp : SameReports R P)
    (hq : SameReports R Q) : SameReports P Q := by
  obtain ⟨pr, pc⟩ := (sameReports_iff R P).mp hp
  obtain ⟨qr, qc⟩ := (sameReports_iff R Q).mp hq
  exact (sameReports_iff P Q).mpr
    ⟨fun i k hk => (pr i k hk).symm.trans (qr i k hk),
     fun j k hk => (pc j k hk).symm.trans (qc j k hk)⟩

/-- For each attainable report the entire image can be recovered with
three adaptive cell probes, even though three fixed readings can fail. -/
theorem adaptive_ten (R : Grid 10 10) : Resolves 3 (SameReports R) := by
  refine resolves_of_panel _ 1 4 1 4
    (fun P Q hp hq => recover10 (common_reports hp hq)) ?_ ?_
  · intro j
    obtain ⟨x, y, force⟩ := force10 (R 1 j) (R 4 j) (R 7 j)
    exact ⟨x, y, fun P hp => force _ _ _
      (marked_weight (fun i => R i j) (fun i => P i j) (hp.2 j)).symm⟩
  intro A ha
  obtain ⟨j, k, test, both⟩ := split10 (A 1 1) (A 1 4) (A 1 7)
  refine ⟨mark j, mark k, ?_, ?_⟩
  · intro P hp
    rw [read_mark (P 1), read_mark (A 1)]
    exact test _ _ _ (marked_weight (P 1) (A 1) ((common_reports hp ha).1 1))
  · intro P Q hp hq
    rw [read_mark (P 1) j, read_mark (Q 1) j, read_mark (P 1) k, read_mark (Q 1) k]
    exact both _ _ _ _ _ _ (marked_weight (P 1) (Q 1) ((common_reports hp hq).1 1))

#print axioms common_reports
#print axioms residue10
#print axioms axis_pair10
#print axioms adaptive_ten

end MomentTomography
