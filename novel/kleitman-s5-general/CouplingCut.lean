/-
Kleitman s = 5, m = 4 (n = 21): shifted layer-coupling cut.

Exact label: THEOREM (arithmetic core, conditional on the five profile
constraints and the two coupling cuts stated as hypotheses).
The profile constraints are the standard partition-averaging bounds for a
family with no 5 pairwise disjoint members; the coupling cuts are derived
in README.md by counting disjoint omitted pairs in layers 3 and 2
(check_coupling_cut.py audits every constant).  This file certifies that
those inputs force the ceiling 2094646, cutting the profile-LP gap over
the Chi-Wang candidate |P| = 2092585 from 2225 to 2061.  Maximality of P
at m >= 4 remains OPEN; this is not a closure.

Notation: pk = number of present k-sets, t = omitted 5-sets,
o6 = omitted 6-sets, xk = pk / C(21,k).  Tail k >= 7 contributes at most
2014992 = sum_{k>=7} C(21,k).
-/

theorem kleitman_s5_m4_coupling_ceiling
    (p0 p1 p2 p3 p4 p5 p6 t o6 : Nat)
    (hp5 : p5 + t = 20349) (hp6 : p6 + o6 = 54264) (hp0 : p0 ≤ 1)
    -- Profile constraint (5,4,4,4,4): x5 + 4*x4 ≤ 4, denominators cleared.
    (h54 : 5985 * p5 + 4 * 20349 * p4 ≤ 4 * 5985 * 20349)
    -- Profile constraint (5,5,5,3,3): 3*x5 + 2*x3 ≤ 4.
    (h53 : 1330 * 3 * p5 + 2 * 20349 * p3 ≤ 4 * 1330 * 20349)
    -- Profile constraint (5,5,5,4,2): 3*x5 + x4 + x2 ≤ 4.
    (h542 : 3 * (5985 * 210) * p5 + 20349 * 210 * p4 + 20349 * 5985 * p2
        ≤ 4 * 20349 * 5985 * 210)
    -- Profile constraint (5,5,5,5,1): 4*x5 + x1 ≤ 4.
    (h51 : 21 * 4 * p5 + 20349 * p1 ≤ 4 * 21 * 20349)
    -- Profile constraint (5,5,5,6,0): 3*x5 + x6 + x0 ≤ 4.
    (h560 : 3 * 54264 * p5 + 20349 * p6 + 20349 * 54264 * p0
        ≤ 4 * 20349 * 54264)
    -- Coupling cut, layer 3: (p3 - 514) * p3 ≤ 160 * t implies this
    -- linear form (p3 ≥ 515 gives p3 - 514 ≤ 160*t/515 ≤ t/3).
    (hc3 : 3 * p3 ≤ 1542 + t)
    -- Coupling cut, layer 2: (p2 - 39) * p2 ≤ 30*t/17 + 45*o6/34 implies
    -- this linear form (p2 ≥ 40 gives p2 - 39 ≤ (t + o6)/22).
    (hc2 : 22 * p2 ≤ 858 + t + o6) :
    2014992 + p6 + p5 + p4 + p3 + p2 + p1 + p0 ≤ 2094646 := by
  have hA : 9 * (p4 + p2) ≤ 40871 + t := by omega
  have h60 : p6 + p0 ≤ 54264 + 8 * t := by omega
  by_cases ht3 : t ≤ 3
  · have hp4 : p4 ≤ 4488 := by omega
    have h42 : p4 + p2 ≤ 4540 := by omega
    have hp1 : p1 = 0 := by omega
    have h60' : p6 + p0 ≤ 54264 := by omega
    omega
  · omega

-- Boundary control: the abstract profile attaining the new ceiling
-- (t = o6 = p0 = p1 = 0, p4 = 4488, p3 = 514, p2 = 39) satisfies every
-- hypothesis, so these constraints alone cannot cut below 2094646.
theorem coupling_ceiling_sharp_for_method :
    2014992 + 54264 + 20349 + 4488 + 514 + 39 + 0 + 0 = 2094646 ∧
    3 * 514 ≤ 1542 + 0 ∧ 22 * 39 ≤ 858 + 0 + 0 := by
  omega

-- Falsifier control: the old profile-LP ceiling profile (p3 = 665,
-- p2 = 52, t = o6 = 0) violates both coupling cuts, which is exactly
-- where the 164 improvement (2225 -> 2061) comes from.
theorem profile_ceiling_violates_coupling :
    ¬ (3 * 665 ≤ 1542 + 0) ∧ ¬ (22 * 52 ≤ 858 + 0 + 0) := by
  omega

#print axioms kleitman_s5_m4_coupling_ceiling
#print axioms coupling_ceiling_sharp_for_method
#print axioms profile_ceiling_violates_coupling
