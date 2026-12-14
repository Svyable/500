import Replacement.Base
namespace ProofAtlas500.Heilbronn
set_option maxHeartbeats 16000000
set_option maxRecDepth 4096

theorem replace_4 (x y d : Int) (hd : 0 < d)
    (xl : 0 ≤ x) (xh : x ≤ 6*d) (yl : 0 ≤ y) (yh : y ≤ 9*d)
    (hs : replacementSafe (2, 4) x y d) : x = 2*d ∧ y = 4*d := by
  have h45 : 4*d ≤ ((0)*x + (2)*y + (0)*d) ∨ ((0)*x + (2)*y + (0)*d) ≤ -(4*d) :=
    hs (2, 0) (by decide) (4, 0) (by decide) (by decide) (by decide) (by decide)
  rcases h45 with g45 | g45
  ·
    have h44 : 4*d ≤ ((0)*x + (6)*y + (-12)*d) ∨ ((0)*x + (6)*y + (-12)*d) ≤ -(4*d) :=
      hs (0, 2) (by decide) (6, 2) (by decide) (by decide) (by decide) (by decide)
    rcases h44 with g44 | g44
    ·
      have h43 : 4*d ≤ ((-4)*x + (0)*y + (0)*d) ∨ ((-4)*x + (0)*y + (0)*d) ≤ -(4*d) :=
        hs (0, 2) (by decide) (0, 6) (by decide) (by decide) (by decide) (by decide)
      rcases h43 with g43 | g43
      ·
        omega
      ·
        have h42 : 4*d ≤ ((-4)*x + (0)*y + (24)*d) ∨ ((-4)*x + (0)*y + (24)*d) ≤ -(4*d) :=
          hs (6, 2) (by decide) (6, 6) (by decide) (by decide) (by decide) (by decide)
        rcases h42 with g42 | g42
        ·
          have h41 : 4*d ≤ ((0)*x + (4)*y + (-36)*d) ∨ ((0)*x + (4)*y + (-36)*d) ≤ -(4*d) :=
            hs (1, 9) (by decide) (5, 9) (by decide) (by decide) (by decide) (by decide)
          rcases h41 with g41 | g41
          ·
            omega
          ·
            have h40 : 4*d ≤ ((-2)*x + (-2)*y + (4)*d) ∨ ((-2)*x + (-2)*y + (4)*d) ≤ -(4*d) :=
              hs (2, 0) (by decide) (0, 2) (by decide) (by decide) (by decide) (by decide)
            rcases h40 with g40 | g40
            ·
              omega
            ·
              have h39 : 4*d ≤ ((-6)*x + (-2)*y + (12)*d) ∨ ((-6)*x + (-2)*y + (12)*d) ≤ -(4*d) :=
                hs (2, 0) (by decide) (0, 6) (by decide) (by decide) (by decide) (by decide)
              rcases h39 with g39 | g39
              ·
                omega
              ·
                have h38 : 4*d ≤ ((-6)*x + (-4)*y + (24)*d) ∨ ((-6)*x + (-4)*y + (24)*d) ≤ -(4*d) :=
                  hs (4, 0) (by decide) (0, 6) (by decide) (by decide) (by decide) (by decide)
                rcases h38 with g38 | g38
                ·
                  omega
                ·
                  have h37 : 4*d ≤ ((-9)*x + (-1)*y + (18)*d) ∨ ((-9)*x + (-1)*y + (18)*d) ≤ -(4*d) :=
                    hs (2, 0) (by decide) (1, 9) (by decide) (by decide) (by decide) (by decide)
                  rcases h37 with g37 | g37
                  ·
                    omega
                  ·
                    have h36 : 4*d ≤ ((-2)*x + (2)*y + (8)*d) ∨ ((-2)*x + (2)*y + (8)*d) ≤ -(4*d) :=
                      hs (4, 0) (by decide) (6, 2) (by decide) (by decide) (by decide) (by decide)
                    rcases h36 with g36 | g36
                    ·
                      have h35 : 4*d ≤ ((-6)*x + (2)*y + (24)*d) ∨ ((-6)*x + (2)*y + (24)*d) ≤ -(4*d) :=
                        hs (4, 0) (by decide) (6, 6) (by decide) (by decide) (by decide) (by decide)
                      rcases h35 with g35 | g35
                      ·
                        have h34 : 4*d ≤ ((-4)*x + (2)*y + (8)*d) ∨ ((-4)*x + (2)*y + (8)*d) ≤ -(4*d) :=
                          hs (2, 0) (by decide) (4, 4) (by decide) (by decide) (by decide) (by decide)
                        rcases h34 with g34 | g34
                        ·
                          have h33 : 4*d ≤ ((-9)*x + (3)*y + (18)*d) ∨ ((-9)*x + (3)*y + (18)*d) ≤ -(4*d) :=
                            hs (2, 0) (by decide) (5, 9) (by decide) (by decide) (by decide) (by decide)
                          rcases h33 with g33 | g33
                          ·
                            have h32 : 4*d ≤ ((-2)*x + (4)*y + (-8)*d) ∨ ((-2)*x + (4)*y + (-8)*d) ≤ -(4*d) :=
                              hs (0, 2) (by decide) (4, 4) (by decide) (by decide) (by decide) (by decide)
                            rcases h32 with g32 | g32
                            ·
                              have h31 : 4*d ≤ ((-4)*x + (0)*y + (16)*d) ∨ ((-4)*x + (0)*y + (16)*d) ≤ -(4*d) :=
                                hs (4, 0) (by decide) (4, 4) (by decide) (by decide) (by decide) (by decide)
                              rcases h31 with g31 | g31
                              ·
                                have h30 : 4*d ≤ ((-3)*x + (-1)*y + (16)*d) ∨ ((-3)*x + (-1)*y + (16)*d) ≤ -(4*d) :=
                                  hs (4, 4) (by decide) (3, 7) (by decide) (by decide) (by decide) (by decide)
                                rcases h30 with g30 | g30
                                ·
                                  have h29 : 4*d ≤ ((-9)*x + (-3)*y + (36)*d) ∨ ((-9)*x + (-3)*y + (36)*d) ≤ -(4*d) :=
                                    hs (4, 0) (by decide) (1, 9) (by decide) (by decide) (by decide) (by decide)
                                  rcases h29 with g29 | g29
                                  ·
                                    have h28 : 4*d ≤ ((-2)*x + (-2)*y + (16)*d) ∨ ((-2)*x + (-2)*y + (16)*d) ≤ -(4*d) :=
                                      hs (6, 2) (by decide) (4, 4) (by decide) (by decide) (by decide) (by decide)
                                    rcases h28 with g28 | g28
                                    ·
                                      omega
                                    ·
                                      omega
                                  ·
                                    omega
                                ·
                                  omega
                              ·
                                omega
                            ·
                              omega
                          ·
                            omega
                        ·
                          omega
                      ·
                        omega
                    ·
                      omega
        ·
          omega
    ·
      omega
  ·
    omega

end ProofAtlas500.Heilbronn
