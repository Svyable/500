import Pairs.Base
namespace ProofAtlas500.Heilbronn
set_option maxHeartbeats 16000000
set_option maxRecDepth 4096
theorem sites_0_1 (x y d : Int) (hd : 0 < d)
    (xl : 0 ≤ x) (xh : x ≤ 6*d) (yl : 0 ≤ y) (yh : y ≤ 9*d)
    (hs : nineSafe (2, 0) (4, 0) x y d) :
    (x = 2*d ∧ y = 0*d) ∨ (x = 4*d ∧ y = 0*d) := by
  have h36 : 4*d ≤ ((-4)*x + (0)*y + (0)*d) ∨ ((-4)*x + (0)*y + (0)*d) ≤ -(4*d) := hs (0, 2) (by decide) (0, 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases h36 with g36 | g36
  ·
    omega
  ·
    have h35 : 4*d ≤ ((-4)*x + (0)*y + (24)*d) ∨ ((-4)*x + (0)*y + (24)*d) ≤ -(4*d) := hs (6, 2) (by decide) (6, 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases h35 with g35 | g35
    ·
      have h34 : 4*d ≤ ((0)*x + (4)*y + (-36)*d) ∨ ((0)*x + (4)*y + (-36)*d) ≤ -(4*d) := hs (1, 9) (by decide) (5, 9) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      rcases h34 with g34 | g34
      ·
        omega
      ·
        have h33 : 4*d ≤ ((-7)*x + (1)*y + (-2)*d) ∨ ((-7)*x + (1)*y + (-2)*d) ≤ -(4*d) := hs (0, 2) (by decide) (1, 9) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        rcases h33 with g33 | g33
        ·
          omega
        ·
          have h32 : 4*d ≤ ((-7)*x + (-1)*y + (44)*d) ∨ ((-7)*x + (-1)*y + (44)*d) ≤ -(4*d) := hs (6, 2) (by decide) (5, 9) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          rcases h32 with g32 | g32
          ·
            have h31 : 4*d ≤ ((-3)*x + (1)*y + (-6)*d) ∨ ((-3)*x + (1)*y + (-6)*d) ≤ -(4*d) := hs (0, 6) (by decide) (1, 9) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            rcases h31 with g31 | g31
            ·
              omega
            ·
              have h30 : 4*d ≤ ((-3)*x + (-1)*y + (24)*d) ∨ ((-3)*x + (-1)*y + (24)*d) ≤ -(4*d) := hs (6, 6) (by decide) (5, 9) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              rcases h30 with g30 | g30
              ·
                have h29 : 4*d ≤ ((0)*x + (2)*y + (-8)*d) ∨ ((0)*x + (2)*y + (-8)*d) ≤ -(4*d) := hs (2, 4) (by decide) (4, 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                rcases h29 with g29 | g29
                ·
                  have h28 : 4*d ≤ ((0)*x + (6)*y + (-36)*d) ∨ ((0)*x + (6)*y + (-36)*d) ≤ -(4*d) := hs (0, 6) (by decide) (6, 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  rcases h28 with g28 | g28
                  ·
                    have h27 : 4*d ≤ ((-1)*x + (3)*y + (-18)*d) ∨ ((-1)*x + (3)*y + (-18)*d) ≤ -(4*d) := hs (0, 6) (by decide) (3, 7) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                    rcases h27 with g27 | g27
                    ·
                      have h26 : 4*d ≤ ((-5)*x + (-3)*y + (36)*d) ∨ ((-5)*x + (-3)*y + (36)*d) ≤ -(4*d) := hs (6, 2) (by decide) (3, 7) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                      rcases h26 with g26 | g26
                      ·
                        omega
                      ·
                        omega
                    ·
                      omega
                  ·
                    omega
                ·
                  have h28 : 4*d ≤ ((0)*x + (6)*y + (-12)*d) ∨ ((0)*x + (6)*y + (-12)*d) ≤ -(4*d) := hs (0, 2) (by decide) (6, 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  rcases h28 with g28 | g28
                  ·
                    omega
                  ·
                    have h27 : 4*d ≤ ((-2)*x + (-2)*y + (12)*d) ∨ ((-2)*x + (-2)*y + (12)*d) ≤ -(4*d) := hs (2, 4) (by decide) (0, 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                    rcases h27 with g27 | g27
                    ·
                      have h26 : 4*d ≤ ((-2)*x + (2)*y + (0)*d) ∨ ((-2)*x + (2)*y + (0)*d) ≤ -(4*d) := hs (4, 4) (by decide) (6, 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                      rcases h26 with g26 | g26
                      ·
                        omega
                      ·
                        have h25 : 4*d ≤ ((-2)*x + (2)*y + (-4)*d) ∨ ((-2)*x + (2)*y + (-4)*d) ≤ -(4*d) := hs (0, 2) (by decide) (2, 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                        rcases h25 with g25 | g25
                        ·
                          omega
                        ·
                          have h24 : 4*d ≤ ((-2)*x + (4)*y + (-8)*d) ∨ ((-2)*x + (4)*y + (-8)*d) ≤ -(4*d) := hs (0, 2) (by decide) (4, 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                          rcases h24 with g24 | g24
                          ·
                            omega
                          ·
                            have h23 : 4*d ≤ ((-4)*x + (6)*y + (-12)*d) ∨ ((-4)*x + (6)*y + (-12)*d) ≤ -(4*d) := hs (0, 2) (by decide) (6, 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                            rcases h23 with g23 | g23
                            ·
                              omega
                            ·
                              have h22 : 4*d ≤ ((-5)*x + (3)*y + (-6)*d) ∨ ((-5)*x + (3)*y + (-6)*d) ≤ -(4*d) := hs (0, 2) (by decide) (3, 7) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                              rcases h22 with g22 | g22
                              ·
                                omega
                              ·
                                have h21 : 4*d ≤ ((-7)*x + (5)*y + (-10)*d) ∨ ((-7)*x + (5)*y + (-10)*d) ≤ -(4*d) := hs (0, 2) (by decide) (5, 9) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                                rcases h21 with g21 | g21
                                ·
                                  omega
                                ·
                                  have h20 : 4*d ≤ ((-2)*x + (-4)*y + (20)*d) ∨ ((-2)*x + (-4)*y + (20)*d) ≤ -(4*d) := hs (6, 2) (by decide) (2, 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                                  rcases h20 with g20 | g20
                                  ·
                                    have h19 : 4*d ≤ ((-2)*x + (-2)*y + (16)*d) ∨ ((-2)*x + (-2)*y + (16)*d) ≤ -(4*d) := hs (6, 2) (by decide) (4, 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                                    rcases h19 with g19 | g19
                                    ·
                                      have h18 : 4*d ≤ ((-4)*x + (-6)*y + (36)*d) ∨ ((-4)*x + (-6)*y + (36)*d) ≤ -(4*d) := hs (6, 2) (by decide) (0, 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                                      rcases h18 with g18 | g18
                                      ·
                                        have h17 : 4*d ≤ ((-5)*x + (-3)*y + (36)*d) ∨ ((-5)*x + (-3)*y + (36)*d) ≤ -(4*d) := hs (6, 2) (by decide) (3, 7) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                                        rcases h17 with g17 | g17
                                        ·
                                          have h16 : 4*d ≤ ((-7)*x + (-5)*y + (52)*d) ∨ ((-7)*x + (-5)*y + (52)*d) ≤ -(4*d) := hs (6, 2) (by decide) (1, 9) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                                          rcases h16 with g16 | g16
                                          ·
                                            have h15 : 4*d ≤ ((-2)*x + (4)*y + (-12)*d) ∨ ((-2)*x + (4)*y + (-12)*d) ≤ -(4*d) := hs (2, 4) (by decide) (6, 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                                            rcases h15 with g15 | g15
                                            ·
                                              omega
                                            ·
                                              have h14 : 4*d ≤ ((-3)*x + (1)*y + (2)*d) ∨ ((-3)*x + (1)*y + (2)*d) ≤ -(4*d) := hs (2, 4) (by decide) (3, 7) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                                              rcases h14 with g14 | g14
                                              ·
                                                omega
                                              ·
                                                have h13 : 4*d ≤ ((-5)*x + (3)*y + (-2)*d) ∨ ((-5)*x + (3)*y + (-2)*d) ≤ -(4*d) := hs (2, 4) (by decide) (5, 9) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                                                rcases h13 with g13 | g13
                                                ·
                                                  omega
                                                ·
                                                  have h12 : 4*d ≤ ((-2)*x + (-4)*y + (24)*d) ∨ ((-2)*x + (-4)*y + (24)*d) ≤ -(4*d) := hs (4, 4) (by decide) (0, 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                                                  rcases h12 with g12 | g12
                                                  ·
                                                    have h11 : 4*d ≤ ((-3)*x + (-1)*y + (16)*d) ∨ ((-3)*x + (-1)*y + (16)*d) ≤ -(4*d) := hs (4, 4) (by decide) (3, 7) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                                                    rcases h11 with g11 | g11
                                                    ·
                                                      have h10 : 4*d ≤ ((-5)*x + (-3)*y + (32)*d) ∨ ((-5)*x + (-3)*y + (32)*d) ≤ -(4*d) := hs (4, 4) (by decide) (1, 9) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                                                      rcases h10 with g10 | g10
                                                      ·
                                                        have h9 : 4*d ≤ ((0)*x + (6)*y + (-36)*d) ∨ ((0)*x + (6)*y + (-36)*d) ≤ -(4*d) := hs (0, 6) (by decide) (6, 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                                                        rcases h9 with g9 | g9
                                                        ·
                                                          omega
                                                        ·
                                                          have h8 : 4*d ≤ ((-1)*x + (3)*y + (-18)*d) ∨ ((-1)*x + (3)*y + (-18)*d) ≤ -(4*d) := hs (0, 6) (by decide) (3, 7) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                                                          rcases h8 with g8 | g8
                                                          ·
                                                            omega
                                                          ·
                                                            have h7 : 4*d ≤ ((-3)*x + (5)*y + (-30)*d) ∨ ((-3)*x + (5)*y + (-30)*d) ≤ -(4*d) := hs (0, 6) (by decide) (5, 9) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                                                            rcases h7 with g7 | g7
                                                            ·
                                                              omega
                                                            ·
                                                              have h6 : 4*d ≤ ((-1)*x + (-3)*y + (24)*d) ∨ ((-1)*x + (-3)*y + (24)*d) ≤ -(4*d) := hs (6, 6) (by decide) (3, 7) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                                                              rcases h6 with g6 | g6
                                                              ·
                                                                have h5 : 4*d ≤ ((-3)*x + (-5)*y + (48)*d) ∨ ((-3)*x + (-5)*y + (48)*d) ≤ -(4*d) := hs (6, 6) (by decide) (1, 9) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                                                                rcases h5 with g5 | g5
                                                                ·
                                                                  have h4 : 4*d ≤ ((-2)*x + (-2)*y + (20)*d) ∨ ((-2)*x + (-2)*y + (20)*d) ≤ -(4*d) := hs (3, 7) (by decide) (1, 9) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                                                                  rcases h4 with g4 | g4
                                                                  ·
                                                                    have h3 : 4*d ≤ ((-2)*x + (2)*y + (-8)*d) ∨ ((-2)*x + (2)*y + (-8)*d) ≤ -(4*d) := hs (3, 7) (by decide) (5, 9) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                                                                    rcases h3 with g3 | g3
                                                                    ·
                                                                      omega
                                                                    ·
                                                                      have h2 : 4*d ≤ ((-5)*x + (-1)*y + (14)*d) ∨ ((-5)*x + (-1)*y + (14)*d) ≤ -(4*d) := hs (2, 4) (by decide) (1, 9) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                                                                      rcases h2 with g2 | g2
                                                                      ·
                                                                        omega
                                                                      ·
                                                                        have h1 : 4*d ≤ ((-5)*x + (1)*y + (16)*d) ∨ ((-5)*x + (1)*y + (16)*d) ≤ -(4*d) := hs (4, 4) (by decide) (5, 9) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                                                                        rcases h1 with g1 | g1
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
                    ·
                      omega
              ·
                omega
          ·
            omega
    ·
      omega
end ProofAtlas500.Heilbronn
