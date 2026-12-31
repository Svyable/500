import Conditioning
-- A perfectly correlated event has mass 1/2 on an avoid set of mass 1/2.
-- A false bound that pretends its prior probability is 1/4 must fail.
example : (1/2 : ℝ) ≤ 2*(1/4)*(1/2) := by norm_num
