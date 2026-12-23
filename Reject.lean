import Bracket
-- Dropping the two-unit reduction in the new base must break the insert cap.
example : (66:ℤ)*(64*256) + 2145 ≤ 64*(66*256) + 2016 := by decide
