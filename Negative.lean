import Rigidity
-- Changing the column boundary includes a second cell when s = 1.
example : (if (1 : Fin 2).rev.val < 1 ∧ (1 : Fin 2).val < 1 then (1:ℤ) else 0) =
    (if (1 : Fin 2).rev.val < 1 ∧ (1 : Fin 2).val ≤ 1 then (1:ℤ) else 0) := by decide
