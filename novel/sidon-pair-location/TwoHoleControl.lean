import TwoHole
open SidonPairLocation SidonInsertionRepair
example (bad : ∀ {A D E : List Nat} {x y : Nat}, x ≠ y → x ∉ A → y ∉ A →
    IsSidon (x :: remaining A D) → IsSidon (y :: remaining A E) →
    ∃ F : List Nat, F.length ≤ D.length + E.length + 1 ∧
      IsSidon (x :: y :: remaining A F)) : False := by
  obtain ⟨h1,h2,h3⟩ := two_hole_sharp
  obtain ⟨F,c,h⟩ := bad (A := [0,3]) (D := []) (E := []) (x := 1) (y := 2)
    (by decide) (by decide) (by decide) h1 h2
  have := h3 F h
  simp at c
  omega
