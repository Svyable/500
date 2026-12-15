/- Atlas 476 Rota rank six, characteristics 2 and 3: parity wall.
   The five-mark trace form F (coefficients from novel/476-rota-char5,
   written/classical invariant-theory input, not reproved here) has
   every coefficient divisible by 1536 = 2^9 * 3.  Hence every marked
   contraction vanishes in characteristics 2 and 3, for any marks or
   weights.  The divided form F/1536 is nonzero mod 2 and mod 3 on
   diagonal marks, but divided nonvanishing does NOT force a placement
   term prime to 2 (or 3): the abstract falsifier below is the wall.
   NOT SOLVED: unrestricted rank-six vector Rota in char 2/3 remains
   open here (flag-adapted case is PR #21, char 5 is PR #21). -/
set_option maxRecDepth 10000
namespace FrontierNext.RotaParity

/-- Trace-form coefficients by partition type
    5, 4+1, 3+2, 2+2+1, 3+1+1, 2+1+1+1, 1^5. -/
def coeff : List Int := [1536, 4608, 6144, -4608, -1536, 6144, 16896]

/-- Diagonal mark values t_P in the same type order. -/
def diagVals : List Int := [276480, 55296, 36864, 32256, 24576, 23040, 16896]

theorem coeff_div_1536 : ∀ c ∈ coeff, 1536 ∣ c := by decide
theorem diag_div_1536 : ∀ c ∈ diagVals, 1536 ∣ c := by decide

/-- 1536 = 2^9 * 3: marked contractions vanish mod 2 and mod 3. -/
theorem factor_1536 : (1536 : Int) = 2 ^ 9 * 3 := by decide
theorem coeff_mod_two : ∀ c ∈ coeff, c % 2 = 0 := by decide
theorem coeff_mod_three : ∀ c ∈ coeff, c % 3 = 0 := by decide

/-- Divided diagonal values: nonzero mod 2 (21, 15, 11) and mod 3
    (16, 11), so the divided form is a genuine candidate invariant. -/
theorem divided_diag :
    diagVals.map (fun c => c / 1536) = [180, 36, 24, 21, 16, 15, 11] := by
  decide
theorem divided_nonzero_mod_two :
    ∃ c ∈ diagVals, (c / 1536) % 2 = 1 := by decide
theorem divided_nonzero_mod_three :
    ∃ c ∈ diagVals, (c / 1536) % 3 ≠ 0 := by decide

/-- **Parity wall, abstract form.**  A placement sum can have exact
    divided value 1 mod 2 while every placement term is even:
    768 terms of 2 sum to 1536.  So `F/1536 ≢ 0 (mod 2)` alone cannot
    force an odd placement term, i.e. cannot force a transversal
    decomposition in characteristic 2.  Same for 3: 512 terms of 3. -/
theorem divided_does_not_force_odd_term :
    (List.replicate 768 (2 : Int)).sum = 1536 ∧
    (∀ t ∈ List.replicate 768 (2 : Int), t % 2 = 0) ∧
    (1536 : Int) / 1536 % 2 = 1 := by decide

theorem divided_does_not_force_term_prime_to_three :
    (List.replicate 512 (3 : Int)).sum = 1536 ∧
    (∀ t ∈ List.replicate 512 (3 : Int), t % 3 = 0) := by decide

/-- Valuation form: if every term is divisible by 2, the sum is; the
    converse at divided level is exactly what fails above. -/
theorem sum_even_of_terms_even (l : List Int)
    (h : ∀ t ∈ l, 2 ∣ t) : 2 ∣ l.sum := by
  induction l with
  | nil => exact ⟨0, rfl⟩
  | cons a l ih =>
      obtain ⟨u, hu⟩ := h a (by simp)
      obtain ⟨v, hv⟩ := ih (fun t ht => h t (List.mem_cons_of_mem a ht))
      exact ⟨u + v, by simp [hu, hv]; omega⟩

#print axioms coeff_div_1536
#print axioms divided_diag
#print axioms divided_does_not_force_odd_term
#print axioms sum_even_of_terms_even
end FrontierNext.RotaParity
