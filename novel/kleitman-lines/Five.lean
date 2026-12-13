import E19
import F16
import F17
import F18

namespace EK19
def Exact (n s v : Nat) : Prop :=
  (∀ f : List Nat, f.Nodup → (∀ x ∈ f, x < 2^n) → Free s f → f.length ≤ v) ∧
  ∃ f : List Nat, f.Nodup ∧ (∀ x ∈ f, x < 2^n) ∧ Free s f ∧ f.length = v

theorem e16 : Exact 16 5 65116 := by
  obtain ⟨v,a,h⟩ := Kleitman.all_lines 5 4 (by decide) (by decide)
  have e : v = 65116 := by omega
  subst v
  exact ⟨F16.upper, liftFamily a⟩

theorem e17 : Exact 17 5 130464 := by
  obtain ⟨v,a,h⟩ := Kleitman.all_lines 5 3 (by decide) (by decide)
  have e : v = 130464 := by omega
  subst v
  exact ⟨F17.upper, liftFamily a⟩

theorem e18 : Exact 18 5 261292 := by
  obtain ⟨v,a,h⟩ := Kleitman.all_lines 5 2 (by decide) (by decide)
  have e : v = 261292 := by omega
  subst v
  exact ⟨F18.upper, liftFamily a⟩

#print axioms e16
#print axioms e17
#print axioms e18
end EK19
