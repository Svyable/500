import TwentyThreeFiniteSound

namespace Erdos600.TwentyThreeFinite

def active (s : Scenario) (t : Nat) : Bool := !(s.options[t]?.getD []).isEmpty
def hasPartner (s : Scenario) (t : Nat) (hh : Bool) : Bool :=
  (List.range 67).any (fun u=>active s u && typeEdge s t u hh)
def highFit (s : Scenario) (t : Nat) : Bool :=
  active s t && decide (t/10+t%10≤9) && decide (t%10≤10-s.R) &&
  (decide (t/10+t%10=0) || hasPartner s t false) &&
  (decide (t/10≤6-lo s) || hasPartner s t true)
def lowFit (s : Scenario) (t d : Nat) : Bool :=
  active s t && decide (d≤t/10+t%10) && decide (t/10+t%10≤9+d) &&
  (decide (t/10+t%10=d) || hasPartner s t false)

/-- The small literal type lists used by the numerical checker are
conservative filters: every type satisfying the certified necessary
capacity conditions must occur. -/
def fitTable (s : Scenario) : Bool :=
  (List.range 67).all (fun t=>
    (!highFit s t || s.highTypes.contains t) &&
    (!lowFit s t 1 || s.lowTypes.contains t) &&
    (!lowFit s t 2 || s.lowTenTypes.contains t))

theorem fit_table_high (s : Scenario) (h : fitTable s=true) (t : Nat)
    (ht : t<67) (fit : highFit s t=true) : t∈s.highTypes := by
  have a := List.all_eq_true.mp h t (List.mem_range.mpr ht)
  simpa [fit] using (show (!highFit s t || s.highTypes.contains t)=true from by
    simp only [Bool.and_eq_true] at a
    exact a.1.1)

theorem fit_table_low (s : Scenario) (h : fitTable s=true) (t : Nat)
    (ht : t<67) (fit : lowFit s t 1=true) : t∈s.lowTypes := by
  have a := List.all_eq_true.mp h t (List.mem_range.mpr ht)
  simpa [fit] using (show (!lowFit s t 1 || s.lowTypes.contains t)=true from by
    simp only [Bool.and_eq_true] at a
    exact a.1.2)

theorem fit_table_ten (s : Scenario) (h : fitTable s=true) (t : Nat)
    (ht : t<67) (fit : lowFit s t 2=true) : t∈s.lowTenTypes := by
  have a := List.all_eq_true.mp h t (List.mem_range.mpr ht)
  simpa [fit] using (show (!lowFit s t 2 || s.lowTenTypes.contains t)=true from by
    simp only [Bool.and_eq_true] at a
    exact a.2)

#print axioms fit_table_high
#print axioms fit_table_low
#print axioms fit_table_ten
end Erdos600.TwentyThreeFinite
