import Bound

/- Comparisons for the reference count polynomial. The 50-digit parameter
is the lower endpoint already bracketed by verify.py. -/
namespace K6
def den : Nat := 10^50
def num : Nat := 43365011308756315294660538927963841758465082378509
def refined : Nat := cost num (den-num)
def listedNum : Nat := 177317484356058583191507813054634696381717660665298943
def listedDen : Nat := 3922259566132139792965847407095371200939231757396361609216

theorem unit_interval : 0 < num ∧ num < den := by decide
theorem reproduce_listed :
    cost 135935 (313467-135935) * listedDen =
      listedNum * (2^55 * 313467^9) := by decide

theorem beats_listed :
    refined*listedDen < listedNum*(2^55*den^9) := by decide

theorem beats_uint32 :
    refined*3696014295^9 < candidate*den^9 := by decide

theorem upper :
    refined*10^48 < 740687762935215567873272722295767936873802593199*(2^41*den^9) := by decide

#print axioms unit_interval
#print axioms reproduce_listed
#print axioms beats_listed
#print axioms beats_uint32
#print axioms upper
end K6
