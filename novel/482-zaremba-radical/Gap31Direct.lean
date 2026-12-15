import Lean
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
namespace Gap31Direct

def digits (q a : Nat) : List Nat :=
  if _h : a = 0 then [] else q/a :: digits a (q%a)
termination_by a
decreasing_by exact Nat.mod_lt _ (by omega)

def trace (q a : Nat) : List Nat → Bool
  | [] => a == 0 && q == 1
  | d::ds => a != 0 && q/a == d && trace a (q%a) ds

theorem trace_digits (q a : Nat) (ds : List Nat) (h : trace q a ds = true) :
    Nat.gcd q a = 1 ∧ digits q a = ds := by
  induction ds generalizing q a with
  | nil =>
    have he : a=0 ∧ q=1 := by simpa [trace] using h
    obtain ⟨rfl,rfl⟩ := he
    constructor
    · decide
    · rw [digits]; decide
  | cons d ds ih =>
    have he : a ≠ 0 ∧ q/a=d ∧ trace a (q%a) ds = true := by
      simpa [trace, Bool.and_eq_true, and_assoc] using h
    have hh := ih a (q%a) he.2.2
    constructor
    · rw [Nat.gcd_comm q a, Nat.gcd_rec, Nat.gcd_comm]
      exact hh.1
    · rw [digits, dite_eq_right he.1, he.2.1, hh.2]

def Witness (q k : Nat) : Prop :=
  ∃ a : Nat, 0<a ∧ a<q ∧ Nat.gcd q a=1 ∧
    (∀ d∈digits q a, d≤k)

theorem witness_of_trace (q a k : Nat) (ds : List Nat)
    (ha : 0<a) (hlt : a<q) (h : trace q a ds = true)
    (hd : ds.all (fun d => decide (d≤k)) = true) : Witness q k := by
  obtain ⟨hg,he⟩ := trace_digits q a ds h
  refine ⟨a,ha,hlt,hg,?_⟩
  rw [he]
  intro d hm
  exact of_decide_eq_true ((List.all_eq_true.mp hd) d hm)

theorem witness_7_31 : Witness (7^31) 3 := by
  apply witness_of_trace (7^31) 66649521895809312737111256 3 [2,2,1,2,1,1,1,1,3,3,1,3,2,3,3,1,1,1,2,3,1,3,2,1,2,1,3,1,1,3,1,1,3,2,2,2,1,2,3,1,2,3,1,2,2,1,1,1,2,1,2,2,2,1,1,3,2,1,1,1,1,1,2,1,1,1,3,2,2,2,3,1,1,1,1,1,3,1,1,3,2,2]
  all_goals decide +kernel

theorem witness_11_27 : Witness (11^27) 3 := by
  apply witness_of_trace (11^27) 5089175881111772803467528371 3 [2,1,1,2,1,3,1,2,3,3,1,1,1,1,1,2,1,1,3,2,3,2,2,3,1,2,3,1,2,2,2,2,1,1,1,1,1,1,1,1,2,2,2,3,1,1,2,1,1,1,1,2,1,1,1,2,3,2,2,1,1,1,1,2,3,2,1,1,2,1,1,2,1,2,2,2,1,1,1,2,2,3,1,2,2,2,3,1,3,2]
  all_goals decide +kernel

theorem witness_7_3 : Witness (7^3) 2 := by
  apply witness_of_trace (7^3) 131 2 [2,1,1,1,1,1,1,1,2,2]
  all_goals decide +kernel

theorem witness_7_5 : Witness (7^5) 2 := by
  apply witness_of_trace (7^5) 6521 2 [2,1,1,2,1,2,1,2,1,1,1,1,2,2,2]
  all_goals decide +kernel

theorem witness_7_9 : Witness (7^9) 2 := by
  apply witness_of_trace (7^9) 15445834 2 [2,1,1,1,1,2,1,1,2,1,2,1,1,1,2,1,2,2,1,1,1,1,1,2,2,2,1,2]
  all_goals decide +kernel

theorem witness_7_11 : Witness (7^11) 2 := by
  apply witness_of_trace (7^11) 835713941 2 [2,2,1,2,1,2,1,2,1,1,2,2,2,2,2,1,1,1,2,1,1,1,2,1,2,1,1,1,1,1,2,1,2]
  all_goals decide +kernel

theorem witness_11_7 : Witness (11^7) 2 := by
  apply witness_of_trace (11^7) 7198491 2 [2,1,2,2,2,2,2,1,1,2,2,1,2,2,2,2,1,1,2,1,1,2,2]
  all_goals decide +kernel

theorem witness_11_11 : Witness (11^11) 2 := by
  apply witness_of_trace (11^11) 119887954132 2 [2,2,1,1,1,2,1,1,1,1,1,1,2,1,2,1,2,1,2,1,2,2,1,1,1,2,1,2,1,1,1,2,1,2,1,2,1,1,2,2,1,2]
  all_goals decide +kernel


#print axioms trace_digits
#print axioms witness_of_trace
#print axioms witness_7_31
#print axioms witness_11_27
#print axioms witness_7_3
#print axioms witness_7_5
#print axioms witness_7_9
#print axioms witness_7_11
#print axioms witness_11_7
#print axioms witness_11_11
end Gap31Direct
