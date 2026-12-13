import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# An exponent-sensitive radical bound for Zaremba's problem

The target uses the actual successive quotients of Euclidean division.
We construct finite positive words ending in a digit at least two,
then prove that Euclid recovers the words exactly.
-/
namespace ProofAtlas500.Zaremba

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

/-- With 0 < a < q these are the partial quotients of a/q after its initial 0. -/
def quotients (q a : ℕ) : List ℕ :=
  if a = 0 then [] else (q / a) :: quotients a (q % a)
termination_by a
decreasing_by exact Nat.mod_lt _ (by omega)

def Bound (q k : ℕ) : Prop :=
  ∃ a : ℕ, 1 ≤ a ∧ a < q ∧ Nat.Coprime a q ∧ ∀ d ∈ quotients q a, d ≤ k

def act : List ℕ → ℕ × ℕ → ℕ × ℕ
  | [], v => v
  | d :: w, v => let t := act w v; (d * t.1 + t.2, t.1)

def den (w : List ℕ) : ℕ := (act w (1,0)).1
def num (w : List ℕ) : ℕ := (act w (1,0)).2

def Valid (k : ℕ) (w : List ℕ) : Prop := ∀ d ∈ w, 1 ≤ d ∧ d ≤ k

instance (k : ℕ) (w : List ℕ) : Decidable (Valid k w) := by
  unfold Valid
  infer_instance

private theorem cons_step {q a d : ℕ} (ha : 0 < a) (hlt : a < q)
    (hd : 1 ≤ d) (cop : Nat.Coprime a q) :
    q < d*q+a ∧ Nat.Coprime q (d*q+a) ∧
      quotients (d*q+a) q = d :: quotients q a := by
  have hq : 0 < q := by omega
  have e : (d*q+a) % q = a := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  have ed : (d*q+a) / q = d := by
    rw [Nat.mul_add_div hq, Nat.div_eq_of_lt hlt,Nat.add_zero]
  refine ⟨?_,?_,?_⟩
  · have := Nat.mul_le_mul_right q hd
    omega
  · unfold Nat.Coprime
    rw [Nat.gcd_rec,e]
    exact cop
  · rw [quotients,if_neg (by omega : q ≠ 0),ed,e]

theorem recover {k b : ℕ} {w : List ℕ} (h : Valid k w) (hb : 2 ≤ b) :
    let l := w ++ [b]
    0 < num l ∧ num l < den l ∧ Nat.Coprime (num l) (den l) ∧
      quotients (den l) (num l) = l := by
  induction w with
  | nil =>
    simp [num,den,act,quotients]
    <;> omega
  | cons d w ih =>
    have hd := (h d (by simp)).1
    have hw : Valid k w := fun t ht => h t (List.mem_cons_of_mem _ ht)
    obtain ⟨ha,hlt,cop,eq⟩ := ih hw
    obtain ⟨step,co,dig⟩ := cons_step ha hlt hd cop
    refine ⟨lt_trans ha hlt,step,co,?_⟩
    exact dig.trans (congrArg (List.cons d) eq)

theorem fromWord {k q b : ℕ} {w : List ℕ} (h : Valid k w) (hb : 2 ≤ b)
    (hk : b ≤ k) (eq : den (w ++ [b]) = q) : Bound q k := by
  obtain ⟨ha,hlt,cop,dig⟩ := recover h hb
  subst q
  refine ⟨_,ha,hlt,cop,?_⟩
  rw [dig]
  intro d hd
  rcases List.mem_append.mp hd with hd|hd
  · exact (h d hd).2
  · simpa [List.mem_singleton.mp hd] using hk

/-- The two end digits leave room for either type of fold. -/
def Stable (k q : ℕ) : Prop :=
  ∃ (a b : ℕ) (w : List ℕ), 2 ≤ a ∧ a < k ∧ 2 ≤ b ∧ b < k ∧
    Valid k w ∧ den ((a :: w) ++ [b]) = q

theorem Stable.bound {q k : ℕ} (h : Stable k q) : Bound q k := by
  obtain ⟨a,b,w,ha,ha',hb,hb',hw,eq⟩ := h
  refine fromWord ?_ hb hb'.le eq
  intro d hd
  rcases List.mem_cons.mp hd with rfl|hh
  · omega
  exact hw d hh

#print axioms recover
#print axioms Stable.bound

#check Nat.mul_add_mod
#check Nat.mul_add_div
#check Nat.gcd_rec
#check Nat.primeFactors_prod_primeFactors
#check Nat.prod_primeFactors_pow_factorization
#check Nat.primeFactors_one
#check Nat.Prime.primeFactors
#check Finset.prod_le_prod'
#check Finset.prod_le_prod
#check Finset.prod_pow
#check Nat.div_div_eq_div_mul
#check Nat.div_div_eq_div_mul
#check Nat.mem_primeFactors
#check Nat.primeFactors_pow
#check Nat.primeFactors_mul
#check Nat.testBit_eq_decide_div_mod_eq

end ProofAtlas500.Zaremba
