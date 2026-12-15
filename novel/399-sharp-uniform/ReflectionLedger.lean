module

public import ProjectionIncidence

@[expose] public section

open Finset BigOperators

/-- A reflection ledger is an incidence array, not a list of independent runs:
all rows account for charges from the same finite set of events. -/
structure ReflectionLedger (E V : Type*) where
  events : Finset E
  views : Finset V
  contribution : E → V → ℕ
  demand : E → ℕ
  capacity : V → ℕ

namespace ReflectionLedger
variable {E V : Type*} (L : ReflectionLedger E V)

def Recorded : Prop :=
  ∀ e ∈ L.events, L.demand e ≤ ∑ v ∈ L.views, L.contribution e v

def WithinBudget : Prop :=
  ∀ v ∈ L.views, (∑ e ∈ L.events, L.contribution e v) ≤ L.capacity v

theorem demand_le_capacity (h : L.Recorded) (g : L.WithinBudget) :
    (∑ e ∈ L.events, L.demand e) ≤ ∑ v ∈ L.views, L.capacity v := by
  calc
    _ ≤ ∑ e ∈ L.events, ∑ v ∈ L.views, L.contribution e v :=
      Finset.sum_le_sum h
    _ = ∑ v ∈ L.views, ∑ e ∈ L.events, L.contribution e v :=
      Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum g

end ReflectionLedger

namespace TrifferenceIntegrated
open TrifferenceIncidence

def fiber (C : Finset Word) (i : Fin 6) (z : Fin 3) : Finset Word :=
  C.filter fun w => w i = z

def Balanced (C : Finset Word) : Prop :=
  C.card = 15 ∧ ∀ i z, (fiber C i z).card = 5

def Trifferent (C : Finset Word) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, a ≠ b → a ≠ c → b ≠ c →
    ∃ i, a i ≠ b i ∧ a i ≠ c i ∧ b i ≠ c i

def pairs (C : Finset Word) : Finset (Word × Word) :=
  (C ×ˢ C).filter fun p => p.1 ≠ p.2

def ledger (S : Finset (Word × Word)) (cap : ℕ) :
    ReflectionLedger (Word × Word) (Fin 6 × Fin 3) where
  events := S
  views := Finset.univ
  contribution := fun p v => pairPay p.1 p.2 dualWeight v.1 v.2
  demand := fun p => 65 * TrifferenceIncidence.dist p.1 p.2
  capacity := fun _ => cap

theorem ledger_recorded (S : Finset (Word × Word))
    (h : ∀ p ∈ S, 3 ≤ TrifferenceIncidence.dist p.1 p.2) : (ledger S cap).Recorded := by
  intro p hp
  change 65 * TrifferenceIncidence.dist p.1 p.2 ≤ ∑ v : Fin 6 × Fin 3, pairPay p.1 p.2 dualWeight v.1 v.2
  rw [← Finset.univ_product_univ, Finset.sum_product, pair_sum]
  have lo := h p hp
  have hi := dist_le_six p.1 p.2
  generalize TrifferenceIncidence.dist p.1 p.2 = d at *
  interval_cases d <;> decide

theorem balance_count {C : Finset Word} (h : Balanced C) :
    (∑ p ∈ pairs C, TrifferenceIncidence.dist p.1 p.2) = 900 := by
  classical
  have fibers (i : Fin 6) (a : Word) : (∑ b ∈ C, diff a b i) = 10 := by
    have eq : (C.filter fun b : Word => a i = b i).card = 5 := by
      simpa [fiber, eq_comm] using h.2 i (a i)
    have count : (∑ b ∈ C, if a i = b i then (1 : ℕ) else 0) = 5 := by
      rw [← Finset.sum_filter]
      simpa using eq
    have addUp : (∑ b ∈ C, (diff a b i + (if a i = b i then 1 else 0))) = C.card := by
      calc
        _ = ∑ b ∈ C, (1 : ℕ) := by
          apply Finset.sum_congr rfl
          intro b _
          by_cases hb : a i = b i <;> simp [diff, hb]
        _ = C.card := by simp
    rw [Finset.sum_add_distrib, count, h.1] at addUp
    omega
  calc
    _ = ∑ p ∈ C ×ˢ C, TrifferenceIncidence.dist p.1 p.2 := by
      unfold pairs
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p _
      by_cases hn : p.1 = p.2
      · simp [hn, TrifferenceIncidence.dist, diff]
      · simp [hn]
    _ = ∑ i : Fin 6, ∑ a ∈ C, ∑ b ∈ C, diff a b i := by
      unfold TrifferenceIncidence.dist
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_product]
    _ = 900 := by simp [fibers, h.1]

theorem min_dist {C : Finset Word} (h : Balanced C) (tr : Trifferent C)
    (a b : Word) (ha : a ∈ C) (hb : b ∈ C) (hab : a ≠ b) : 3 ≤ TrifferenceIncidence.dist a b := by
  classical
  let witness (i : Fin 6) := C.filter fun c => a i ≠ b i ∧ a i ≠ c i ∧ b i ≠ c i
  have hc (i : Fin 6) : (witness i).card ≤ 5 * diff a b i := by
    by_cases hi : a i = b i
    · simp [witness, hi, diff]
    · have third : ∃ z : Fin 3, ∀ x, a i ≠ x → b i ≠ x → x = z := by
        generalize a i = x at hi ⊢
        generalize b i = y at hi ⊢
        fin_cases x <;> fin_cases y <;> first | contradiction | decide
      obtain ⟨z, hz⟩ := third
      have sub : witness i ⊆ fiber C i z := by
        intro c hc
        have m := Finset.mem_filter.mp hc
        exact Finset.mem_filter.mpr ⟨m.1, hz _ m.2.2.1 m.2.2.2⟩
      simpa [diff, hi, h.2 i z] using Finset.card_le_card sub
  have hrest : ((C.erase a).erase b).card = 13 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb⟩),
      Finset.card_erase_of_mem ha, h.1]
  have cover : (C.erase a).erase b ⊆ (Finset.univ : Finset (Fin 6)).biUnion witness := by
    intro c hc
    have hb' := Finset.mem_erase.mp hc
    have ha' := Finset.mem_erase.mp hb'.2
    obtain ⟨i, hi⟩ := tr a ha b hb c ha'.2 hab ha'.1.symm hb'.1.symm
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨ha'.2, hi⟩⟩
  have hs : 13 ≤ 5 * TrifferenceIncidence.dist a b := by
    calc
      13 = ((C.erase a).erase b).card := hrest.symm
      _ ≤ ((Finset.univ : Finset (Fin 6)).biUnion witness).card := Finset.card_le_card cover
      _ ≤ ∑ i : Fin 6, (witness i).card := Finset.card_biUnion_le
      _ ≤ ∑ i : Fin 6, 5 * diff a b i := Finset.sum_le_sum fun i _ => hc i
      _ = 5 * TrifferenceIncidence.dist a b := by rw [TrifferenceIncidence.dist, Finset.mul_sum]
  omega

/-- For any real balanced code with 15 words, at least one of its 18 reflections
exceeds the ordered-pair cap of 3210. Local code certification is the only
noncombinatorial input still needed to exclude such a code. -/
theorem mirror_overflow {C : Finset Word} (h : Balanced C) (tr : Trifferent C) :
    ∃ i z, 3210 < projectedSum (pairs C) dualWeight i z := by
  by_contra! localCap
  have hd : ∀ p ∈ pairs C, 3 ≤ TrifferenceIncidence.dist p.1 p.2 := by
    intro p hp
    obtain ⟨hm, hn⟩ := Finset.mem_filter.mp hp
    exact min_dist h tr _ _ (Finset.mem_product.mp hm).1 (Finset.mem_product.mp hm).2 hn
  have bound : (ledger (pairs C) 3210).WithinBudget := by
    intro v _
    exact localCap v.1 v.2
  have result := (ledger (pairs C) 3210).demand_le_capacity (ledger_recorded _ hd) bound
  change (∑ p ∈ pairs C, 65 * TrifferenceIncidence.dist p.1 p.2) ≤ ∑ _ : Fin 6 × Fin 3, (3210 : ℕ) at result
  rw [← Finset.mul_sum, balance_count h] at result
  simp at result

end TrifferenceIntegrated

#print axioms ReflectionLedger.demand_le_capacity
#print axioms TrifferenceIntegrated.balance_count
#print axioms TrifferenceIntegrated.min_dist
#print axioms TrifferenceIntegrated.mirror_overflow
