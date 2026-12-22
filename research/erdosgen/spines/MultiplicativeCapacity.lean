import Lean

namespace ErdosGen.MultiplicativeCapacity

theorem coprime_product (q : Nat) (ps : List Nat)
    (h : ∀ p ∈ ps, q.Coprime p) : q.Coprime ps.prod := by
  induction ps with
  | nil => exact Nat.coprime_one_right q
  | cons p ps ih =>
    rw [List.prod_cons]
    exact Nat.Coprime.mul_right (h p (by simp))
      (ih (fun r hr => h r (List.mem_cons_of_mem p hr)))

theorem pairwise_product_dvd (N : Nat) (ps : List Nat)
    (hpair : ps.Pairwise Nat.Coprime) (hdvd : ∀ p ∈ ps, p ∣ N) :
    ps.prod ∣ N := by
  induction ps with
  | nil => exact Nat.one_dvd N
  | cons p ps ih =>
    obtain ⟨hp,hps⟩ := List.pairwise_cons.mp hpair
    rw [List.prod_cons]
    exact (coprime_product p ps hp).mul_dvd_of_dvd_of_dvd
      (hdvd p (by simp)) (ih hps (fun r hr => hdvd r (List.mem_cons_of_mem p hr)))

theorem product_with_blocker_dvd (q N : Nat) (ps : List Nat)
    (hq : q ∣ N) (hc : ∀ p ∈ ps, q.Coprime p)
    (hpair : ps.Pairwise Nat.Coprime) (hdvd : ∀ p ∈ ps, p ∣ N) :
    q * ps.prod ∣ N :=
  (coprime_product q ps hc).mul_dvd_of_dvd_of_dvd hq (pairwise_product_dvd N ps hpair hdvd)

theorem product_power_le (A : Nat) (ps : List Nat)
    (h : ∀ p ∈ ps, A ≤ p^2) : A^ps.length ≤ ps.prod^2 := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hhead := h p (by simp)
    have htail := ih (fun r hr => h r (List.mem_cons_of_mem p hr))
    calc
      A^(p::ps).length = A * A^ps.length := by simp [Nat.pow_succ,Nat.mul_comm]
      _ ≤ p^2 * ps.prod^2 := Nat.mul_le_mul hhead htail
      _ = (p::ps).prod^2 := by simp [List.prod_cons,Nat.pow_two,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]

theorem product_power_lt (A : Nat) (ps : List Nat) (hA : 0 < A)
    (hn : ps ≠ []) (h : ∀ p ∈ ps, A < p^2) :
    A^ps.length < ps.prod^2 := by
  cases ps with
  | nil => contradiction
  | cons p ps =>
    have hhead := h p (by simp)
    have htail := product_power_le A ps (fun r hr => Nat.le_of_lt (h r (List.mem_cons_of_mem p hr)))
    calc
      A^(p::ps).length = A^ps.length * A := by simp [Nat.pow_succ]
      _ < A^ps.length * p^2 := Nat.mul_lt_mul_of_pos_left hhead (Nat.pow_pos hA)
      _ ≤ ps.prod^2 * p^2 := Nat.mul_le_mul htail (Nat.le_refl _)
      _ = (p::ps).prod^2 := by simp [List.prod_cons,Nat.pow_two,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]

/-- A multiplicative replacement for an injective finite shadow: tags can
share a shadow site but their coprime product must divide its budget. -/
theorem fiber_capacity (A q N : Nat) (ps : List Nat)
    (hA : 0 < A) (hq : 0 < q) (hN : 0 < N) (hn : ps ≠ [])
    (hqdvd : q ∣ N) (hc : ∀ p ∈ ps, q.Coprime p)
    (hpair : ps.Pairwise Nat.Coprime) (hdvd : ∀ p ∈ ps, p ∣ N)
    (hweight : ∀ p ∈ ps, A < p^2) :
    A^ps.length * q^2 < N^2 := by
  have hprod := Nat.le_of_dvd hN (product_with_blocker_dvd q N ps hqdvd hc hpair hdvd)
  have hpow := product_power_lt A ps hA hn hweight
  have hq2 : 0 < q^2 := Nat.pow_pos hq
  calc
    A^ps.length * q^2 < ps.prod^2 * q^2 := Nat.mul_lt_mul_of_pos_right hpow hq2
    _ = (q * ps.prod)^2 := by simp [Nat.pow_two,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
    _ ≤ N^2 := by simpa only [Nat.pow_two] using Nat.mul_self_le_mul_self hprod

/-- Arithmetic transport in the near-owner branch: if p divides the
positive gap and p < b, the recovered residue has at most a third of
the target's offset. The actual greedy-owner/rejection hypotheses must
still be supplied by the #460 adapter. -/
theorem near_gap_residue (a b p : Nat) (hp : 0 < p)
    (hab : b < a) (hpb : p < b) (hdvd : p ∣ a-b) :
    3 * (b % p) < a := by
  have hgap : p ≤ a-b := Nat.le_of_dvd (by omega) hdvd
  have hdiv : 0 < b/p := Nat.div_pos (Nat.le_of_lt hpb) hp
  have hmul : p * 1 ≤ p * (b/p) := Nat.mul_le_mul_left p hdiv
  have hmod := Nat.mod_lt b hp
  have hdecomp := Nat.mod_add_div b p
  omega

#print axioms pairwise_product_dvd
#print axioms product_with_blocker_dvd
#print axioms fiber_capacity
#print axioms near_gap_residue
end ErdosGen.MultiplicativeCapacity
