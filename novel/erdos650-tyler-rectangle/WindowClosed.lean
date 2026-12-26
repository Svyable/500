import FiniteTableReplay
import WindowAdapterReplay

namespace Tyler650
theorem normalized_cap_closed : NormalizedCap := normalized_rectangle_label_bound_closed

theorem rectangle23_window_label_bound
    {x N a1 a2 b1 b2 b3 : ℝ} {M D : Finset ℝ}
    (ha : a1<a2) (hab : a2<b1) (hb : b1<b2) (hc : b2<b3)
    (hal : x+N<a1) (hbu : b3≤x+2*N)
    (hcross : b3-a2 ≠ b1-a1)
    (hrectangle : ∀ a∈({a1,a2}:Finset ℝ), ∀ b∈({b1,b2,b3}:Finset ℝ),
      ∃ p : ℝ, ∃ U : Finset ℝ, FullRow x N (b-a) p U ∧
        U.card≤6 ∧ a∈U ∧ b∈U ∧ U⊆M)
    (hcard : M.card≤15)
    (hrows : ∀ d∈D, ∃ p : ℝ, ∃ U : Finset ℝ, FullRow x N d p U ∧ U⊆M) :
    D.card≤13 :=
  (rectangle23_window_pair_bound_of_normalized normalized_cap_closed ha hab hb hc hal hbu hcross hrectangle hcard hrows).2

theorem rectangle32_window_pair_bound
    {x N a1 a2 a3 b1 b2 : ℝ} {M D : Finset ℝ}
    (ha : a1<a2) (ha' : a2<a3) (hab : a3<b1) (hb : b1<b2)
    (hal : x+N<a1) (hbu : b2≤x+2*N)
    (hcross : b1-a1 ≠ b2-a3)
    (hrectangle : ∀ a∈({a1,a2,a3}:Finset ℝ), ∀ b∈({b1,b2}:Finset ℝ),
      ∃ p : ℝ, ∃ U : Finset ℝ, FullRow x N (b-a) p U ∧
        U.card≤6 ∧ a∈U ∧ b∈U ∧ U⊆M)
    (hcard : M.card≤15)
    (hrows : ∀ d∈D, ∃ p : ℝ, ∃ U : Finset ℝ, FullRow x N d p U ∧ U⊆M) :
    15≤M.card ∧ D.card≤13 :=
  rectangle32_window_pair_bound_of_normalized normalized_cap_closed ha ha' hab hb hal hbu hcross hrectangle hcard hrows

theorem nat_window_rectangle23_no_deficit
    {x : ℝ} {N a1 a2 b1 b2 b3 : ℕ} {S M : Finset ℕ}
    (hx : 1≤x) (steps : ∀ f∈S, 0<f ∧ f≤N)
    (marks : ∀ m : ℕ, m∈M ↔ x<(m:ℝ) ∧ (m:ℝ)<x+3*(N:ℝ) ∧ ∃ f∈S, f∣m)
    (deficit : M.card<S.card) (small : S.card≤16)
    (ha : a1<a2) (hab : a2<b1) (hb : b1<b2) (hc : b2<b3)
    (hal : x+N<(a1:ℝ)) (hbu : (b3:ℝ)≤x+2*N)
    (hcross : b3-a2 ≠ b1-a1)
    (rect : NatRect S M {a1,a2} {b1,b2,b3}) : False :=
  nat_window_rectangle23_no_deficit_of_normalized normalized_cap_closed hx steps marks deficit small ha hab hb hc hal hbu hcross rect

theorem nat_window_rectangle32_no_deficit
    {x : ℝ} {N a1 a2 a3 b1 b2 : ℕ} {S M : Finset ℕ}
    (hx : 1≤x) (steps : ∀ f∈S, 0<f ∧ f≤N)
    (marks : ∀ m : ℕ, m∈M ↔ x<(m:ℝ) ∧ (m:ℝ)<x+3*(N:ℝ) ∧ ∃ f∈S, f∣m)
    (deficit : M.card<S.card) (small : S.card≤16)
    (ha : a1<a2) (ha' : a2<a3) (hab : a3<b1) (hb : b1<b2)
    (hal : x+N<(a1:ℝ)) (hbu : (b2:ℝ)≤x+2*N)
    (hcross : b1-a1 ≠ b2-a3)
    (rect : NatRect S M {a1,a2,a3} {b1,b2}) : False :=
  nat_window_rectangle32_no_deficit_of_normalized normalized_cap_closed hx steps marks deficit small ha ha' hab hb hal hbu hcross rect

#print axioms normalized_cap_closed
#print axioms rectangle23_window_label_bound
#print axioms rectangle32_window_pair_bound
#print axioms nat_window_rectangle23_no_deficit
#print axioms nat_window_rectangle32_no_deficit
end Tyler650
