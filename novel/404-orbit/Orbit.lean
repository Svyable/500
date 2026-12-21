import Solution

namespace Unbounded.Orbit

variable {α β : Type} {p : Int → α} {q : Int → β} {A B N : Int}

/-- When one label changes across B, the two collision comparisons
identify its companion at both neighbors in the A direction. -/
def Cross (p : Int → α) (q : Int → β) (A B : Int) : Prop :=
  ∀ n, (p (n+B) = p n → q (n+B) = q n) ∧
    (p (n+B) ≠ p n → q (n+B) = q (n+A) ∧ q (n+B) = q (n-A))

/-- No fixed CRT modulus or fixed label alphabet. An odd multiple of
the row stride is a column period, so a two-step equality suffices. -/
theorem odd_orbit (pa : inv p A) (qn : inv q N)
    (odd : ∃ k : Nat, N = A*(2*(k:Int)+1)) (h : Cross p q A B) :
    inv q B ∧ ∀ n, p (n+B) = p n ∨ q (n+A) = q n := by
  obtain ⟨k,rfl⟩ := odd
  have orbit (n : Int) (e : p (n+B) ≠ p n) : q (n+A) = q n := by
    have step (r : Int) : q (n+A*r+A+A) = q (n+A*r) := by
      have change : p (n+A*r+A+B) ≠ p (n+A*r+A) := by
        rw [show n+A*r+A+B = n+B+A*r+A by omega,pa _,pa _,walk pa,walk pa]
        exact e
      have f := (h _).2 change
      rw [Int.add_sub_cancel] at f
      exact f.1.symm.trans f.2
    have iter (j : Nat) : q (n+A*(2*(j:Int)+1)) = q (n+A) := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Int.natCast_succ,show n+A*(2*((j:Int)+1)+1) =
          n+A*(2*(j:Int)+1)+A+A by grind only,step,ih]
    exact (iter k).symm.trans (qn n)
  constructor
  · intro n
    by_cases e : p (n+B) = p n
    · exact (h n).1 e
    exact ((h n).2 e).1.trans (orbit n e)
  · intro n
    by_cases e : p (n+B) = p n
    · exact .inl e
    exact .inr (orbit n e)

/-- One change forces invariance at every residue by Bézout transport. -/
theorem collapse {U V : Int} (pu : inv p U) (qv : inv q V) (cop : Bez U V)
    (switch : ∀ n, p (n+B) = p n ∨ q (n+A) = q n) : inv p B ∨ inv q A := by
  by_cases e : inv p B
  · exact .inl e
  right
  obtain ⟨u,v,h⟩ := cop
  have ex : ∃ n, p (n+B) ≠ p n := by
    apply Classical.byContradiction
    intro no
    exact e (fun n => Classical.byContradiction fun ne => no ⟨n,ne⟩)
  obtain ⟨n,change⟩ := ex
  intro m
  let j := n+U*(u*(m-n))
  have ne : p (j+B) ≠ p j := by
    unfold j
    rw [show n+U*(u*(m-n))+B=n+B+U*(u*(m-n)) by omega,walk pu,walk pu]
    exact change
  have transport (x : Int) : q (m+x) = q (j+x) := by
    have ident : (U*u+V*v)*(m-n) = 1*(m-n) := congrArg (fun w : Int => w*(m-n)) h
    rw [show m+x=j+x+V*(v*(m-n)) by
      unfold j
      rw [Int.add_mul,Int.mul_assoc,Int.mul_assoc V,Int.one_mul] at ident
      omega,walk qv]
  rw [transport,show q m = q j by simpa using transport 0]
  exact (switch j).resolve_left ne

theorem no_full_graph {U V : Int}
    (pa : inv p A) (qn : inv q N) (odd : ∃ k : Nat, N = A*(2*(k:Int)+1))
    (h : Cross p q A B) (pu : inv p U) (qv : inv q V) (cop : Bez U V)
    (na : ¬ N ∣ A) (nb : ¬ N ∣ B)
    (least : ∀ d, inv p d → inv q d → N ∣ d) : False := by
  obtain ⟨qb,sw⟩ := odd_orbit pa qn odd h
  rcases collapse pu qv cop sw with pb|qa
  · exact nb (least B pb qb)
  · exact na (least A pa qa)

end Unbounded.Orbit
#print axioms Unbounded.Orbit.odd_orbit
#print axioms Unbounded.Orbit.collapse
#print axioms Unbounded.Orbit.no_full_graph
