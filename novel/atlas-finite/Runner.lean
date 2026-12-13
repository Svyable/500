/-! Atlas 431. Rational lonely-runner times in [0,1].
    A witness can be put over the sum of two input speeds. -/
namespace Atlas.Runner

def low (k : Nat) (b : Nat → Nat) (v : Nat) := k * b v + 1
def high (k : Nat) (b : Nat → Nat) (v : Nat) := k * b v + (k-1)

/-- At time p/q, b v is the lap number, with a 1/k gap at each end. -/
def Safe (V : List Nat) (k : Nat) (b : Nat → Nat) (p q : Nat) :=
  ∀ v ∈ V, low k b v * q ≤ k*p*v ∧ k*p*v ≤ high k b v * q

theorem chain {a b c u v w : Nat} (hv : 0 < v)
    (ab : a*v ≤ b*u) (bc : b*w ≤ c*v) : a*w ≤ c*u := by
  apply Nat.le_of_mul_le_mul_right _ hv
  calc
    a*w*v = a*v*w := by ac_rfl
    _ ≤ b*u*w := Nat.mul_le_mul_right w ab
    _ = b*w*u := by ac_rfl
    _ ≤ c*v*u := Nat.mul_le_mul_right u bc
    _ = c*u*v := by ac_rfl

theorem extreme (V : List Nat) (f : Nat → Nat) (ne : V ≠ [])
    (pos : ∀ v ∈ V, 0 < v) :
    ∃ i ∈ V, ∀ v ∈ V, f v*i ≤ f i*v := by
  induction V with
  | nil => exact False.elim (ne rfl)
  | cons x l ih =>
    by_cases empty : l = []
    · subst l; exact ⟨x,by simp,by simp⟩
    obtain ⟨i,hi,H⟩ := ih empty (fun v hv => pos v (List.mem_cons_of_mem x hv))
    rcases Nat.le_total (f x*i) (f i*x) with e|e
    · refine ⟨i,List.mem_cons_of_mem x hi,?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl|t
      · exact e
      · exact H v t
    · refine ⟨x,by simp,?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl|t
      · exact Nat.le_refl _
      · exact chain (pos i (List.mem_cons_of_mem x hi)) (H v t) e

/-- Select the minimum upper endpoint by reversing comparisons. -/
theorem least (V : List Nat) (f : Nat → Nat) (ne : V ≠ [])
    (pos : ∀ v ∈ V, 0 < v) :
    ∃ i ∈ V, ∀ v ∈ V, f i*v ≤ f v*i := by
  induction V with
  | nil => exact False.elim (ne rfl)
  | cons x l ih =>
    by_cases empty : l = []
    · subst l; exact ⟨x,by simp,by simp⟩
    obtain ⟨i,hi,H⟩ := ih empty (fun v hv => pos v (List.mem_cons_of_mem x hv))
    rcases Nat.le_total (f i*x) (f x*i) with e|e
    · refine ⟨i,List.mem_cons_of_mem x hi,?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl|t
      · exact e
      · exact H v t
    · refine ⟨x,by simp,?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl|t
      · exact Nat.le_refl _
      · exact chain (pos i (List.mem_cons_of_mem x hi)) e (H v t)

/-- Take the mediant of the largest lower endpoint and the smallest upper
    endpoint. The numerator is b i + b j + 1 after cancellation of k. -/
theorem pair_time {V : List Nat} {k p q : Nat} {b : Nat → Nat}
    (ne : V ≠ []) (pos : ∀ v ∈ V, 0 < v) (hk : 2 ≤ k) (hq : 0 < q)
    (h : Safe V k b p q) :
    ∃ i ∈ V, ∃ j ∈ V, Safe V k b (b i + b j + 1) (i+j) := by
  obtain ⟨i,hi,L⟩ := extreme V (low k b) ne pos
  obtain ⟨j,hj,U⟩ := least V (high k b) ne pos
  have cross (u v : Nat) (hu : u ∈ V) (hv : v ∈ V) :
      low k b u*v ≤ high k b v*u :=
    chain hq (h u hu).1 (h v hv).2
  refine ⟨i,hi,j,hj,?_⟩
  intro v hv
  have num : k*(b i + b j + 1) = low k b i + high k b j := by
    unfold low high
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_add]
    omega
  rw [num, Nat.add_mul, Nat.mul_add, Nat.mul_add]
  exact ⟨Nat.add_le_add (L v hv) (cross v j hv hj),
    Nat.add_le_add (cross i v hi hv) (U v hv)⟩

theorem finite_search {V : List Nat} {k : Nat} (ne : V ≠ [])
    (pos : ∀ v ∈ V, 0 < v) (hk : 2 ≤ k) :
    (∃ p q b, 0 < q ∧ p ≤ q ∧ Safe V k b p q) ↔
    (∃ i ∈ V, ∃ j ∈ V, ∃ s, 0 < s ∧ s < i+j ∧ ∃ b, Safe V k b s (i+j)) := by
  constructor
  · rintro ⟨p,q,b,hq,pq,h⟩
    have lap (v : Nat) (hv : v ∈ V) : b v < v := by
      have bound : low k b v * q ≤ k*v*q := calc
        _ ≤ k*p*v := (h v hv).1
        _ ≤ k*q*v := Nat.mul_le_mul_right v (Nat.mul_le_mul_left k pq)
        _ = k*v*q := by ac_rfl
      have le := Nat.le_of_mul_le_mul_right bound hq
      unfold low at le
      by_cases he : v ≤ b v
      · have := Nat.mul_le_mul_left k he; omega
      · omega
    obtain ⟨i,hi,j,hj,t⟩ := pair_time ne pos hk hq h
    exact ⟨i,hi,j,hj,b i+b j+1,by omega,by have := lap i hi; have := lap j hj; omega,b,t⟩
  · rintro ⟨i,hi,j,hj,s,hs,hlt,b,t⟩
    exact ⟨s,i+j,b,by omega,by omega,t⟩

#print axioms pair_time
#print axioms finite_search
end Atlas.Runner
