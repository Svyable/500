import Certificates

namespace Rotation
variable {n m k : Nat} {G : Graph n}

theorem Span.cycle (s : Span G m k) (lo : 3 ≤ k) : Cycle G k := by
  obtain ⟨le,_,p,w,e⟩ := s
  exact ⟨lo,p,⟨fun i hi => w.adj i (by omega),fun i j ij hj => w.inj i j ij (by omega)⟩,e⟩

/-- Finite simple graphs of minimum degree at least three, without any girth hypothesis. -/
theorem unrestricted (G : Graph n) (hn : 0 < n) (h4 : ¬ Cycle G 4) (h8 : ¬ Cycle G 8) :
    ∃ m k, Longest G m ∧ Span G m k ∧ 14 ≤ k ∧ Cycle G k := by
  obtain ⟨m,k,L,s,t⟩ := longest G hn
  have bound := generalBound (G:=G) (m:=m) (k:=k) ⟨L,s,t,by
    intro j hj
    simp [general] at hj
    rcases hj with rfl|rfl <;> assumption⟩
  exact ⟨m,k,L,s,bound,s.cycle (by omega)⟩

def Bipartite (G : Graph n) :=
  ∃ side : Fin n → Bool, ∀ x y, G.E x y → side y = !side x

theorem even (b : Bipartite G) (h : Cycle G k) : k % 2 = 0 := by
  obtain ⟨side,f⟩ := b
  obtain ⟨lo,p,w,e⟩ := h
  have par (i) (lt : i < k) : side (p i) = if i%2 = 0 then side (p 0) else !side (p 0) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [f _ _ (w.adj i lt),ih (by omega)]
      split <;> split <;> first | omega | simp
  have t := par (k-1) (by omega)
  rw [f _ _ e] at t
  split at t
  · cases r : side (p 0) <;> simp [r] at t
  · omega

/-- No regularity assumption and no upper bound on the number of vertices. -/
theorem bipartite (G : Graph n) (hn : 0 < n) (b : Bipartite G)
    (h4 : ¬ Cycle G 4) (h8 : ¬ Cycle G 8) (h16 : ¬ Cycle G 16) :
    ∃ m k, Longest G m ∧ Span G m k ∧ 26 ≤ k ∧ Cycle G k := by
  obtain ⟨m,k,L,s,t⟩ := longest G hn
  have bound := bipBound (G:=G) (m:=m) (k:=k) ⟨L,s,t,by
    intro j hj cy
    have ev := even b cy
    simp [bip] at hj
    have ne : j ≠ 4 := fun e => h4 (e ▸ cy)
    have ne' : j ≠ 8 := fun e => h8 (e ▸ cy)
    have ne'' : j ≠ 16 := fun e => h16 (e ▸ cy)
    omega⟩
  exact ⟨m,k,L,s,bound,s.cycle (by omega)⟩

end Rotation
#print axioms Rotation.unrestricted
#print axioms Rotation.bipartite
