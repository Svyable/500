import Fan
import Circumference

namespace Eight
variable {n k : Nat}

def number (x : V n) : Fin (2*n) :=
  ⟨if x.1 then n+x.2.val else x.2.val, by split <;> omega⟩

def vertex (i : Fin (2*n)) : V n :=
  if h : i.val < n then (false,⟨i.val,h⟩) else (true,⟨i.val-n,by omega⟩)

theorem left (x : V n) : vertex (number x) = x := by
  obtain ⟨b,i⟩ := x
  cases b <;> simp [number,vertex,i.isLt]

theorem right (i : Fin (2*n)) : number (vertex i) = i := by
  apply Fin.ext
  unfold vertex
  split <;> simp [number] <;> omega

def forget (G : Graph n) : Rotation.Graph (2*n) where
  E i j := G.E (vertex i) (vertex j)
  symm := G.symm
  loopless i h := by
    have e := G.side h
    cases r : (vertex i).1 <;> simp [r] at e
  degree i a b := by
    let f := fun j => number (G.start (vertex i) j)
    have ne {j l} (eq : f j = f l) : j = l := by
      have h := congrArg vertex eq
      simp only [f,left] at h
      exact G.inj _ _ _ h
    have d : f 0 ≠ f 1 := fun e => absurd (ne e) (by decide)
    have u : f 0 ≠ f 2 := fun e => absurd (ne e) (by decide)
    have v : f 1 ≠ f 2 := fun e => absurd (ne e) (by decide)
    have s : ∃ j, f j ≠ a ∧ f j ≠ b := by
      by_cases h : f 0 ≠ a ∧ f 0 ≠ b
      · exact ⟨0,h⟩
      by_cases k : f 1 ≠ a ∧ f 1 ≠ b
      · exact ⟨1,k⟩
      exact ⟨2,by grind⟩
    obtain ⟨j,t⟩ := s
    exact ⟨f j,by rw [show vertex (f j) = _ from left _];exact G.adj _ _,t⟩

theorem transfer (G : Graph n) (h : Rotation.Cycle (forget G) k) : Cycle G k := by
  obtain ⟨lo,p,w,e⟩ := h
  let q := fun i => vertex (p (if i = k then 0 else i))
  have small (i) (hi : i < k) : q i = vertex (p i) := by simp [q,show i ≠ k by omega]
  have last : q k = vertex (p 0) := by simp [q]
  refine ⟨q,by rw [small 0 (by omega),last],?_,?_⟩
  · intro i hi
    rw [small i hi]
    by_cases r : i+1 < k
    · rw [small _ r];exact w.adj i r
    rw [show i+1=k by omega,last,show i=k-1 by omega]
    exact G.symm e
  · intro i j ij hj eq
    rw [small i (by omega),small j hj] at eq
    have d := congrArg number eq
    rw [right,right] at d
    exact w.inj i j ij hj d

theorem obstruction102 (G : Graph n) (hn : 0 < n) (small : 2*n < 102)
    (h4 : ¬ Cycle G 4) (h8 : ¬ Cycle G 8) (h16 : ¬ Cycle G 16) :
    Root G ∧ ∃ k, 26 ≤ k ∧ k ≤ 2*n ∧ k % 2 = 0 ∧ Cycle G k := by
  have b : Rotation.Bipartite (forget G) :=
    ⟨fun i => (vertex i).1,fun _ _ e => G.side e⟩
  obtain ⟨m,k,_,s,lo,h⟩ := Rotation.bipartite (forget G) (by omega) b
    (fun h => h4 (transfer G h)) (fun h => h8 (transfer G h)) (fun h => h16 (transfer G h))
  obtain ⟨le,_,_,w,_⟩ := s
  exact ⟨reduction102 G hn small h4 h8 h16,k,lo,Nat.le_trans le w.bound,
    Rotation.even b h,transfer G h⟩

end Eight
#print axioms Eight.obstruction102
