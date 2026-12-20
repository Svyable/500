import Blocks
namespace Rofa
set_option maxHeartbeats 2000000

structure Graceful (k n r : Nat) (f : Rows) : Prop extends Fan k n r f where
  hub : r ≤ k*n
  valid : ∀ i d, i<k → d<n → f i (d+1) ≤ k*n ∧ f i (d+1) ≠ r

-- m special legs leave a consecutive interval of k*n labels for ordinary legs.
structure Shell (m k n c r : Nat) (p : Rows) : Prop extends Fan m n r p where
  cut : c ≤ m*n
  offset : r ≤ c ∧ c < r+n
  outside : ∀ i d, i<m → d<n → p i (d+1) ≤ (m+k)*n ∧ p i (d+1) ≠ r ∧
    (p i (d+1) ≤ c ∨ c+k*n < p i (d+1))
  large : ∀ i d, i<m → d<n → k*n < wt (p i) d

def Goal (k n d : Nat) := ∃ r f, Graceful k n r f ∧ (f 0 d = 0 ∨ f 0 d = k*n)

theorem attach {m k n c r p d} (hm : 0<m) (hn : 0<n) (s : Shell m k n c r p)
    (hit : p 0 d = 0 ∨ p 0 d = (m+k)*n) : Goal (m+k) n d := by
  obtain ⟨lr,ur⟩ := s.offset
  obtain ⟨g,hg,e⟩ := prescribe (n-1) (r+n-(c+1)) (by omega)
  let b := blocks k n c r g
  have hb : Fan k n r b := blockFan hn hg (by omega)
  have vb (i d) (hi : i<k) (hd : d<n) : c < b i (d+1) ∧ b i (d+1) ≤ c+k*n :=
    blockBound hg hi hd
  have wb (i d) (hi : i<k) (hd : d<n) : wt (b i) d ≤ k*n := by
    cases d with
    | zero =>
      unfold b; rw [first (by omega)]; exact Nat.mul_le_mul_right n hi
    | succ d =>
      have := vb i d hi (by omega)
      have := vb i (d+1) hi hd
      unfold wt gap; omega
  let f : Rows := fun i => if i<m then p i else b (i-m)
  have u := s.cut
  have v : (m+k)*n=m*n+k*n := Nat.add_mul m k n
  refine ⟨r,f,⟨⟨?_,?_,?_⟩,by omega,?_⟩,by simpa [f,hm] using hit⟩
  · intro i hi; unfold f; split
    · exact s.root _ ‹_›
    · exact hb.root _ (by omega)
  · intro i j x y hi hj hx hy eq
    simp only [nodes,f] at eq
    split at eq <;> split at eq
    · exact s.labels _ _ _ _ ‹_› ‹_› hx hy eq
    · have := s.outside i x ‹_› hx; have := vb (j-m) y (by omega) hy; omega
    · have := s.outside j y ‹_› hy; have := vb (i-m) x (by omega) hx; omega
    · have := hb.labels (i-m) (j-m) x y (by omega) (by omega) hx hy eq; omega
  · intro i j x y hi hj hx hy eq
    simp only [weights,f] at eq
    split at eq <;> split at eq
    · exact s.diffs _ _ _ _ ‹_› ‹_› hx hy eq
    · have := s.large i x ‹_› hx; have := wb (j-m) y (by omega) hy; omega
    · have := s.large j y ‹_› hy; have := wb (i-m) x (by omega) hx; omega
    · have := hb.diffs (i-m) (j-m) x y (by omega) (by omega) hx hy eq; omega
  · intro i x hi hx
    unfold f; split
    · have := s.outside i x ‹_› hx; omega
    · have := vb (i-m) x (by omega) hx; omega

theorem ordinary (k n d : Nat) (hn : 0<n) (hd : d≤n) (ok : n ≠ 4 ∨ d ≠ 2) :
    Goal (1+k) n d := by
  obtain ⟨a,h,z⟩ := position n d hd ok
  let N := (1+k)*n
  have total : N=n+k*n := by simp [N,Nat.add_mul]
  have le : n≤N := by omega
  have cut := h.bound 0 (by omega)
  simp [cap] at cut
  let p : Rows := fun _ => expand N a
  have s : Shell 1 k n (n/2) (a 0) p := by
    refine ⟨⟨?_,?_,?_⟩,by simp; omega,by omega,?_,?_⟩
    · intros; simp [p,expand]
    · intro i j x y hi hj hx hy eq
      have := separate h le (x+1) (y+1) hx hy eq; omega
    · intro i j x y hi hj hx hy eq
      change wt (expand N a) x = wt (expand N a) y at eq
      have := cost h le x hx; have := cost h le y hy
      exact ⟨by omega,h.diff _ _ hx hy (by omega)⟩
    · intro i x hi hx
      have t := band h le (x+1) hx
      have ne : expand N a (x+1) ≠ a 0 := by
        intro q
        have := separate h le (x+1) 0 hx (by omega) (by simpa [expand] using q)
        omega
      change expand N a (x+1) ≤ N ∧ _
      unfold p
      omega
    · intro i x hi hx
      have := cost h le x hx; have := h.small x hx
      unfold p; omega
  apply attach (by decide) hn s
  change expand N a d = 0 ∨ expand N a d = N
  unfold expand; split <;> omega
