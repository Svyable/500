import Statement
import Four
namespace Rofa

-- A finite injection fills the entire target interval.
theorem cover {k n r : Nat} {f : Rows} (hn : 0<n) (hr : r ≤ k*n)
    (hv : ∀ i d, i<k → d<n → f i d ≤ k*n ∧ f i d ≠ r)
    (u : Distinct k n f) (x : Nat) (hx : x ≤ k*n) :
    x = r ∨ ∃ e : Edge k n, f e.1 e.2 = x := by
  let g (a : Nat) := f (a/n) (a%n)
  let l := (List.range (k*n)).map g
  have nd : l.Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ List.nodup_range
    intro a b ha hb ne eq
    simp only [List.mem_range] at ha hb
    obtain ⟨i,j⟩ := u (a/n) (b/n) (a%n) (b%n) ((Nat.div_lt_iff_lt_mul hn).mpr ha)
      ((Nat.div_lt_iff_lt_mul hn).mpr hb) (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) eq
    have t := Nat.mod_add_div a n
    rw [i,j,Nat.mod_add_div] at t
    exact ne t.symm
  have row (y) (hy : y ∈ l) : ∃ e : Edge k n, f e.1 e.2 = y := by
    obtain ⟨a,h,e⟩ := List.mem_map.mp hy
    exact ⟨(⟨a/n,(Nat.div_lt_iff_lt_mul hn).mpr (List.mem_range.mp h)⟩,
      ⟨a%n,Nat.mod_lt _ hn⟩), e⟩
  have valid (y) (hy : y ∈ l) : y ≤ k*n ∧ y ≠ r := by
    obtain ⟨e,rfl⟩ := row y hy
    exact hv _ _ e.1.isLt e.2.isLt
  by_cases eq : x = r
  · exact .inl eq
  right
  by_cases mem : x ∈ l
  · exact row x mem
  have extra : (x :: r :: l).Nodup :=
    List.nodup_cons.mpr ⟨by simp [eq, mem], List.nodup_cons.mpr ⟨fun h => (valid r h).2 rfl, nd⟩⟩
  have sub : x :: r :: l ⊆ List.range (k*n+1) := by
    intro y hy
    simp only [List.mem_cons] at hy
    apply List.mem_range.mpr
    rcases hy with rfl|rfl|h
    · omega
    · omega
    · exact Nat.lt_succ_of_le (valid y h).1
  have := extra.length_le_of_subset sub
  simp [l] at this
  omega

def readRow {k n : Nat} (r : Nat) (f : Rows) : Vertex k n → Nat
  | none => r
  | some e => f e.1 (e.2.val+1)

theorem Graceful.atDepth {k n r f} (h : Graceful k n r f) (i d)
    (hi : i<k) (hd : d≤n) : f i d ≤ k*n := by
  cases d with
  | zero => rw [h.root i hi]; exact h.hub
  | succ d => exact (h.valid _ _ hi hd).1

theorem Graceful.finish {k n r f} (h : Graceful k n r f) (hn : 0<n)
    (v : Vertex k n) (z : readRow r f v = 0) : Solves v (readRow r f) := by
  have w (e : Edge k n) : difference (readRow r f) e = wt (f e.1) e.2 := by
    have t : readRow r f (parent e) = f e.1 e.2 := by
      unfold parent; split
      · rw [show e.2.val = 0 from ‹_›,h.root _ e.1.isLt]; rfl
      · simp [readRow,show e.2.val-1+1=e.2.val by omega]
    unfold difference
    rw [t]; rfl
  have b (i d) (hi : i<k) (hd : d<n) : weights f i d ≤ k*n ∧ weights f i d ≠ 0 := by
    have x := h.atDepth i d hi (by omega)
    have y := h.valid i d hi hd
    have ne : f i d ≠ f i (d+1) := by
      cases d with
      | zero => rw [h.root i hi]; exact Ne.symm y.2
      | succ d =>
        intro q
        have := h.labels i i d (d+1) hi hi (by omega) hd q
        omega
    unfold weights wt gap; omega
  refine ⟨z,?_,?_,?_,?_,?_,?_⟩
  · rintro (_|e)
    · exact h.hub
    · exact (h.valid _ _ e.1.isLt e.2.isLt).1
  · rintro (_|e) (_|g) eq
    · rfl
    · exact False.elim ((h.valid _ _ g.1.isLt g.2.isLt).2 eq.symm)
    · exact False.elim ((h.valid _ _ e.1.isLt e.2.isLt).2 eq)
    · obtain ⟨i,j⟩ := h.labels _ _ _ _ e.1.isLt g.1.isLt e.2.isLt g.2.isLt eq
      exact congrArg some (Prod.ext (Fin.ext i) (Fin.ext j))
  · intro x hx
    rcases cover hn h.hub h.valid h.labels x hx with eq|⟨e,t⟩
    · exact ⟨none,eq.symm⟩
    · exact ⟨some e,t⟩
  · intro e; rw [w]
    have t := b _ _ e.1.isLt e.2.isLt
    exact ⟨Nat.pos_of_ne_zero t.2,t.1⟩
  · intro e g eq
    rw [w,w] at eq
    obtain ⟨i,j⟩ := h.diffs _ _ _ _ e.1.isLt g.1.isLt e.2.isLt g.2.isLt eq
    exact Prod.ext (Fin.ext i) (Fin.ext j)
  · intro x pos hx
    obtain ⟨e,t⟩ := (cover hn (by omega) b h.diffs x hx).resolve_left (by omega)
    exact ⟨e,(w e).trans t⟩

theorem Graceful.compl {k n r f} (h : Graceful k n r f) :
    Graceful k n (k*n-r) (fun i d => k*n-f i d) := by
  have w (i d) (hi : i<k) (hd : d<n) : wt (fun j => k*n-f i j) d = wt (f i) d := by
    have := h.atDepth i d hi (by omega)
    have := h.atDepth i (d+1) hi hd
    simp only [wt,gap]; omega
  have := h.hub
  refine ⟨⟨fun i hi => by rw [h.root _ hi],?_,?_⟩,by omega,?_⟩
  · intro i j d e hi hj hd he eq
    have := h.valid i d hi hd; have := h.valid j e hj he
    simp only [nodes] at eq
    apply h.labels i j d e hi hj hd he
    unfold nodes; omega
  · intro i j d e hi hj hd he eq
    simp only [weights,w i d hi hd,w j e hj he] at eq
    exact h.diffs i j d e hi hj hd he eq
  · intro i d hi hd
    have := h.valid i d hi hd; omega

def swap (t i : Nat) := if i=t then 0 else if i=0 then t else i

theorem Graceful.move {k n r f} (h : Graceful k n r f) (t : Fin k) :
    Graceful k n r (fun i => f (swap t i)) := by
  have b (i) (hi : i < k) : swap t i < k := by
    unfold swap
    repeat' split
    all_goals omega
  have inj (i j) (e : swap t i = swap t j) : i = j := by
    unfold swap at e
    repeat' split at e
    all_goals omega
  refine ⟨⟨fun i hi => h.root _ (b i hi),?_,?_⟩,h.hub, fun i d hi hd => h.valid _ d (b i hi) hd⟩
  · intro i j d e hi hj hd he eq
    obtain ⟨a,c⟩ := h.labels _ _ d e (b i hi) (b j hj) hd he eq
    exact ⟨inj i j a,c⟩
  · intro i j d e hi hj hd he eq
    obtain ⟨a,c⟩ := h.diffs _ _ d e (b i hi) (b j hj) hd he eq
    exact ⟨inj i j a,c⟩

theorem zeroRotatable : Conjecture := by
  intro k n hk hn v
  have hit (d) (hd : d≤n) : ∃ r f, Graceful k n r f ∧ f 0 d = 0 := by
    obtain ⟨r,f,h,z|z⟩ := every k n d hk hn hd
    · exact ⟨_,_,h,z⟩
    · exact ⟨_,_,h.compl,by simp [z]⟩
  cases v with
  | none =>
    obtain ⟨r,f,h,z⟩ := hit 0 (by omega)
    exact ⟨_,h.finish hn none ((h.root 0 hk).symm.trans z)⟩
  | some e =>
    obtain ⟨r,f,h,z⟩ := hit (e.2.val+1) e.2.isLt
    exact ⟨_,(h.move e.1).finish hn (some e) (by simp [readRow,swap,z])⟩

#print axioms zeroRotatable
