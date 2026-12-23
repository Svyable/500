import Address
namespace Four

def zig (n : Nat) : Seq := fun i =>
  if i=0 then 0 else if 2*i≤n then n+1-i else n-i

private theorem perm {l r : List Nat} (d : l.Nodup) (e : l ⊆ r)
    (len : l.length = r.length) : l.Perm r := by
  induction l generalizing r with
  | nil =>
    have z : r = [] := List.length_eq_zero_iff.mp len.symm
    rw [z]
  | cons x xs ih =>
    obtain ⟨ne,nd'⟩ := List.nodup_cons.mp d
    have a := e List.mem_cons_self
    have sub : xs ⊆ r.erase x := fun i b =>
      (List.mem_erase_of_ne (show i≠x from fun h => ne (h ▸ b))).mpr
        (e (List.mem_cons_of_mem _ b))
    have l := ih nd' sub (by rw [List.length_erase_of_mem a];simp at len;omega)
    exact (l.cons x).trans (List.perm_cons_erase a).symm

theorem zigPath (n : Nat) : Chain n (zig n) := by
  let r : Seq := fun i => if 2*i ≤ n then 2*i else 2*(n-i)+1
  refine ⟨⟨by simp [zig],?_,⟨r,?_⟩,?_⟩,⟨n,n,?_⟩,?_⟩
  · intro i hi;have := mem.mp hi;unfold zig;(repeat' split) <;> omega
  · intro i hi
    have := mem.mp hi
    simp only [zig,r]
    (repeat' split) <;> omega
  · apply perm
    · apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ (nd n)
      intro i j a b ne e
      have := mem.mp a
      have := mem.mp b
      unfold w gap zig at e
      (repeat' split at e) <;> omega
    · intro i hi
      obtain ⟨x,a,rfl⟩ := List.mem_map.mp hi
      have := mem.mp a
      apply mem.mpr
      unfold w gap zig
      (repeat' split) <;> omega
    · simp
  · intro i a b
    have := mem.mp a
    unfold zig at b
    (repeat' split at b) <;> omega
  · intro i a j b _ e
    have := mem.mp a
    have := mem.mp b
    unfold zig at e
    (repeat' split at e) <;> omega

private theorem fold (n k x : Nat) (a : x ∈ labels n) :
    ∃ q : Int, (2:Int)^k * ((n:Int)-x) = q*(2*(n:Int)-1) + ((n:Int)-step (zig n) k x)
       ∨ (2:Int)^k * ((n:Int)-x) = q*(2*(n:Int)-1) - ((n:Int)-step (zig n) k x) := by
  induction k generalizing x with
  | zero => exact ⟨0,.inl (by simp [step])⟩
  | succ k ih =>
    obtain ⟨q,h⟩ := ih _ ((zigPath n).next a)
    have p : 2*((n:Int)-x) = (n:Int)-w (zig n) x ∨
        2*((n:Int)-x) = 2*(n:Int)-1-((n:Int)-w (zig n) x) := by
      have := mem.mp a
      unfold w gap zig
      (repeat' split) <;> omega
    simp only [step,Int.pow_succ,Int.mul_assoc]
    rcases p with l|l
    · exact ⟨q,by rw [l];exact h⟩
    refine ⟨2^k-q,?_⟩
    rw [l]
    rcases h with h|h
    · right;grind
    · left;grind

theorem matching (k : Nat) : ∃ u, Chain (2^k) u ∧
    ∀ x ∈ labels (2^k), step u (k+1) x = x := by
  let n := 2^k
  refine ⟨zig n,zigPath n,fun x a => ?_⟩
  have reach (j x) (l : x ∈ labels n) : step (zig n) j x ∈ labels n := by
    induction j generalizing x with
    | zero => exact l
    | succ j ih => exact ih _ ((zigPath n).next l)
  let y := step (zig n) (k+1) x
  have xh := mem.mp a
  have yh : 0<y ∧ y≤n := mem.mp (reach (k+1) x a)
  change 0<x ∧ x≤n at xh
  obtain ⟨q,h⟩ := fold n (k+1) x a
  have e : (2:Int)^(k+1) = 2*(n:Int) := by
    unfold n
    rw [Int.natCast_pow,Int.pow_succ,Int.mul_comm]
    rfl
  rw [e] at h
  change y=x
  have close (z : Int) (d : (2*(n:Int)-1) ∣ z) (l : z.natAbs < (2*(n:Int)-1).natAbs) :
      z=0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d l
  rcases h with h|h
  · have d : 2*(n:Int)-1 ∣ (y:Int)-x := by
      refine ⟨q-((n:Int)-x),?_⟩
      unfold y;grind
    have := close _ d (by omega)
    omega
  have d : 2*(n:Int)-1 ∣ (n:Int)-x+((n:Int)-y) := by
    refine ⟨q-((n:Int)-x),?_⟩
    unfold y;grind
  have := close _ d (by omega)
  omega
#print axioms matching
end Four
