/-! Atlas 482. Canonical positive continued fractions, encoded by their
continuants. Classical folding is separated from the bound on the seam. -/
namespace Atlas.Folding

structure Mat where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

def mul (x y : Mat) : Mat :=
  ⟨x.a*y.a+x.b*y.c, x.a*y.b+x.b*y.d, x.c*y.a+x.d*y.c, x.c*y.b+x.d*y.d⟩
def tr (x : Mat) : Mat := ⟨x.a,x.c,x.b,x.d⟩
def digit (a : Nat) : Mat := ⟨a,1,1,0⟩
def mat : List Nat → Mat
  | [] => ⟨1,0,0,1⟩
  | x::xs => mul (digit x) (mat xs)

theorem assoc (x y z : Mat) : mul (mul x y) z = mul x (mul y z) := by
  simp only [mul, Mat.mk.injEq]
  grind

theorem append (u v : List Nat) : mat (u ++ v) = mul (mat u) (mat v) := by
  induction u with
  | nil => simp [mat,mul]
  | cons a l ih => simp only [List.cons_append,mat,ih,assoc]

theorem rev (l : List Nat) : mat l.reverse = tr (mat l) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.reverse_cons,append,ih]
    simp [mat,mul,digit,tr,Nat.mul_comm,Nat.add_comm]

/-- The top-left continuant is the denominator of [0; digits]. -/
def denom (l : List Nat) := (mat l).a
def seam (z d : Nat) : List Nat :=
  if z = 1 then [d+1,d-1] else [d,z-1,1,d-1]

theorem fold_eq (u : List Nat) (d z : Nat) (hd : 2 ≤ d) (hz : 1 ≤ z) :
    denom (u ++ seam z d ++ u.reverse) = z * denom (u ++ [d]) ^ 2 := by
  unfold denom
  rw [append,append,rev,append]
  obtain ⟨t,rfl⟩ : ∃ t, d = t+2 := ⟨d-2, by omega⟩
  by_cases h : z = 1
  · subst z
    simp [seam,mat,mul,digit,tr,Nat.pow_two]
    grind
  · obtain ⟨s,rfl⟩ : ∃ s, z = s+2 := ⟨z-2, by omega⟩
    simp [seam,mat,mul,digit,tr,Nat.pow_two]
    grind

def Bounded (k : Nat) (w : List Nat) := ∀ d ∈ w, 1 ≤ d ∧ d ≤ k

/-- An extendible witness with first and last partial quotient in [2,k-1]. -/
def Seed (k q : Nat) := ∃ a u d, 2 ≤ a ∧ a < k ∧ Bounded k u ∧
    2 ≤ d ∧ d < k ∧ denom (a :: (u ++ [d])) = q

theorem fold_seed {k q z : Nat} (seed : Seed k q) (hz : 1 ≤ z) (cap : z ≤ k+1) :
    Seed k (z*q^2) := by
  obtain ⟨a,u,d,ha,ak,hu,hd,dk,e⟩ := seed
  refine ⟨a,u ++ seam z d ++ u.reverse,a,ha,ak,?_,ha,ak,?_⟩
  · intro t ht
    simp only [List.mem_append,List.mem_reverse] at ht
    rcases ht with (h|h)|h
    · exact hu t h
    · unfold seam at h
      split at h <;> simp at h <;> omega
    · exact hu t h
  · have eq := fold_eq (a::u) d z hd hz
    rw [← e]
    simpa only [List.cons_append,List.reverse_cons,List.append_assoc] using eq

theorem tower {k q : Nat} (h : Seed k q) (j : Nat) : Seed k (q^(2^j)) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [Nat.pow_succ,Nat.pow_mul]
    simpa only [Nat.one_mul] using fold_seed ih (z:=1) (by decide) (by omega)

theorem eleven (j : Nat) : Seed 5 (11^(2^j)) := by
  apply tower
  exact ⟨2,[1],3,by decide,by decide,by simp [Bounded],by decide,by decide,by decide⟩

theorem all_powers {k p : Nat} (hp : 1 ≤ p) (cap : p ≤ k+1) (seed : Seed k p)
    (n : Nat) (hn : 0 < n) : Seed k (p^n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n=1
    · subst n; simpa using seed
    have half := ih (n/2) (by omega) (by omega)
    have step := fold_seed half (z:=p^(n%2)) (by
      have cases' : n%2 = 0 ∨ n%2 = 1 := by omega
      rcases cases' with e|e <;> simp [e,hp]) (by
      have cases' : n%2 = 0 ∨ n%2 = 1 := by omega
      rcases cases' with e|e <;> simp [e,cap])
    rw [← Nat.pow_mul, ← Nat.pow_add, show n%2+n/2*2=n by omega] at step
    exact step

theorem seven (n : Nat) (hn : 0 < n) : Seed 6 (7^n) := by
  apply all_powers (by decide) (by decide) _ n hn
  exact ⟨3,[],2,by decide,by decide,by simp [Bounded],by decide,by decide,by decide⟩

#print axioms all_powers
#print axioms seven

/-- The ordinary odd fold creates a forbidden digit independently of the seed. -/
theorem odd_barrier (p d : Nat) (hp : 7 ≤ p) : ¬ Bounded 5 (seam p d) := by
  intro h
  have hn : p ≠ 1 := by omega
  have := h (p-1) (by simp [seam,hn])
  omega

#print axioms fold_eq
#print axioms fold_seed
#print axioms tower
#print axioms eleven
#print axioms odd_barrier
end Atlas.Folding
