module
public import Packing

@[expose] public section

namespace Erdos600
variable {V : Type} {G : V → V → Prop} {r : Nat}

/-- The new vertex none has exactly the old neighbors of v. -/
def Clone (G : V → V → Prop) (v : V) (x y : Option V) :=
  G (x.getD v) (y.getD v)

theorem clone_books (v : V) (irr : ∀ x, ¬ G x x) (sym : ∀ {x y}, G x y → G y x)
    (old : ∀ x y, G x y → Book G (r-1) x y) (hr : 2 ≤ r) :
    (∀ x, ¬ Clone G v x x) ∧ (∀ x y, Clone G v x y → Clone G v y x) ∧
    ∀ x y, Clone G v x y → Book (Clone G v) r x y := by
  refine ⟨fun x => irr _, fun _ _ h => sym h, ?_⟩
  intro x y h
  obtain ⟨⟨z,hz⟩,L,hl,hp⟩ := old (x.getD v) (y.getD v) h
  refine ⟨⟨some z,hz⟩,none :: L.map some,by simp; omega,?_⟩
  rintro (_ | w) hw
  · simp
  exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨w,hp w hw,rfl⟩)

/-- Arithmetic behind the normalized density telescope. -/
private theorem step {n A f g : Nat} (hn : 0 < n)
    (h : n*(n+1) + n*A ≤ f) (recurrence : (n+2)*f ≤ n*(g+A)) :
    (n+1)*(n+2) + (n+1)*A ≤ g := by
  have h' := Nat.le_trans (Nat.mul_le_mul_left (n+2) h) recurrence
  rw [Nat.mul_add, Nat.mul_left_comm (n+2) n (n+1),
      Nat.mul_comm (n+2) (n+1), Nat.mul_left_comm (n+2) n A,
      ← Nat.mul_add] at h'
  have u := Nat.le_of_mul_le_mul_left h' hn
  rw [show n+2 = n+1+1 by rfl, Nat.add_mul (n+1) 1 A, Nat.one_mul] at u
  change (n+1)*(n+1+1) + (n+1)*A ≤ g
  omega

/-- If the next extremal level stays within C, a single strict crossing
F(N) > CN propagates a positive quadratic density through the whole window. -/
theorem window {F H : Nat → Nat} {N M C : Nat} (hn : 0 < N) (hm : N ≤ M)
    (clone : ∀ n, N ≤ n → n < M → (n+2)*F n ≤ n*H (n+1))
    (small : ∀ n, N < n → n ≤ M → H n ≤ F n + C)
    (start : N*C < F N) :
    M*(M+1) + M*((N*(N+1))*C) ≤ (N*(N+1))*F M := by
  let D := N*(N+1)
  induction hm with
  | refl =>
    have u := Nat.mul_le_mul_left D (show 1+N*C ≤ F N by omega)
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm D N C] at u
    exact u
  | @step n hn' ih =>
    change N ≤ n at hn'
    have prev := ih (fun j hj jl => clone j hj (by omega))
      (fun j hj jl => small j hj (by omega))
    apply step (by omega) prev
    have u := Nat.mul_le_mul_left D
      (Nat.le_trans (clone n hn' (by omega)) (Nat.mul_le_mul_left n (small (n+1) (by omega) (by omega))))
    rw [Nat.mul_left_comm D (n+2), Nat.mul_left_comm D n, Nat.mul_add D] at u
    exact u

/-- The count-sequence implication. The two growth inputs are separate
from the graph construction so their status is explicit. -/
theorem unbounded_gaps {F H : Nat → Nat}
    (clone : ∀ n, 0 < n → (n+2)*F n ≤ n*H (n+1))
    (sparse : ∀ D N : Nat, ∃ M ≥ N, D*F M < M*(M+1))
    (dense : ∀ C L : Nat, ∃ N > L, N*C < F N) :
    ∀ C L : Nat, ∃ m > L, F m + C < H m := by
  intro C L
  obtain ⟨N,hn,hs⟩ := dense C L
  obtain ⟨M,hm,hu⟩ := sparse (N*(N+1)) N
  apply Classical.byContradiction
  intro h
  have bad := window (F := F) (H := H) (by omega : 0 < N) hm
    (fun n hn' _ => clone n (by omega))
    (fun n hn' _ => Nat.le_of_not_lt fun h' => h ⟨n,by omega,h'⟩) hs
  omega

#print axioms clone_books
#print axioms window
#print axioms unbounded_gaps
end Erdos600
