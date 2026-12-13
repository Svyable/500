import Init
set_option autoImplicit false
namespace Distinction

-- 6. A one-dimensional discrete Gauss law. The signed source is independent
-- data here. Nothing identifies it with information by definition.
def total (s : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => total s n + s n

def solves (s F : Nat → Int) (n : Nat) :=
  ∀ i, i < n → F (i+1) - F i = s i

theorem integrate_flux (s F : Nat → Int) (n : Nat) (h : solves s F n) :
    F n = F 0 + total s n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have a := ih (fun i hi => h i (by omega))
    have b := h n (by omega)
    rw [total]
    omega

theorem source_iff (s : Nat → Int) (n : Nat) :
    (∃ F, solves s F n ∧ F n = F 0) ↔ total s n = 0 := by
  constructor
  · rintro ⟨F,h,e⟩
    have a := integrate_flux s F n h
    omega
  · intro h
    refine ⟨total s, ?_, h⟩
    intro i _
    rw [total]
    omega

theorem gauge_freedom (s F : Nat → Int) (n : Nat) (h : solves s F n) (c : Int) :
    solves s (fun i => F i + c) n := by
  intro i hi
  have e := h i hi
  dsimp only
  omega

theorem boundary_unique (s F G : Nat → Int) (n : Nat)
    (hf : solves s F n) (hg : solves s G n) (e : F 0 = G 0) :
    ∀ i, i ≤ n → F i = G i := by
  intro i hi
  rw [integrate_flux s F i (fun j hj => hf j (by omega)),
      integrate_flux s G i (fun j hj => hg j (by omega)), e]

-- 9. Accounting model. Local entropy S, exported entropy store E,
-- production p. An external store is part of the state, not a free reset.
def balances (S E p : Nat → Int) :=
  ∀ i, S (i+1) + E (i+1) = S i + E i + p i

theorem reset_cost (S E p : Nat → Int) (h : balances S E p) (n : Nat)
    (cycle : S n = S 0) : E n - E 0 = total p n := by
  have a := integrate_flux p (fun i => S i + E i) n (by
    intro i _
    have e := h i
    dsimp only
    omega)
  omega

theorem closed_reset (S E p : Nat → Int) (h : balances S E p) (n : Nat)
    (cycle : S n = S 0) (positive : 0 < total p n) : E 0 < E n := by
  have e := reset_cost S E p h n cycle
  omega

theorem reservoir_bound (S E p : Nat → Int) (h : balances S E p)
    (cap : Int) (bounded : ∀ k, E k ≤ cap) (unit : ∀ k, 1 ≤ p k) (n : Nat)
    (cycle : S n = S 0) : (n : Int) ≤ cap - E 0 := by
  have lower : ∀ k : Nat, (k : Int) ≤ total p k := by
    intro k
    induction k with
    | zero => simp [total]
    | succ k ih =>
      rw [total]
      have a := unit k
      omega
  have a := lower n
  have b := bounded n
  have c := reset_cost S E p h n cycle
  omega

theorem reset_realizable (S p : Nat → Int) :
    ∃ E, balances S E p ∧ E 0 = 0 := by
  refine ⟨fun n => S 0 + total p n - S n, ?_, ?_⟩
  · intro i
    dsimp only
    rw [total]
    omega
  · simp [total]
end Distinction
