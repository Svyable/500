import Std

namespace LegendreSymbol
open Lean.Grind
variable {K : Type} [Field K]

/-- Sparse pairs of exponent and coefficient, with exponents cast into K. -/
abbrev Poly (K : Type) := List (K × K)

def mass : Poly K → K
  | [] => 0
  | (_, c) :: p => c + mass p

def moment (s : K) : Poly K → K
  | [] => 0
  | (k, c) :: p => c / (s + k) + moment s p

def regular (s : K) (p : Poly K) : Prop := ∀ a ∈ p, s + a.1 ≠ 0

/-- Apply x d/dx + b to the polynomial. -/
def euler (b : K) (p : Poly K) : Poly K :=
  p.map fun (k,c) => (k, (k + b) * c)

theorem euler_moment (s b : K) (p : Poly K) (h : regular s p) :
    moment s (euler b p) = mass p + (b - s) * moment s p := by
  induction p with
  | nil => simp only [euler, List.map_nil, moment, mass]; grind
  | cons a p ih =>
    obtain ⟨k,c⟩ := a
    have hn : s + k ≠ 0 := h (k,c) (by simp)
    have ht := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    change (k + b) * c / (s + k) + moment s (euler b p) =
      c + mass p + (b - s) * (c / (s + k) + moment s p)
    rw [ht, Field.div_eq_mul_inv, Field.div_eq_mul_inv]
    have hi := Field.mul_inv_cancel hn
    grind

def symbol (s : K) (p : Poly K) : K := s * moment s p

/-- The new leading term is annihilated by x d/dx - d. -/
theorem raise_degree (s d c : K) (p q : Poly K)
    (hp : regular s p) (hq : regular s ((d,c) :: q))
    (hm : mass ((d,c) :: q) = mass p)
    (he : euler (-d) q = euler (d - 1) p) :
    (s + d) * symbol s ((d,c) :: q) = (s + 1 - d) * symbol s p := by
  have h := euler_moment s (-d) ((d,c) :: q) hq
  change (d + -d) * c / (s + d) + moment s (euler (-d) q) = _ at h
  rw [he, euler_moment s (d - 1) p hp, hm, Field.div_eq_mul_inv] at h
  unfold symbol
  grind

/-- A parity chain starting from 1 or x. Regularity excludes poles at both
evaluation points. The two step premises are normalization at one and the
coefficient recurrence for consecutive degrees of the same parity. -/
inductive Chain (s : K) : Poly K → Prop where
  | base (k : K) (hk : k = 0 ∨ k = 1)
      (h : regular s [(k,1)]) (hr : regular (-1-s) [(k,1)]) : Chain s [(k,1)]
  | step (d c : K) (p q : Poly K) (prev : Chain s p)
      (h : regular s ((d,c) :: q)) (hr : regular (-1-s) ((d,c) :: q))
      (hm : mass ((d,c) :: q) = mass p)
      (he : euler (-d) q = euler (d - 1) p) : Chain s ((d,c) :: q)

theorem reciprocal (s : K) (p : Poly K) (h : Chain s p) :
    symbol s p * symbol (-1-s) p = 1 := by
  induction h with
  | base k hk h hr =>
    have a : s + k ≠ 0 := h (k,1) (by simp)
    have b : -1-s + k ≠ 0 := hr (k,1) (by simp)
    have ai := Field.mul_inv_cancel a
    have bi := Field.mul_inv_cancel b
    simp only [symbol, moment, Field.div_eq_mul_inv]
    rcases hk with rfl | rfl <;> grind
  | step d c p q prev h hr hm he ih =>
    have reg : regular s p ∧ regular (-1-s) p := by
      cases prev <;> constructor <;> assumption
    have a := raise_degree s d c p q reg.1 h hm he
    have b := raise_degree (-1-s) d c p q reg.2 hr hm he
    have u : s + d ≠ 0 := h (d,c) (by simp)
    have v : -1-s + d ≠ 0 := hr (d,c) (by simp)
    have ui := Field.mul_inv_cancel u
    have vi := Field.mul_inv_cancel v
    grind

def correction (s : K) : Poly K → K
  | [] => 0
  | (k,c) :: p => k * c / (s + k) + correction s p

theorem signed_inverse (s : K) (p : Poly K) (h : Chain s p) :
    (1 - correction s p) * (1 - correction (-1-s) p) = 1 := by
  have aux (t : K) (q : Poly K) (hr : regular t q) :
      correction t q = moment t (euler 0 q) := by
    induction q with
    | nil => rfl
    | cons a q ih =>
      obtain ⟨k,c⟩ := a
      have ht := ih (fun a ha => hr a (List.mem_cons_of_mem _ ha))
      change k * c / (t + k) + correction t q =
        (k + 0) * c / (t + k) + moment t (euler 0 q)
      grind
  have norm : mass p = 1 := by
    induction h with
    | base => simp only [mass]; grind
    | step => grind
  have reg : regular s p ∧ regular (-1-s) p := by
    cases h <;> constructor <;> assumption
  rw [aux s p reg.1, aux _ p reg.2, euler_moment _ _ _ reg.1,
    euler_moment _ _ _ reg.2, norm]
  have inv := reciprocal s p h
  unfold symbol at inv
  grind

#print axioms signed_inverse
#print axioms euler_moment
#print axioms raise_degree
#print axioms reciprocal
end LegendreSymbol
