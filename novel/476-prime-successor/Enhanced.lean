import TwoImages
import MarkedBound

/-! Stronger second round followed by the full sequence of adaptive guarantees. -/
namespace Branching
open ThreeMarks Finset Equiv Matrix Function PrimeRota PrimeRota.Two
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime]
local notation "D" => Option (ZMod p)
variable {K : Type*} [Field K] [CharP K p]

def improved (m : ℕ) := (2*m^2 + m - 1) * (m-1).factorial ^ 2

/-- A uniform lower bound on the actual support of the normalized signed score. -/
theorem scores {m : ℕ} (hm : 3 ≤ m) (shape : p+1 = 2*m)
    {a b : D} (ab : a ≠ b) (B : Matrix D D K) (nb : B.det ≠ 0) :
    improved m ≤ (scored a b B).card := by
  have odd : 2 < p := by omega
  have size : Fintype.card D = 2*m := by simp [ZMod.card,shape]
  have cast : ((2*m:ℕ) : K) = 1 := by rw [← shape,Nat.cast_add,CharP.cast_eq_zero K p,zero_add,Nat.cast_one]
  have e := transitions nb
  exact marked_bound hm size (odd_ne K odd) cast (fun x i => B x i * B⁻¹ i x) e.1 e.2
    (scored a b B) (cover odd ab nb (mul_nonsing_inv B (isUnit_iff_ne_zero.mpr nb)))
    (triples ab B)

/-- For p≥5, protect the second round against any set of fewer than
(2m²+m−1)((m−1)!)² forbidden permutations. The order of the first row
is arbitrary, and all future rounds retain the adaptive guarantees. -/
theorem enhanced_second {m : ℕ} (hm : 3 ≤ m) (shape : p+1 = 2*m)
    {a b : D} (ab : a ≠ b) (A B : Matrix D D K) (ha : A.det ≠ 0)
    (hb : B.det ≠ 0) (ρ : Perm D) (ban : Finset (Perm D)) (small : ban.card < improved m) :
    ∃ r ∉ ban, Resilient (p-1) {b,a} (update (update (fun _ => 1) a A) b B)
      (update (update (fun _ => 1) a ρ) b r) :=
  upgrade ab A B ha hb ρ ban (improved m) small (scores hm shape ab)

/-- The existing quadratic count gives six in dimension four.
All later rounds still allow the adaptive guarantees. -/
theorem enhanced_four (h : p = 3) {a b : D} (ab : a ≠ b) (A B : Matrix D D K)
    (ha : A.det ≠ 0) (hb : B.det ≠ 0) (ρ : Perm D)
    (ban : Finset (Perm D)) (small : ban.card < 6) :
    ∃ r ∉ ban, Resilient (p-1) {b,a} (update (update (fun _ => 1) a A) b B)
      (update (update (fun _ => 1) a ρ) b r) := by
  refine upgrade ab A B ha hb ρ ban 6 small ?_
  intro T nt
  have odd : 2 < p := by omega
  have eq : (W a b a b b a : K) = 2 * (M a b a b : K) := by
    have v := congrArg (fun z : ℤ => (z:K)) (swap_integer (even_size odd) ab ab)
    simpa [ZMod.card] using v
  have n : p * ((p+1)/2) = 6 := by rw [h]
  rw [← n]
  exact quadratic_scores odd ab eq nt (mul_nonsing_inv T (isUnit_iff_ne_zero.mpr nt))

end Branching
#print axioms Branching.scores
#print axioms Branching.enhanced_second
#print axioms Branching.enhanced_four
