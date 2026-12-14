import StrongFlow
import Switch
import Intercalate

namespace PrimeRota.Two
open Latin Finset Equiv Matrix ThreeMarks Trade
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The unconditional signed intercalate law in every even order. -/
theorem intercalate {a b i j : I} (he : Even (Fintype.card I)) (ab : a ≠ b) (ij : i ≠ j) :
    IntercalateLaw a b i j := by
  intro x y z xy xz yz
  let m : Box I := ⟨a,b,i,j,x,y,z,ab,ij,xy,xz,yz⟩
  have e := m.cancellation
  rw [← m.flip_columns he,← two_mul] at e
  have one : markedMass a b i j x y x = mass m.one := by
    unfold markedMass
    congr 1
    funext L
    change (corner a b i j x y L ∧ L.row b j = x) =
      (L.row a i = x ∧ L.row a j = y ∧ L.row b i = y ∧ L.row b j = x)
    unfold corner
    apply propext
    grind
  have two : markedMass a b i j x y z = mass m.two := by
    unfold markedMass
    congr 1
    funext L
    change (corner a b i j x y L ∧ L.row b j = z) =
      (L.row a i = x ∧ L.row a j = y ∧ L.row b i = y ∧ L.row b j = z)
    unfold corner
    apply propext
    grind
  rwa [one,two]

theorem integer_swap {a b i j : I} (he : Even (Fintype.card I)) (ab : a ≠ b) (ij : i ≠ j) :
    (Fintype.card I : ℤ) * W a b i j j i = 2 * M a b i j :=
  swap_balance he ab ij (intercalate he ab ij)

variable {p : ℕ} [hp : Fact p.Prime]
local notation "D" => Option (ZMod p)
variable {K : Type*} [Field K] [CharP K p]

theorem unrestricted_scores (h : 2 < p) {a b : D} (ab : a ≠ b)
    (B : Matrix D D K) (hb : B.det ≠ 0) :
    p*(p-1) ≤ (univ.filter (fun r : Perm D => placed (couple a b 1 B r) ≠ 0)).card := by
  refine flow_scores h ab ?_ hb (mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hb))
  have v := congrArg (fun z : ℤ => (z:K)) (integer_swap (even_size h) ab ab)
  simpa [ZMod.card] using v

/-- The adversary sees both bases before choosing its entire veto list. -/
theorem unrestricted_veto (h : 2 < p) {a b : D} (ab : a ≠ b)
    (A B : Matrix D D K) (ha : A.det ≠ 0) (hb : B.det ≠ 0)
    (ban : Finset (Perm D)) (small : ban.card < p*(p-1)) :
    ∃ r : Perm D, r ∉ ban ∧ Wins (p-1) {a,b}
        (Function.update (Function.update (fun _ => 1) a A) b B)
        (Function.update (fun _ => 1) b r) := by
  refine flow_veto h ab A B ha hb ?_ ban small
  have v := congrArg (fun z : ℤ => (z:K)) (integer_swap (even_size h) ab ab)
  simpa [ZMod.card] using v

/-- Number of winning permutations of the second row at the time the
first two bases have been seen. No later basis is fixed. -/
theorem unrestricted_winners (h : 2 < p) {a b : D} (ab : a ≠ b)
    (A B : Matrix D D K) (ha : A.det ≠ 0) (hb : B.det ≠ 0) :
    p*(p-1) ≤ (univ.filter (fun r : Perm D => Wins (p-1) {a,b}
        (Function.update (Function.update (fun _ => 1) a A) b B)
        (Function.update (fun _ => 1) b r))).card := by
  by_contra! small
  obtain ⟨r,miss,win⟩ := unrestricted_veto h ab A B ha hb _ small
  exact miss (mem_filter.mpr ⟨mem_univ _,win⟩)

end PrimeRota.Two
#print axioms PrimeRota.Trade.pathCut
#print axioms PrimeRota.Trade.Box.picked
#print axioms PrimeRota.Trade.Box.flux
#print axioms PrimeRota.Trade.Box.table
#print axioms PrimeRota.Trade.Box.switched_score
#print axioms PrimeRota.Trade.Box.restore
#print axioms PrimeRota.Trade.Box.cancellation
#print axioms PrimeRota.Two.intercalate
#print axioms PrimeRota.Two.integer_swap
#print axioms PrimeRota.Two.unrestricted_scores
#print axioms PrimeRota.Two.unrestricted_veto
#print axioms PrimeRota.Flow.divergence
#print axioms PrimeRota.Two.pair_weight
#print axioms PrimeRota.Two.flow_scores
#print axioms PrimeRota.Two.flow_veto
#print axioms PrimeRota.Two.unrestricted_winners
