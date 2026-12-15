import Switch
import Intercalate

namespace PrimeRota.Two
open Equiv Matrix Latin ThreeMarks
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I]

theorem intercalate (he : Even (Fintype.card I)) {a b i j : I} (ab : a ≠ b) (ij : i ≠ j) :
    IntercalateLaw a b i j := by
  intro x y z xy xz yz
  let f : Switch.Frame I := ⟨a,b,i,j,x,y,z,ab,ij,xy,xz,yz⟩
  have eq (t : I) : markedMass a b i j x y t = mass (fun L => f.tile L x y y t) := by
    unfold markedMass
    congr 1
    funext L
    apply propext
    simp only [corner,Switch.Frame.tile,f]
    grind
  rw [eq,eq]
  exact f.twice he

theorem swap_integer (he : Even (Fintype.card I)) {a b i j : I} (ab : a ≠ b) (ij : i ≠ j) :
    (Fintype.card I : ℤ) * W a b i j j i = 2 * M a b i j :=
  swap_balance he ab ij (intercalate he ab ij)

variable {p : ℕ} [hp : Fact p.Prime]
local notation "D" => Option (ZMod p)
variable {K : Type*} [Field K] [CharP K p]

/-- The online quadratic veto theorem for every odd prime, with arbitrary
first two bases and arbitrary subsequent adaptive play. -/
theorem all_quadratic_veto (h : 2 < p) {a b : D} (ab : a ≠ b)
    (A B : Matrix D D K) (ha : A.det ≠ 0) (hb : B.det ≠ 0)
    (ban : Finset (Perm D)) (small : ban.card < p*((p+1)/2)) :
    ∃ r : Perm D, r ∉ ban ∧ Wins (p-1) {a,b}
        (Function.update (Function.update (fun _ => 1) a A) b B)
        (Function.update (fun _ => 1) b r) :=
  veto_of_intercalate h ab (intercalate (even_size h) ab ab) A B ha hb ban small

/-- Count the winning second permutations themselves, before later bases are supplied. -/
theorem quadratic_winners (h : 2 < p) {a b : D} (ab : a ≠ b)
    (A B : Matrix D D K) (ha : A.det ≠ 0) (hb : B.det ≠ 0) :
    p*((p+1)/2) ≤ (Finset.univ.filter (fun r : Perm D => Wins (p-1) {a,b}
        (Function.update (Function.update (fun _ => 1) a A) b B)
        (Function.update (fun _ => 1) b r))).card := by
  by_contra! small
  obtain ⟨r,miss,win⟩ := all_quadratic_veto h ab A B ha hb _ small
  exact miss (Finset.mem_filter.mpr ⟨Finset.mem_univ _,win⟩)

end PrimeRota.Two
#print axioms PrimeRota.Two.intercalate
#print axioms PrimeRota.Two.swap_integer
#print axioms PrimeRota.Two.all_quadratic_veto
#print axioms PrimeRota.Two.quadratic_winners
