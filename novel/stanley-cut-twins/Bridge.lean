import Swap
import Release

namespace CutTwins.Release
open Tree Graph Graph.Painted

/-- v counts vertices plus one. d is the first potentially unequal grade. -/
structure Pair (v d : Nat) where
  a : Tree
  b : Tree
  sa : size a + 1 = v
  sb : size b + 1 = v
  apart : ¬ iso a b
  agree : ∀ m w, Near d (score m w a) (score m w b)

variable {v d : Nat}

def base (n : Nat) : Pair (8*4^n) (depth n) :=
  ⟨_,_,(twinsSize n).1,(twinsSize n).2,twinsApart n,fun _ _ => sharpNear n⟩

def Pair.swap (p : Pair v d) (hd : 0 < d) : Pair (2*v+2) (d+1) := by
  have l := p.sa
  have r := p.sb
  refine ⟨fork p.a (fork p.b leaf),fork p.b (fork p.a leaf),?_,?_,?_,?_⟩
  · simp only [size]; omega
  · simp only [size]; omega
  · rw [iso]
    rintro (⟨e,_⟩ | ⟨e,_⟩)
    · exact p.apart e
    · have := isoSize e
      simp only [size] at this
      omega
  · intro m w
    simp only [score]
    exact swapNear hd (p.agree m w) _

def Pair.square (p : Pair v d) (hd : 0 < d) : Pair (4*v) (2*d+1) := by
  have l := p.sa
  have r := p.sb
  refine ⟨fork (fork p.a p.a) (fork p.b p.b),fork (fork p.a p.b) (fork p.a p.b),?_,?_,?_,?_⟩
  · simp only [size]; omega
  · simp only [size]; omega
  · simp [iso,p.apart]
  · intro m w
    simp only [score]
    exact liftSharp hd (p.agree m w)

theorem Pair.realize (p : Pair v d) (m bound : Nat) (hm : m < d) (hb : v-1 < bound) :
    WitnessBelow (v-1) m bound := by
  obtain ⟨ca,aa,da⟩ := ordinary_subcubic_tree p.a
  obtain ⟨cb,ab,db⟩ := ordinary_subcubic_tree p.b
  have l := p.sa
  have r := p.sb
  refine ⟨p.a,p.b,by omega,by omega,ca,cb,aa,ab,da,db,?_,?_,hb⟩
  · rintro ⟨e⟩
    exact p.apart e.to_tree_iso
  · intro k hk parts
    exact partitionCoeff_of_near (by omega : size p.a = size p.b) p.agree k (by omega) parts

def bridge : Pair 1032 17 := ((base 2).swap (by decide)).square (by decide)

theorem fifteen : Counterexample 1031 15 := bridge.realize 15 (predicted 15) (by decide) (by decide)
theorem sixteen : Counterexample 1031 16 := bridge.realize 16 (predicted 16) (by decide) (by decide)

theorem from_thirteen (m : Nat) (hm : 13 ≤ m) : ∃ v, Counterexample v m := by
  by_cases h : 17 ≤ m
  · obtain ⟨v,_,e⟩ := eventual m h
    exact ⟨v,e⟩
  have : m = 13 ∨ m = 14 ∨ m = 15 ∨ m = 16 := by omega
  rcases this with rfl|rfl|rfl|rfl
  · exact ⟨_,thirteen⟩
  · exact ⟨_,fourteen⟩
  · exact ⟨_,fifteen⟩
  · exact ⟨_,sixteen⟩


/-- Iterate the determinant from any seed. -/
def Pair.iterate (p : Pair v d) (hd : 0 < d) (n : Nat) :
    Pair (v * 4^n) ((d+1)*2^n-1) := by
  induction n with
  | zero => simpa using p
  | succ n ih =>
    have h : 2 ≤ (d+1)*2^n :=
      Nat.le_trans (by omega : 2 ≤ d+1) (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
    rw [Nat.pow_succ 4, Nat.pow_succ 2, ← Nat.mul_assoc, ← Nat.mul_assoc,
      Nat.mul_comm _ 4, show (d+1)*2^n*2-1 = 2*((d+1)*2^n-1)+1 by omega]
    exact ih.square (by omega)

/-- Mix three sequences, with respective cut thresholds 4s, 5s and 6s.
The next dyadic interval starts at 8s. -/
theorem mixed (m : Nat) (hm : 2 ≤ m) :
    ∃ v, WitnessBelow v m (33*((m+1)*(m+1))/8) := by
  by_cases small : m < 3
  · refine ⟨_,(base 1).realize m _ ?_ ?_⟩
    · change m < 3
      omega
    · have : m = 2 := by omega
      subst m
      decide
  have br (i : Nat) (hi : 4 ≤ i) : ∃ n : Nat, 4*2^n ≤ i ∧ i < 8*2^n := by
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases e : i < 4
      · exact ⟨0,by simp; omega,by simp; omega⟩
      obtain ⟨n,l,u⟩ := ih (by omega)
      by_cases a : i+1 < 8*2^n
      · exact ⟨n,by omega,a⟩
      · refine ⟨n+1,?_,?_⟩ <;> rw [Nat.pow_succ] <;> omega
  obtain ⟨n,lo,hi⟩ := br (m+1) (by omega)
  have sq (a : Nat) (h : a*2^n ≤ m+1) : a*a*4^n ≤ (m+1)*(m+1) := by
    rw [show 4^n = 2^n*2^n from Nat.mul_pow 2 2 n, Nat.mul_mul_mul_comm]
    exact Nat.mul_le_mul h h
  have pos : 0 < 4^n := Nat.pow_pos (by decide)
  by_cases h : m+1 < 5*2^n
  · have := sq 4 lo
    let p : Pair 66 4 := (base 1).swap (by decide)
    exact ⟨_,(p.iterate (by decide) n).realize m _ (by omega) (by omega)⟩
  by_cases j : m+1 < 6*2^n
  · have := sq 5 (by omega)
    let p : Pair 72 5 := ((base 0).swap (by decide)).square (by decide)
    exact ⟨_,(p.iterate (by decide) n).realize m _ (by omega) (by omega)⟩
  · have := sq 6 (by omega)
    let p : Pair 128 7 := base 2
    exact ⟨_,(p.iterate (by decide) n).realize m _ (by omega) (by omega)⟩

#print axioms mixed
#print axioms fifteen
#print axioms sixteen
#print axioms from_thirteen
end CutTwins.Release