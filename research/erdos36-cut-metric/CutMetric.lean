/-
Copyright 2026 Sven Hardy Benson
SPDX-License-Identifier: MIT
Cut-metric constraints for Erdős 36 (minimum overlap).
-/
module
public import Mathlib
@[expose] public section

open Finset
namespace Svyable.Erdos36

/-- Cross-colour indicator, written without a probability approximation. -/
def disagree (a b : Bool) : ℕ := if a = b then 0 else 1

def directed (a b : Bool) : ℕ := if a = true ∧ b = false then 1 else 0

theorem disagree_eq_two_directions (a b : Bool) :
    disagree a b = directed a b + directed b a := by
  cases a <;> cases b <;> decide

def fiveCut (a b c d e : Bool) : ℕ :=
  disagree a b + disagree a c + disagree a d + disagree a e +
  disagree b c + disagree b d + disagree b e +
  disagree c d + disagree c e + disagree d e

/-- Exact balanced-cut cap on five marks. Every cut of K5 crosses at most
six of its ten unordered pairs. Equality is attainable. -/
theorem five_cut_bound (a b c d e : Bool) : fiveCut a b c d e ≤ 6 := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem five_cut_sharp : fiveCut true true false false false = 6 := by decide

/-- A windowed lag count, preserving the exact boundary location. -/
def shiftCut (x : ℕ → Bool) (L t d : ℕ) : ℕ :=
  ∑ i ∈ range L, disagree (x (i+t)) (x (i+t+d))

def shiftDirected (x : ℕ → Bool) (L t d : ℕ) : ℕ :=
  ∑ i ∈ range L, directed (x (i+t)) (x (i+t+d))

def shiftReverse (x : ℕ → Bool) (L t d : ℕ) : ℕ :=
  ∑ i ∈ range L, directed (x (i+t+d)) (x (i+t))

/-- On a genuine binary partition a cut-count is exactly the sum of both
directed overlap counts. Neither orientation is silently discarded. -/
theorem shiftCut_eq_two_directions (x : ℕ → Bool) (L t d : ℕ) :
    shiftCut x L t d = shiftDirected x L t d + shiftReverse x L t d := by
  unfold shiftCut shiftDirected shiftReverse
  simp_rw [disagree_eq_two_directions]
  rw [Finset.sum_add_distrib]

/-- A five-mark inequality for every shift and every finite interval.
The shifted summation windows are retained, so there is no hidden
cyclic-boundary premise. This is a necessary realizability constraint
for an overlap profile. -/
theorem five_shift_cut (x : ℕ → Bool) (L s : ℕ) :
    shiftCut x L 0 s + shiftCut x L 0 (s+s) +
    shiftCut x L 0 (s+s+s) + shiftCut x L 0 (s+s+s+s) +
    shiftCut x L s s + shiftCut x L s (s+s) +
    shiftCut x L s (s+s+s) + shiftCut x L (s+s) s +
    shiftCut x L (s+s) (s+s) + shiftCut x L (s+s+s) s ≤ 6*L := by
  calc
    _ = ∑ i ∈ range L, fiveCut (x i) (x (i+s)) (x (i+s+s))
        (x (i+s+s+s)) (x (i+s+s+s+s)) := by
      simp only [shiftCut, fiveCut, Nat.add_zero, Finset.sum_add_distrib, Nat.add_assoc]
    _ ≤ ∑ _i ∈ range L, (6:ℕ) := Finset.sum_le_sum fun i _ =>
      five_cut_bound (x i) (x (i+s)) (x (i+s+s)) (x (i+s+s+s)) (x (i+s+s+s+s))
    _ = _ := by simp [Nat.mul_comm]

/-- A fractional five-point metric passing triangle and perimeter tests.
It is translation-invariant on the cyclic group of order five. -/
def fractionalLag (i j : Fin 5) : ℚ := if i = j then 0 else 5/8

theorem fractional_triangle (i j k : Fin 5) :
    fractionalLag i k ≤ fractionalLag i j + fractionalLag j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [fractionalLag]

theorem fractional_perimeter (i j k : Fin 5) :
    fractionalLag i j + fractionalLag j k + fractionalLag i k ≤ 2 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [fractionalLag]

/-- The correlation matrix of the fake lag metric is positive
semidefinite: it is a positive multiple of the centred simplex Gram
matrix. Explicit square decomposition, no numerical eigenvalue test. -/
theorem fractional_gram_nonneg (x : Fin 5 → ℚ) :
    0 ≤ ∑ i : Fin 5, ∑ j : Fin 5, x i * x j * (1-2*fractionalLag i j) := by
  have he : (∑ i : Fin 5, ∑ j : Fin 5, x i * x j * (1-2*fractionalLag i j)) =
      (1/4:ℚ)*((x 0-x 1)^2+(x 0-x 2)^2+(x 0-x 3)^2+(x 0-x 4)^2+
        (x 1-x 2)^2+(x 1-x 3)^2+(x 1-x 4)^2+
        (x 2-x 3)^2+(x 2-x 4)^2+(x 3-x 4)^2) := by
    norm_num [Fin.sum_univ_succ, fractionalLag]
    ring
  rw [he]
  positivity

/-- But this same metric violates the K5 cut bound: triangle closure and
positive semidefinite correlation alone do not certify realizability. -/
theorem fractional_five_cut_fails :
    6 < fractionalLag 0 1 + fractionalLag 0 2 + fractionalLag 0 3 +
      fractionalLag 0 4 + fractionalLag 1 2 + fractionalLag 1 3 +
      fractionalLag 1 4 + fractionalLag 2 3 + fractionalLag 2 4 +
      fractionalLag 3 4 := by norm_num [fractionalLag]

end Svyable.Erdos36
#print axioms Svyable.Erdos36.disagree_eq_two_directions
#print axioms Svyable.Erdos36.five_cut_bound
#print axioms Svyable.Erdos36.five_cut_sharp
#print axioms Svyable.Erdos36.shiftCut_eq_two_directions
#print axioms Svyable.Erdos36.five_shift_cut
#print axioms Svyable.Erdos36.fractional_triangle
#print axioms Svyable.Erdos36.fractional_perimeter
#print axioms Svyable.Erdos36.fractional_gram_nonneg
#print axioms Svyable.Erdos36.fractional_five_cut_fails


namespace Svyable.Erdos36

/-- The actual integer interval partition corresponding to a finite word.
The one-based coordinates match the Formal Conjectures problem. -/
def colourClass (x : ℕ → Bool) (W : ℕ) (b : Bool) : Finset ℤ :=
  ((range W).filter (fun i => x i = b)).image (fun i : ℕ => (i:ℤ)+1)

/-- This is the overlap definition in Formal Conjectures' 36.lean. -/
def overlap (A B : Finset ℤ) (k : ℤ) : ℕ :=
  ((A.product B).filter (fun p => p.1-p.2=k)).card

/-- Exact bridge: the full windowed directed count is literally the FC
integer-difference overlap. No cyclic completion or boundary assumption. -/
theorem shiftDirected_eq_overlap (x : ℕ → Bool) (W d : ℕ) :
    shiftDirected x (W-d) 0 d =
      overlap (colourClass x W true) (colourClass x W false) (-(d:ℤ)) := by
  classical
  let I := (range (W-d)).filter (fun i => x i = true ∧ x (i+d) = false)
  let f : ℕ → ℤ × ℤ := fun i => ((i:ℤ)+1, ((i+d:ℕ):ℤ)+1)
  have hc : shiftDirected x (W-d) 0 d = I.card := by
    unfold shiftDirected directed I
    simp only [Nat.add_zero]
    rw [← Finset.sum_filter]
    simp
  have hset : ((colourClass x W true).product (colourClass x W false)).filter
      (fun p => p.1-p.2= -(d:ℤ)) = I.image f := by
    ext z
    rcases z with ⟨a,b⟩
    constructor
    · intro hz
      obtain ⟨hab,hd⟩ := Finset.mem_filter.mp hz
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
      obtain ⟨u,hu,he⟩ := Finset.mem_image.mp ha
      obtain ⟨v,hv,he'⟩ := Finset.mem_image.mp hb
      change (u:ℤ)+1 = a at he
      change (v:ℤ)+1 = b at he'
      have hu' := Finset.mem_filter.mp hu
      have hv' := Finset.mem_filter.mp hv
      have hvu : v=u+d := by
        change a-b = -(d:ℤ) at hd
        omega
      have huW : u < W-d := by
        have hvW := Finset.mem_range.mp hv'.1
        omega
      apply Finset.mem_image.mpr
      refine ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr huW,hu'.2,?_⟩,?_⟩
      · rw [←hvu]
        exact hv'.2
      · apply Prod.ext
        · exact he
        · change ((u+d:ℕ):ℤ)+1=b
          omega
    · intro hz
      obtain ⟨u,hu,he⟩ := Finset.mem_image.mp hz
      rw [← he]
      obtain ⟨huW,hcol,hcol'⟩ := Finset.mem_filter.mp hu
      have hw := Finset.mem_range.mp huW
      apply Finset.mem_filter.mpr
      constructor
      · apply Finset.mem_product.mpr
        exact ⟨Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega),hcol⟩,rfl⟩,
          Finset.mem_image.mpr ⟨u+d,Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega),hcol'⟩,rfl⟩⟩
      · dsimp [f]
        push_cast
        ring
  have hi : Set.InjOn f I := by
    intro a _ b _ he
    have h := congrArg Prod.fst he
    dsimp [f] at h
    omega
  rw [hc,overlap,hset,Finset.card_image_of_injOn hi]

end Svyable.Erdos36
#print axioms Svyable.Erdos36.shiftDirected_eq_overlap


namespace Svyable.Erdos36

/-- Expected disagreement of two independent Bernoulli labels. This is
the sum of the two directional products in the continuum overlap
formulation. -/
def fractionalDisagree (a b : ℝ) : ℝ := a*(1-b)+b*(1-a)

def fractionalFive (a b c d e : ℝ) : ℝ :=
  fractionalDisagree a b + fractionalDisagree a c + fractionalDisagree a d +
  fractionalDisagree a e + fractionalDisagree b c + fractionalDisagree b d +
  fractionalDisagree b e + fractionalDisagree c d + fractionalDisagree c e +
  fractionalDisagree d e

theorem interpolate_cap {x u v M : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hu : u ≤ M) (hv : v ≤ M) : (1-x)*u+x*v ≤ M := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr hu),
    mul_nonneg hx (sub_nonneg.mpr hv)]

/-- The five-cut plane is valid on the WHOLE probability box, not merely
at Boolean points. Coordinatewise affinity transfers the 32 exact
corner controls to every real point of [0,1]^5. -/
theorem fractional_five_bound {a b c d e : ℝ}
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hc : 0 ≤ c ∧ c ≤ 1) (hd : 0 ≤ d ∧ d ≤ 1)
    (he : 0 ≤ e ∧ e ≤ 1) : fractionalFive a b c d e ≤ 6 := by
  have splitA {a b c d e : ℝ} (h : 0 ≤ a ∧ a ≤ 1)
      (h0 : fractionalFive 0 b c d e ≤ 6)
      (h1 : fractionalFive 1 b c d e ≤ 6) : fractionalFive a b c d e ≤ 6 := by
    rw [show fractionalFive a b c d e = (1-a)*fractionalFive 0 b c d e +
      a*fractionalFive 1 b c d e by unfold fractionalFive fractionalDisagree; ring]
    exact interpolate_cap h.1 h.2 h0 h1
  have splitB {a b c d e : ℝ} (h : 0 ≤ b ∧ b ≤ 1)
      (h0 : fractionalFive a 0 c d e ≤ 6)
      (h1 : fractionalFive a 1 c d e ≤ 6) : fractionalFive a b c d e ≤ 6 := by
    rw [show fractionalFive a b c d e = (1-b)*fractionalFive a 0 c d e +
      b*fractionalFive a 1 c d e by unfold fractionalFive fractionalDisagree; ring]
    exact interpolate_cap h.1 h.2 h0 h1
  have splitC {a b c d e : ℝ} (h : 0 ≤ c ∧ c ≤ 1)
      (h0 : fractionalFive a b 0 d e ≤ 6)
      (h1 : fractionalFive a b 1 d e ≤ 6) : fractionalFive a b c d e ≤ 6 := by
    rw [show fractionalFive a b c d e = (1-c)*fractionalFive a b 0 d e +
      c*fractionalFive a b 1 d e by unfold fractionalFive fractionalDisagree; ring]
    exact interpolate_cap h.1 h.2 h0 h1
  have splitD {a b c d e : ℝ} (h : 0 ≤ d ∧ d ≤ 1)
      (h0 : fractionalFive a b c 0 e ≤ 6)
      (h1 : fractionalFive a b c 1 e ≤ 6) : fractionalFive a b c d e ≤ 6 := by
    rw [show fractionalFive a b c d e = (1-d)*fractionalFive a b c 0 e +
      d*fractionalFive a b c 1 e by unfold fractionalFive fractionalDisagree; ring]
    exact interpolate_cap h.1 h.2 h0 h1
  have splitE {a b c d e : ℝ} (h : 0 ≤ e ∧ e ≤ 1)
      (h0 : fractionalFive a b c d 0 ≤ 6)
      (h1 : fractionalFive a b c d 1 ≤ 6) : fractionalFive a b c d e ≤ 6 := by
    rw [show fractionalFive a b c d e = (1-e)*fractionalFive a b c d 0 +
      e*fractionalFive a b c d 1 by unfold fractionalFive fractionalDisagree; ring]
    exact interpolate_cap h.1 h.2 h0 h1
  apply splitA ha <;> apply splitB hb <;> apply splitC hc <;>
    apply splitD hd <;> apply splitE he <;>
    norm_num [fractionalFive, fractionalDisagree]

end Svyable.Erdos36
#print axioms Svyable.Erdos36.interpolate_cap
#print axioms Svyable.Erdos36.fractional_five_bound


namespace Svyable.Erdos36

/-- The full binary word on a progression, not just its pair moments. -/
def sampledWord (x : ℕ → Bool) (s i r : ℕ) : Fin r → Bool :=
  fun j => x (i+j.val*s)

def wordPrefix {r : ℕ} (w : Fin (r+1) → Bool) : Fin r → Bool :=
  fun j => w j.castSucc

def wordSuffix {r : ℕ} (w : Fin (r+1) → Bool) : Fin r → Bool :=
  fun j => w j.succ

theorem sampledWord_prefix (x : ℕ → Bool) (s i r : ℕ) :
    wordPrefix (sampledWord x s i (r+1)) = sampledWord x s i r := by
  rfl

theorem sampledWord_suffix (x : ℕ → Bool) (s i r : ℕ) :
    wordSuffix (sampledWord x s i (r+1)) = sampledWord x s (i+s) r := by
  funext j
  change x (i+(j.val+1)*s) = x (i+s+j.val*s)
  congr 1
  ring

/-- Exact de Bruijn flow conservation for arbitrary test functions of
the whole local word. All the boundary supply is explicit. Choosing
indicators gives every joint-marginal conservation row at once. -/
theorem sampledWord_flow_balance (x : ℕ → Bool) (s L r : ℕ)
    (g : (Fin r → Bool) → ℤ) :
    (∑ i ∈ range L, g (wordPrefix (sampledWord x s i (r+1)))) +
      (∑ j ∈ range s, g (sampledWord x s (L+j) r)) =
    (∑ i ∈ range L, g (wordSuffix (sampledWord x s i (r+1)))) +
      (∑ j ∈ range s, g (sampledWord x s j r)) := by
  simp_rw [sampledWord_prefix,sampledWord_suffix]
  calc
    _ = ∑ i ∈ range (L+s), g (sampledWord x s i r) :=
      (Finset.sum_range_add (fun i => g (sampledWord x s i r)) L s).symm
    _ = (∑ j ∈ range s, g (sampledWord x s j r)) +
        (∑ i ∈ range L, g (sampledWord x s (s+i) r)) := by
      rw [Nat.add_comm L s,Finset.sum_range_add]
    _ = _ := by
      rw [add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [Nat.add_comm s i]

def xorBit (a b : Bool) : Bool := !(a == b)

def parity3 (w : Fin 3 → Bool) : Bool := xorBit (xorBit (w 0) (w 1)) (w 2)

/-- Four equally weighted four-bit patterns: the two triple marginals
are pairwise uniform, but one has even parity and the other odd parity. -/
def fakeTransition (a b : Bool) (i : Fin 4) : Bool :=
  if i = 0 then a else if i = 1 then b else if i = 2 then xorBit a b else !a

def pairMarginal (T : Bool → Bool → Fin 3 → Bool) (i j : Fin 3)
    (u v : Bool) : ℕ :=
  ∑ a : Bool, ∑ b : Bool, if T a b i = u ∧ T a b j = v then 1 else 0

theorem fake_prefix_pairs_uniform (i j : Fin 3) (h : i ≠ j) (u v : Bool) :
    pairMarginal (fun a b => wordPrefix (fakeTransition a b)) i j u v = 1 := by
  fin_cases i <;> fin_cases j <;> cases u <;> cases v <;>
    first | contradiction | decide

theorem fake_suffix_pairs_uniform (i j : Fin 3) (h : i ≠ j) (u v : Bool) :
    pairMarginal (fun a b => wordSuffix (fakeTransition a b)) i j u v = 1 := by
  fin_cases i <;> fin_cases j <;> cases u <;> cases v <;>
    first | contradiction | decide

theorem fake_prefix_even (a b : Bool) :
    parity3 (wordPrefix (fakeTransition a b)) = false := by
  cases a <;> cases b <;> decide

theorem fake_suffix_odd (a b : Bool) :
    parity3 (wordSuffix (fakeTransition a b)) = true := by
  cases a <;> cases b <;> decide

end Svyable.Erdos36
#print axioms Svyable.Erdos36.sampledWord_prefix
#print axioms Svyable.Erdos36.sampledWord_suffix
#print axioms Svyable.Erdos36.sampledWord_flow_balance
#print axioms Svyable.Erdos36.fake_prefix_pairs_uniform
#print axioms Svyable.Erdos36.fake_suffix_pairs_uniform
#print axioms Svyable.Erdos36.fake_prefix_even
#print axioms Svyable.Erdos36.fake_suffix_odd


namespace Svyable.Erdos36

/-- Grishukhin's classical seven-point non-hypermetric cut inequality
(Deza and Laurent, Geometry of Cuts and Metrics, §30.5). We only use
validity on cuts, not a claim about facets. -/
def sevenScore (D : Fin 7 → Fin 7 → ℚ) : ℚ :=
  D 0 1 + D 0 2 + D 0 3 + D 1 2 + D 1 3 + D 2 3 +
  D 4 5 + D 4 6 - D 5 6 - D 0 5 - D 2 5 - D 1 6 - D 3 6 -
  2*(D 0 4 + D 1 4 + D 2 4 + D 3 4)

theorem seven_cut_bound (a b c d e f g : Bool) :
    sevenScore (fun i j => (disagree (![a,b,c,d,e,f,g] i)
      (![a,b,c,d,e,f,g] j):ℚ)) ≤ 0 := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    cases e <;> cases f <;> cases g <;> norm_num [sevenScore,disagree]

def negativeSeven : Finset (Fin 7 × Fin 7) :=
  {(0,1),(0,3),(0,6),(1,2),(1,5),(2,3),(2,6),(3,5),(4,5),(4,6)}

def sevenWitness (i j : Fin 7) : ℚ :=
  if i=j then 0 else if (i,j) ∈ negativeSeven ∨ (j,i) ∈ negativeSeven then 2/3 else 1/3

/-- The explicitly rational seven-point witness violates a valid cut
inequality by exactly one third. -/
theorem seven_witness_violates : sevenScore sevenWitness = 1/3 := by
  norm_num [sevenScore,sevenWitness,negativeSeven]

/-- Three times the Gram quadratic form of the witness. -/
def sevenGram (a b c d e f g : ℝ) : ℝ :=
  3*(a^2+b^2+c^2+d^2+e^2+f^2+g^2) +
  2*(a*c+a*e+a*f+b*d+b*e+b*g+c*e+c*f+d*e+d*g+f*g -
    (a*b+a*d+a*g+b*c+b*f+c*d+c*g+d*f+e*f+e*g))

/-- Exact LDL square certificate: positive semidefinite, no floating
eigenvalue premise. -/
theorem seven_gram_nonneg (a b c d e f g : ℝ) : 0 ≤ sevenGram a b c d e f g := by
  have h : sevenGram a b c d e f g =
      3*(a-b/3+c/3-d/3+e/3+f/3-g/3)^2 +
      (8/3)*(b-c/4+d/4+e/2-f/4+g/4)^2 +
      (5/2)*(c-d/5+2*e/5+f/5-g/5)^2 +
      (12/5)*(d+e/2-f/6+g/6)^2 + (e-f-g)^2 +
      (4/3)*(f+g/2)^2 + g^2 := by unfold sevenGram; ring
  rw [h]
  positivity

def sevenGramInt (a b c d e f g : ℤ) : ℤ :=
  3*(a^2+b^2+c^2+d^2+e^2+f^2+g^2) +
  2*(a*c+a*e+a*f+b*d+b*e+b*g+c*e+c*f+d*e+d*g+f*g -
    (a*b+a*d+a*g+b*c+b*f+c*d+c*g+d*f+e*f+e*g))

theorem seven_gram_int_nonneg (a b c d e f g : ℤ) :
    0 ≤ sevenGramInt a b c d e f g := by
  have h := seven_gram_nonneg (a:ℝ) (b:ℝ) (c:ℝ) (d:ℝ) (e:ℝ) (f:ℝ) (g:ℝ)
  unfold sevenGram at h
  unfold sevenGramInt
  exact_mod_cast h

theorem square_sub_self_even (z : ℤ) : ∃ k : ℤ, z^2-z=2*k := by
  by_cases h : z%2=0
  · have hz : z=2*(z/2) := by omega
    refine ⟨2*(z/2)^2-z/2,?_⟩
    calc
      z^2-z = (2*(z/2))^2-2*(z/2) := by
        conv_lhs => rw [hz]
      _ = _ := by ring
  · have hz : z=2*(z/2)+1 := by omega
    refine ⟨2*(z/2)^2+z/2,?_⟩
    calc
      z^2-z = (2*(z/2)+1)^2-(2*(z/2)+1) := by
        conv_lhs => rw [hz]
      _ = _ := by ring

/-- All integer odd-weight hypermetric guards hold, not only a finite
sample. The positive Gram polynomial is 3 modulo 4 because the net
weight is odd. Thus nonnegativity forces the exact floor 3. -/
theorem seven_all_odd_guards (a b c d e f g : ℤ)
    (hodd : Odd (a+b+c+d+e+f+g)) : 3 ≤ sevenGramInt a b c d e f g := by
  obtain ⟨k,hk⟩ := hodd
  obtain ⟨ka,ha⟩ := square_sub_self_even a
  obtain ⟨kb,hb⟩ := square_sub_self_even b
  obtain ⟨kc,hc⟩ := square_sub_self_even c
  obtain ⟨kd,hd⟩ := square_sub_self_even d
  obtain ⟨ke,he⟩ := square_sub_self_even e
  obtain ⟨kf,hf⟩ := square_sub_self_even f
  obtain ⟨kg,hg⟩ := square_sub_self_even g
  have hsum : a^2+b^2+c^2+d^2+e^2+f^2+g^2 =
      (a+b+c+d+e+f+g)+2*(ka+kb+kc+kd+ke+kf+kg) := by
    linarith only [ha,hb,hc,hd,he,hf,hg]
  have hq : sevenGramInt a b c d e f g =
      (a+b+c+d+e+f+g)^2+2*(a^2+b^2+c^2+d^2+e^2+f^2+g^2) -
      4*(a*b+a*d+a*g+b*c+b*f+c*d+c*g+d*f+e*f+e*g) := by
    unfold sevenGramInt; ring
  rw [hsum,hk] at hq
  have hform : sevenGramInt a b c d e f g =
      4*(k^2+2*k+ka+kb+kc+kd+ke+kf+kg -
        (a*b+a*d+a*g+b*c+b*f+c*d+c*g+d*f+e*f+e*g))+3 := by
    rw [hq]; ring
  have hpos := seven_gram_int_nonneg a b c d e f g
  rw [hform] at hpos ⊢
  omega

/-- Connect the explicit Gram polynomial to the pair metric. -/
theorem seven_witness_gram (a b c d e f g : ℝ) :
    (∑ i : Fin 7, ∑ j : Fin 7, (![a,b,c,d,e,f,g]:Fin 7 → ℝ) i *
      (![a,b,c,d,e,f,g]:Fin 7 → ℝ) j * (1-2*(sevenWitness i j:ℝ))) =
      sevenGram a b c d e f g / 3 := by
  norm_num [Fin.sum_univ_succ,sevenWitness,negativeSeven,sevenGram]
  ring

end Svyable.Erdos36
#print axioms Svyable.Erdos36.seven_cut_bound
#print axioms Svyable.Erdos36.seven_witness_violates
#print axioms Svyable.Erdos36.seven_gram_nonneg
#print axioms Svyable.Erdos36.seven_gram_int_nonneg
#print axioms Svyable.Erdos36.square_sub_self_even
#print axioms Svyable.Erdos36.seven_all_odd_guards
#print axioms Svyable.Erdos36.seven_witness_gram
