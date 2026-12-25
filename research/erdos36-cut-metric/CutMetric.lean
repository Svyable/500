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


namespace Svyable.Erdos36

/-- Complement-symmetric potential on the last six bits (oldest first).
The table is checked at every possible initial word and append edge. -/
def bitVal (b : Bool) : ℕ := if b then 1 else 0

def sixIndex (a b c d e f : Bool) : ℕ :=
  32*bitVal a+16*bitVal b+8*bitVal c+4*bitVal d+2*bitVal e+bitVal f

def suffixPotential (a b c d e f : Bool) : ℤ :=
  let j := sixIndex a b c d e f
  ([2,-3,1,-12,-6,3,-15,-14,-6,-1,3,0,-24,-5,-23,-10,
    -1,-10,4,-11,-1,4,-2,-3,-15,-12,4,-1,-21,-4,-8,1] : List ℤ).getD
      (min j (63-j)) 0

def initialSix (a b c d e f : Bool) : ℤ :=
    (4 : ℤ)*(disagree a b:ℤ) +
    (4 : ℤ)*(disagree b c:ℤ) +
    (-7 : ℤ)*(disagree a c:ℤ) +
    (4 : ℤ)*(disagree c d:ℤ) +
    (-7 : ℤ)*(disagree b d:ℤ) +
    (-6 : ℤ)*(disagree a d:ℤ) +
    (4 : ℤ)*(disagree d e:ℤ) +
    (-7 : ℤ)*(disagree c e:ℤ) +
    (-6 : ℤ)*(disagree b e:ℤ) +
    (1 : ℤ)*(disagree a e:ℤ) +
    (4 : ℤ)*(disagree e f:ℤ) +
    (-7 : ℤ)*(disagree d f:ℤ) +
    (-6 : ℤ)*(disagree c f:ℤ) +
    (1 : ℤ)*(disagree b f:ℤ) +
    (2 : ℤ)*(disagree a f:ℤ)

def initialFive (a b c d e : Bool) : ℤ :=
    (4 : ℤ)*(disagree a b:ℤ) +
    (4 : ℤ)*(disagree b c:ℤ) +
    (-7 : ℤ)*(disagree a c:ℤ) +
    (4 : ℤ)*(disagree c d:ℤ) +
    (-7 : ℤ)*(disagree b d:ℤ) +
    (-6 : ℤ)*(disagree a d:ℤ) +
    (4 : ℤ)*(disagree d e:ℤ) +
    (-7 : ℤ)*(disagree c e:ℤ) +
    (-6 : ℤ)*(disagree b e:ℤ) +
    (1 : ℤ)*(disagree a e:ℤ)

def appendCost (a b c d e f g : Bool) : ℤ :=
    (4 : ℤ)*(disagree f g:ℤ) +
    (-7 : ℤ)*(disagree e g:ℤ) +
    (-6 : ℤ)*(disagree d g:ℤ) +
    (1 : ℤ)*(disagree c g:ℤ) +
    (2 : ℤ)*(disagree b g:ℤ) +
    (1 : ℤ)*(disagree a g:ℤ)

theorem suffixPotential_le (a b c d e f : Bool) :
    suffixPotential a b c d e f ≤ 4 := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem initialSix_le_potential (a b c d e f : Bool) :
    initialSix a b c d e f ≤ suffixPotential a b c d e f := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem initialFive_le_four (a b c d e : Bool) :
    initialFive a b c d e ≤ 4 := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem appendCost_le_potential (a b c d e f g : Bool) :
    appendCost a b c d e f g ≤
      suffixPotential b c d e f g - suffixPotential a b c d e f := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    cases g <;> decide

/-- Sum only pairs ending at the new position, with no wrapped edges. -/
def chainStep (x : ℕ → Bool) (n : ℕ) : ℤ :=
    (if 1 ≤ n then (4:ℤ)*(disagree (x (n-1)) (x n):ℤ) else 0) +
    (if 2 ≤ n then (-7:ℤ)*(disagree (x (n-2)) (x n):ℤ) else 0) +
    (if 3 ≤ n then (-6:ℤ)*(disagree (x (n-3)) (x n):ℤ) else 0) +
    (if 4 ≤ n then (1:ℤ)*(disagree (x (n-4)) (x n):ℤ) else 0) +
    (if 5 ≤ n then (2:ℤ)*(disagree (x (n-5)) (x n):ℤ) else 0) +
    (if 6 ≤ n then (1:ℤ)*(disagree (x (n-6)) (x n):ℤ) else 0)

def chainScore (x : ℕ → Bool) : ℕ → ℤ
  | 0 => 0
  | n+1 => chainScore x n + chainStep x n

theorem chainScore_five (x : ℕ → Bool) :
    chainScore x 5 = initialFive (x 0) (x 1) (x 2) (x 3) (x 4) := by
  norm_num [chainScore,chainStep,initialFive]
  ring

theorem chainScore_six (x : ℕ → Bool) :
    chainScore x 6 = initialSix (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  norm_num [chainScore,chainStep,initialSix]
  ring

theorem chainStep_six_add (x : ℕ → Bool) (t : ℕ) :
    chainStep x (t+6) = appendCost
      (x t) (x (t+1)) (x (t+2)) (x (t+3)) (x (t+4)) (x (t+5)) (x (t+6)) := by
  have h1 : 1 ≤ t+6 := by omega
  have h2 : 2 ≤ t+6 := by omega
  have h3 : 3 ≤ t+6 := by omega
  have h4 : 4 ≤ t+6 := by omega
  have h5 : 5 ≤ t+6 := by omega
  have h6 : 6 ≤ t+6 := by omega
  have he1 : t+6-1=t+5 := by omega
  have he2 : t+6-2=t+4 := by omega
  have he3 : t+6-3=t+3 := by omega
  have he4 : t+6-4=t+2 := by omega
  have he5 : t+6-5=t+1 := by omega
  have he6 : t+6-6=t := by omega
  simp only [chainStep,appendCost,h1,h2,h3,h4,h5,h6,ite_true,
    he1,he2,he3,he4,he5,he6]

/-- The 128 local checks telescope along an arbitrary word. -/
theorem chainScore_le_potential (x : ℕ → Bool) (t : ℕ) :
    chainScore x (t+6) ≤ suffixPotential
      (x t) (x (t+1)) (x (t+2)) (x (t+3)) (x (t+4)) (x (t+5)) := by
  induction t with
  | zero =>
    rw [show 0+6=6 by rfl,chainScore_six]
    exact initialSix_le_potential (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
  | succ t ih =>
    rw [show t+1+6=(t+6)+1 by omega,chainScore,chainStep_six_add]
    have h := appendCost_le_potential
      (x t) (x (t+1)) (x (t+2)) (x (t+3)) (x (t+4)) (x (t+5)) (x (t+6))
    have hnext : suffixPotential (x (t+1)) (x (t+2)) (x (t+3))
        (x (t+4)) (x (t+5)) (x (t+6)) =
      suffixPotential (x (t+1)) (x (t+1+1)) (x (t+1+2))
        (x (t+1+3)) (x (t+1+4)) (x (t+1+5)) := by
      simp only [Nat.add_assoc]
    rw [←hnext]
    linarith only [ih,h]

/-- Sharp boundary cost, independent of the length of the chain. -/
theorem chainScore_le_four (x : ℕ → Bool) {n : ℕ} (hn : 5 ≤ n) :
    chainScore x n ≤ 4 := by
  by_cases h : n=5
  · rw [h,chainScore_five]
    exact initialFive_le_four _ _ _ _ _
  · have he : n=(n-6)+6 := by omega
    rw [he]
    exact (chainScore_le_potential x (n-6)).trans (suffixPotential_le _ _ _ _ _ _)

/-- The full valid-pair lag count, adding one terminal point. -/
theorem fullLag_succ (x : ℕ → Bool) (n k : ℕ) :
    (shiftCut x (n+1-k) 0 k:ℤ) =
      (shiftCut x (n-k) 0 k:ℤ) +
        if k≤n then (disagree (x (n-k)) (x n):ℤ) else 0 := by
  by_cases h : k≤n
  · have he : n+1-k=(n-k)+1 := by omega
    have he' : n-k+k=n := by omega
    rw [he,ite_eq_left h]
    simp only [shiftCut,Finset.sum_range_succ,Nat.add_zero,he',Nat.cast_add]
  · have he : n+1-k=0 := by omega
    have he' : n-k=0 := by omega
    rw [he,he',ite_eq_right h]
    simp [shiftCut]

def fullLagScore (x : ℕ → Bool) (n : ℕ) : ℤ :=
    (4:ℤ)*(shiftCut x (n-1) 0 1:ℤ) +
    (-7:ℤ)*(shiftCut x (n-2) 0 2:ℤ) +
    (-6:ℤ)*(shiftCut x (n-3) 0 3:ℤ) +
    (1:ℤ)*(shiftCut x (n-4) 0 4:ℤ) +
    (2:ℤ)*(shiftCut x (n-5) 0 5:ℤ) +
    (1:ℤ)*(shiftCut x (n-6) 0 6:ℤ)

/-- The recursive score equals the actual sum of six full valid-pair
lags. No cyclic padding or local-window surrogate is introduced. -/
theorem chainScore_eq_fullLagScore (x : ℕ → Bool) (n : ℕ) :
    chainScore x n = fullLagScore x n := by
  induction n with
  | zero => simp [chainScore,fullLagScore,shiftCut]
  | succ n ih =>
    rw [chainScore,ih]
    simp only [fullLagScore,chainStep,fullLag_succ x n 1,
      fullLag_succ x n 2,fullLag_succ x n 3,
      fullLag_succ x n 4,fullLag_succ x n 5,
      fullLag_succ x n 6]
    split_ifs <;> ring

theorem fullLagScore_le_four (x : ℕ → Bool) {n : ℕ} (hn : 5 ≤ n) :
    fullLagScore x n ≤ 4 := by
  rw [←chainScore_eq_fullLagScore]
  exact chainScore_le_four x hn

/-- The length hypothesis is necessary. -/
theorem chainScore_short_control : chainScore (fun i => decide (i=1)) 3 = 8 := by decide

/-- The uniform cost is attained already at length five. -/
theorem chainScore_sharp : ∃ x : ℕ → Bool, chainScore x 5 = 4 := by
  refine ⟨fun i => decide (i=1 ∨ i=3),?_⟩
  decide

end Svyable.Erdos36
#print axioms Svyable.Erdos36.suffixPotential_le
#print axioms Svyable.Erdos36.initialSix_le_potential
#print axioms Svyable.Erdos36.initialFive_le_four
#print axioms Svyable.Erdos36.appendCost_le_potential
#print axioms Svyable.Erdos36.chainScore_five
#print axioms Svyable.Erdos36.chainScore_six
#print axioms Svyable.Erdos36.chainStep_six_add
#print axioms Svyable.Erdos36.chainScore_le_potential
#print axioms Svyable.Erdos36.chainScore_le_four
#print axioms Svyable.Erdos36.fullLag_succ
#print axioms Svyable.Erdos36.chainScore_eq_fullLagScore
#print axioms Svyable.Erdos36.fullLagScore_le_four
#print axioms Svyable.Erdos36.chainScore_short_control
#print axioms Svyable.Erdos36.chainScore_sharp

namespace Svyable.Erdos36

/-- Exact residue decomposition, including the final incomplete block. -/
theorem sum_range_residue {M : Type*} [AddCommMonoid M]
    (f : ℕ → M) (q s t : ℕ) (ht : t ≤ s) :
    (∑ i ∈ range (q*s+t), f i) =
      ∑ r ∈ range s, ∑ i ∈ range (q+if r<t then 1 else 0), f (i*s+r) := by
  have hrect (j : ℕ) :
      (∑ i ∈ range (j*s), f i) = ∑ r ∈ range s, ∑ i ∈ range j, f (i*s+r) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_mul,Finset.sum_range_add,ih]
      simp only [Finset.sum_range_succ,Finset.sum_add_distrib]
  rw [Finset.sum_range_add,hrect,← Finset.sum_filter_add_sum_filter_not (range s)
    (fun r => r<t) (fun r => ∑ i ∈ range q, f (i*s+r))]
  have hfilter : (range s).filter (fun r => r<t)=range t := by
    ext r
    simp only [mem_filter,mem_range]
    omega
  rw [hfilter]
  have hsplit := Finset.sum_filter_add_sum_filter_not (range s) (fun r => r<t)
    (fun r => ∑ i ∈ range (q+if r<t then 1 else 0), f (i*s+r))
  rw [hfilter] at hsplit
  rw [←hsplit]
  rw [show (∑ r ∈ range t, ∑ i ∈ range (q+if r<t then 1 else 0), f (i*s+r)) =
      ∑ r ∈ range t, ((∑ i ∈ range q, f (i*s+r))+f (q*s+r)) by
    apply Finset.sum_congr rfl
    intro r hr
    have h := mem_range.mp hr
    rw [ite_eq_left h,Finset.sum_range_succ]]
  rw [Finset.sum_add_distrib]
  have he : (∑ r ∈ (range s).filter (fun r => ¬r<t),
      ∑ i ∈ range (q+if r<t then 1 else 0), f (i*s+r)) =
      ∑ r ∈ (range s).filter (fun r => ¬r<t), ∑ i ∈ range q, f (i*s+r) := by
    apply Finset.sum_congr rfl
    intro r hr
    rw [ite_eq_right (mem_filter.mp hr).2,Nat.add_zero]
  rw [he]
  ac_rfl

theorem stride_lag_residue (x : ℕ → Bool) (q s t k : ℕ) (ht : t<s) :
    shiftCut x (q*s+t-k*s) 0 (k*s) =
      ∑ r ∈ range s, shiftCut (fun i => x (i*s+r))
        (q+(if r<t then 1 else 0)-k) 0 k := by
  by_cases h : k≤q
  · have he : q*s+t-k*s=(q-k)*s+t := by
      have hm : q*s=(q-k)*s+k*s := by
        rw [←Nat.add_mul, Nat.sub_add_cancel h]
      omega
    unfold shiftCut
    simp only [Nat.add_zero]
    rw [he,sum_range_residue _ (q-k) s t ht.le]
    apply Finset.sum_congr rfl
    intro r _
    have hlen : q-k+(if r<t then 1 else 0)=q+(if r<t then 1 else 0)-k := by
      split_ifs <;> omega
    rw [hlen]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    congr 1
    ring
  · have hks : (q+1)*s ≤ k*s := Nat.mul_le_mul_right s (by omega)
    have hn : q*s+t-k*s=0 := by rw [Nat.add_mul] at hks; omega
    rw [hn]
    simp only [shiftCut, Finset.sum_range_zero]
    symm
    apply Finset.sum_eq_zero
    intro r _
    have hlen : q+(if r<t then 1 else 0)-k=0 := by split_ifs <;> omega
    rw [hlen,Finset.sum_range_zero]

/-- The same signed six-lag expression at stride s and arbitrary length. -/
def strideLagScore (x : ℕ → Bool) (N s : ℕ) : ℤ :=
    (4:ℤ)*(shiftCut x (N-1*s) 0 (1*s):ℤ) +
    (-7:ℤ)*(shiftCut x (N-2*s) 0 (2*s):ℤ) +
    (-6:ℤ)*(shiftCut x (N-3*s) 0 (3*s):ℤ) +
    (1:ℤ)*(shiftCut x (N-4*s) 0 (4*s):ℤ) +
    (2:ℤ)*(shiftCut x (N-5*s) 0 (5*s):ℤ) +
    (1:ℤ)*(shiftCut x (N-6*s) 0 (6*s):ℤ)

theorem strideScore_eq_chains (x : ℕ → Bool) (q s t : ℕ) (ht : t<s) :
    strideLagScore x (q*s+t) s =
      ∑ r ∈ range s, fullLagScore (fun i => x (i*s+r))
        (q+(if r<t then 1 else 0)) := by
  unfold strideLagScore fullLagScore
  simp only [stride_lag_residue x q s t _ ht, Nat.cast_sum,
    Finset.mul_sum, ←Finset.sum_add_distrib]

/-- Sharp boundary tariff: at most four per residue chain, not four
per window. This holds with arbitrary incomplete terminal blocks. -/
theorem strideLagScore_le (x : ℕ → Bool) (N s : ℕ) (hs : 0<s)
    (hn : 5*s ≤ N) : strideLagScore x N s ≤ 4*(s:ℤ) := by
  have hdiv : 5 ≤ N/s := (Nat.le_div_iff_mul_le hs).2 hn
  have ht : N%s<s := Nat.mod_lt _ hs
  have he : N=N/s*s+N%s := by
    simpa [Nat.mul_comm,Nat.add_comm] using (Nat.div_add_mod N s).symm
  calc
    strideLagScore x N s =
        ∑ r ∈ range s, fullLagScore (fun i => x (i*s+r))
          (N/s+(if r<N%s then 1 else 0)) := by
      rw [←strideScore_eq_chains x (N/s) s (N%s) ht, ←he]
    _ ≤ ∑ _r ∈ range s, (4:ℤ) := by
      apply Finset.sum_le_sum
      intro r _
      apply fullLagScore_le_four
      omega
    _ = 4*(s:ℤ) := by simp [mul_comm]

end Svyable.Erdos36
#print axioms Svyable.Erdos36.sum_range_residue
#print axioms Svyable.Erdos36.stride_lag_residue
#print axioms Svyable.Erdos36.strideScore_eq_chains
#print axioms Svyable.Erdos36.strideLagScore_le

namespace Svyable.Erdos36

/-- A multiaffine functional on a finite cube is bounded by its vertices.
Coordinates outside the finite set may be arbitrary; the vertex
certificate must already cover them. No probability premise is needed. -/
theorem finite_cube_bound {α : Type*} [DecidableEq α] (U : Finset α)
    (f : (α → ℝ) → ℝ) (B : ℝ)
    (haff : ∀ x i, i∈U → f x=(1-x i)*f (Function.update x i 0)+
      x i*f (Function.update x i 1))
    (hvertex : ∀ x, (∀ i∈U,x i=0 ∨ x i=1) → f x≤B)
    (x : α → ℝ) (hx : ∀ i∈U,0≤x i ∧ x i≤1) : f x≤B := by
  classical
  have aux (S : Finset α) (hSU : S⊆U) (y : α → ℝ)
      (hy : ∀ i∈U,0≤y i ∧ y i≤1)
      (hv : ∀ i∈U,i∉S → y i=0 ∨ y i=1) : f y≤B := by
    induction S using Finset.induction_on generalizing y with
    | empty => exact hvertex y (fun i hi => hv i hi (Finset.notMem_empty i))
    | @insert i S hi ih =>
      have hiU := hSU (Finset.mem_insert_self _ _)
      have hS : S⊆U := fun j hj => hSU (Finset.mem_insert_of_mem hj)
      have h0 : f (Function.update y i 0)≤B := by
        apply ih hS
        · intro j hj
          by_cases he : j=i
          · subst j
            simp
          · simpa [Function.update_of_ne he] using hy j hj
        · intro j hj hjS
          by_cases he : j=i
          · subst j
            simp
          · have hj' : j∉insert i S := by simp [he,hjS]
            simpa [Function.update_of_ne he] using hv j hj hj'
      have h1 : f (Function.update y i 1)≤B := by
        apply ih hS
        · intro j hj
          by_cases he : j=i
          · subst j
            simp
          · simpa [Function.update_of_ne he] using hy j hj
        · intro j hj hjS
          by_cases he : j=i
          · subst j
            simp
          · have hj' : j∉insert i S := by simp [he,hjS]
            simpa [Function.update_of_ne he] using hv j hj hj'
      rw [haff y i hiU]
      obtain ⟨hyl,hyu⟩ := hy i hiU
      have h0' := mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hyu)
      have h1' := mul_le_mul_of_nonneg_left h1 hyl
      linarith only [h0',h1']
  exact aux U Finset.Subset.rfl x hx (fun i hi h => (h hi).elim)

/-- The independent two-coordinate disagreement polynomial agrees with
the original indicator at vertices and is affine in each distinct
coordinate even for fractional bin values. -/
def realDisagree (x y : ℝ) : ℝ := x*(1-y)+(1-x)*y

theorem realDisagree_update (x : ℕ → ℝ) (j a b : ℕ) (hab : a≠b) :
    realDisagree (x a) (x b) =
      (1-x j)*realDisagree (Function.update x j 0 a) (Function.update x j 0 b) +
      x j*realDisagree (Function.update x j 1 a) (Function.update x j 1 b) := by
  by_cases ha : a=j
  · subst a
    simp only [Function.update_self,Function.update_of_ne hab.symm,realDisagree]
    ring
  · by_cases hb : b=j
    · subst b
      simp only [Function.update_self,Function.update_of_ne ha,realDisagree]
      ring
    · simp only [Function.update_of_ne ha,Function.update_of_ne hb,realDisagree]
      ring

def realLag (x : ℕ → ℝ) (L d : ℕ) : ℝ :=
  ∑ i∈range L, realDisagree (x i) (x (i+d))

theorem realLag_affine (x : ℕ → ℝ) (L d j : ℕ) (hd : 0<d) :
    realLag x L d=(1-x j)*realLag (Function.update x j 0) L d+
      x j*realLag (Function.update x j 1) L d := by
  unfold realLag
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact realDisagree_update x j i (i+d) (by omega)

def realStrideScore (x : ℕ → ℝ) (N s : ℕ) : ℝ :=
  4*realLag x (N-1*s) (1*s)-7*realLag x (N-2*s) (2*s)-
    6*realLag x (N-3*s) (3*s)+realLag x (N-4*s) (4*s)+
    2*realLag x (N-5*s) (5*s)+realLag x (N-6*s) (6*s)

/-- Every bin value may lie anywhere in [0,1]; the same signed
boundary tariff survives the fractional relaxation. -/
theorem realStrideScore_le (x : ℕ → ℝ) (N s : ℕ) (hs : 0<s)
    (hn : 5*s≤N) (hx : ∀ i<N, 0≤x i ∧ x i≤1) :
    realStrideScore x N s≤4*(s:ℝ) := by
  classical
  apply finite_cube_bound (range N) (fun y => realStrideScore y N s)
    (4*(s:ℝ)) _ _ x (fun i hi => hx i (mem_range.mp hi))
  · intro y j _
    unfold realStrideScore
    rw [realLag_affine y _ _ j (by positivity : 0<1*s),
      realLag_affine y _ _ j (by positivity : 0<2*s),
      realLag_affine y _ _ j (by positivity : 0<3*s),
      realLag_affine y _ _ j (by positivity : 0<4*s),
      realLag_affine y _ _ j (by positivity : 0<5*s),
      realLag_affine y _ _ j (by positivity : 0<6*s)]
    ring
  · intro y hy
    let z := fun i => decide (y i=1)
    have he (d : ℕ) :
        realLag y (N-d) d=(shiftCut z (N-d) 0 d:ℝ) := by
      unfold realLag shiftCut
      push_cast
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := mem_range.mp hi
      obtain hi0|hi1 := hy i (mem_range.mpr (by omega))
      · obtain hj0|hj1 := hy (i+d) (mem_range.mpr (by omega))
        · norm_num [realDisagree,disagree,z,hi0,hj0]
        · norm_num [realDisagree,disagree,z,hi0,hj1]
      · obtain hj0|hj1 := hy (i+d) (mem_range.mpr (by omega))
        · norm_num [realDisagree,disagree,z,hi1,hj0]
        · norm_num [realDisagree,disagree,z,hi1,hj1]
    have heq : realStrideScore y N s=(strideLagScore z N s:ℝ) := by
      unfold realStrideScore strideLagScore
      push_cast
      rw [he (1*s),he (2*s),he (3*s),he (4*s),he (5*s),he (6*s)]
      ring
    rw [heq]
    exact_mod_cast strideLagScore_le z N s hs hn

/-- Dimensionless signed spin bins, matching the usual [-1,1] coordinate
of cut-metric correlation certificates. -/
noncomputable def spinLag (z : ℕ → ℝ) (L d : ℕ) : ℝ :=
  ∑ i∈range L,(1-z i*z (i+d))/2

theorem realLag_eq_spinLag (z : ℕ → ℝ) (L d : ℕ) :
    realLag (fun i => (z i+1)/2) L d=spinLag z L d := by
  unfold realLag spinLag
  apply Finset.sum_congr rfl
  intro i _
  unfold realDisagree
  ring

theorem normalized_spin_stride (z : ℕ → ℝ) (N s : ℕ) (hs : 0<s)
    (hn : 5*s≤N) (hz : ∀ i<N, -1≤z i ∧ z i≤1) :
    4*spinLag z (N-1*s) (1*s)-7*spinLag z (N-2*s) (2*s)-
      6*spinLag z (N-3*s) (3*s)+spinLag z (N-4*s) (4*s)+
      2*spinLag z (N-5*s) (5*s)+spinLag z (N-6*s) (6*s) ≤ 4*(s:ℝ) := by
  have h := realStrideScore_le (fun i => (z i+1)/2) N s hs hn (by
    intro i hi
    obtain ⟨hlo,hhi⟩ := hz i hi
    constructor <;> linarith)
  unfold realStrideScore at h
  simp only [realLag_eq_spinLag] at h
  exact h

end Svyable.Erdos36
#print axioms Svyable.Erdos36.finite_cube_bound
#print axioms Svyable.Erdos36.realDisagree_update
#print axioms Svyable.Erdos36.realLag_affine
#print axioms Svyable.Erdos36.realStrideScore_le
#print axioms Svyable.Erdos36.realLag_eq_spinLag
#print axioms Svyable.Erdos36.normalized_spin_stride
