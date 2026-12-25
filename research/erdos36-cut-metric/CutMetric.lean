/-
Copyright 2026 Sven Hardy Benson
SPDX-License-Identifier: MIT
Cut-metric constraints for Erdős 36 (minimum overlap).
-/
import Mathlib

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
    <;> ring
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
  ((range W).filter (fun i => x i = b)).image (fun i => (i:ℤ)+1)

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
      have hu' := Finset.mem_filter.mp hu
      have hv' := Finset.mem_filter.mp hv
      have hvu : v=u+d := by
        simp only [Prod.fst,Prod.snd] at hd
        omega
      have huW : u < W-d := by
        have hvW := Finset.mem_range.mp hv'.1
        omega
      apply Finset.mem_image.mpr
      refine ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr huW,hu'.2,?_⟩,?_⟩
      · rw [←hvu]
        exact hv'.2
      · dsimp [f]
        rw [←hvu,he,he']
    · intro hz
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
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
