import HigherMoments
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Ring

/-!
# Sharp four- and five-moment certificates

The lower bounds use a transparent meet-in-the-middle certificate:
enumerate only nonzero signed sums of each half, negate one half, sort,
and test strict adjacent inequalities and absence of zero. We prove that
this certificate excludes every nonzero ternary vector with zero weighted
sum. A linear combination of the moment identities gives that weighted
sum without requiring any converse about the mixed-radix key.
-/
namespace MomentTomography

open Finset
open scoped BigOperators

/-- Local weighted sum on consecutive indices starting at s. -/
def weightedSum {n : ℕ} (w : ℕ → ℤ) (s : ℕ) (v : Fin n → ℤ) : ℤ :=
  ∑ i, v i * w (s + i.val)

theorem weighted_succ {n : ℕ} (w : ℕ → ℤ) (s : ℕ) (v : Fin (n+1) → ℤ) :
    weightedSum w s v = v 0 * w s + weightedSum w (s+1) (fun i => v i.succ) := by
  simp [weightedSum, Fin.sum_univ_succ, Nat.add_comm, Nat.add_left_comm]

theorem weighted_append {l r : ℕ} (w : ℕ → ℤ) (v : Fin (l+r) → ℤ) :
    weightedSum w 0 v =
      weightedSum w 0 (fun i : Fin l => v (i.castAdd r)) +
      weightedSum w l (fun i : Fin r => v (Fin.natAdd l i)) := by
  simp [weightedSum, Fin.sum_univ_add]

theorem weighted_zero (w : ℕ → ℤ) (s n : ℕ) :
    weightedSum w s (0 : Fin n → ℤ) = 0 := by
  simp [weightedSum]

private theorem trits (x : ℤ) (h : -1 ≤ x ∧ x ≤ 1) :
    x = -1 ∨ x = 0 ∨ x = 1 := by omega

/-- All signed sums of n consecutive weights starting at s. -/
def signedSums (w : ℕ → ℤ) : ℕ → ℕ → List ℤ
  | 0, _ => [0]
  | n+1, s =>
    let rest := signedSums w n (s+1)
    rest.map (fun z => -w s + z) ++ (rest ++ rest.map (fun z => w s + z))

/-- Signed sums arising from coefficient vectors other than the all-zero vector. -/
def nonzeroSums (w : ℕ → ℤ) : ℕ → ℕ → List ℤ
  | 0, _ => []
  | n+1, s =>
    let rest := signedSums w n (s+1)
    rest.map (fun z => -w s + z) ++
      (nonzeroSums w n (s+1) ++ rest.map (fun z => w s + z))

/-- The enumerator includes every actual ternary weighted sum. -/
theorem weighted_mem (w : ℕ → ℤ) (s n : ℕ) (v : Fin n → ℤ) (ht : Ternary v) :
    weightedSum w s v ∈ signedSums w n s := by
  induction n generalizing s with
  | zero => simp [weightedSum, signedSums]
  | succ n ih =>
    let tail : Fin n → ℤ := fun i => v i.succ
    have htail := ih (s+1) tail (fun i => ht i.succ)
    rw [weighted_succ]
    change v 0 * w s + weightedSum w (s+1) tail ∈ _
    rcases trits (v 0) (ht 0) with h | h | h
    · simp only [signedSums, List.mem_append, List.mem_map, h, neg_one_mul]
      exact Or.inl ⟨_, htail, rfl⟩
    · simp only [signedSums, List.mem_append, List.mem_map, h, zero_mul, zero_add]
      exact Or.inr (Or.inl htail)
    · simp only [signedSums, List.mem_append, List.mem_map, h, one_mul]
      exact Or.inr (Or.inr ⟨_, htail, rfl⟩)

/-- Crucially, a nonzero coefficient vector is included even if its
weighted sum happens to be zero. -/
theorem weighted_mem_nonzero (w : ℕ → ℤ) (s n : ℕ) (v : Fin n → ℤ)
    (ht : Ternary v) (hne : v ≠ 0) : weightedSum w s v ∈ nonzeroSums w n s := by
  induction n generalizing s with
  | zero =>
    exfalso
    apply hne
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    let tail : Fin n → ℤ := fun i => v i.succ
    have htail := weighted_mem w (s+1) n tail (fun i => ht i.succ)
    rw [weighted_succ]
    change v 0 * w s + weightedSum w (s+1) tail ∈ _
    rcases trits (v 0) (ht 0) with h | h | h
    · simp only [nonzeroSums, List.mem_append, List.mem_map, h, neg_one_mul]
      exact Or.inl ⟨_, htail, rfl⟩
    · have htail_ne : tail ≠ 0 := by
        intro he
        apply hne
        funext i
        refine Fin.cases ?_ ?_ i
        · exact h
        · intro j
          exact congrFun he j
      have hm := ih (s+1) tail (fun i => ht i.succ) htail_ne
      simp only [nonzeroSums, List.mem_append, List.mem_map, h, zero_mul, zero_add]
      exact Or.inr (Or.inl hm)
    · simp only [nonzeroSums, List.mem_append, List.mem_map, h, one_mul]
      exact Or.inr (Or.inr ⟨_, htail, rfl⟩)

/-- Linear-time strict-neighbor test after sorting. -/
def increasing : List ℤ → Bool
  | [] => true
  | [_] => true
  | a::b::xs => decide (a < b) && increasing (b::xs)

theorem increasing_pairwise (xs : List ℤ) (h : increasing xs = true) :
    xs.Pairwise (· < ·) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases xs with
    | nil => simp
    | cons b ys =>
      simp only [increasing, Bool.and_eq_true, decide_eq_true_eq] at h
      have htail := ih h.2
      refine List.pairwise_cons.mpr ⟨?_, htail⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact h.1
      · exact lt_trans h.1 ((List.pairwise_cons.mp htail).1 _ hz)

/-- A fully structurally recursive merge. Even exhausting fuel returns
a permutation (the strict check below detects any failed ordering). -/
def mergeFuel : ℕ → List ℤ → List ℤ → List ℤ
  | 0, xs, ys => xs ++ ys
  | _+1, [], ys => ys
  | _+1, xs, [] => xs
  | f+1, x::xs, y::ys =>
    if x ≤ y then x :: mergeFuel f xs (y::ys)
    else y :: mergeFuel f (x::xs) ys

theorem mergeFuel_perm (f : ℕ) (xs ys : List ℤ) :
    (mergeFuel f xs ys).Perm (xs ++ ys) := by
  induction f generalizing xs ys with
  | zero => simp [mergeFuel]
  | succ f ih =>
    cases xs with
    | nil => simp [mergeFuel]
    | cons x xs =>
      cases ys with
      | nil => simp [mergeFuel]
      | cons y ys =>
        simp only [mergeFuel]
        split
        · exact List.Perm.cons x (ih xs (y::ys))
        · exact (List.Perm.cons y (ih (x::xs) ys)).trans List.perm_middle.symm

/-- Bottom-up depth-bounded sort using only structural recursion and
the checked permutation-preserving merge, so kernel reduction is direct. -/
def sortFuel : ℕ → List ℤ → List ℤ
  | 0, xs => xs
  | _+1, [] => []
  | _+1, [x] => [x]
  | f+1, x::y::zs =>
    let xs := x::y::zs
    let mid := xs.length / 2
    mergeFuel xs.length (sortFuel f (xs.take mid)) (sortFuel f (xs.drop mid))

theorem sortFuel_perm (f : ℕ) (xs : List ℤ) : (sortFuel f xs).Perm xs := by
  induction f generalizing xs with
  | zero => simp [sortFuel]
  | succ f ih =>
    cases xs with
    | nil => simp [sortFuel]
    | cons x xs =>
      cases xs with
      | nil => simp [sortFuel]
      | cons y zs =>
        let xs := x::y::zs
        let l := xs.take (xs.length / 2)
        let r := xs.drop (xs.length / 2)
        change (mergeFuel xs.length (sortFuel f l) (sortFuel f r)).Perm xs
        refine (mergeFuel_perm _ _ _).trans (((ih l).append (ih r)).trans ?_)
        have e : l ++ r = xs := by simp [l, r]
        rw [e]

/-- Keys of the two nonzero halves, with opposite sign for the right half. -/
def halfKeys (w : ℕ → ℤ) (l r : ℕ) : List ℤ :=
  nonzeroSums w l 0 ++ (nonzeroSums w r l).map (fun z => -z)

/-- A finite arithmetic certificate: no zero key and no repeated key. -/
def checked (w : ℕ → ℤ) (l r : ℕ) : Bool :=
  (halfKeys w l r).all (fun z => decide (z ≠ 0)) &&
    increasing (sortFuel 16 (halfKeys w l r))

theorem checked_spec (w : ℕ → ℤ) (l r : ℕ) (h : checked w l r = true) :
    0 ∉ halfKeys w l r ∧ (halfKeys w l r).Nodup := by
  simp only [checked, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  refine ⟨fun hz => h.1 0 hz rfl, ?_⟩
  have hsort := increasing_pairwise _ h.2
  have hn : (sortFuel 16 (halfKeys w l r)).Nodup :=
    hsort.imp fun hlt => ne_of_lt hlt
  exact (sortFuel_perm _ _).nodup_iff.mp hn

/-- Soundness of the certificate, with no assumptions about the weights.
Every nonzero vector would give a zero half key or a key common to both
halves. Both possibilities are ruled out by the certificate. -/
theorem checked_unique (w : ℕ → ℤ) (l r : ℕ) (h : checked w l r = true)
    (v : Fin (l+r) → ℤ) (ht : Ternary v) (hz : weightedSum w 0 v = 0) : v = 0 := by
  obtain ⟨hzero, hn⟩ := checked_spec w l r h
  let u : Fin l → ℤ := fun i => v (i.castAdd r)
  let t : Fin r → ℤ := fun i => v (Fin.natAdd l i)
  have hsum : weightedSum w 0 u + weightedSum w l t = 0 :=
    (weighted_append w v).symm.trans hz
  have huT : Ternary u := fun i => ht (i.castAdd r)
  have htT : Ternary t := fun i => ht (Fin.natAdd l i)
  by_cases hu : u = 0
  · by_cases he : t = 0
    · funext i
      exact Fin.addCases (fun j => congrFun hu j) (fun j => congrFun he j) i
    · have hm := weighted_mem_nonzero w l r t htT he
      have hr0 : weightedSum w l t = 0 := by
        rw [hu, weighted_zero, zero_add] at hsum
        exact hsum
      have hmem : (0 : ℤ) ∈ (nonzeroSums w r l).map (fun z => -z) :=
        List.mem_map.mpr ⟨_, hm, by rw [hr0, neg_zero]⟩
      exact (hzero (List.mem_append.mpr (Or.inr hmem))).elim
  · have hm := weighted_mem_nonzero w 0 l u huT hu
    by_cases he : t = 0
    · have hl0 : weightedSum w 0 u = 0 := by
        rw [he, weighted_zero, add_zero] at hsum
        exact hsum
      rw [hl0] at hm
      exact (hzero (List.mem_append.mpr (Or.inl hm))).elim
    · have hR := weighted_mem_nonzero w l r t htT he
      have hmem : weightedSum w 0 u ∈ (nonzeroSums w r l).map (fun z => -z) :=
        List.mem_map.mpr ⟨_, hR, by omega⟩
      exact ((List.disjoint_left.mp (List.disjoint_of_nodup_append hn)) hm hmem).elim

/-- Fixed large integer base for a scalar linear combination of moments. -/
def keyWeight (k i : ℕ) : ℤ :=
  ∑ d ∈ range k, (16777216 : ℤ)^d * (i : ℤ)^d

/-- Zero low moments imply zero scalar key. No injectivity of the
mixed-radix encoding is required for the soundness direction. -/
theorem key_zero_of_vanish {k n : ℕ} (v : Fin n → ℤ) (h : LowVanish k v) :
    weightedSum (keyWeight k) 0 v = 0 := by
  simp only [weightedSum, zero_add, keyWeight, mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro d hd
  calc
    _ = (16777216 : ℤ)^d * moment v d := by
      unfold moment
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    _ = 0 := by rw [h d (mem_range.mp hd), mul_zero]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked4 : checked (keyWeight 4) 5 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked5 : checked (keyWeight 5) 7 8 = true := by decide +kernel

theorem noAxis4_11 : ¬ AxisSwitch 4 11 := by
  rintro ⟨v, ht, hz, hne⟩
  exact hne (checked_unique (keyWeight 4) 5 6 checked4 v ht (key_zero_of_vanish v hz))

theorem noAxis5_15 : ¬ AxisSwitch 5 15 := by
  rintro ⟨v, ht, hz, hne⟩
  exact hne (checked_unique (keyWeight 5) 7 8 checked5 v ht (key_zero_of_vanish v hz))

/-- Classical degree-11 height-one switching coefficients. -/
def a4 (i : Fin 12) : ℤ :=
  if i = 0 ∨ i = 4 ∨ i = 7 ∨ i = 11 then 1
  else if i = 1 ∨ i = 2 ∨ i = 9 ∨ i = 10 then -1 else 0

/-- Classical degree-15 height-one switching coefficients. -/
def a5 (i : Fin 16) : ℤ :=
  if i = 0 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 13 ∨ i = 14 then 1
  else if i = 1 ∨ i = 2 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 15 then -1 else 0

theorem axis4_witness : AxisSwitch 4 12 := by
  refine ⟨a4, ?_, ?_, ?_⟩
  · unfold Ternary
    decide
  · intro d hd
    have he : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases he with rfl | rfl | rfl | rfl <;> decide
  · intro h
    have e := congrFun h 0
    change (1 : ℤ) = 0 at e
    omega

theorem axis5_witness : AxisSwitch 5 16 := by
  refine ⟨a5, ?_, ?_, ?_⟩
  · unfold Ternary
    decide
  · intro d hd
    have he : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
    rcases he with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro h
    have e := congrFun h 0
    change (1 : ℤ) = 0 at e
    omega

/-- Exact rectangular threshold when four consecutive moments are observed. -/
theorem rectangle_four_iff (m n : ℕ) :
    RectangleSwitch 4 m n ↔ 12 ≤ m ∧ 12 ≤ n :=
  rectangle_threshold (by decide) axis4_witness noAxis4_11 m n

/-- Exact rectangular threshold when five consecutive moments are observed. -/
theorem rectangle_five_iff (m n : ℕ) :
    RectangleSwitch 5 m n ↔ 16 ≤ m ∧ 16 ≤ n :=
  rectangle_threshold (by decide) axis5_witness noAxis5_15 m n

#print axioms weighted_succ
#print axioms weighted_append
#print axioms weighted_zero
#print axioms weighted_mem
#print axioms weighted_mem_nonzero
#print axioms increasing_pairwise
#print axioms mergeFuel_perm
#print axioms sortFuel_perm
#print axioms checked_spec
#print axioms checked_unique
#print axioms key_zero_of_vanish
#print axioms checked4
#print axioms checked5
#print axioms noAxis4_11
#print axioms noAxis5_15
#print axioms axis4_witness
#print axioms axis5_witness
#print axioms rectangle_four_iff
#print axioms rectangle_five_iff

end MomentTomography
