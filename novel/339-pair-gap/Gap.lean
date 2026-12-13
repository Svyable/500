module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Range
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

/-!
A negative answer to Question 6.2 of Bence-Muk, arXiv:2612.17085v1.
Vertices are numbered from zero. An edge is a finset in (range n).powersetCard r.
-/
namespace MatchingGap
open Finset
open scoped Classical

abbrev Edge := Finset ℕ

def height (e : Edge) (t : ℕ) : ℕ := (e ∩ range t).card

def Pass (A : ℕ → ℕ → Bool) (n : ℕ) (e : Edge) : Prop :=
  ∀ t, 0 < t → t ≤ n → A t (height e t) = true

noncomputable def flag (P : Prop) : ℕ := if P then 1 else 0

def count (A : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | n+1, k => if A (n+1) k then count A n k + (if k = 0 then 0 else count A n (k-1)) else 0

private theorem final_test (A : ℕ → ℕ → Bool) {n k : ℕ} {e : Edge}
    (he : e ∈ (range (n+1)).powersetCard k) :
    Pass A (n+1) e ↔ Pass A n e ∧ A (n+1) k = true := by
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp he
  have z : height e (n+1) = k := by rw [height, inter_eq_left.mpr hs, hc]
  constructor
  · intro h
    exact ⟨fun t ht ht' => h t ht (by omega), z ▸ h (n+1) (by omega) le_rfl⟩
  · rintro ⟨h, f⟩ t ht ht'
    by_cases u : t = n+1
    · rw [u, z]; exact f
    · exact h t ht (by omega)

private theorem early (A : ℕ → ℕ → Bool) (n : ℕ) (e : Edge) :
    Pass A n (insert n e) ↔ Pass A n e := by
  have eq : ∀ t ≤ n, height (insert n e) t = height e t := by
    intro t ht
    rw [height, height, insert_inter_of_notMem (by simpa using ht : n ∉ range t)]
  exact ⟨fun h t ht hl => eq t hl ▸ h t ht hl, fun h t ht hl => by rw [eq t hl]; exact h t ht hl⟩

private theorem split_sum (f : Edge → ℕ) (n k : ℕ)
    (hf : ∀ e, f (insert n e) = f e) :
    (∑ e ∈ (range (n+1)).powersetCard (k+1), f e) =
      (∑ e ∈ (range n).powersetCard (k+1), f e) +
      ∑ e ∈ (range n).powersetCard k, f e := by
  rw [range_add_one, powersetCard_succ_insert notMem_range_self]
  have hn : ∀ {j} {e : Edge}, e ∈ (range n).powersetCard j → n ∉ e :=
    fun h h' => notMem_range_self ((mem_powersetCard.mp h).1 h')
  rw [sum_union, sum_image]
  · simp_rw [hf]
  · intro e he g hg h
    simpa only [erase_insert (hn he), erase_insert (hn hg)] using congrArg (fun s : Edge => s.erase n) h
  · apply disjoint_left.mpr
    intro e he hi
    obtain ⟨s, _, rfl⟩ := mem_image.mp hi
    exact hn he (mem_insert_self _ _)

/-- Count all r-sets meeting arbitrary prefix tests by one-dimensional recursion. -/
theorem count_correct (A : ℕ → ℕ → Bool) (n k : ℕ) :
    (∑ e ∈ (range n).powersetCard k, flag (Pass A n e)) = count A n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rw [powersetCard_zero, sum_singleton]; simp [count, flag, Pass]
    | succ k =>
      have h : (range 0).powersetCard (k+1) = ∅ := by
        ext e
        simp only [mem_powersetCard, range_zero, subset_empty, notMem_empty, iff_false]
        rintro ⟨rfl, he⟩
        simp at he
      rw [h, sum_empty, count, ite_eq_right (by omega)]
  | succ n ih =>
    rw [count]
    by_cases h : A (n+1) k = true
    · rw [ite_eq_left h]
      trans ∑ e ∈ (range (n+1)).powersetCard k, flag (Pass A n e)
      · exact sum_congr rfl fun e he => by rw [final_test A he, and_iff_left h]
      cases k with
      | zero => simpa using ih 0
      | succ k =>
        rw [split_sum _ n k (fun e => by rw [early]), ih, ih]
        simp
    · rw [ite_eq_right h]
      apply sum_eq_zero
      intro e he
      rw [final_test A he]
      simp [flag, h]

def threshold (t k : ℕ) : Bool := decide (3*k ≤ t)
def safe (b : ℕ → ℕ) (t k : ℕ) : Bool := decide (t < 2*b t + k)
def corridor (b : ℕ → ℕ) (t k : ℕ) : Bool := safe b t k && decide (k < b t)

def Bonus (b : ℕ → ℕ) (n : ℕ) (e : Edge) : Prop :=
  Pass (safe b) n e ∧ ∃ t, 0 < t ∧ t ≤ n ∧ b t ≤ height e t

/-- Weights in thirds. The second unit requires both a lower barrier
at all times and an upper barrier crossing at some time. -/
noncomputable def score (b : ℕ → ℕ) (n : ℕ) (e : Edge) : ℕ :=
  flag (¬ Pass threshold n e) + flag (Bonus b n e)

theorem objective (b : ℕ → ℕ) (n r : ℕ) :
    (∑ e ∈ (range n).powersetCard r, score b n e) +
      count threshold n r + count (corridor b) n r = n.choose r + count (safe b) n r := by
  have point (e : Edge) : score b n e + flag (Pass threshold n e) +
      flag (Pass (corridor b) n e) = 1 + flag (Pass (safe b) n e) := by
    have iff' : Pass (corridor b) n e ↔ Pass (safe b) n e ∧ ¬ Bonus b n e := by
      constructor
      · intro h
        refine ⟨fun t ht hl => (Bool.and_eq_true_iff.mp (h t ht hl)).1, ?_⟩
        rintro ⟨_, t, ht, hl, hu⟩
        exact (Nat.not_lt.mpr hu) (of_decide_eq_true (Bool.and_eq_true_iff.mp (h t ht hl)).2)
      · rintro ⟨hs, hb⟩ t ht hl
        refine Bool.and_eq_true_iff.mpr ⟨hs t ht hl, decide_eq_true ?_⟩
        exact Nat.lt_of_not_le fun h => hb ⟨hs, t, ht, hl, h⟩
    have sub : Bonus b n e → Pass (safe b) n e := And.left
    rw [score, iff']
    unfold flag
    split_ifs <;> first | omega | tauto
  have h := sum_congr (s₁ := (range n).powersetCard r) rfl (fun e _ => point e)
  simp only [sum_add_distrib, count_correct, sum_const, nsmul_eq_mul, Nat.cast_id, mul_one,
    card_powersetCard, card_range] at h
  exact h

/-- u is shifted to the right of v, tested by initial segments. -/
def RightOf (u v : Edge) : Prop := ∀ t, height u t ≤ height v t

private theorem flag_mono {P Q : Prop} (h : P → Q) : flag P ≤ flag Q := by
  unfold flag
  split_ifs <;> first | omega | tauto

theorem shift (b : ℕ → ℕ) (n : ℕ) {u v : Edge} (h : RightOf u v) :
    score b n u ≤ score b n v := by
  apply Nat.add_le_add
  · apply flag_mono
    intro hu hv
    apply hu
    intro t ht hl
    have hp : 3 * height v t ≤ t := of_decide_eq_true (hv t ht hl)
    exact decide_eq_true (le_trans (Nat.mul_le_mul_left _ (h t)) hp)
  · apply flag_mono
    rintro ⟨hs, t, ht, hl, hc⟩
    refine ⟨?_, t, ht, hl, hc.trans (h t)⟩
    intro i hi hi'
    have hp : i < 2*b i + height u i := of_decide_eq_true (hs i hi hi')
    exact decide_eq_true (lt_of_lt_of_le hp (Nat.add_le_add_left (h i) _))

theorem forbidden (b : ℕ → ℕ) (n : ℕ) {e : Edge} (h : Pass threshold n e) :
    score b n e = 0 := by
  have hb : ¬ Bonus b n e := by
    rintro ⟨hs, t, ht, hl, hc⟩
    have h₁ : 3 * height e t ≤ t := of_decide_eq_true (h t ht hl)
    have h₂ : t < 2*b t + height e t := of_decide_eq_true (hs t ht hl)
    omega
  simp [score, flag, h, hb]

theorem capped (b : ℕ → ℕ) (n : ℕ) (e : Edge) : score b n e ≤ 2 := by
  unfold score flag
  split_ifs <;> omega

private theorem prefix_union {a c : Edge} (h : Disjoint a c) (t : ℕ) :
    height (a ∪ c) t = height a t + height c t := by
  unfold height
  rw [union_inter_distrib_right, card_union_of_disjoint]
  exact disjoint_of_subset_left inter_subset_left (disjoint_of_subset_right inter_subset_left h)

/-- In fact every pair satisfying the necessary prefix capacities is covered. -/
theorem capacity (b : ℕ → ℕ) (n : ℕ) {e c : Edge}
    (hp : ∀ t, 2 * height e t + height c t ≤ t) :
    score b n e + score b n c ≤ 3 := by
  have incompatible : ¬ (Bonus b n e ∧ Bonus b n c) := by
    rintro ⟨⟨_, t, ht, hl, hu⟩, hs, _⟩
    have hw : t < 2*b t + height c t := of_decide_eq_true (hs t ht hl)
    have := hp t
    omega
  unfold score flag
  split_ifs <;> first | omega | tauto

theorem pair (b : ℕ → ℕ) (n : ℕ) {e c u v : Edge} (hu : RightOf e u) (hv : RightOf e v)
    (huv : Disjoint u v) (huc : Disjoint u c) (hvc : Disjoint v c) :
    score b n e + score b n c ≤ 3 := by
  apply capacity
  intro t
  have z : height (u ∪ v ∪ c) t ≤ t :=
    (card_le_card inter_subset_right).trans (card_range t).le
  rw [prefix_union (disjoint_union_left.mpr ⟨huc, hvc⟩), prefix_union huv] at z
  have := hu t
  have := hv t
  omega

/-- Coordinatewise comparison of two listings implies the prefix comparison.
In the paper both listings are strictly increasing. -/
theorem rightOf_image {r : ℕ} {u v : ℕ → ℕ}
    (hv : Set.InjOn v ↑(range r)) (h : ∀ i < r, v i ≤ u i) :
    RightOf ((range r).image u) ((range r).image v) := by
  intro t
  unfold height
  rw [← filter_mem_eq_inter, ← filter_mem_eq_inter, filter_image, filter_image]
  refine card_image_le.trans ?_
  rw [card_image_iff.mpr (hv.mono (filter_subset _ _))]
  apply card_le_card
  intro i hi
  obtain ⟨hi, hit⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi, mem_range.mpr (lt_of_le_of_lt (h i (mem_range.mp hi)) (mem_range.mp hit))⟩

def tau (r : ℕ) : Edge := (range r).image (fun i => 3*i+2)

theorem tau_test {r : ℕ} {e : Edge} (h : RightOf e (tau r)) (n : ℕ) :
    Pass threshold n e := by
  intro t _ _
  have bound : height (tau r) t ≤ t / 3 := by
    rw [height, tau, ← filter_mem_eq_inter, filter_image]
    refine card_image_le.trans ((card_le_card ?_).trans (card_range (t/3)).le)
    intro i hi
    have := mem_range.mp (mem_filter.mp hi).2
    rw [mem_range]
    omega
  exact decide_eq_true (by have := (h t).trans bound; omega : 3 * height e t ≤ t)

/-- All four row types of Lemma 4.1 and the box constraints. We prove them
on all finite subsets, so in particular on the uniform layer in the objective. -/
structure Feasible (r : ℕ) (x : Edge → ℚ) : Prop where
  box : ∀ e, 0 ≤ x e ∧ x e ≤ 1
  S : ∀ u v, RightOf u v → x u ≤ x v
  T : ∀ e, RightOf e (tau r) → x e = 0
  M : ∀ a b c, Disjoint a b → Disjoint a c → Disjoint b c → x a + x b + x c ≤ 2
  P : ∀ e c a b, RightOf e a → RightOf e b → Disjoint a b → Disjoint a c →
    Disjoint b c → x e + x c ≤ 1

noncomputable def weight (b : ℕ → ℕ) (n : ℕ) (e : Edge) : ℚ := (score b n e : ℚ) / 3

theorem feasible (b : ℕ → ℕ) (n r : ℕ) : Feasible r (weight b n) := by
  have hp : (0 : ℚ) < 3 := by decide
  constructor
  · intro e
    refine ⟨div_nonneg (Nat.cast_nonneg _) hp.le, (div_le_iff₀ hp).mpr ?_⟩
    rw [one_mul, ← Nat.cast_ofNat (n := 3), Nat.cast_le]
    exact (capped b n e).trans (by decide)
  · intro u v h
    exact (div_le_div_iff_of_pos_right hp).mpr (Nat.cast_le.mpr (shift b n h))
  · intro e h
    rw [weight, forbidden b n (tau_test h n), Nat.cast_zero, zero_div]
  · intro a c d _ _ _
    unfold weight
    rw [← add_div, ← add_div, div_le_iff₀ hp, ← Nat.cast_add, ← Nat.cast_add]
    have z : score b n a + score b n c + score b n d ≤ 6 := by
      have := capped b n a
      have := capped b n c
      have := capped b n d
      omega
    exact (Nat.cast_le.mpr z).trans (by decide +kernel)
  · intro e c u v hu hv h₁ h₂ h₃
    unfold weight
    rw [← add_div, div_le_iff₀ hp, ← Nat.cast_add, one_mul, ← Nat.cast_ofNat (n := 3)]
    exact Nat.cast_le.mpr (pair b n hu hv h₁ h₂ h₃)

theorem beats (b : ℕ → ℕ) (n r : ℕ)
    (h : 3 * (n.choose r - (n-2).choose r) +
        count threshold n r + count (corridor b) n r < n.choose r + count (safe b) n r) :
    ((n.choose r - (n-2).choose r : ℕ) : ℚ) <
      ∑ e ∈ (range n).powersetCard r, weight b n e := by
  have hz := objective b n r
  have z : (n.choose r - (n-2).choose r) * 3 <
      ∑ e ∈ (range n).powersetCard r, score b n e := by omega
  unfold weight
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul, ← Nat.cast_sum, ← div_eq_mul_inv, lt_div_iff₀ (by decide : (0 : ℚ) < 3)]
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_lt (α := ℚ)).mpr z

def barrier (t : ℕ) : ℕ :=
  ([1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 5, 6, 6, 7, 7, 7,
    8, 8, 9, 9, 9, 10, 10, 11, 11, 11, 12, 12, 12, 13, 13, 13,
    14, 14, 15, 15, 15, 16, 16, 16, 17, 17, 17, 18, 18, 19, 19, 19,
    20, 20, 20, 21, 21, 21, 22, 22, 22, 23, 23, 23, 24, 24, 25, 25,
    25, 26, 26, 26, 27, 27, 27, 28, 28, 28, 29, 29, 29, 30, 30, 30,
    31, 31, 31, 32, 32, 32, 33, 33, 33, 34, 34, 34, 35, 35, 35, 36,
    36, 36, 37, 37, 37, 38, 38, 38, 39, 39, 39, 40, 40, 40, 41, 41,
    41, 42, 42, 42, 43, 43, 43, 44, 44, 44, 45, 45, 45, 45, 46, 46,
    46, 47, 47, 47, 48, 48, 48, 49, 49, 49, 50, 50, 50, 50, 51, 51,
    51, 52, 52, 52, 52, 53, 53, 53, 54, 54, 54, 54, 55, 55, 55, 56,
    56, 56, 56, 57, 57, 57, 57, 57, 57, 57] : List ℕ)[t]?.getD (t+1)

set_option maxHeartbeats 10000000
set_option maxRecDepth 10000
def excess : ℕ := 1125118151816655056557764597402977360461987

theorem numeric : 3 * (Nat.choose 169 56 - Nat.choose 167 56) + excess +
    count threshold 169 56 + count (corridor barrier) 169 56 =
    Nat.choose 169 56 + count (safe barrier) 169 56 := by decide +kernel

/-- The sum of the scores is three times the LP objective. -/
theorem exact_score :
    (∑ e ∈ (range 169).powersetCard 56, score barrier 169 e) =
    3 * (Nat.choose 169 56 - Nat.choose 167 56) + excess :=
  Nat.add_right_cancel (Nat.add_right_cancel ((objective barrier 169 56).trans numeric.symm))

private theorem strict_numeric : 3 * (Nat.choose 169 56 - Nat.choose 167 56) +
    count threshold 169 56 + count (corridor barrier) 169 56 <
    Nat.choose 169 56 + count (safe barrier) 169 56 := by
  rw [← numeric]
  exact Nat.add_lt_add_right (Nat.add_lt_add_right (Nat.lt_add_of_pos_right
    (by decide : 0 < excess)) _) _

/-- The rank-56 base LP has a rational feasible point strictly above
the 2-star. This refutes the universal tightness in Question 6.2. -/
theorem rank56 : ∃ x : Edge → ℚ, Feasible 56 x ∧
    ((Nat.choose 169 56 - Nat.choose 167 56 : ℕ) : ℚ) <
      ∑ e ∈ (range 169).powersetCard 56, x e :=
  ⟨weight barrier 169, feasible barrier 169 56, beats barrier 169 56 strict_numeric⟩

theorem not_tight : ¬ ∀ r : ℕ, 2 ≤ r → ∀ x : Edge → ℚ, Feasible r x →
    (∑ e ∈ (range (3*r+1)).powersetCard r, x e) ≤
      ((Nat.choose (3*r+1) r - Nat.choose (3*r-1) r : ℕ) : ℚ) := by
  obtain ⟨x, hx, hgt⟩ := rank56
  exact fun h => (not_le.mpr hgt) (h 56 (by decide) x hx)

end MatchingGap
