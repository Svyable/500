/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the repository LICENSE.
Consumes the MIT donor excerpt in PrefixWindow.lean, with provenance
and full MIT notice preserved in this directory.
-/
import PrefixWindow
import Mathlib.Data.Set.Finite.Basic

/-!
# Exact unordered-pair deficit and the deletion boundary

The collision deficit of a finite sumset is exactly the least number
of unordered pairs that must be discarded to make the sum injective.
Selecting one representative per sum uses Mathlib's existing finite
surjectivity transversal. This concerns pair deletion, not point deletion.

The donor moving-window assembly has a finite old-index-loss tariff
and a converse in terms of subquadratic pair deficits. A separate
arithmetic-progression block control shows why one cannot infer a large
true Sidon subset from a small pair deficit by simple cardinality alone.
-/

open Filter Topology Finset

namespace QuasiSidonBudget

/-- The finite sumset over unordered pairs agrees with the ordered-product image.
Generalization of the donor's prefix image lemma. -/
theorem sumset_eq_product (a : ℕ → ℕ) (S : Finset ℕ) :
    S.sym2.image (pairSum a) = (S ×ˢ S).image (fun p => a p.1 + a p.2) := by
  ext z
  simp only [mem_image, mem_product]
  constructor
  · rintro ⟨p, hp, rfl⟩
    induction p using Sym2.ind with
    | h i j =>
      obtain ⟨hi, hj⟩ := Finset.mk_mem_sym2_iff.1 hp
      exact ⟨(i, j), ⟨hi, hj⟩, rfl⟩
  · rintro ⟨⟨i, j⟩, ⟨hi, hj⟩, rfl⟩
    exact ⟨s(i, j), Finset.mk_mem_sym2_iff.2 ⟨hi, hj⟩, rfl⟩

/-- Excess unordered pairs over distinct sums, including equal-index pairs. -/
def pairDeficit (a : ℕ → ℕ) (S : Finset ℕ) : ℕ :=
  S.sym2.card - (S.sym2.image (pairSum a)).card

/-- Any deletion making the retained pair-sum map injective pays at least the deficit. -/
theorem pairDeficit_le_bad (a : ℕ → ℕ) (S : Finset ℕ) (B : Finset (Sym2 ℕ))
    (hinj : Set.InjOn (pairSum a) ↑(S.sym2 \ B)) : pairDeficit a S ≤ B.card := by
  have h₁ : (S.sym2 \ B).card ≤ (S.sym2.image (pairSum a)).card := by
    rw [← card_image_of_injOn hinj]
    exact card_le_card (image_subset_image sdiff_subset)
  have h₂ := card_le_card_sdiff_add_card (s := S.sym2) (t := B)
  unfold pairDeficit
  omega

/-- A transversal of the sum fibers attains the precise pair deletion budget;
every original sum survives. -/
theorem optimal_pair_deletion (a : ℕ → ℕ) (S : Finset ℕ) :
    ∃ B : Finset (Sym2 ℕ), B ⊆ S.sym2 ∧ B.card = pairDeficit a S ∧
      Set.InjOn (pairSum a) ↑(S.sym2 \ B) ∧
      (S.sym2 \ B).image (pairSum a) = S.sym2.image (pairSum a) := by
  classical
  have hs : Set.SurjOn (pairSum a) ↑S.sym2 ↑(S.sym2.image (pairSum a)) := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := mem_image.1 hy
    exact ⟨x, hx, hxy⟩
  obtain ⟨R, hR, hi, he⟩ :=
    Finset.exists_subset_injOn_image_eq_of_surjOn (f := pairSum a)
      (↑S.sym2 : Set (Sym2 ℕ)) (S.sym2.image (pairSum a)) hs
  have hsub : R ⊆ S.sym2 := fun x hx => hR hx
  have hcard : R.card = (S.sym2.image (pairSum a)).card := by
    rw [← card_image_of_injOn hi, he]
  have hset : S.sym2 \ (S.sym2 \ R) = R := by
    ext x
    simp only [mem_sdiff]
    constructor
    · rintro ⟨hx, hn⟩
      by_contra hr
      exact hn ⟨hx, hr⟩
    · intro hx
      exact ⟨hsub hx, fun ht => ht.2 hx⟩
  refine ⟨S.sym2 \ R, sdiff_subset, ?_, ?_, ?_⟩
  · rw [card_sdiff_of_subset hsub, pairDeficit, hcard]
  · rw [hset]; exact hi
  · rw [hset]; exact he

/-- Exact minimum-budget characterization, not merely a sufficient condition. -/
theorem pairDeficit_le_iff (a : ℕ → ℕ) (S : Finset ℕ) (k : ℕ) :
    pairDeficit a S ≤ k ↔
      ∃ B : Finset (Sym2 ℕ), B ⊆ S.sym2 ∧ B.card ≤ k ∧
        Set.InjOn (pairSum a) ↑(S.sym2 \ B) := by
  constructor
  · intro h
    obtain ⟨B, hsub, hc, hi, _⟩ := optimal_pair_deletion a S
    exact ⟨B, hsub, hc.le.trans h, hi⟩
  · rintro ⟨B, _, hc, hi⟩
    exact (pairDeficit_le_bad a S B hi).trans hc

/-- Exact prefix deficit in the donor normalization. -/
def prefixDeficit (a : ℕ → ℕ) (N : ℕ) : ℕ :=
  (N + 1).choose 2 - (prefixSums a N).card

theorem prefixDeficit_eq_pairDeficit (a : ℕ → ℕ) (N : ℕ) :
    prefixDeficit a N = pairDeficit a (range N) := by
  rw [prefixDeficit, pairDeficit, card_sym2, card_range, prefixSums_eq_image_sym2]

/-- Old-index omission and bad-pair deletion are separate charges.
This follows from the donor's finite inequality without assuming that
an omitted index consumes only one unordered pair. -/
theorem prefixDeficit_le_old_bad (a : ℕ → ℕ) (N : ℕ) (S : Finset ℕ) (hS : S ⊆ range N)
    (B : Finset (Sym2 ℕ)) (hinj : Set.InjOn (pairSum a) ↑(S.sym2 \ B)) :
    prefixDeficit a N ≤ ((N + 1).choose 2 - (S.card + 1).choose 2) + B.card := by
  have h₁ := card_prefixSums_ge a N S hS B hinj
  have h₂ : S.sym2.card ≤ (range N).sym2.card :=
    card_le_card (Finset.sym2_mono hS)
  rw [card_sym2, card_sym2, card_range] at h₂
  unfold prefixDeficit
  omega

/-- The donor limit has an exact converse: it is equivalent to subquadratic
deletion of unordered pairs in the full prefix, without deleting indices.
No strict monotonicity or quadratic growth is assumed for this equivalence. -/
theorem quasi_iff_sparse_pair_deletion (a : ℕ → ℕ) :
    Tendsto (fun N : ℕ => ((prefixSums a N).card : ℝ) / (N : ℝ)^2) atTop
        (𝓝 (1/2 : ℝ)) ↔
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∃ B : Finset (Sym2 ℕ),
      B ⊆ (range N).sym2 ∧ (B.card : ℝ) ≤ ε * (N : ℝ)^2 ∧
        Set.InjOn (pairSum a) ↑((range N).sym2 \ B) := by
  constructor
  · intro h ε hε
    rw [Metric.tendsto_atTop] at h
    obtain ⟨N₀, hN₀⟩ := h (ε / 2) (by positivity)
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / ε)
    apply eventually_atTop.2
    refine ⟨max (max N₀ N₁) 1, fun N hN => ?_⟩
    have h0 : N₀ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
    have h1 : N₁ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
    have hpos : 1 ≤ N := (le_max_right _ _).trans hN
    have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast hpos
    have hN2 : (0 : ℝ) < (N : ℝ)^2 := by positivity
    have hdist := hN₀ N h0
    rw [Real.dist_eq, abs_lt] at hdist
    have hlo : (1 / 2 : ℝ) - ε / 2 < ((prefixSums a N).card : ℝ) / (N : ℝ)^2 := by linarith [hdist.1]
    have hlo' := (lt_div_iff₀ hN2).1 hlo
    have hNε : 1 / ε < (N : ℝ) := hN₁.trans_le (by exact_mod_cast h1)
    have hmul : 1 < ε * (N : ℝ) := by
      have := (div_lt_iff₀ hε).1 hNε
      linarith
    have hlinear : (N : ℝ) ≤ ε * (N : ℝ)^2 := by
      have hm := mul_le_mul_of_nonneg_right hmul.le (show (0 : ℝ) ≤ N from Nat.cast_nonneg _)
      nlinarith
    obtain ⟨B, hB, hc, hinj, _⟩ := optimal_pair_deletion a (range N)
    rw [← prefixDeficit_eq_pairDeficit, prefixDeficit] at hc
    have hc' : (B.card : ℝ) = (((N+1).choose 2 : ℕ) : ℝ) - (prefixSums a N).card := by
      rw [hc, Nat.cast_sub (card_prefixSums_le a N)]
    rw [choose_two_real] at hc'
    exact ⟨B, hB, by nlinarith, hinj⟩
  · intro h
    apply tendsto_of_good_pairs
    intro ε hε
    filter_upwards [h ε hε] with N hN
    obtain ⟨B, _, hc, hinj⟩ := hN
    refine ⟨range N, Subset.rfl, B, ?_, hc, hinj⟩
    rw [card_range]
    have : 0 ≤ ε * (N : ℝ) := by positivity
    linarith

/-- Oriented ordered bad-pair counts control the actual unordered bad
pairs of a moving finite window. Its orientation uses a level comparison,
not an assumption that all levels or all values are disjoint. -/
theorem unordered_bad_window (levels : ℕ → Finset ℕ) (lev : ℕ → ℕ)
    (Good : Sym2 ℕ → Prop) [DecidablePred Good] (J : ℕ) (ε : ℝ) (L l : ℕ)
    (hL : L + J ≤ l)
    (hb : ∀ l, L ≤ l → ∀ m, l ≤ m + J → m ≤ l →
      ((((levels l) ×ˢ (levels m)).filter fun p : ℕ × ℕ => ¬ Good s(p.1, p.2)).card : ℝ) ≤ ε * 4 ^ l)
    (S : Finset ℕ)
    (hS : ∀ i ∈ S, i ∈ levels (lev i) ∧ l ≤ lev i + J ∧ lev i ≤ l) :
    ((S.sym2.filter fun p => ¬ Good p).card : ℝ) ≤ (J+1)^2 * (ε * 4^l) := by
  let P := (S ×ˢ S).filter fun p : ℕ × ℕ => lev p.2 ≤ lev p.1 ∧ ¬ Good s(p.1,p.2)
  have hsub : S.sym2.filter (fun p => ¬ Good p) ⊆ P.image (fun p => s(p.1,p.2)) := by
    intro z hz
    rw [mem_filter] at hz
    obtain ⟨hs, hbad⟩ := hz
    induction z using Sym2.ind with
    | _ i j =>
      rw [mk_mem_sym2_iff] at hs
      rcases le_total (lev j) (lev i) with h | h
      · exact mem_image.2 ⟨(i,j), by simp [P,hs.1,hs.2,h,hbad], rfl⟩
      · refine mem_image.2 ⟨(j,i), ?_, Sym2.eq_swap⟩
        rw [Sym2.eq_swap] at hbad
        simp [P,hs.1,hs.2,h,hbad]
  have hp : (P.card : ℝ) ≤ (J+1)^2 * (ε * 4^l) :=
    card_bad_window levels Good J ε L l hL hb P (by
      intro p hp
      simp only [P, mem_filter, mem_product] at hp
      obtain ⟨h₁,h₁',h₁''⟩ := hS p.1 hp.1.1
      obtain ⟨h₂,h₂',h₂''⟩ := hS p.2 hp.1.2
      exact ⟨lev p.1, lev p.2, h₁, h₂, h₂', hp.2.1, h₁'', hp.2.2⟩)
  exact (show ((S.sym2.filter fun p => ¬ Good p).card : ℝ) ≤ P.card by
    exact_mod_cast (card_le_card hsub).trans card_image_le).trans hp

/-- A true Sidon subset cannot include an entire three-term progression. -/
theorem no_AP_triple (S : Finset ℕ)
    (hsid : Set.InjOn (pairSum id) ↑S.sym2) {x y z : ℕ} (hne : x ≠ y)
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (he : x+z=y+y) : False := by
  have h := hsid (Finset.mk_mem_sym2_iff.2 ⟨hx,hz⟩)
    (Finset.mk_mem_sym2_iff.2 ⟨hy,hy⟩) he
  rcases (Sym2.mk_eq_mk_iff (p := (x,z)) (q := (y,y))).1 h with h | h
  · exact hne (congrArg Prod.fst h)
  · exact hne (congrArg Prod.fst h)

/-- If m arithmetic-progression triples cover a finite true Sidon subset,
then it has at most 2m points. No disjointness assumption is needed.
This is a point-deletion obstruction, unlike pair collision deficit. -/
theorem AP_blocks_cap (m : ℕ) (b : Fin m → Fin 3 → ℕ)
    (hne : ∀ i, b i 0 ≠ b i 1) (hap : ∀ i, b i 0+b i 2=b i 1+b i 1)
    (S : Finset ℕ) (hcover : ∀ x ∈ S, ∃ i j, b i j = x)
    (hsid : Set.InjOn (pairSum id) ↑S.sym2) : S.card ≤ 2*m := by
  classical
  have hmissing (i : Fin m) : ∃ j : Fin 3, b i j ∉ S := by
    by_contra! h
    exact no_AP_triple S hsid (hne i) (h 0) (h 1) (h 2) (hap i)
  let R : Fin m → Finset ℕ := fun i =>
    ((univ : Finset (Fin 3)).erase (Classical.choose (hmissing i))).image (b i)
  have hsub : S ⊆ (univ : Finset (Fin m)).biUnion R := by
    intro x hx
    obtain ⟨i,j,rfl⟩ := hcover x hx
    refine mem_biUnion.2 ⟨i, mem_univ _, mem_image.2 ⟨j, ?_, rfl⟩⟩
    refine mem_erase.2 ⟨?_,mem_univ _⟩
    intro he
    exact Classical.choose_spec (hmissing i) (he ▸ hx)
  have hR (i : Fin m) : (R i).card ≤ 2 := by
    unfold R
    refine card_image_le.trans ?_
    simp [card_erase_of_mem (mem_univ _)]
  calc S.card ≤ ((univ : Finset (Fin m)).biUnion R).card := card_le_card hsub
    _ ≤ ∑ i ∈ univ, (R i).card := card_biUnion_le
    _ ≤ ∑ _i : Fin m, (2 : ℕ) := sum_le_sum fun i _ => hR i
    _ = 2*m := by simp [mul_comm]

/-- Two actual separated base-five digit blocks, each a three-term progression. -/
def twoBlocks : Finset ℕ := {1,6,11,25,150,275}

/-- Only two unordered pair collisions are lost, out of 21 pairs. -/
theorem two_block_deficit : pairDeficit id twoBlocks = 2 := by
  rw [pairDeficit, card_sym2, sumset_eq_product]
  decide

private def blockMark (i : Fin 2) (j : Fin 3) : ℕ := 5^(2*i.val) + j.val*5^(2*i.val+1)

/-- Nevertheless, at most four of the six original marks can form a true Sidon set. -/
theorem two_block_cap (S : Finset ℕ) (hS : S ⊆ twoBlocks)
    (hsid : Set.InjOn (pairSum id) ↑S.sym2) : S.card ≤ 4 := by
  apply AP_blocks_cap 2 blockMark _ _ S _ hsid
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro x hx
    have hx' := hS hx
    simp [twoBlocks] at hx'
    rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0,0,by decide⟩
    · exact ⟨0,1,by decide⟩
    · exact ⟨0,2,by decide⟩
    · exact ⟨1,0,by decide⟩
    · exact ⟨1,1,by decide⟩
    · exact ⟨1,2,by decide⟩

/-- Four marks are attainable, so the separated two-block obstruction is sharp. -/
theorem two_block_sharp :
    ∃ S : Finset ℕ, S ⊆ twoBlocks ∧ S.card = 4 ∧ Set.InjOn (pairSum id) ↑S.sym2 := by
  refine ⟨{1,6,25,150}, by decide, by decide, ?_⟩
  apply card_image_iff.1
  rw [card_sym2, sumset_eq_product]
  decide

end QuasiSidonBudget

#print axioms QuasiSidonBudget.sumset_eq_product
#print axioms QuasiSidonBudget.pairDeficit_le_bad
#print axioms QuasiSidonBudget.optimal_pair_deletion
#print axioms QuasiSidonBudget.pairDeficit_le_iff
#print axioms QuasiSidonBudget.prefixDeficit_eq_pairDeficit
#print axioms QuasiSidonBudget.prefixDeficit_le_old_bad
#print axioms QuasiSidonBudget.quasi_iff_sparse_pair_deletion
#print axioms QuasiSidonBudget.unordered_bad_window
#print axioms QuasiSidonBudget.no_AP_triple
#print axioms QuasiSidonBudget.AP_blocks_cap
#print axioms QuasiSidonBudget.two_block_deficit
#print axioms QuasiSidonBudget.two_block_cap
#print axioms QuasiSidonBudget.two_block_sharp
