/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import CellLedger
import Mathlib.Data.Finset.Powerset

/-!
# Quantitative overlap ledger

A shared output has one unit of cross-cell deficit per excess tag, but
pairwise intersection charging counts every pair of tags. The precise
comparison depends on output multiplicity, not on the total number of cells.
-/

open Finset

namespace QuasiSidonBudget

section Multiplicity

variable {α β κ : Type*} [DecidableEq β] [DecidableEq κ]

/-- Tags whose cell images actually contain the output. -/
def outputTags (P : Finset α) (f : α → β) (tag : α → κ) (y : β) : Finset κ :=
  (P.image tag).filter fun k => y ∈ cellImage P f tag k

/-- Number of distinct tags present at one output (not input multiplicity). -/
def tagMultiplicity (P : Finset α) (f : α → β) (tag : α → κ) (y : β) : ℕ :=
  (outputTags P f tag y).card

/-- Each unordered pair of distinct tags meeting at an output is charged once. -/
def overlapCharge (P : Finset α) (f : α → β) (tag : α → κ) : ℕ :=
  ∑ y ∈ P.image f, (tagMultiplicity P f tag y).choose 2

private theorem mem_outputTags (P : Finset α) (f : α → β) (tag : α → κ) (y : β) (k : κ) :
    k ∈ outputTags P f tag y ↔ (k,y) ∈ taggedImage P f tag := by
  constructor
  · intro h
    obtain ⟨_, hy⟩ := mem_filter.1 h
    obtain ⟨a, ha, hf⟩ := mem_image.1 hy
    obtain ⟨ha, ht⟩ := mem_filter.1 ha
    exact mem_image.2 ⟨a,ha,Prod.ext ht hf⟩
  · intro h
    obtain ⟨a, ha, he⟩ := mem_image.1 h
    have ht : tag a = k := congrArg Prod.fst he
    have hf : f a = y := congrArg Prod.snd he
    exact mem_filter.2 ⟨mem_image.2 ⟨a,ha,ht⟩,mem_image.2 ⟨a,mem_filter.2 ⟨ha,ht⟩,hf⟩⟩

theorem tagMultiplicity_pos (P : Finset α) (f : α → β) (tag : α → κ) {y : β}
    (hy : y ∈ P.image f) : 0 < tagMultiplicity P f tag y := by
  obtain ⟨a,ha,rfl⟩ := mem_image.1 hy
  apply card_pos.2
  exact ⟨tag a,(mem_outputTags P f tag _ _).2 (mem_image.2 ⟨a,ha,rfl⟩)⟩

/-- Count the tagged image by output fibers instead of tag fibers. -/
theorem taggedImage_card_by_output (P : Finset α) (f : α → β) (tag : α → κ) :
    (taggedImage P f tag).card = ∑ y ∈ P.image f, tagMultiplicity P f tag y := by
  rw [card_eq_sum_card_image Prod.snd (taggedImage P f tag), taggedImage_snd]
  apply sum_congr rfl
  intro y _
  have he : (taggedImage P f tag).filter (fun z => z.2 = y) =
      (outputTags P f tag y).image (fun k => (k,y)) := by
    ext z
    constructor
    · intro hz
      obtain ⟨hz,hy⟩ := mem_filter.1 hz
      exact mem_image.2 ⟨z.1,(mem_outputTags P f tag y z.1).2 (by
        rw [← hy]; exact hz),Prod.ext rfl hy.symm⟩
    · intro hz
      obtain ⟨k,hk,rfl⟩ := mem_image.1 hz
      exact mem_filter.2 ⟨(mem_outputTags P f tag y k).1 hk,rfl⟩
  rw [he, tagMultiplicity]
  exact card_image_of_injOn (fun _ _ _ _ h => congrArg Prod.fst h)

/-- Exact cross deficit as the sum of excess output-tag multiplicities. -/
theorem crossDeficit_eq_sum_excess (P : Finset α) (f : α → β) (tag : α → κ) :
    crossDeficit P f tag = ∑ y ∈ P.image f, (tagMultiplicity P f tag y - 1) := by
  rw [crossDeficit, mapDeficit, taggedImage_snd, taggedImage_card_by_output]
  have h : (∑ y ∈ P.image f, (tagMultiplicity P f tag y - 1)) + (P.image f).card =
    ∑ y ∈ P.image f, tagMultiplicity P f tag y := by
    calc
      _ = (∑ y ∈ P.image f, (tagMultiplicity P f tag y - 1)) + ∑ _y ∈ P.image f, (1 : ℕ) := by simp
      _ = ∑ y ∈ P.image f, ((tagMultiplicity P f tag y - 1) + 1) := by rw [sum_add_distrib]
      _ = _ := sum_congr rfl fun y hy => Nat.sub_add_cancel (tagMultiplicity_pos P f tag hy)
  omega

/-- Equivalent intersection-pair tariff, counting a two-element tag subset
rather than an ordered pair. Its inner count is the cardinality of the
intersection of the two cell images. -/
theorem overlapCharge_eq_pair_intersections (P : Finset α) (f : α → β) (tag : α → κ) :
    overlapCharge P f tag =
      ∑ u ∈ (P.image tag).powersetCard 2,
        ((P.image f).filter fun y => u ⊆ outputTags P f tag y).card := by
  classical
  unfold overlapCharge tagMultiplicity
  simp_rw [← card_powersetCard]
  have he (y : β) :
      (outputTags P f tag y).powersetCard 2 =
        ((P.image tag).powersetCard 2).filter
          (fun u => u ⊆ outputTags P f tag y) := by
    ext u
    simp only [mem_powersetCard, mem_filter]
    constructor
    · rintro ⟨h,hc⟩
      exact ⟨⟨h.trans filter_subset,hc⟩,h⟩
    · rintro ⟨⟨_,hc⟩,h⟩
      exact ⟨h,hc⟩
  simp_rw [he, card_eq_sum_ones, sum_filter]
  exact sum_comm

/-- Scalar triangular arithmetic, avoiding truncated division. -/
private theorem twice_choose_two (r : ℕ) : 2 * r.choose 2 = r * (r-1) := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.mul_add, ih]
    cases r with
    | zero => decide
    | succ r => simp only [Nat.succ_sub_one]; ring

private theorem excess_le_choose (r : ℕ) : r-1 ≤ r.choose 2 := by
  have h := twice_choose_two r
  rcases r with _ | r
  · decide
  rcases r with _ | r
  · decide
  have hm := Nat.mul_le_mul_right (r+1) (show 2 ≤ r+2 by omega)
  simp only [Nat.succ_sub_one] at h ⊢
  omega

private theorem choose_eq_excess_iff (r : ℕ) : r.choose 2 = r-1 ↔ r ≤ 2 := by
  have h := twice_choose_two r
  constructor
  · intro he
    by_contra hn
    have hr : 3 ≤ r := by omega
    have hm := Nat.mul_le_mul_right (r-1) hr
    rw [he] at h
    omega
  · intro hr
    interval_cases r <;> decide

/-- Each excess tag is paid at most once by the pairwise intersection ledger. -/
theorem crossDeficit_le_overlapCharge (P : Finset α) (f : α → β) (tag : α → κ) :
    crossDeficit P f tag ≤ overlapCharge P f tag := by
  rw [crossDeficit_eq_sum_excess, overlapCharge]
  exact sum_le_sum fun y _ => excess_le_choose (tagMultiplicity P f tag y)

/-- A uniform cap M on actual output multiplicity bounds the overcharge:
2C ≤ M D, with no assumption of disjoint cells. -/
theorem twice_overlapCharge_le_cap_mul (P : Finset α) (f : α → β) (tag : α → κ) (M : ℕ)
    (hM : ∀ y ∈ P.image f, tagMultiplicity P f tag y ≤ M) :
    2 * overlapCharge P f tag ≤ M * crossDeficit P f tag := by
  rw [overlapCharge, crossDeficit_eq_sum_excess, mul_sum, mul_sum]
  apply sum_le_sum
  intro y hy
  rw [twice_choose_two]
  exact Nat.mul_le_mul_right _ (hM y hy)

/-- Pairwise intersection charging is exact iff no output occupies three
or more distinct tag cells. -/
theorem overlapCharge_eq_cross_iff (P : Finset α) (f : α → β) (tag : α → κ) :
    overlapCharge P f tag = crossDeficit P f tag ↔
      ∀ y ∈ P.image f, tagMultiplicity P f tag y ≤ 2 := by
  rw [overlapCharge,crossDeficit_eq_sum_excess]
  constructor
  · intro he y hy
    by_contra hn
    have hne : (tagMultiplicity P f tag y).choose 2 ≠ tagMultiplicity P f tag y - 1 :=
      fun h => hn ((choose_eq_excess_iff _).1 h)
    have hlt : tagMultiplicity P f tag y - 1 < (tagMultiplicity P f tag y).choose 2 :=
      lt_of_le_of_ne (excess_le_choose _) (Ne.symm hne)
    have h := sum_lt_sum (fun z _ => excess_le_choose (tagMultiplicity P f tag z))
      ⟨y,hy,hlt⟩
    omega
  · intro h
    exact sum_congr rfl fun y hy => (choose_eq_excess_iff _).2 (h y hy)

end Multiplicity

/-- All M distinct singleton tags meeting one common output attain the cap
bound. At M=2 they also attain the lower bound with positive deficit. -/
theorem overlap_complete_cell_sharp (M : ℕ) (hM : 0 < M) :
    crossDeficit (range M) (fun _ => (0 : ℕ)) id = M-1 ∧
      overlapCharge (range M) (fun _ => (0 : ℕ)) id = M.choose 2 ∧
      2 * overlapCharge (range M) (fun _ => (0 : ℕ)) id =
        M * crossDeficit (range M) (fun _ => (0 : ℕ)) id := by
  have hi : (range M).image (fun _ => (0 : ℕ)) = {0} := by
    ext y
    simp only [mem_image, mem_range, mem_singleton]
    constructor
    · rintro ⟨_,_,rfl⟩; rfl
    · rintro rfl; exact ⟨0,hM,rfl⟩
  have ht : outputTags (range M) (fun _ => (0 : ℕ)) id 0 = range M := by
    ext k
    rw [mem_outputTags]
    simp [taggedImage]
  have hc : crossDeficit (range M) (fun _ => (0 : ℕ)) id = M-1 := by
    rw [crossDeficit_eq_sum_excess,hi,sum_singleton,tagMultiplicity,ht,card_range]
  have ho : overlapCharge (range M) (fun _ => (0 : ℕ)) id = M.choose 2 := by
    rw [overlapCharge,hi,sum_singleton,tagMultiplicity,ht,card_range]
  exact ⟨hc,ho,by rw [hc,ho,twice_choose_two]⟩

/-- Three tags sharing a sum already exhibit strict overcount. -/
theorem overlap_three_control :
    crossDeficit (range 3) (fun _ => (0 : ℕ)) id = 2 ∧
      overlapCharge (range 3) (fun _ => (0 : ℕ)) id = 3 := by
  obtain ⟨h1,h2,_⟩ := overlap_complete_cell_sharp 3 (by decide)
  exact ⟨h1,h2⟩

/-- Removing arbitrary inputs can only cost their number plus the retained
map's collision deficit; no global injectivity premise is needed. -/
theorem deficit_le_removed_add_retained {α β : Type*} [DecidableEq α] [DecidableEq β]
    (P B : Finset α) (f : α → β) :
    mapDeficit P f ≤ B.card + mapDeficit (P \ B) f := by
  have h₁ := card_le_card (image_subset_image (f := f) (sdiff_subset : P \ B ⊆ P))
  have h₂ := card_le_card_sdiff_add_card (s := P) (t := B)
  have h₃ : ((P \ B).image f).card ≤ (P \ B).card := card_image_le
  unfold mapDeficit
  omega

/-- Actual finite unordered-pair window: discarded bad pairs pay the sharp
triangular tariff; retained within-cell and between-cell collisions each
pay their own budget. The cross budget may be nonzero. -/
theorem window_deficit_le_triangular_add_overlap
    (a : ℕ → ℕ) (levels : ℕ → Finset ℕ) (lev : ℕ → ℕ)
    (Good : Sym2 ℕ → Prop) [DecidablePred Good] (J : ℕ) (ε : ℝ) (L l : ℕ)
    (hL : L + J ≤ l)
    (hb : ∀ l, L ≤ l → ∀ m, l ≤ m + J → m ≤ l →
      ((((levels l) ×ˢ (levels m)).filter fun p : ℕ × ℕ => ¬ Good s(p.1, p.2)).card : ℝ) ≤ ε * 4 ^ l)
    (S : Finset ℕ)
    (hS : ∀ i ∈ S, i ∈ levels (lev i) ∧ l ≤ lev i + J ∧ lev i ≤ l) :
    let R := S.sym2 \ (S.sym2.filter fun p => ¬ Good p)
    (pairDeficit a S : ℝ) ≤ (((J+2).choose 2 : ℕ) : ℝ) * (ε * 4^l) +
      localDeficit R (pairSum a) (Sym2.map lev) +
      overlapCharge R (pairSum a) (Sym2.map lev) := by
  dsimp only
  let B := S.sym2.filter fun p => ¬ Good p
  let R := S.sym2 \ B
  have hd := deficit_le_removed_add_retained S.sym2 B (pairSum a)
  rw [mapDeficit_eq_local_add_cross R (pairSum a) (Sym2.map lev)] at hd
  have hc := crossDeficit_le_overlapCharge R (pairSum a) (Sym2.map lev)
  have hnat : pairDeficit a S ≤ B.card + localDeficit R (pairSum a) (Sym2.map lev) +
      overlapCharge R (pairSum a) (Sym2.map lev) := by
    change pairDeficit a S ≤ _ at hd
    omega
  have hr : (pairDeficit a S : ℝ) ≤ (B.card : ℝ) +
      localDeficit R (pairSum a) (Sym2.map lev) + overlapCharge R (pairSum a) (Sym2.map lev) := by
    exact_mod_cast hnat
  have hb' := unordered_bad_window_triangular levels lev Good J ε L l hL hb S hS
  change (B.card : ℝ) ≤ _ at hb'
  linarith

end QuasiSidonBudget

#print axioms QuasiSidonBudget.tagMultiplicity_pos
#print axioms QuasiSidonBudget.taggedImage_card_by_output
#print axioms QuasiSidonBudget.crossDeficit_eq_sum_excess
#print axioms QuasiSidonBudget.overlapCharge_eq_pair_intersections
#print axioms QuasiSidonBudget.crossDeficit_le_overlapCharge
#print axioms QuasiSidonBudget.twice_overlapCharge_le_cap_mul
#print axioms QuasiSidonBudget.overlapCharge_eq_cross_iff
#print axioms QuasiSidonBudget.overlap_complete_cell_sharp
#print axioms QuasiSidonBudget.overlap_three_control
#print axioms QuasiSidonBudget.deficit_le_removed_add_retained
#print axioms QuasiSidonBudget.window_deficit_le_triangular_add_overlap
