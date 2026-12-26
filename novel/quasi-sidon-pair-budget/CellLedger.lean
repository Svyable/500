/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the repository LICENSE.
Consumes the MIT-licensed donor excerpts and adaptations in PrefixWindow
and CollisionBudget; full donor notice remains in LICENSE-MIT.
The card_bad_window_triangular proof is adapted from MIT PrefixWindow's
original donor card_bad_window (Copyright (c) 2026 Repository contributors).
-/
import CollisionBudget

/-!
# Exact collision ledger across level cells

A finite map is factored into its tagged image and the projection forgetting
the tag. The global deficit is precisely the sum of local (within-tag)
deficits and the cross-tag deficit. The latter is zero exactly when equal
outputs have equal tags, equivalently when the cell images are pairwise
disjoint. Local injectivity alone is not global injectivity.

The actual unordered-pair level tag is an instance of this ledger. The
three-point progression is an exact control: every level cell is injective
but one collision crosses the cells.
-/

open Finset

namespace QuasiSidonBudget

section Tagged

variable {α β κ : Type*} [DecidableEq β] [DecidableEq κ]

/-- Excess input cardinality over distinct outputs. -/
def mapDeficit (P : Finset α) (f : α → β) : ℕ := P.card - (P.image f).card

/-- The input fiber belonging to one tag. -/
def tagCell (P : Finset α) (tag : α → κ) (k : κ) : Finset α :=
  P.filter fun x => tag x = k

/-- Distinct output values within one cell. -/
def cellImage (P : Finset α) (f : α → β) (tag : α → κ) (k : κ) : Finset β :=
  (tagCell P tag k).image f

/-- Retain both the tag and output value, removing only within-cell duplicates. -/
def taggedImage (P : Finset α) (f : α → β) (tag : α → κ) : Finset (κ × β) :=
  P.image fun x => (tag x, f x)

/-- Sum of the local collision deficits (one cost per excess within-cell input). -/
def localDeficit (P : Finset α) (f : α → β) (tag : α → κ) : ℕ :=
  ∑ k ∈ P.image tag, mapDeficit (tagCell P tag k) f

/-- Extra collisions introduced by forgetting the tags after removing all
within-cell duplicates. Equivalently, count distinct cell-output pairs
minus distinct global outputs. -/
def crossDeficit (P : Finset α) (f : α → β) (tag : α → κ) : ℕ :=
  mapDeficit (taggedImage P f tag) Prod.snd

theorem mapDeficit_zero_iff (P : Finset α) (f : α → β) :
    mapDeficit P f = 0 ↔ Set.InjOn f ↑P := by
  rw [mapDeficit, Nat.sub_eq_zero_iff_le]
  constructor
  · intro h
    exact card_image_iff.1 (le_antisymm card_image_le h)
  · intro h
    exact (card_image_of_injOn h).ge

/-- The output projection of the tagged image is the original image. -/
theorem taggedImage_snd (P : Finset α) (f : α → β) (tag : α → κ) :
    (taggedImage P f tag).image Prod.snd = P.image f := by
  rw [taggedImage, image_image]
  rfl

private theorem taggedImage_fst (P : Finset α) (f : α → β) (tag : α → κ) :
    (taggedImage P f tag).image Prod.fst = P.image tag := by
  rw [taggedImage, image_image]
  rfl

/-- The tag fiber of the tagged image is exactly the lifted image of that cell. -/
theorem tagged_fiber_eq (P : Finset α) (f : α → β) (tag : α → κ) (k : κ) :
    (taggedImage P f tag).filter (fun z => z.1 = k) =
      (cellImage P f tag k).image (Prod.mk k) := by
  ext z
  constructor
  · intro hz
    obtain ⟨hz, hk⟩ := mem_filter.1 hz
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hz
    refine mem_image.2 ⟨f a, mem_image.2 ⟨a, mem_filter.2 ⟨ha,hk⟩, rfl⟩, ?_⟩
    exact Prod.ext hk.symm rfl
  · intro hz
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hy
    obtain ⟨ha, hk⟩ := mem_filter.1 ha
    exact mem_filter.2 ⟨mem_image.2 ⟨a,ha,Prod.ext hk rfl⟩,rfl⟩

/-- Distinct tagged outputs are counted exactly once within each cell. -/
theorem taggedImage_card (P : Finset α) (f : α → β) (tag : α → κ) :
    (taggedImage P f tag).card = ∑ k ∈ P.image tag, (cellImage P f tag k).card := by
  rw [card_eq_sum_card_image Prod.fst (taggedImage P f tag), taggedImage_fst]
  apply sum_congr rfl
  intro k _
  rw [tagged_fiber_eq]
  exact card_image_of_injOn (fun _ _ _ _ h => congrArg Prod.snd h)

/-- The within-cell deficit is exactly the deficit of the tagged map. -/
theorem localDeficit_eq_tagged (P : Finset α) (f : α → β) (tag : α → κ) :
    localDeficit P f tag = P.card - (taggedImage P f tag).card := by
  have hp : P.card = ∑ k ∈ P.image tag, (tagCell P tag k).card :=
    card_eq_sum_card_image tag P
  have ht := taggedImage_card P f tag
  have hsum : localDeficit P f tag + (taggedImage P f tag).card = P.card := by
    rw [localDeficit, ht, ← sum_add_distrib, hp]
    apply sum_congr rfl
    intro k _
    unfold mapDeficit cellImage
    exact Nat.sub_add_cancel card_image_le
  omega

/-- Exact cross-cell subtraction, so every collision is charged just once. -/
theorem crossDeficit_eq_sum_images_sub (P : Finset α) (f : α → β) (tag : α → κ) :
    crossDeficit P f tag =
      (∑ k ∈ P.image tag, (cellImage P f tag k).card) - (P.image f).card := by
  rw [crossDeficit, mapDeficit, taggedImage_snd, taggedImage_card]

/-- The global deficit splits exactly into local and cross-cell deficits. -/
theorem mapDeficit_eq_local_add_cross (P : Finset α) (f : α → β) (tag : α → κ) :
    mapDeficit P f = localDeficit P f tag + crossDeficit P f tag := by
  have h₁ : (taggedImage P f tag).card ≤ P.card := card_image_le
  have h₂ : (P.image f).card ≤ (taggedImage P f tag).card := by
    rw [← taggedImage_snd P f tag]
    exact card_image_le
  rw [mapDeficit, localDeficit_eq_tagged, crossDeficit, mapDeficit, taggedImage_snd]
  omega

/-- The precise global collision guard: equal outputs must have equal tags.
Within-cell collisions are allowed. -/
theorem crossDeficit_zero_iff (P : Finset α) (f : α → β) (tag : α → κ) :
    crossDeficit P f tag = 0 ↔ ∀ a ∈ P, ∀ b ∈ P, f a = f b → tag a = tag b := by
  rw [crossDeficit, mapDeficit_zero_iff]
  constructor
  · intro h a ha b hb he
    have ht := h (mem_image.2 ⟨a,ha,rfl⟩) (mem_image.2 ⟨b,hb,rfl⟩) he
    exact congrArg Prod.fst ht
  · intro h x hx y hy he
    obtain ⟨a,ha,rfl⟩ := mem_image.1 hx
    obtain ⟨b,hb,rfl⟩ := mem_image.1 hy
    exact Prod.ext (h a ha b hb he) he

/-- The cross-deficit is zero exactly when distinct cells have disjoint images. -/
theorem crossDeficit_zero_iff_disjoint (P : Finset α) (f : α → β) (tag : α → κ) :
    crossDeficit P f tag = 0 ↔
      (↑(P.image tag) : Set κ).PairwiseDisjoint (cellImage P f tag) := by
  rw [crossDeficit_zero_iff]
  constructor
  · intro h x hx y hy hne
    change Disjoint (cellImage P f tag x) (cellImage P f tag y)
    rw [Finset.disjoint_left]
    intro z hz hzy
    obtain ⟨a,ha,hfa⟩ := mem_image.1 hz
    obtain ⟨b,hb,hfb⟩ := mem_image.1 hzy
    obtain ⟨ha, hta⟩ := mem_filter.1 ha
    obtain ⟨hb, htb⟩ := mem_filter.1 hb
    exact hne (hta.symm.trans ((h a ha b hb (hfa.trans hfb.symm)).trans htb))
  · intro h a ha b hb he
    by_contra hn
    have hd := h (mem_image.2 ⟨a,ha,rfl⟩) (mem_image.2 ⟨b,hb,rfl⟩) hn
    have hza : f a ∈ cellImage P f tag (tag a) :=
      mem_image.2 ⟨a,mem_filter.2 ⟨ha,rfl⟩,rfl⟩
    have hzb : f a ∈ cellImage P f tag (tag b) :=
      mem_image.2 ⟨b,mem_filter.2 ⟨hb,rfl⟩,he.symm⟩
    exact (Finset.disjoint_left.1 hd) hza hzb

/-- The exact missing premise for promoting local injectivity to global
injectivity is the cross-cell guard. -/
theorem global_inj_iff_local_and_guard (P : Finset α) (f : α → β) (tag : α → κ) :
    Set.InjOn f ↑P ↔
      (∀ k ∈ P.image tag, Set.InjOn f ↑(tagCell P tag k)) ∧ crossDeficit P f tag = 0 := by
  constructor
  · intro h
    refine ⟨?_, (crossDeficit_zero_iff P f tag).2 ?_⟩
    · intro k _ a ha b hb he
      exact h (mem_filter.1 ha).1 (mem_filter.1 hb).1 he
    · intro a ha b hb he
      exact congrArg tag (h ha hb he)
  · rintro ⟨hl,hg⟩ a ha b hb he
    have hk := (crossDeficit_zero_iff P f tag).1 hg a ha b hb he
    exact hl (tag a) (mem_image.2 ⟨a,ha,rfl⟩)
      (mem_filter.2 ⟨ha,rfl⟩) (mem_filter.2 ⟨hb,hk.symm⟩) he

end Tagged

/-- Specialization to actual unordered pair sums with unordered level-pair tags. -/
theorem pairDeficit_partition (a : ℕ → ℕ) (S : Finset ℕ) (lev : ℕ → ℕ) :
    pairDeficit a S =
      localDeficit S.sym2 (pairSum a) (Sym2.map lev) +
        crossDeficit S.sym2 (pairSum a) (Sym2.map lev) :=
  mapDeficit_eq_local_add_cross S.sym2 (pairSum a) (Sym2.map lev)

/-- Both within-cell and cross-cell budgets must be paid. This is the actual
unordered-pair consumer of the finite map ledger. -/
theorem pairDeficit_le_local_cross (a : ℕ → ℕ) (S : Finset ℕ) (lev : ℕ → ℕ) (K C : ℕ)
    (hlocal : localDeficit S.sym2 (pairSum a) (Sym2.map lev) ≤ K)
    (hcross : crossDeficit S.sym2 (pairSum a) (Sym2.map lev) ≤ C) :
    pairDeficit a S ≤ K+C := by
  rw [pairDeficit_partition a S lev]
  exact Nat.add_le_add hlocal hcross

/-- Three singleton levels with a single cross-level sum collision. -/
def singletonMarks : Finset ℕ := {0,1,2}

private theorem level_id (p : Sym2 ℕ) : p.map id = p := by
  induction p using Sym2.ind with
  | _ i j => rfl

/-- Every unordered level cell is injective when each mark has its own level. -/
theorem singleton_cells_inj :
    ∀ k ∈ singletonMarks.sym2.image (Sym2.map id),
      Set.InjOn (pairSum id) ↑(tagCell singletonMarks.sym2 (Sym2.map id) k) := by
  intro k hk a ha b hb he
  have h₁ := (mem_filter.1 ha).2
  have h₂ := (mem_filter.1 hb).2
  rw [level_id] at h₁ h₂
  exact h₁.trans h₂.symm

/-- Local deficits are all zero, but global and cross-cell deficits are one.
The collision is the equality 0+2=1+1 between two distinct level tags. -/
theorem singleton_cross_control :
    pairDeficit id singletonMarks = 1 ∧
      localDeficit singletonMarks.sym2 (pairSum id) (Sym2.map id) = 0 ∧
      crossDeficit singletonMarks.sym2 (pairSum id) (Sym2.map id) = 1 := by
  have hglobal : pairDeficit id singletonMarks = 1 := by
    rw [pairDeficit, card_sym2, sumset_eq_product]
    decide
  have hlocal : localDeficit singletonMarks.sym2 (pairSum id) (Sym2.map id) = 0 := by
    unfold localDeficit
    apply sum_eq_zero
    intro k hk
    exact (mapDeficit_zero_iff _ _).2 (singleton_cells_inj k hk)
  have h := pairDeficit_partition id singletonMarks id
  rw [hglobal,hlocal,zero_add] at h
  exact ⟨hglobal,hlocal,h.symm⟩

/-- The exact number of ordered pairs of levels in a complete window,
oriented with the larger level first: diagonal included, hence triangular. -/
theorem oriented_window_count (J l : ℕ) (hJ : J ≤ l) :
    (((Icc (l-J) l ×ˢ Icc (l-J) l).filter fun q : ℕ × ℕ => q.2 ≤ q.1).card) =
      (J+2).choose 2 := by
  let T := Icc (l-J) l
  let I := (T ×ˢ T).filter fun q : ℕ × ℕ => q.2 ≤ q.1
  have hI : Set.InjOn (fun p : ℕ × ℕ => s(p.1,p.2)) ↑I := by
    intro p hp q hq he
    have hp' := (mem_filter.1 hp).2
    have hq' := (mem_filter.1 hq).2
    rcases (Sym2.mk_eq_mk_iff (p := p) (q := q)).1 he with h | h
    · exact h
    · have hle : q.1 ≤ q.2 := by rw [h] at hp'; exact hp'
      have heq : q.1 = q.2 := le_antisymm hle hq'
      rw [h]
      exact Prod.ext heq.symm heq
  have himg : I.image (fun p : ℕ × ℕ => s(p.1,p.2)) = T.sym2 := by
    ext z
    constructor
    · intro hz
      obtain ⟨p,hp,rfl⟩ := mem_image.1 hz
      exact Finset.mk_mem_sym2_iff.2 (mem_product.1 (mem_filter.1 hp).1)
    · intro hz
      induction z using Sym2.ind with
      | _ i j =>
        obtain ⟨hi,hj⟩ := Finset.mk_mem_sym2_iff.1 hz
        rcases le_total j i with h | h
        · exact mem_image.2 ⟨(i,j),mem_filter.2 ⟨mem_product.2 ⟨hi,hj⟩,h⟩,rfl⟩
        · exact mem_image.2 ⟨(j,i),mem_filter.2 ⟨mem_product.2 ⟨hj,hi⟩,h⟩,Sym2.eq_swap⟩
  have hT : T.card = J+1 := by
    change (Icc (l-J) l).card = J+1
    rw [Nat.card_Icc]
    omega
  change I.card = _
  rw [← card_image_of_injOn hI, himg, card_sym2, hT]

/-- MIT donor card_bad_window with its exact oriented triangular cell count. -/
theorem card_bad_window_triangular (levels : ℕ → Finset ℕ) (Good : Sym2 ℕ → Prop) [DecidablePred Good] (J : ℕ) (ε : ℝ) (L l : ℕ) (hL : L + J ≤ l)
    (hb : ∀ l, L ≤ l → ∀ m, l ≤ m + J → m ≤ l →
      ((((levels l) ×ˢ (levels m)).filter fun p : ℕ × ℕ => ¬ Good s(p.1, p.2)).card : ℝ) ≤ ε * 4 ^ l)
    (P : Finset (ℕ × ℕ))
    (hP : ∀ p ∈ P, ∃ l₁ l₂, p.1 ∈ levels l₁ ∧ p.2 ∈ levels l₂ ∧ l ≤ l₂ + J ∧ l₂ ≤ l₁ ∧ l₁ ≤ l ∧
      ¬ Good s(p.1, p.2)) :
    (P.card : ℝ) ≤ (((J+2).choose 2 : ℕ) : ℝ) * (ε * 4 ^ l) := by
  have hε : 0 ≤ ε := by
    have := hb l (by omega) l (by omega) le_rfl
    have h0 : (0 : ℝ) ≤ _ := Nat.cast_nonneg
      ((((levels l) ×ˢ (levels l)).filter fun p : ℕ × ℕ => ¬ Good s(p.1, p.2)).card)
    by_contra hneg
    push Not at hneg
    have : ε * 4 ^ l < 0 := mul_neg_of_neg_of_pos hneg (by positivity)
    linarith
  set I := (Icc (l - J) l ×ˢ Icc (l - J) l).filter fun q : ℕ × ℕ => q.2 ≤ q.1
  have hsub : P ⊆ I.biUnion fun q =>
      ((levels q.1) ×ˢ (levels q.2)).filter fun p : ℕ × ℕ => ¬ Good s(p.1, p.2) := by
    intro p hp
    obtain ⟨l₁, l₂, h1, h2, h3, h4, h5, h6⟩ := hP p hp
    refine mem_biUnion.2 ⟨(l₁, l₂), ?_, ?_⟩
    · simp only [I, mem_filter, mem_product, mem_Icc]; omega
    · simp only [mem_filter, mem_product]; exact ⟨⟨h1, h2⟩, h6⟩
  have h1 : (P.card : ℝ) ≤ ∑ q ∈ I,
      ((((levels q.1) ×ˢ (levels q.2)).filter fun p : ℕ × ℕ => ¬ Good s(p.1, p.2)).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  have h2 : ∀ q ∈ I, ((((levels q.1) ×ˢ (levels q.2)).filter fun p : ℕ × ℕ => ¬ Good s(p.1, p.2)).card : ℝ)
      ≤ ε * 4 ^ l := by
    intro q hq
    simp only [I, mem_filter, mem_product, mem_Icc] at hq
    refine (hb q.1 (by omega) q.2 (by omega) hq.2).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hq.1.1.2) hε
  have h3 : (I.card : ℝ) = (((J+2).choose 2 : ℕ) : ℝ) := by
    exact_mod_cast oriented_window_count J l (by omega : J ≤ l)
  calc (P.card : ℝ) ≤ ∑ q ∈ I, ε * 4 ^ l := h1.trans (sum_le_sum h2)
    _ = I.card * (ε * 4 ^ l) := by rw [sum_const, nsmul_eq_mul]
    _ = (((J+2).choose 2 : ℕ) : ℝ) * (ε * 4 ^ l) := by rw [h3]

/-- The sharp triangular ordered bad-pair count controls the actual unordered bad
pairs of a moving finite window. Its orientation uses a level comparison,
not an assumption that all levels or all values are disjoint. -/
theorem unordered_bad_window_triangular (levels : ℕ → Finset ℕ) (lev : ℕ → ℕ)
    (Good : Sym2 ℕ → Prop) [DecidablePred Good] (J : ℕ) (ε : ℝ) (L l : ℕ)
    (hL : L + J ≤ l)
    (hb : ∀ l, L ≤ l → ∀ m, l ≤ m + J → m ≤ l →
      ((((levels l) ×ˢ (levels m)).filter fun p : ℕ × ℕ => ¬ Good s(p.1, p.2)).card : ℝ) ≤ ε * 4 ^ l)
    (S : Finset ℕ)
    (hS : ∀ i ∈ S, i ∈ levels (lev i) ∧ l ≤ lev i + J ∧ lev i ≤ l) :
    ((S.sym2.filter fun p => ¬ Good p).card : ℝ) ≤ (((J+2).choose 2 : ℕ) : ℝ) * (ε * 4^l) := by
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
  have hp : (P.card : ℝ) ≤ (((J+2).choose 2 : ℕ) : ℝ) * (ε * 4^l) :=
    card_bad_window_triangular levels Good J ε L l hL hb P (by
      intro p hp
      simp only [P, mem_filter, mem_product] at hp
      obtain ⟨h₁,h₁',h₁''⟩ := hS p.1 hp.1.1
      obtain ⟨h₂,h₂',h₂''⟩ := hS p.2 hp.1.2
      exact ⟨lev p.1, lev p.2, h₁, h₂, h₂', hp.2.1, h₁'', hp.2.2⟩)
  exact (show ((S.sym2.filter fun p => ¬ Good p).card : ℝ) ≤ P.card by
    exact_mod_cast (card_le_card hsub).trans card_image_le).trans hp

/-- The actual finite window deficit with an explicit global cross-cell guard.
Local injectivity is only required on retained pairs in each level cell;
the zero cross-deficit is the precise condition that joins those cells. -/
theorem window_deficit_le_triangular_of_guard
    (a : ℕ → ℕ) (levels : ℕ → Finset ℕ) (lev : ℕ → ℕ)
    (Good : Sym2 ℕ → Prop) [DecidablePred Good] (J : ℕ) (ε : ℝ) (L l : ℕ)
    (hL : L + J ≤ l)
    (hb : ∀ l, L ≤ l → ∀ m, l ≤ m + J → m ≤ l →
      ((((levels l) ×ˢ (levels m)).filter fun p : ℕ × ℕ => ¬ Good s(p.1, p.2)).card : ℝ) ≤ ε * 4 ^ l)
    (S : Finset ℕ)
    (hS : ∀ i ∈ S, i ∈ levels (lev i) ∧ l ≤ lev i + J ∧ lev i ≤ l)
    (hlocal : ∀ k ∈ (S.sym2 \ (S.sym2.filter fun p => ¬ Good p)).image (Sym2.map lev),
      Set.InjOn (pairSum a)
        ↑(tagCell (S.sym2 \ (S.sym2.filter fun p => ¬ Good p)) (Sym2.map lev) k))
    (hcross : crossDeficit (S.sym2 \ (S.sym2.filter fun p => ¬ Good p)) (pairSum a) (Sym2.map lev) = 0) :
    (pairDeficit a S : ℝ) ≤ (((J+2).choose 2 : ℕ) : ℝ) * (ε * 4^l) := by
  have hinj := (global_inj_iff_local_and_guard
    (S.sym2 \ (S.sym2.filter fun p => ¬ Good p)) (pairSum a) (Sym2.map lev)).2 ⟨hlocal,hcross⟩
  have hd := pairDeficit_le_bad a S (S.sym2.filter fun p => ¬ Good p) hinj
  exact (show (pairDeficit a S : ℝ) ≤ (S.sym2.filter fun p => ¬ Good p).card by exact_mod_cast hd).trans
    (unordered_bad_window_triangular levels lev Good J ε L l hL hb S hS)

end QuasiSidonBudget

#print axioms QuasiSidonBudget.mapDeficit_zero_iff
#print axioms QuasiSidonBudget.taggedImage_snd
#print axioms QuasiSidonBudget.tagged_fiber_eq
#print axioms QuasiSidonBudget.taggedImage_card
#print axioms QuasiSidonBudget.localDeficit_eq_tagged
#print axioms QuasiSidonBudget.crossDeficit_eq_sum_images_sub
#print axioms QuasiSidonBudget.mapDeficit_eq_local_add_cross
#print axioms QuasiSidonBudget.crossDeficit_zero_iff
#print axioms QuasiSidonBudget.crossDeficit_zero_iff_disjoint
#print axioms QuasiSidonBudget.global_inj_iff_local_and_guard
#print axioms QuasiSidonBudget.pairDeficit_partition
#print axioms QuasiSidonBudget.pairDeficit_le_local_cross
#print axioms QuasiSidonBudget.singleton_cells_inj
#print axioms QuasiSidonBudget.singleton_cross_control
#print axioms QuasiSidonBudget.oriented_window_count
#print axioms QuasiSidonBudget.card_bad_window_triangular
#print axioms QuasiSidonBudget.unordered_bad_window_triangular
#print axioms QuasiSidonBudget.window_deficit_le_triangular_of_guard
