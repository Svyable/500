import AtlasUniqueCover
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
A finite prescribed patch for a signed tile has a unique rational continuation.
The continuation need not be Boolean until we apply the quadratic test.
-/
noncomputable section
open scoped BigOperators
namespace Atlas426.Window

def diam (F : Finset ℤ) (h : F.Nonempty) : ℕ :=
  (F.max' h - F.min' h).toNat

variable {F : Finset ℤ}

theorem width (h : F.Nonempty) : (diam F h : ℤ) = F.max' h - F.min' h :=
  Int.toNat_of_nonneg (sub_nonneg.mpr (Finset.min'_le F _ (Finset.max'_mem F h)))

/-- Any property forced from all the other sites in an equation propagates
from a run of length equal to the diameter, in both directions. -/
theorem propagate (h : F.Nonempty) (u : ℤ) (P : ℤ → Prop)
    (seed : ∀ i, u ≤ i → i < u + diam F h → P i)
    (step : ∀ t a : ℤ, a ∈ F → (∀ b ∈ F.erase a, P (t-b)) → P (t-a)) :
    ∀ i, P i := by
  have hw := width h
  have grow : ∀ n : ℕ, ∀ i : ℤ, u - n ≤ i → i < u + diam F h + n → P i := by
    intro n
    induction n with
    | zero => simpa using seed
    | succ n ih =>
      intro i hi hj
      by_cases hl : i < u - n
      · have H := step (i + F.max' h) (F.max' h) (Finset.max'_mem F h)
        rw [add_sub_cancel_right] at H
        apply H
        intro b hb
        obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hb
        have := Finset.le_max' F b hmem
        have := Finset.min'_le F b hmem
        apply ih <;> omega
      by_cases hr : i < u + diam F h + n
      · exact ih _ (by omega) hr
      have H := step (i + F.min' h) (F.min' h) (Finset.min'_mem F h)
      rw [add_sub_cancel_right] at H
      apply H
      intro b hb
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hb
      have := Finset.le_max' F b hmem
      have := Finset.min'_le F b hmem
      apply ih <;> omega
  intro i
  exact grow ((i-u).natAbs+1) i (by omega) (by omega)

def Exact (F : Finset ℤ) (x : ℤ → ℚ) (t : ℤ) : Prop :=
  (∑ a ∈ F, x (t-a)) = 1

theorem unique_extension (h : F.Nonempty) (u : ℤ) {x y : ℤ → ℚ}
    (hx : ∀ t, Exact F x t) (hy : ∀ t, Exact F y t)
    (hs : ∀ i, u ≤ i → i < u + diam F h → x i = y i) :
    x = y := by
  funext i
  refine propagate h u (fun j => x j = y j) hs ?_ i
  intro t a ha ih
  have he : (∑ b ∈ F.erase a, x (t-b)) = ∑ b ∈ F.erase a, y (t-b) :=
    Finset.sum_congr rfl ih
  have H := Eq.trans (hx t) (Eq.symm (hy t))
  rw [← Finset.sum_erase_add _ _ ha, ← Finset.sum_erase_add F (fun b => y (t-b)) ha,
    he] at H
  exact add_left_cancel H

private def distOut (lo hi z : ℤ) : ℕ := (lo-z).toNat + (z-hi+1).toNat

/-- Solve outward for the unique missing extreme summand. -/
private def fill (F : Finset ℤ) (h : F.Nonempty) (s : ℤ) (n : ℕ)
    (x : ℤ → ℚ) (z : ℤ) : ℚ :=
  if z < s - F.max' h then
    1 - ∑ b ∈ F.erase (F.max' h),
      if _hb : b ∈ F.erase (F.max' h) then
        fill F h s n x (z + F.max' h - b) else 0
  else if s + n - F.min' h ≤ z then
    1 - ∑ b ∈ F.erase (F.min' h),
      if _hb : b ∈ F.erase (F.min' h) then
        fill F h s n x (z + F.min' h - b) else 0
  else x z
termination_by distOut (s - F.max' h) (s + n - F.min' h) z
decreasing_by
  all_goals
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp _hb
    have := Finset.min'_le F b hm
    have := Finset.le_max' F b hm
    unfold distOut
    omega

theorem rational_extension (h : F.Nonempty) (s : ℤ) (n : ℕ)
    (x : ℤ → ℚ) (hx : ∀ t, s ≤ t → t < s + n → Exact F x t) :
    ∃ y : ℤ → ℚ, (∀ t, Exact F y t) ∧
      ∀ i, s - F.max' h ≤ i → i < s + n - F.min' h → y i = x i := by
  let y := fill F h s n x
  have hs : ∀ i, s - F.max' h ≤ i → i < s + n - F.min' h → y i = x i := by
    intro i hi hj
    unfold y
    rw [fill, if_neg (by omega), if_neg (by omega)]
  refine ⟨y, ?_, hs⟩
  intro t
  unfold Exact
  by_cases hl : t < s
  · rw [← Finset.sum_erase_add _ _ (Finset.max'_mem F h)]
    apply eq_sub_iff_add_eq'.mp
    change fill F h s n x (t - F.max' h) = _
    rw [fill, if_pos (by omega), sub_add_cancel]
    congr 1
    exact Finset.sum_congr rfl fun b hb => dif_pos hb
  by_cases hr : t < s + n
  · refine Eq.trans (Finset.sum_congr rfl ?_) (hx t (by omega) hr)
    intro b hb
    have := Finset.min'_le F b hb
    have := Finset.le_max' F b hb
    apply hs <;> omega
  have := Finset.min'_le F _ (Finset.max'_mem F h)
  rw [← Finset.sum_erase_add _ _ (Finset.min'_mem F h)]
  apply eq_sub_iff_add_eq'.mp
  change fill F h s n x (t - F.min' h) = _
  rw [fill, if_neg (by omega), if_pos (by omega), sub_add_cancel]
  congr 1
  exact Finset.sum_congr rfl fun b hb => dif_pos hb

end Atlas426.Window
end

/-!
The shift span of a solution lives in an affine recurrence of order D.
Products live in its symmetric square. A first nonzero defect after a long
zero run would produce a triangular family too large for that square.
-/
noncomputable section
open scoped BigOperators
open Submodule
namespace Atlas426.Window

def shift (x : ℤ → ℚ) (i : ℤ) : ℤ → ℚ := fun t => x (t+i)

/-- A gap adjacent to a nonzero entry gives independent translates. -/
private theorem triangular {n : ℕ} (v : Fin (n+1) → ℤ → ℚ)
    (atRow : Fin (n+1) → ℤ)
    (diag : ∀ j, v j (atRow j) ≠ 0)
    (below : ∀ j k, k < j → v k (atRow j) = 0) :
    LinearIndependent ℚ v := by
  classical
  apply linearIndependent_iff'.mpr
  intro s g hg i hi
  by_contra hn
  let r := s.filter (fun j => g j ≠ 0)
  have hr : r.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi,hn⟩⟩
  let j := r.max' hr
  obtain ⟨hj, hgj⟩ := Finset.mem_filter.mp (show j ∈ r from Finset.max'_mem r hr)
  have he := congrFun hg (atRow j)
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem j hj] at he
  · exact (mul_ne_zero hgj (diag j)) he
  · intro k hk hne
    by_cases hk0 : g k = 0
    · simp [hk0]
    have hkj : k ≤ j := Finset.le_max' r k (Finset.mem_filter.mpr ⟨hk,hk0⟩)
    simp [below j k (lt_of_le_of_ne hkj hne)]

private theorem gap_step {n : ℕ} {y : ℤ → ℚ} {ι : Type} [Fintype ι] (v : ι → ℤ → ℚ)
    (bound : Fintype.card ι ≤ n)
    (orbit : ∀ i, shift y i ∈ span ℚ (Set.range v)) (t : ℤ)
    (gap : (∀ i : ℤ, t - n ≤ i → i < t → y i = 0) ∨
           (∀ i : ℤ, t < i → i ≤ t + n → y i = 0)) : y t = 0 := by
  by_contra hn
  suffices ∃ f : Fin (n+1) → ℤ, LinearIndependent ℚ (fun j => shift y (f j)) by
    obtain ⟨f,hf⟩ := this
    classical
    obtain ⟨_,hc⟩ := exists_finite_card_le_of_finite_of_linearIndependent_of_span
      (Set.finite_range v) hf.linearIndepOn_id (by rintro _ ⟨i,rfl⟩; exact orbit _)
    rw [Set.Finite.toFinset_range, Set.Finite.toFinset_range,
      Finset.card_image_of_injective _ hf.injective, Finset.card_univ,
      Fintype.card_fin] at hc
    have hcard := hc.trans (Finset.card_image_le.trans (Finset.card_univ.le.trans bound))
    omega
  rcases gap with h | h
  · refine ⟨fun j => j.val, triangular _ (fun j => t - j.val) ?_ ?_⟩
    · intro j
      simpa [shift] using hn
    intro j k hkj
    simp only [shift]
    apply h <;> omega
  · refine ⟨fun j => -(j.val : ℤ), triangular _ (fun j => t + j.val) ?_ ?_⟩
    · intro j
      simpa [shift] using hn
    intro j k hkj
    simp only [shift]
    apply h <;> omega

theorem zero_orbit {n : ℕ} {y : ℤ → ℚ} {ι : Type} [Fintype ι] (v : ι → ℤ → ℚ)
    (bound : Fintype.card ι ≤ n)
    (orbit : ∀ i, shift y i ∈ span ℚ (Set.range v)) (s : ℤ)
    (h : ∀ i : ℤ, s ≤ i → i < s + n → y i = 0) : ∀ i, y i = 0 := by
  have grow : ∀ m : ℕ, ∀ i : ℤ, s - m ≤ i → i < s + n + m → y i = 0 := by
    intro m
    induction m with
    | zero => simpa using h
    | succ m ih =>
      intro i hi hj
      by_cases hl : i < s - m
      · apply gap_step v bound orbit i
        right
        intro j hj1 hj2
        apply ih <;> omega
      by_cases hr : i < s + n + m
      · exact ih _ (by omega) hr
      apply gap_step v bound orbit i
      left
      intro j hj1 hj2
      apply ih <;> omega
  intro i
  exact grow ((i-s).natAbs+1) i (by omega) (by omega)

private abbrev Triangle (m : ℕ) := Σ i : Fin m, Fin (i.val+1)

private theorem triangle_card (m : ℕ) : Fintype.card (Triangle m) = (m+1).choose 2 := by
  unfold Triangle
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Nat.choose_succ_succ (m+1) 1]
    change (∑ i : Fin m, (i.val + 1)) + (m+1) = (m+1).choose 1 + (m+1).choose 2
    rw [ih, Nat.choose_one_right, add_comm]

private def products {m : ℕ} (v : Fin m → ℤ → ℚ) (ij : Triangle m) : ℤ → ℚ :=
  v ij.1 * v ⟨ij.2.val, by have := ij.2.isLt; have := ij.1.isLt; omega⟩

private theorem product_mem {m : ℕ} (v : Fin m → ℤ → ℚ) (x y : ℤ → ℚ)
    (hx : x ∈ span ℚ (Set.range v)) (hy : y ∈ span ℚ (Set.range v)) :
    x * y ∈ span ℚ (Set.range (products v)) := by
  induction hx, hy using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨i,rfl⟩ := hx
    obtain ⟨j,rfl⟩ := hy
    apply Submodule.subset_span
    by_cases h : j.val ≤ i.val
    · exact ⟨⟨i,⟨j.val,by omega⟩⟩,rfl⟩
    · rw [mul_comm]
      exact ⟨⟨j,⟨i.val,by omega⟩⟩,rfl⟩
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ _ _ _ a b => rw [add_mul]; exact Submodule.add_mem _ a b
  | add_right _ _ _ _ _ _ a b => rw [mul_add]; exact Submodule.add_mem _ a b
  | smul_left r _ _ _ _ a => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r a
  | smul_right r _ _ _ _ a => rw [mul_smul_comm]; exact Submodule.smul_mem _ r a

theorem affine_orbit {F : Finset ℤ} (h : F.Nonempty)
    (x : ℤ → ℚ) (he : ∀ t, Exact F x t) :
    ∃ v : Fin (diam F h + 1) → ℤ → ℚ, (1 : ℤ → ℚ) ∈ span ℚ (Set.range v) ∧
      ∀ i, shift x i ∈ span ℚ (Set.range v) := by
  let v : Fin (diam F h + 1) → ℤ → ℚ :=
    fun j => if j.val = diam F h then 1 else shift x j.val
  let V := span ℚ (Set.range v)
  have hc : (1 : ℤ → ℚ) ∈ V := Submodule.subset_span
    ⟨Fin.last _, by simp [v]⟩
  refine ⟨v,hc, propagate h 0 (fun i => shift x i ∈ V) ?_ ?_⟩
  · intro i hi hj
    apply Submodule.subset_span
    refine ⟨⟨i.toNat, by omega⟩, ?_⟩
    simp [v, show i.toNat ≠ diam F h by omega, Int.toNat_of_nonneg hi]
  intro t a ha ih
  have eq : (∑ b ∈ F, shift x (t-b)) = 1 := by
    funext u
    rw [Finset.sum_apply]
    simp only [shift, Pi.one_apply, ← add_sub_assoc]
    exact he (u+t)
  rw [← Finset.sum_erase_add _ _ ha] at eq
  rw [show shift x (t-a) = 1 - ∑ b ∈ F.erase a, shift x (t-b) from
    eq_sub_iff_add_eq'.mpr eq]
  exact V.sub_mem hc (V.sum_mem ih)

/-- A quadratic identity on a long enough patch propagates everywhere. -/
theorem boolean_rigidity {F : Finset ℤ} (h : F.Nonempty)
    (x : ℤ → ℚ) (he : ∀ t, Exact F x t) (s : ℤ)
    (hb : ∀ t : ℤ, s ≤ t → t < s + ((diam F h + 2).choose 2 : ℕ) →
      x t = 0 ∨ x t = 1) : ∀ t, x t = 0 ∨ x t = 1 := by
  obtain ⟨v,hc,hv⟩ := affine_orbit h x he
  let y : ℤ → ℚ := fun t => x t * (x t - 1)
  have H : ∀ t, y t = 0 := by
    refine zero_orbit (y := y) (products v) (triangle_card _).le ?_ s ?_
    · intro i
      exact product_mem v (shift x i) (shift x i - 1) (hv i) (Submodule.sub_mem _ (hv i) hc)
    · intro i hi hj
      rcases hb i hi hj with ht | ht <;> simp [y,ht]
  intro t
  exact (mul_eq_zero.mp (H t)).imp_right sub_eq_zero.mp

end Atlas426.Window
end

/-!
For an arbitrary finite signed integer tile, any patch of unique representations
on a single sufficiently long interval has a unique global completion preserving
all of its data. No periodic or spectral input enters this theorem.
-/
noncomputable section
open scoped BigOperators
namespace Atlas426.Window
open Classical

def window (d : ℕ) := (d+1).choose 2 + 1

def Patch (F : Finset ℤ) (C : Set ℤ) (s : ℤ) (n : ℕ) : Prop :=
  ∀ t : ℤ, s ≤ t → t < s + n →
    ∃! u : ℤ × ℤ, u.1 ∈ F ∧ u.2 ∈ C ∧ u.1 + u.2 = t

def bit (C : Set ℤ) (i : ℤ) : ℚ := if i ∈ C then 1 else 0

theorem bit_eq (C : Set ℤ) (i : ℤ) : bit C i = 1 ↔ i ∈ C := by
  simp [bit]

theorem exact_bit (F : Finset ℤ) (C : Set ℤ) (t : ℤ)
    (h : ∃! u : ℤ × ℤ, u.1 ∈ F ∧ u.2 ∈ C ∧ u.1 + u.2 = t) :
    Exact F (bit C) t := by
  obtain ⟨⟨a,b⟩,⟨ha,hb,hab⟩,hu⟩ := h
  change a + b = t at hab
  unfold Exact
  rw [Finset.sum_eq_single_of_mem a ha]
  · rw [show t-a = b by omega]
    exact (bit_eq _ _).2 hb
  intro j _hj hne
  have hn : t-j ∉ C := by
    intro hmem
    exact hne (congrArg Prod.fst (hu (j,t-j) ⟨_hj,hmem,show j+(t-j)=t by omega⟩))
  simp [bit,hn]

theorem boolean_cover (F : Finset ℤ) (x : ℤ → ℚ)
    (he : ∀ t, Exact F x t) (hb : ∀ i, x i = 0 ∨ x i = 1) :
    UniqueCover F {i | x i = 1} := by
  let c : ℤ → ℕ := fun i => if x i = 1 then 1 else 0
  have hc : ∀ i, (c i : ℚ) = x i := by
    intro i
    rcases hb i with h | h <;> simp [c,h]
  have ht : ∀ t : ℤ, (∑ a ∈ F, c (t-a)) = 1 := by
    intro t
    apply Nat.cast_injective (R := ℚ)
    rw [Nat.cast_sum, Nat.cast_one]
    simp_rw [hc]
    exact he t
  have eq : {i | c i = 1} = {i | x i = 1} := by ext; simp [c]
  rw [← eq]
  exact convolution_uniqueCover F c ht

/-- The interval [s−max F, s+n−min F) contains all complement coordinates
examined by the patch. The completion preserves even its two boundary strips. -/
theorem unique_patch_extension (F : Finset ℤ) (h : F.Nonempty)
    (C : Set ℤ) (s : ℤ) (n : ℕ) (hn : window (diam F h) ≤ n)
    (localCover : Patch F C s n) :
    ∃! B : Set ℤ, UniqueCover F B ∧
      ∀ i : ℤ, s - F.max' h ≤ i → i < s + n - F.min' h → (i ∈ B ↔ i ∈ C) := by
  obtain ⟨x,he,hs⟩ := rational_extension h s n (bit C)
    (fun t ht hu => exact_bit _ _ _ (localCover t ht hu))
  have hw := width h
  have hsize : (diam F h + 2).choose 2 ≤ n + diam F h := by
    rw [Nat.choose_succ_succ (diam F h + 1) 1, Nat.choose_one_right]
    unfold window at hn
    change diam F h + 1 + (diam F h + 1).choose 2 ≤ n + diam F h
    omega
  have hb : ∀ t, x t = 0 ∨ x t = 1 := by
    apply boolean_rigidity h x he (s - F.max' h)
    intro i hi hj
    rw [hs i hi (by omega)]
    unfold bit
    split <;> simp
  refine ⟨{i | x i = 1}, ⟨boolean_cover F x he hb, ?_⟩, ?_⟩
  · intro i hi hj
    change x i = 1 ↔ _
    rw [hs i hi hj, bit_eq]
  rintro B ⟨hB,agree⟩
  have eq : bit B = x := by
    apply unique_extension h (s - F.max' h) (fun t => exact_bit _ _ _ (hB t)) he
    intro i hi hj
    rw [hs i hi (by omega)]
    simp only [bit,agree i hi (by omega)]
  ext i
  change i ∈ B ↔ x i = 1
  rw [← eq, bit_eq]

/-- Exact local-to-global criterion, without any restriction on F. -/
theorem tiling_iff_patch (F : Finset ℤ) (h : F.Nonempty) (s : ℤ) :
    (∃ B, UniqueCover F B) ↔ ∃ C, Patch F C s (window (diam F h)) := by
  constructor
  · rintro ⟨B,hB⟩
    exact ⟨B,fun t _ _ => hB t⟩
  rintro ⟨C,hC⟩
  obtain ⟨B,⟨hB,_⟩,_⟩ := unique_patch_extension F h C s _ le_rfl hC
  exact ⟨B,hB⟩

end Atlas426.Window
#print axioms Atlas426.Window.unique_patch_extension
#print axioms Atlas426.Window.tiling_iff_patch
end
#print axioms Atlas426.Window.boolean_rigidity
#print axioms Atlas426.Window.rational_extension

/-!
After completing one tile of diameter D, every other finite tile needs only
D+1 consecutive exact equations. The test length is independent of the
diameter of the other tile. There can be arbitrarily many other tiles.
-/
noncomputable section
open scoped BigOperators
namespace Atlas426.Window

/-- For a fixed complement of F, the errors made by G live in the
original affine span. There is no need to take its symmetric square. -/
theorem linear_test (F : Finset ℤ) (h : F.Nonempty) (B : Set ℤ)
    (hB : UniqueCover F B) (G : Finset ℤ) (s : ℤ)
    (patch : Patch G B s (diam F h + 1)) : UniqueCover G B := by
  obtain ⟨v,hc,hv⟩ := affine_orbit h (bit B) (fun t => exact_bit F B t (hB t))
  let y : ℤ → ℚ := fun t => (∑ a ∈ G, bit B (t-a)) - 1
  have hy : ∀ t, y t = 0 := by
    refine zero_orbit (y := y) v (Fintype.card_fin _).le ?_ s ?_
    · intro i
      have eq : shift y i = (∑ a ∈ G, shift (bit B) (i-a)) - 1 := by
        funext t
        simp only [shift, y, Pi.sub_apply, Pi.one_apply, Finset.sum_apply, ← add_sub_assoc]
      rw [eq]
      exact Submodule.sub_mem _ (Submodule.sum_mem _ (fun a _ => hv (i-a))) hc
    · intro i hi hj
      exact sub_eq_zero.mpr (exact_bit G B i (patch i hi hj))
  have hb : ∀ i, bit B i = 0 ∨ bit B i = 1 := by intro i; unfold bit; split <;> simp
  have hg := boolean_cover G (bit B) (fun t => sub_eq_zero.mp (hy t)) hb
  rwa [show {i | bit B i = 1} = B by ext; exact bit_eq B _] at hg

/-- One prescribed window forces a unique completion. Any other tile that
passes its own D+1-site test entirely inside that data has the same complement.
The second interval may depend on the tile. -/
theorem simultaneous (F : Finset ℤ) (h : F.Nonempty) (C : Set ℤ)
    (s : ℤ) (n : ℕ) (hn : window (diam F h) ≤ n) (patch : Patch F C s n) :
    ∃ B : Set ℤ, UniqueCover F B ∧
      (∀ i : ℤ, s - F.max' h ≤ i → i < s + n - F.min' h → (i ∈ B ↔ i ∈ C)) ∧
      ∀ (G : Finset ℤ) (r : ℤ), Patch G C r (diam F h + 1) →
        (∀ t : ℤ, r ≤ t → t < r + (↑(diam F h + 1 : ℕ) : ℤ) →
          ∀ a ∈ G, s - F.max' h ≤ t-a ∧ t-a < s + n - F.min' h) →
        UniqueCover G B := by
  obtain ⟨B,⟨hB,agree⟩,_⟩ := unique_patch_extension F h C s n hn patch
  refine ⟨B,hB,agree,?_⟩
  intro G r hg inside
  apply linear_test F h B hB G r
  intro t ht hu
  have eq : ∀ u : ℤ × ℤ,
      (u.1 ∈ G ∧ u.2 ∈ B ∧ u.1 + u.2 = t) ↔
      (u.1 ∈ G ∧ u.2 ∈ C ∧ u.1 + u.2 = t) := by
    rintro ⟨a,b⟩
    change (a ∈ G ∧ b ∈ B ∧ a + b = t) ↔ (a ∈ G ∧ b ∈ C ∧ a + b = t)
    by_cases ha : a ∈ G
    · by_cases hab : a + b = t
      · obtain ⟨l,u⟩ := inside t ht hu a ha
        rw [agree b (by omega) (by omega)]
      simp [hab]
    simp [ha]
  simp_rw [eq]
  exact hg t ht hu


/-- The D+1 in the secondary test cannot be decreased, at any diameter.
Delete zero from a complete residue interval for the fixed complement. -/
theorem linear_test_sharp (d : ℕ) :
    ∃ (F : Finset ℤ) (h : F.Nonempty) (B : Set ℤ) (G : Finset ℤ),
      diam F h = d ∧ UniqueCover F B ∧ Patch G B 1 d ∧ ¬ UniqueCover G B := by
  let F := (Finset.range (d+1)).image (fun i : ℕ => (i : ℤ))
  let p : ℤ := d + 1
  let B : Set ℤ := {z | p ∣ z}
  have hp : 0 < p := by unfold p; omega
  have mem : ∀ a : ℤ, a ∈ F ↔ 0 ≤ a ∧ a < p := by
    intro a
    unfold F p
    rw [Finset.mem_image]
    constructor
    · rintro ⟨i,hi,rfl⟩
      rw [Finset.mem_range] at hi
      omega
    · rintro ⟨hl,hu⟩
      exact ⟨a.toNat, Finset.mem_range.mpr (by omega), by omega⟩
  have h0 : (0:ℤ) ∈ F := (mem 0).mpr ⟨le_rfl,hp⟩
  have hd : (d:ℤ) ∈ F := (mem d).mpr (by unfold p; omega)
  have h : F.Nonempty := ⟨0,h0⟩
  have lo : F.min' h = 0 :=
    le_antisymm (Finset.min'_le _ _ h0) ((mem _).mp (Finset.min'_mem _ h)).1
  have hi : F.max' h = d := by
    have := ((mem _).mp (Finset.max'_mem _ h)).2
    have := Finset.le_max' _ _ hd
    unfold p at *
    omega
  have hb : (0:ℤ) ∈ B := dvd_zero _
  have rem : ∀ a b : ℤ, a ∈ F → b ∈ B → (a+b) % p = a := by
    intro a b ha hB
    obtain ⟨l,u⟩ := (mem a).mp ha
    obtain ⟨m,hm⟩ := (show p ∣ b from hB)
    rw [hm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt l u]
  refine ⟨F,h,B,F.erase 0,?_,?_,?_,?_⟩
  · simp [diam,hi,lo]
  · intro t
    have hdiv : t % p + p * (t/p) = t := by rw [Int.emod_def, sub_add_cancel]
    refine ⟨(t % p,p*(t/p)),⟨(mem _).mpr ⟨Int.emod_nonneg t hp.ne', Int.emod_lt_of_pos t hp⟩,
      ⟨t/p,rfl⟩,hdiv⟩,?_⟩
    rintro ⟨a,b⟩ ⟨ha,hb',hab⟩
    change a + b = t at hab
    have he := rem a b ha hb'
    rw [hab] at he
    exact Prod.ext he.symm (show b = p * (t / p) by omega)
  · intro t ht hu
    have htp : t < p := by unfold p; omega
    refine ⟨(t,0),⟨Finset.mem_erase.mpr ⟨by omega,(mem t).mpr ⟨by omega,htp⟩⟩,
      hb,add_zero _⟩,?_⟩
    rintro ⟨a,b⟩ ⟨ha,hb',hab⟩
    change a + b = t at hab
    have he := rem a b (Finset.mem_erase.mp ha).2 hb'
    rw [hab,Int.emod_eq_of_lt (by omega) htp] at he
    exact Prod.ext he.symm (show b = 0 by omega)
  · intro hall
    obtain ⟨⟨a,b⟩,⟨ha,hb',hab⟩,_⟩ := hall 0
    change a + b = 0 at hab
    have he := rem a b (Finset.mem_erase.mp ha).2 hb'
    rw [hab, Int.emod_eq_of_lt le_rfl hp] at he
    exact (Finset.mem_erase.mp ha).1 he.symm

end Atlas426.Window
#print axioms Atlas426.Window.linear_test
#print axioms Atlas426.Window.simultaneous
#print axioms Atlas426.Window.linear_test_sharp
