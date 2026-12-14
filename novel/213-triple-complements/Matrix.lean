import Build
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

open Finset
namespace Atlas213

/-- A column is the set of rows on which it is one. -/
abbrev Columns (m n : ℕ) := Fin n → Finset (Fin m)

def Avoids {m n : ℕ} (A : Columns m n) (t : ℕ) : Prop :=
  ∀ r : Finset (Fin m), r.card = m-3 → (univ.filter (fun j => r ⊆ A j)).card < t

def Represents {m n : ℕ} (A : Columns m n) (F : MatrixCounts (Fin m)) : Prop :=
  ∀ g : Finset (Fin m) → ℤ,
    (∑ e ∈ (univ : Finset (Fin m)).powerset, g e * F e) = ∑ j, g (A j)ᶜ

variable {m n : ℕ}

theorem encode (A : Columns m n) :
    ∃ F : MatrixCounts (Fin m), (∀ e, 0 ≤ F e) ∧ Represents A F := by
  refine ⟨fun e => ∑ j, if (A j)ᶜ = e then (1:ℤ) else 0,?_,?_⟩
  · intro e
    apply sum_nonneg
    intro i _
    split <;> decide
  · intro g
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    simp [mul_ite]

theorem decode (F : MatrixCounts (Fin m)) (nn : ∀ e, 0 ≤ F e) (sz : cols univ F = n) :
    ∃ A : Columns m n, Represents A F := by
  let s := (univ : Finset (Fin m)).powerset
  let copies : Finset (Σ _ : Finset (Fin m), ℕ) := s.sigma fun e => range (F e).toNat
  have len : Fintype.card ↥copies = n := by
    rw [Fintype.card_coe]
    unfold copies
    rw [card_sigma]
    simp only [card_range]
    apply Int.ofNat_inj.mp
    rw [Nat.cast_sum]
    simpa only [Int.toNat_of_nonneg (nn _), s, cols] using sz
  let φ := Fintype.equivFinOfCardEq len
  refine ⟨fun j => (φ.symm j).val.1ᶜ,?_⟩
  intro g
  calc
    _ = ∑ x ∈ copies, g x.1 := by
      unfold copies
      rw [sum_sigma]
      apply sum_congr rfl
      intro e _
      change g e * F e = ∑ _i ∈ range (F e).toNat, g e
      rw [sum_const,nsmul_eq_mul,card_range,Int.toNat_of_nonneg (nn e),mul_comm]
    _ = ∑ x : ↥copies, g x.val.1 := (sum_attach copies (fun x => g x.1)).symm
    _ = _ := Fintype.sum_equiv φ _ _ (by intro i; simp)

variable {F : MatrixCounts (Fin m)} {A : Columns m n}

theorem Represents.size (h : Represents A F) : cols univ F = n := by
  simpa [cols] using h (fun _ => 1)

theorem Represents.total (h : Represents A F) :
    ones univ F = (∑ j, (A j).card : ℕ) := by
  unfold ones
  rw [h,Nat.cast_sum]
  apply sum_congr rfl
  intro j _
  rw [card_compl,Fintype.card_fin,card_fin]
  have := card_le_univ (A j)
  rw [Fintype.card_fin] at this
  omega

theorem Represents.rows (h : Represents A F) (t : Finset (Fin m)) :
    cols t F = ((univ.filter (fun j => tᶜ ⊆ A j)).card:ℤ) := by
  have u := h (fun e => if e ⊆ t then 1 else 0)
  simp only [ite_mul,one_mul,zero_mul,← sum_filter] at u
  have eq : (univ : Finset (Fin m)).powerset.filter (· ⊆ t) = t.powerset := by
    ext e; simp
  rw [eq] at u
  unfold cols
  rw [u,sum_const,nsmul_eq_mul,mul_one]
  congr 2
  ext j
  simp only [mem_filter,mem_univ,true_and]
  exact compl_le_iff_compl_le

theorem Represents.iff_free (h : Represents A F) (nn : ∀ e, 0 ≤ F e)
    (hm : 3 ≤ m) (a : ℕ) : Free univ a F ↔ Avoids A (3*a+2) := by
  constructor
  · intro ok r hr
    have sz : rᶜ.card = 3 := by rw [card_compl,Fintype.card_fin,hr]; omega
    have p := ok.2 rᶜ (mem_powersetCard.mpr ⟨subset_univ _,sz⟩)
    rw [h.rows,compl_compl] at p
    omega
  · intro ok
    refine ⟨nn,?_⟩
    intro t ht
    have p := ok tᶜ (by rw [card_compl,Fintype.card_fin,(mem_powersetCard.mp ht).2])
    rw [h.rows]
    omega

end Atlas213
