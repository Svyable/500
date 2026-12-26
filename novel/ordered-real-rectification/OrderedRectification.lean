import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! Order-faithful finite additive rectification in the real line.
The finite free integer basis is the same native mechanism as #552.
Rounding scaled basis values replaces the previous arbitrary radix separator.
No uniform bound on the scale, nor global strict order preservation, is claimed. -/

open Finset
namespace OrderedRectification

/-- Approximate any specified finite pool of real values using one integer
additive homomorphism on its generated subgroup, at any sufficiently large scale. -/
theorem approximate_span (T : Finset ℝ) {ε : ℝ} (hε : 0 < ε) (L : ℕ) :
    ∃ M : ℕ, 0 < M ∧ L ≤ M ∧
      ∃ h : (Submodule.span ℤ (T : Set ℝ)) →+ ℤ,
        ∀ x : Submodule.span ℤ (T : Set ℝ), (x : ℝ) ∈ T →
          |(h x : ℝ) / M - (x : ℝ)| < ε := by
  classical
  let W := Submodule.span ℤ (T : Set ℝ)
  let : Module.Finite ℤ W := Module.Finite.span_finset ℤ T
  obtain ⟨n,b⟩ := Module.basisOfFiniteTypeTorsionFree' (R:=ℤ) (M:=W)
  let lift (x : T) : W := ⟨x, Submodule.subset_span x.property⟩
  let cost (x : W) : ℕ := ∑ i, (b.equivFun x i).natAbs
  let C := T.attach.sup (fun x => cost (lift x))
  obtain ⟨m,hm⟩ := exists_nat_gt ((C : ℝ) / ε)
  let M := max (m+1) L
  have hM : 0 < M := lt_of_lt_of_le (Nat.zero_lt_succ m) (le_max_left _ _)
  have hMC : (C : ℝ) < ε * (M : ℝ) := by
    have hm' : (C : ℝ) / ε < (M : ℝ) := hm.trans_le (by exact_mod_cast (show m ≤ M from (Nat.le_succ m).trans (le_max_left _ _)))
    have := (div_lt_iff₀ hε).mp hm'
    linarith
  let a (i : Fin n) : ℤ := ⌊(M : ℝ) * (b i : ℝ)⌋
  let h : W →+ ℤ :=
    { toFun := fun x => ∑ i, (b.equivFun x i)*a i
      map_zero' := by simp
      map_add' := by intro x y; simp [map_add, add_mul, Finset.sum_add_distrib] }
  refine ⟨M,hM,le_max_right _ _,h,?_⟩
  intro x hx
  have hcost : cost x ≤ C := Finset.le_sup (s:=T.attach) (f:=fun z => cost (lift z))
    (mem_attach _ ⟨(x:ℝ),hx⟩)
  have hb : ∑ i, (b.equivFun x i : ℝ) * (b i : ℝ) = (x : ℝ) := by
    have e := congrArg (fun z : W => (z:ℝ)) (b.sum_equivFun x)
    simpa [zsmul_eq_mul] using e
  have hsum : (h x : ℝ) - (M:ℝ)*(x:ℝ) =
      ∑ i, (b.equivFun x i : ℝ) * ((a i : ℝ) - (M:ℝ)*(b i : ℝ)) := by
    change ((∑ i, b.equivFun x i * a i : ℤ):ℝ) - _ = _
    rw [Int.cast_sum, ← hb, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    ring
  have hterm (i : Fin n) :
      |(b.equivFun x i : ℝ) * ((a i : ℝ) - (M:ℝ)*(b i : ℝ))| ≤
        (b.equivFun x i).natAbs := by
    have ha₁ : (a i : ℝ) ≤ (M:ℝ)*(b i : ℝ) := Int.floor_le _
    have ha₂ : (M:ℝ)*(b i : ℝ) < (a i : ℝ)+1 := Int.lt_floor_add_one _
    have ha : |(a i : ℝ) - (M:ℝ)*(b i : ℝ)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    rw [abs_mul]
    calc
      _ ≤ |(b.equivFun x i : ℝ)| * 1 := mul_le_mul_of_nonneg_left ha (abs_nonneg _)
      _ = _ := by rw [mul_one]; exact_mod_cast (Int.natCast_natAbs (b.equivFun x i)).symm
  have herr : |(h x : ℝ) - (M:ℝ)*(x:ℝ)| ≤ (C:ℝ) := by
    rw [hsum]
    calc
      _ ≤ ∑ i, |(b.equivFun x i : ℝ) * ((a i : ℝ) - (M:ℝ)*(b i : ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ((b.equivFun x i).natAbs : ℝ) := Finset.sum_le_sum (fun i _ => hterm i)
      _ = (cost x : ℝ) := by simp [cost]
      _ ≤ (C : ℝ) := by exact_mod_cast hcost
  have hM' : (0:ℝ)<M := by exact_mod_cast hM
  have heq : (h x : ℝ)/M-(x:ℝ) = ((h x:ℝ)-(M:ℝ)*(x:ℝ))/M := by
    field_simp
  rw [heq, abs_div, abs_of_pos hM']
  apply (div_lt_iff₀ hM').mpr
  exact herr.trans_lt hMC

/-- A finite family of strictly positive distances has a common strictly
positive safety radius. -/
theorem finite_radius (S : Finset ℝ) :
    ∃ δ : ℝ, 0<δ ∧ ∀ d ∈ S, 0<d → 2*δ<d := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1,by norm_num,by simp⟩
  | @insert x s hx ih =>
    obtain ⟨δ,hδ,hs⟩ := ih
    by_cases h : 0<x
    · refine ⟨min δ (x/3), lt_min hδ (by linarith), ?_⟩
      intro d hd hdpos
      rcases mem_insert.mp hd with rfl | hd
      · have e := min_le_right δ (x/3); linarith
      · have e := min_le_left δ (x/3); have e' := hs d hd hdpos; linarith
    · refine ⟨δ,hδ,?_⟩
      intro d hd hdpos
      rcases mem_insert.mp hd with rfl | hd
      · contradiction
      · exact hs d hd hdpos

/-- Simultaneously preserve every finite-pool strict comparison, and
approximate the numerical values at arbitrary accuracy and minimum scale. -/
theorem ordered_span (T : Finset ℝ) {ε : ℝ} (hε : 0<ε) (L : ℕ) :
    ∃ M : ℕ, 0<M ∧ L≤M ∧
      ∃ h : (Submodule.span ℤ (T : Set ℝ)) →+ ℤ,
        (∀ x : Submodule.span ℤ (T : Set ℝ), (x:ℝ)∈T →
          |(h x : ℝ)/M-(x:ℝ)|<ε) ∧
        (∀ x y : Submodule.span ℤ (T : Set ℝ), (x:ℝ)∈T → (y:ℝ)∈T →
          (x:ℝ)<(y:ℝ) → h x < h y) := by
  classical
  obtain ⟨δ,hδ,hd⟩ := finite_radius ((T.product T).image (fun p => p.2-p.1))
  obtain ⟨M,hM,hL,h,hh⟩ := approximate_span T (lt_min hε hδ) L
  refine ⟨M,hM,hL,h,?_,?_⟩
  · intro x hx; exact (hh x hx).trans_le (min_le_left _ _)
  · intro x y hx hy hxy
    have hex : |(h x:ℝ)/M-(x:ℝ)|<δ := (hh x hx).trans_le (min_le_right _ _)
    have hey : |(h y:ℝ)/M-(y:ℝ)|<δ := (hh y hy).trans_le (min_le_right _ _)
    have hgap : 2*δ < (y:ℝ)-(x:ℝ) := hd _ (mem_image.mpr ⟨((x:ℝ),(y:ℝ)),mem_product.mpr ⟨hx,hy⟩,rfl⟩) (sub_pos.mpr hxy)
    have he₁ := (abs_lt.mp hex).2
    have he₂ := (abs_lt.mp hey).1
    have hlt : (h x:ℝ)/M < (h y:ℝ)/M := by linarith
    have hM' : (0:ℝ)<M := by exact_mod_cast hM
    have he := (div_lt_div_iff_of_pos_right hM').mp hlt
    exact_mod_cast he

#print axioms approximate_span
#print axioms finite_radius
#print axioms ordered_span
end OrderedRectification
