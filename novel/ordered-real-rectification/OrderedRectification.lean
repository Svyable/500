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
    calc
      _ = (↑(∑ i, b.equivFun x i • b i : W) : ℝ) := by
        simp only [Submodule.coe_sum, Submodule.coe_smul, zsmul_eq_mul]
      _ = _ := congrArg (fun z : W => (z:ℝ)) (b.sum_equivFun x)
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
      _ = _ := by rw [mul_one, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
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
      · have e := min_le_right δ (d/3); linarith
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

namespace OrderedRectification

/-- Extension off the finite span is deliberately unconstrained. -/
theorem ordered_map (T : Finset ℝ) :
    ∃ f : ℝ → ℤ, f 0=0 ∧ StrictMonoOn f (T:Set ℝ) ∧
      ∀ x∈Submodule.span ℤ (T:Set ℝ), ∀ y∈Submodule.span ℤ (T:Set ℝ),
        f (x+y)=f x+f y := by
  classical
  let W := Submodule.span ℤ (T:Set ℝ)
  obtain ⟨_,_,_,h,_,ho⟩ := ordered_span T (ε:=1) (by norm_num) 1
  let f (x : ℝ) : ℤ := if hx : x∈W then h ⟨x,hx⟩ else 0
  have hf (x : ℝ) (hx : x∈W) : f x=h ⟨x,hx⟩ := dite_eq_left hx
  refine ⟨f,?_,?_,?_⟩
  · rw [hf _ (W.zero_mem)]
    exact map_zero h
  · intro x hx y hy hxy
    have hxW : x∈W := Submodule.subset_span hx
    have hyW : y∈W := Submodule.subset_span hy
    rw [hf x hxW,hf y hyW]
    exact ho ⟨x,hxW⟩ ⟨y,hyW⟩ hx hy hxy
  · intro x hx y hy
    rw [hf _ (W.add_mem hx hy),hf x hx,hf y hy]
    exact map_add h ⟨x,hx⟩ ⟨y,hy⟩

/-- Integer profile with exactly the same mark and positive-step counts.
Only finite three-term progression incidence is transported; no affine
spacing or absolute interval length is preserved by this consumer. -/
theorem real_ap_cover_to_nat (A D : Finset ℝ)
    (hA : ∀ a∈A, 0≤a) (hD : ∀ d∈D, 0<d)
    (cover : ∀ d∈D, ∃ p∈A, p+d∈A ∧ p+2*d∈A) :
    ∃ A' D' : Finset ℕ, A'.card=A.card ∧ D'.card=D.card ∧
      (∀ d∈D', 0<d) ∧
      (∀ d∈D', ∃ p∈A', p+d∈A' ∧ p+2*d∈A') := by
  classical
  let T := insert 0 (A∪D)
  have h0 : (0:ℝ)∈T := mem_insert_self _ _
  obtain ⟨f,hf0,hmono,hadd⟩ := ordered_map T
  have hAT : A⊆T := fun a ha=>mem_insert_of_mem (mem_union_left _ ha)
  have hDT : D⊆T := fun d hd=>mem_insert_of_mem (mem_union_right _ hd)
  have hnon (x : ℝ) (hx : x∈T) (hp : 0≤x) : 0≤f x := by
    rcases hp.eq_or_lt with e | e
    · rw [← e,hf0]
    · rw [← hf0]
      exact (hmono h0 hx e).le
  let g (x : ℝ) : ℕ := (f x).toNat
  have hg (x : ℝ) (hx : x∈T) (hp : 0≤x) : (g x : ℤ)=f x :=
    Int.toNat_of_nonneg (hnon x hx hp)
  have hgi (x y : ℝ) (hx : x∈T) (hy : y∈T) (hxp : 0≤x) (hyp : 0≤y)
      (e : g x=g y) : x=y := by
    have he := congrArg (fun z : ℕ => (z:ℤ)) e
    rw [hg x hx hxp,hg y hy hyp] at he
    exact hmono.injOn hx hy he
  have hW (x : ℝ) (hx : x∈T) : x∈Submodule.span ℤ (T:Set ℝ) :=
    Submodule.subset_span hx
  refine ⟨A.image g,D.image g,?_,?_,?_,?_⟩
  · exact card_image_of_injOn (fun x hx y hy e=>hgi x y (hAT hx) (hAT hy) (hA x hx) (hA y hy) e)
  · exact card_image_of_injOn (fun x hx y hy e=>hgi x y (hDT hx) (hDT hy) (hD x hx).le (hD y hy).le e)
  · intro d hd
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hd
    have hp := hmono h0 (hDT hz) (hD z hz)
    rw [hf0,← hg z (hDT hz) (hD z hz).le] at hp
    exact_mod_cast hp
  · intro d hd
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hd
    obtain ⟨p,hp,hp1,hp2⟩ := cover z hz
    have ep1 : g (p+z)=g p+g z := by
      apply Int.ofNat_inj.mp
      rw [Int.natCast_add,hg _ (hAT hp1) (hA _ hp1),hg _ (hAT hp) (hA _ hp),
        hg _ (hDT hz) (hD _ hz).le]
      exact hadd p (hW p (hAT hp)) z (hW z (hDT hz))
    have ep2 : g (p+2*z)=g p+2*g z := by
      apply Int.ofNat_inj.mp
      rw [Int.natCast_add,Int.natCast_mul,hg _ (hAT hp2) (hA _ hp2),hg _ (hAT hp) (hA _ hp),
        hg _ (hDT hz) (hD _ hz).le]
      have e := hadd (p+z) (hW _ (hAT hp1)) z (hW z (hDT hz))
      have e' := hadd p (hW p (hAT hp)) z (hW z (hDT hz))
      rw [show p+2*z=(p+z)+z by ring,e,e']
      push_cast
      ring
    exact ⟨g p,mem_image_of_mem _ hp,ep1 ▸ mem_image_of_mem g hp1,ep2 ▸ mem_image_of_mem g hp2⟩

/-- The opposite direction is ordinary natural-to-real embedding. -/
theorem nat_ap_cover_to_real (A D : Finset ℕ) (hD : ∀ d∈D, 0<d)
    (cover : ∀ d∈D, ∃ p∈A, p+d∈A ∧ p+2*d∈A) :
    ∃ A' D' : Finset ℝ, A'.card=A.card ∧ D'.card=D.card ∧
      (∀ a∈A', 0≤a) ∧ (∀ d∈D', 0<d) ∧
      (∀ d∈D', ∃ p∈A', p+d∈A' ∧ p+2*d∈A') := by
  classical
  let f (n : ℕ) : ℝ := n
  refine ⟨A.image f,D.image f,card_image_of_injective _ Nat.cast_injective,
    card_image_of_injective _ Nat.cast_injective,?_,?_,?_⟩
  · intro a ha
    obtain ⟨z,_,rfl⟩ := mem_image.mp ha
    exact Nat.cast_nonneg z
  · intro d hd
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hd
    change (0:ℝ)<(z:ℝ)
    exact_mod_cast hD z hz
  · intro d hd
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hd
    obtain ⟨p,hp,hp1,hp2⟩ := cover z hz
    refine ⟨f p,mem_image_of_mem _ hp,?_,?_⟩
    · simpa [f] using mem_image_of_mem f hp1
    · simpa [f] using mem_image_of_mem f hp2

#print axioms ordered_map
#print axioms real_ap_cover_to_nat
#print axioms nat_ap_cover_to_real
end OrderedRectification

namespace OrderedRectification
/-- A rounded functional on the basis 1,√2: exact floor and error, not a
floating-point check. The previous arbitrary radix reverses 2−√2, whereas
the rounded functional makes that element strictly positive. -/
theorem irrational_rounding_control :
    ⌊100*Real.sqrt 2⌋ = (141:ℤ) ∧
      |(141:ℝ)/100-Real.sqrt 2| < 1/100 ∧
      0 < (2:ℝ)-Real.sqrt 2 ∧
      2-19 < (0:ℤ) ∧ 0 < (200-141:ℤ) := by
  have hs := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  have hp := Real.sqrt_nonneg (2:ℝ)
  have hl : (141:ℝ)/100 < Real.sqrt 2 := by
    by_contra! hn
    nlinarith [mul_nonneg hp (sub_nonneg.mpr hn)]
  have hu : Real.sqrt 2 < (142:ℝ)/100 := by
    by_contra! hn
    nlinarith [mul_nonneg hp (sub_nonneg.mpr hn)]
  refine ⟨?_,?_,by linarith,by norm_num,by norm_num⟩
  · apply Int.floor_eq_iff.mpr
    constructor <;> push_cast <;> linarith
  · rw [abs_lt]; constructor <;> linarith

#print axioms irrational_rounding_control
end OrderedRectification
