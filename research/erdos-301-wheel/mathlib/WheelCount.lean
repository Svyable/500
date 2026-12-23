/-
Copyright 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HarmonicTiling

open Finset
open scoped BigOperators
namespace Erdos301

def residues (M : ℕ) : Finset ℕ :=
  (Icc 1 M).filter (fun a => a.Coprime M)

theorem wheel_count {M N b t : ℕ} (hM : 0<M) (hb : 0<b) (ht : 0<t) :
    (residues M).card * (N/(M*b*t)) ≤
      ((core M N).filter (fun a => t ≤ N/(a*b))).card := by
  classical
  let K := N/(M*b*t)
  let U := (range K).product (residues M)
  let f := fun z : ℕ×ℕ => M*z.1+z.2
  have hf : Set.InjOn f (↑U : Set (ℕ×ℕ)) := by
    intro z hz w hw he
    have hz' := mem_filter.mp (mem_product.mp hz).2
    have hw' := mem_filter.mp (mem_product.mp hw).2
    have hzr := mem_Icc.mp hz'.1
    have hwr := mem_Icc.mp hw'.1
    change M*z.1+z.2 = M*w.1+w.2 at he
    have he' : M*z.1+(z.2-1) = M*w.1+(w.2-1) := by omega
    have hq := congrArg (fun x => x/M) he'
    have hzsmall : z.2-1<M := by omega
    have hwsmall : w.2-1<M := by omega
    rw [Nat.mul_add_div hM,Nat.mul_add_div hM,Nat.div_eq_of_lt hzsmall,Nat.div_eq_of_lt hwsmall] at hq
    simp at hq
    exact Prod.ext hq (by rw [hq] at he; omega)
  have hsub : U.image f ⊆ (core M N).filter (fun a => t ≤ N/(a*b)) := by
    intro a ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    have hz' := mem_product.mp hz
    have hj := mem_range.mp hz'.1
    have hr := mem_filter.mp hz'.2
    have hr' := mem_Icc.mp hr.1
    have hpos : 0 < f z := by dsimp [f]; omega
    have hbound : f z ≤ M*K := by
      dsimp [f]
      calc
        _ ≤ M*z.1+M := Nat.add_le_add_left hr'.2 _
        _ = M*(z.1+1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    have hm : M*K*b*t ≤ N := by
      dsimp [K]
      calc
        _ = (N/(M*b*t))*(M*b*t) := by ring
        _ ≤ _ := Nat.div_mul_le_self _ _
    have hmul : f z*b*t ≤ N :=
      (Nat.mul_le_mul_right t (Nat.mul_le_mul_right b hbound)).trans hm
    have hN : f z ≤ N := by
      exact (Nat.le_mul_of_pos_right _ (Nat.mul_pos hb ht)).trans (by simpa [Nat.mul_assoc] using hmul)
    have hcop : (f z).Coprime M := by
      dsimp [f]
      rw [Nat.mul_comm M z.1,Nat.add_comm]
      simpa using hr.2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos,hN⟩,hcop⟩,
      (Nat.le_div_iff_mul_le (Nat.mul_pos hpos hb)).mpr (by simpa [Nat.mul_comm t] using hmul)⟩
  have H := card_le_card hsub
  rw [card_image_of_injOn hf, show U.card = K*(residues M).card by simp [U]] at H
  simpa [K,Nat.mul_comm] using H

theorem wheel_sum (B T : Finset ℕ) {M N : ℕ}
    (hM : 0<M) (hB : ∀ b ∈ B, 0<b) (hT : ∀ t ∈ T, 0<t) :
    (∑ b ∈ B, ∑ t ∈ T, (residues M).card * (N/(M*b*t))) ≤
      ∑ z ∈ basePairs B M N, (thresholds T (N/(z.2*z.1))).card := by
  classical
  have hp : (∑ z ∈ basePairs B M N, (thresholds T (N/(z.2*z.1))).card) =
      ∑ b ∈ B, ∑ a ∈ core M N, (thresholds T (N/(a*b))).card :=
    sum_product B (core M N) (fun z => (thresholds T (N/(z.2*z.1))).card)
  rw [hp]
  apply sum_le_sum
  intro b hb
  have hrewrite : (∑ a ∈ core M N, (thresholds T (N/(a*b))).card) =
      ∑ t ∈ T, ((core M N).filter (fun a => t ≤ N/(a*b))).card := by
    simp only [thresholds,card_filter]
    exact sum_comm
  rw [hrewrite]
  exact sum_le_sum (fun t ht => wheel_count hM (hB b hb) (hT t ht))


/-- Uniform affine version. The finite base box incurs an explicit floor error. -/
theorem affine_budget {B C T A : Finset ℕ} {M N e : ℕ}
    (hM : 0<M) (hA : A ⊆ Icc 1 N) (hfree : NoUnitFractionSum A)
    (hB : ∀ b ∈ B, 0<b) (hC : ∀ c ∈ C, 0<c) (hT : ∀ t∈T, 0<t)
    (hdiv : ∀ b∈B, ∀ c∈C, b*c ∣ M^e)
    (hinj : ((B.product C : Finset (ℕ×ℕ)) : Set (ℕ×ℕ)).InjOn (fun z => z.1*z.2))
    (hcert : ∀ S ⊆ C, NoUnitFractionSum S → ∀ t∈T,
      (thresholds T t).card ≤ ((initialBox C t) \ S).card) :
    (A.card : ℚ) ≤
      (1 - ∑ b∈B, ∑ t∈T, ((residues M).card : ℚ)/(M*b*t : ℕ)) * N
        + (residues M).card * B.card * T.card := by
  classical
  have h := finite_omission_budget hA hfree hB hC hdiv hinj hcert
  have h' := wheel_sum B T (N := N) hM hB hT
  have hnat : A.card + (∑ b∈B, ∑ t∈T, (residues M).card * (N/(M*b*t))) ≤ N := by omega
  have hQ : (A.card : ℚ) + (∑ b∈B, ∑ t∈T, ((residues M).card : ℚ) * ↑(N/(M*b*t))) ≤ N := by
    exact_mod_cast hnat
  have hfloor (b t : ℕ) (hb : b∈B) (ht : t∈T) :
      (N:ℚ)/(M*b*t:ℕ) ≤ ↑(N/(M*b*t):ℕ)+1 := by
    have hp : 0<M*b*t := Nat.mul_pos (Nat.mul_pos hM (hB b hb)) (hT t ht)
    have hlt := Nat.mod_lt N hp
    have he := Nat.div_add_mod N (M*b*t)
    have hltQ : ((↑(N%(M*b*t):ℕ)):ℚ)<(M*b*t:ℕ) := by exact_mod_cast hlt
    have heQ : ((M*b*t:ℕ):ℚ) * (↑(N/(M*b*t):ℕ)) + (↑(N%(M*b*t)):ℚ) = N := by
      exact_mod_cast he
    apply (div_le_iff₀ (by exact_mod_cast hp)).mpr
    nlinarith
  have hs : (∑ b∈B, ∑ t∈T, ((residues M).card : ℚ)/(M*b*t:ℕ)*N) ≤
      ∑ b∈B, ∑ t∈T, ((residues M).card:ℚ) * (↑(N/(M*b*t):ℕ)+1) := by
    apply sum_le_sum
    intro b hb
    apply sum_le_sum
    intro t ht
    calc
      _ = ((residues M).card:ℚ) * ((N:ℚ)/(M*b*t:ℕ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hfloor b t hb ht) (by positivity)
  simp_rw [mul_add,mul_one,sum_add_distrib] at hs
  simp only [sum_const,nsmul_eq_mul] at hs
  
  simp_rw [← sum_mul] at hs
  rw [sub_mul,one_mul]
  nlinarith

#print axioms affine_budget
#print axioms wheel_count
#print axioms wheel_sum
end Erdos301
