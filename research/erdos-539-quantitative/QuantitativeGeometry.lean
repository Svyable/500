/-
Copyright 2026 Sven Hardy Benson.
Portions copyright 2026 Kenta Kitamura.
Apache-2.0.
The asymmetric mixed-fibre lemma adapts Kenta Kitamura's Apache-2.0
mixed_growth proof; the product-excess recursion is new in this file.
-/
import KitaGeometry
import QuantitativeAlgebra
open Finset Erdos539Geometry
namespace Erdos539Quantitative
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
noncomputable section
local instance (priority := 2000) {α : Type*} : DecidableEq (α → ℝ) := Classical.decEq _
variable {ι κ : Type*}
theorem mixed_growth_asymmetric (E : Finset ((ι → ℝ) × (κ → ℝ))) (U : Finset (ι → ℝ))
    {c c' a b L M : ℝ} (hc : 0 < c) (hc' : 0 < c') (ha : 0 ≤ a) (hb : 0 ≤ b) (hL : 0 < L) (hM : 0 < M)
    (hU : L ≤ U.card)
    (hcommon : ∀ x ∈ U, ∀ x' ∈ U, M ≤ (commonNeighbors E x x').card)
    (hleft : ∀ V : Finset (ι → ℝ), V.Nonempty →
      c * (V.card : ℝ) ^ a ≤ (posDiff V).card)
    (hright : ∀ V : Finset (κ → ℝ), V.Nonempty →
      c' * (V.card : ℝ) ^ b ≤ (posDiff V).card) :
    c * c' * L ^ a * M ^ b ≤ (posDiff (mixedSet E)).card := by
  classical
  have hw : ∀ u : ↥(posDiff U), ∃ p : (ι → ℝ) × (ι → ℝ),
      p.1 ∈ U ∧ p.2 ∈ U ∧ pdiff p.1 p.2 = u := by
    intro u
    obtain ⟨x,hx,x',hx',h⟩ := mem_posDiff.mp u.property
    exact ⟨(x,x'),hx,hx',h⟩
  choose w hw using hw
  let C : (ι → ℝ) → Finset (κ → ℝ) := fun u ↦
    if hu : u ∈ posDiff U then
      commonNeighbors E (w ⟨u,hu⟩).1 (w ⟨u,hu⟩).2
    else ∅
  have hCM : ∀ u ∈ posDiff U, M ≤ ((C u).card : ℝ) := by
    intro u hu
    dsimp [C]
    rw [dite_eq_left hu]
    exact hcommon _ (hw ⟨u,hu⟩).1 _ (hw ⟨u,hu⟩).2.1
  have hCgeom : ∀ u ∈ posDiff U, ∃ x ∈ U, ∃ x' ∈ U,
      pdiff x x' = u ∧ ∀ y ∈ C u, (x,y) ∈ E ∧ (x',y) ∈ E := by
    intro u hu
    refine ⟨(w ⟨u,hu⟩).1,(hw ⟨u,hu⟩).1,(w ⟨u,hu⟩).2,
      (hw ⟨u,hu⟩).2.1,(hw ⟨u,hu⟩).2.2,?_⟩
    intro y hy
    dsimp [C] at hy
    rw [dite_eq_left hu] at hy
    exact (Finset.mem_filter.mp hy).2
  have hCnonempty : ∀ u ∈ posDiff U, (C u).Nonempty := by
    intro u hu
    apply Finset.card_pos.mp
    exact_mod_cast (lt_of_lt_of_le hM (hCM u hu))
  have hUempty : U.Nonempty := by
    apply Finset.card_pos.mp
    exact_mod_cast (lt_of_lt_of_le hL hU)
  have hleft' : c * L ^ a ≤ (posDiff U).card := by
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hL.le hU ha) hc.le).trans
      (hleft U hUempty)
  have hright' : ∀ u ∈ posDiff U, c' * M ^ b ≤ ((posDiff (C u)).card : ℝ) := by
    intro u hu
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hM.le (hCM u hu) hb) hc'.le).trans
      (hright (C u) (hCnonempty u hu))
  have hsum : ∑ u ∈ posDiff U, c' * M ^ b ≤
      ∑ u ∈ posDiff U, ((posDiff (C u)).card : ℝ) :=
    Finset.sum_le_sum hright'
  have hcount : (∑ u ∈ posDiff U, ((posDiff (C u)).card : ℝ)) ≤
      (posDiff (mixedSet E)).card := by
    exact_mod_cast sum_card_posDiff_le E U C hCgeom
  have hmul := mul_le_mul_of_nonneg_right hleft' (by positivity : 0 ≤ c' * M ^ b)
  calc
    c * c' * L ^ a * M ^ b = (c * L ^ a) * (c' * M ^ b) := by ring
    _ ≤ (posDiff U).card * (c' * M ^ b) := hmul
    _ = ∑ u ∈ posDiff U, c' * M ^ b := by simp
    _ ≤ (posDiff (mixedSet E)).card := hsum.trans hcount


def constant (d : ℕ) : ℝ := Real.exp (-2*(d:ℝ)^2*Real.log 2)
lemma const_pos (d : ℕ) : 0<constant d := Real.exp_pos _
lemma log_const (d : ℕ) : Real.log (constant d) = -2*(d:ℝ)^2*Real.log 2 := by
  simp [constant]

lemma growth_of_log {d : ℕ} {m q : ℝ} (hm : 0<m) (hq : 0<q)
    (h : alpha d * Real.log m - 2*(d:ℝ)^2*Real.log 2≤Real.log q) :
    constant d * m^(alpha d)≤q := by
  apply (Real.log_le_log_iff (mul_pos (const_pos d) (Real.rpow_pos_of_pos hm _)) hq).mp
  rw [Real.log_mul (ne_of_gt (const_pos d)) (ne_of_gt (Real.rpow_pos_of_pos hm _)),
      log_const,Real.log_rpow hm]
  linarith

/-- All finite coordinate sets, with an explicit exponentially decaying
excess exponent. The old symmetric induction only asserted existence. -/
theorem fixed_dimension_log (d : ℕ) :
    ∀ (ι : Type) [Fintype ι], Fintype.card ι=d →
      ∀ F : Finset (ι→ℝ), F.Nonempty →
      alpha d * Real.log (F.card:ℝ) - 2*(d:ℝ)^2*Real.log 2≤Real.log ((posDiff F).card:ℝ) := by
  classical
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro ι _ hd F hF
    obtain ⟨G,h0,hcard,hpd⟩ := exists_zero_translate F hF
    rw [←hcard,←hpd]
    have hGn : G.Nonempty := ⟨0,h0⟩
    have hn : (0:ℝ)<G.card := by exact_mod_cast hGn.card_pos
    have hn1 : (1:ℝ)≤G.card := by exact_mod_cast hGn.card_pos
    have hq : (0:ℝ)<(posDiff G).card := by exact_mod_cast (posDiff_nonempty hGn).card_pos
    have hnlog : 0≤Real.log (G.card:ℝ) := Real.log_nonneg hn1
    obtain ⟨P,B,hBG,hsize,hsgn⟩ := exists_large_orthant G
    rw [hd] at hsize
    have he : (0:ℝ)<B.card := by
      by_contra! h
      have hz : B.card=0 := by exact_mod_cast (le_antisymm h (by positivity : (0:ℝ)≤B.card))
      simp [hz] at hsize
      exact hGn.ne_empty hsize
    have hsizeR : (G.card:ℝ)≤(2:ℝ)^d*(B.card:ℝ) := by exact_mod_cast hsize
    have hsizeLog := (Real.log_le_log_iff hn (mul_pos (by positivity) he)).mpr hsizeR
    rw [Real.log_mul (by positivity) (ne_of_gt he),Real.log_pow] at hsizeLog
    have htwo : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
    have elementary (hbq : B.card≤(posDiff G).card) :
        alpha d*Real.log (G.card:ℝ)-2*(d:ℝ)^2*Real.log 2≤Real.log ((posDiff G).card:ℝ) := by
      have hh := (Real.log_le_log_iff he hq).mpr (by exact_mod_cast hbq)
      have ha := mul_le_mul_of_nonneg_right (alpha_bounds d).2 hnlog
      have hd2 : (d:ℝ)≤2*(d:ℝ)^2 := by
        by_cases hzero : d=0
        · simp [hzero]
        · have h1 : (1:ℝ)≤d := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hzero)
          nlinarith
      have hd2' := mul_le_mul_of_nonneg_right hd2 htwo
      linarith
    by_cases hP0 : P=∅
    · apply elementary
      apply card_le_posDiff_of_nonpos hBG h0
      intro x hx i
      exact (hsgn x hx).2 i (by simp [hP0])
    by_cases hPall : P=Finset.univ
    · apply elementary
      apply card_le_posDiff_of_nonneg hBG h0
      intro x hx i
      exact (hsgn x hx).1 i (by simp [hPall])
    let l := Fintype.card P
    let r := Fintype.card {i // i∉P}
    have hl : 0<l := by
      obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr hP0
      exact Fintype.card_pos_iff.mpr ⟨⟨i,hi⟩⟩
    have hr : 0<r := by
      have hmiss : ∃ i, i∉P := by
        by_contra! h; exact hPall (Finset.eq_univ_of_forall h)
      obtain ⟨i,hi⟩ := hmiss
      exact Fintype.card_pos_iff.mpr ⟨⟨i,hi⟩⟩
    have hlr : l+r=d := by
      have hh := Fintype.card_subtype_compl (fun i:ι=>i∈P)
      have hle := Fintype.card_subtype_le (fun i:ι=>i∈P)
      change r=Fintype.card ι-l at hh
      change l≤Fintype.card ι at hle
      omega
    have hL : ∀ V : Finset (P→ℝ), V.Nonempty →
        constant l*(V.card:ℝ)^(alpha l)≤(posDiff V).card := by
      intro V hV
      apply growth_of_log (by exact_mod_cast hV.card_pos) (by exact_mod_cast (posDiff_nonempty hV).card_pos)
      exact ih l (by omega) P rfl V hV
    have hR : ∀ V : Finset ({i // i∉P}→ℝ), V.Nonempty →
        constant r*(V.card:ℝ)^(alpha r)≤(posDiff V).card := by
      intro V hV
      apply growth_of_log (by exact_mod_cast hV.card_pos) (by exact_mod_cast (posDiff_nonempty hV).card_pos)
      exact ih r (by omega) {i // i∉P} rfl V hV
    let E := orthantEdges P B
    have hEc : E.card=B.card := orthantEdges_card P B
    have hEn : E.Nonempty := Finset.card_pos.mp (by rw [hEc]; exact_mod_cast he)
    have hEL : (E.image Prod.fst).card≤(posDiff G).card := by
      have hp := leftPart_card_le P hBG h0 (fun x hx => (hsgn x hx).1)
      simpa only [E,orthantEdges,Finset.image_image,Function.comp_def] using hp
    have hER : (E.image Prod.snd).card≤(posDiff G).card := by
      have hp := rightPart_card_le P hBG h0 (fun x hx => (hsgn x hx).2)
      simpa only [E,orthantEdges,Finset.image_image,Function.comp_def] using hp
    rw [←hlr] at ⊢
    apply log_step hl hr hnlog
    intro k hk
    obtain ⟨U,_,_,hUs,hUc⟩ := Erdos539DRC.dependent_random_choice_finset E k
      (posDiff G).card (by omega) hEn hEL hER
    let L : ℝ := (E.card:ℝ)^k/(2*((posDiff G).card:ℝ)^(2*k-1:ℕ))
    let M : ℝ := (E.card:ℝ)/(2*((posDiff G).card:ℝ)^(1+1/(k:ℝ)))
    have heE : (0:ℝ)<E.card := by simpa [hEc] using he
    have hLp : 0<L := by dsimp [L]; positivity
    have hMp : 0<M := by dsimp [M]; positivity
    have ha := (alpha_bounds l).1
    have hb := (alpha_bounds r).1
    have hmix := mixed_growth_asymmetric E U (const_pos l) (const_pos r)
      (by linarith : 0≤alpha l) (by linarith : 0≤alpha r) hLp hMp hUs
      (fun x hx y hy => (show M ≤ (commonNeighbors E x y).card from hUc x hx y hy)) hL hR
    have hmixq : constant l*constant r*L^(alpha l)*M^(alpha r)≤(posDiff G).card :=
      hmix.trans (by exact_mod_cast posDiff_mixedSet_orthantEdges_card_le P hBG)
    have hcL := const_pos l
    have hcR := const_pos r
    have hpL := Real.rpow_pos_of_pos hLp (alpha l)
    have hpM := Real.rpow_pos_of_pos hMp (alpha r)
    have hlog := (Real.log_le_log_iff (mul_pos (mul_pos (mul_pos hcL hcR) hpL) hpM) hq).mpr hmixq
    rw [Real.log_mul (mul_pos (mul_pos hcL hcR) hpL).ne' hpM.ne',
      Real.log_mul (mul_pos hcL hcR).ne' hpL.ne',
      Real.log_mul hcL.ne' hcR.ne',log_const,log_const,
      Real.log_rpow hLp,Real.log_rpow hMp] at hlog
    have hexp : ((2*k-1:ℕ):ℝ)=2*(k:ℝ)-1 := by
      rw [Nat.cast_sub (by omega : 1≤2*k)]; push_cast; rfl
    have hlogL : Real.log L=(k:ℝ)*Real.log (E.card:ℝ)-Real.log 2-
        (2*(k:ℝ)-1)*Real.log ((posDiff G).card:ℝ) := by
      unfold L
      rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by norm_num) (by positivity),
        Real.log_pow,Real.log_pow,hexp]
      ring
    have hlogM : Real.log M=Real.log (E.card:ℝ)-Real.log 2-
        (1+1/(k:ℝ))*Real.log ((posDiff G).card:ℝ) := by
      unfold M
      rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by norm_num) (by positivity),
        Real.log_rpow hq]
      ring
    rw [hlogL,hlogM,hEc] at hlog
    have hRP : 0≤R (alpha l) (alpha r) k := by unfold R; exact add_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
    have herr := mul_le_mul_of_nonneg_left hsizeLog hRP
    rw [←hlr] at herr
    unfold R T at *
    nlinarith only [hlog,herr]

#print axioms mixed_growth_asymmetric
#print axioms fixed_dimension_log
end
end Erdos539Quantitative
