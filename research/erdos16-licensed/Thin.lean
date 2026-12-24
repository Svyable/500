/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported from Svyable/500 #470 at 95508fe9e9b162394536cbb167a2fe36cf6b8a01.
-/
module

public import Twist
public import Changes
public import OverlapBudget
public import Mathlib.NumberTheory.Chebyshev

@[expose] public noncomputable section
open Nat Finset Filter
open scoped Classical Topology
namespace Escape

def express (K : Finset ℕ) (n : ℕ) : Prop :=
  ∃ k ∈ K, ∃ p : ℕ, p.Prime ∧ n = 2^k+p

noncomputable def targets (d L X : ℕ) (K : Finset ℕ) :=
  (Ioc X (2*X)).filter fun n => express K n ∧ ∃ m t, t < L ∧ U m ∧ n = m+d*t

private lemma uniformPrimes (ps : Supply) {d : ℕ} (hd : 0 < d) (D : Finset ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop, ∀ a ∈ D, a.Coprime d →
      c*X ≤ (Nat.log 2 X:ℝ) * (primeWindow d a X).card := by
  induction D using Finset.induction_on with
  | empty => exact ⟨1,by norm_num,Eventually.of_forall (by simp)⟩
  | @insert a D _ ih =>
    obtain ⟨c,hc,hh⟩ := ih
    by_cases co : a.Coprime d
    · obtain ⟨b,hb,h⟩ := ps d a hd co
      refine ⟨min b c,lt_min hb hc,?_⟩
      filter_upwards [hh,h] with X hx he
      intro j hj cop
      rcases mem_insert.mp hj with rfl | hj
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)).trans he
      · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)).trans (hx j hj cop)
    · refine ⟨c,hc,?_⟩
      filter_upwards [hh] with X hx
      intro j hj cop
      rcases mem_insert.mp hj with rfl | hj
      · contradiction
      · exact hx j hj cop

private lemma rectangle {d L X k a : ℕ} {K : Finset ℕ} (_hd : 0 < d) (hL : L ≤ X)
    (hk : k ∈ K) (hk' : k < Nat.log 2 X) (ha : a < d)
    (h : ∀ p : ℕ, L ≤ p → p % d = a →
        ∃ m t : ℕ, t < L ∧ U m ∧ 2^k+p = m+d*t) :
    (primeWindow d a X).card ≤
      ((targets d L X K).filter fun n => k ∈ powers X n).card := by
  apply card_le_card_of_injOn (fun p => 2^k+p)
  · intro p hp
    obtain ⟨hw,hpr,he⟩ := mem_filter.mp hp
    obtain ⟨lo,up⟩ := mem_Ioc.mp hw
    have hx : X ≠ 0 := by rintro rfl; simp at hk'
    have hb := Nat.pow_le_of_le_log hx (show k+1 ≤ Nat.log 2 X from hk')
    rw [pow_succ] at hb
    rw [Nat.mod_eq_of_lt ha] at he
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨by dsimp; omega,by dsimp; omega⟩,
      ⟨k,hk,p,hpr,rfl⟩,h p (hL.trans lo.le) he⟩,?_⟩
    exact mem_filter.mpr ⟨mem_range.mpr hk',by simpa only [Nat.add_sub_cancel_left] using And.intro lo hpr⟩
  · intro p _ q _ he
    exact Nat.add_left_cancel he

theorem manyThin (E : Energy) (ps : Supply) (d : ℕ) (hd : 0 < d) :
    ∃ L : ℕ, 0 < L ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
      ∀ K : Finset ℕ, K ⊆ Ico 1 (Nat.log 2 X) → ∀ η : ℝ, 0 ≤ η →
        η * Nat.log 2 X ≤ K.card →
        c * η^2 * X ≤ ((targets d L X K).card : ℝ) := by
  obtain ⟨L,hL,h⟩ := anchors d hd
  obtain ⟨b,hb,H⟩ := uniformPrimes ps hd (range d)
  obtain ⟨C,hC,hE⟩ := E
  refine ⟨L,hL,b^2/C,by positivity,?_⟩
  filter_upwards [H,hE,eventually_ge_atTop L,eventually_ge_atTop 2] with X hx he hl hx2
  intro K hK η hη hsize
  let J := Nat.log 2 X
  let F := targets d L X K
  let w := fun n => ((powers X n).card : ℝ)
  have hj : 0 < (J:ℝ) := by
    exact_mod_cast (show 1 ≤ J from Nat.le_log_of_pow_le (by decide) (by simpa))
  have h₁ : (K.card:ℝ)*(b*X) ≤ (J:ℝ) * ∑ n ∈ F, w n := by
    calc
      _ = ∑ _k ∈ K, b*X := by simp
      _ ≤ ∑ k ∈ K, (J:ℝ)*((F.filter fun n => k ∈ powers X n).card : ℝ) := by
        apply sum_le_sum
        intro k hk
        obtain ⟨hkp,hkj⟩ := mem_Ico.mp (hK hk)
        obtain ⟨a,ha,co,ap⟩ := h k hkp
        exact (hx a (mem_range.mpr ha) co).trans (mul_le_mul_of_nonneg_left
          (by exact_mod_cast rectangle hd hl hk hkj ha ap) hj.le)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ hj.le
        unfold w
        norm_cast
        simp only [Finset.card_filter]
        rw [Finset.sum_comm]
        apply Finset.sum_le_sum
        intro n _
        rw [← Finset.card_filter]
        exact Finset.card_le_card (fun i hi => (Finset.mem_filter.mp hi).2)
  have hfirst : b * η * X ≤ ∑ n ∈ F, w n := by
    apply le_of_mul_le_mul_left _ hj
    apply le_trans _ h₁
    calc
      _ = (η * J) * (b*X) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsize (by positivity)
  have hsecond : (∑ n ∈ F, w n ^ 2) ≤ C * X :=
    le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)) he
  have cs := sum_mul_sq_le_sq_mul_sq F (fun _ => (1:ℝ)) w
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at cs
  have sq := (pow_le_pow_left₀ (by positivity) hfirst 2).trans
    (cs.trans (mul_le_mul_of_nonneg_left hsecond (Nat.cast_nonneg _)))
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div, div_le_iff₀ hC]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (X:ℝ))
  change _ ≤ (F.card:ℝ) * C * X
  linarith only [sq]

/-- The linear form of `manyThin`. The global second moment only gives
`η²`; bounding each exponent's overlap row separately and applying the
classical second-moment (Cauchy–Schwarz) inequality per row gives `η`. -/
theorem manyThinLinear (E : RowEnergy) (ps : Supply) (d : ℕ) (hd : 0 < d) :
    ∃ L : ℕ, 0 < L ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
      ∀ K : Finset ℕ, K ⊆ Ico 1 (Nat.log 2 X) → ∀ η : ℝ, 0 ≤ η →
        η * Nat.log 2 X ≤ K.card →
        c * η * X ≤ ((targets d L X K).card : ℝ) := by
  obtain ⟨L,hL,h⟩ := anchors d hd
  obtain ⟨b,hb,H⟩ := uniformPrimes ps hd (range d)
  obtain ⟨C,hC,hE⟩ := E
  refine ⟨L,hL,b^2/C,by positivity,?_⟩
  filter_upwards [H,hE,eventually_ge_atTop L,eventually_ge_atTop 2] with X hx he hl hx2
  intro K hK η hη hsize
  have hj : 0 < (Nat.log 2 X:ℝ) := by
    exact_mod_cast (show 1 ≤ Nat.log 2 X from Nat.le_log_of_pow_le (by decide) (by simpa))
  have hX : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hE' : ∀ k ∈ K, b * X ≤ (Nat.log 2 X:ℝ) *
      (((targets d L X K).filter fun n => k ∈ powers X n).card : ℝ) := by
    intro k hk
    obtain ⟨hkp,hkj⟩ := mem_Ico.mp (hK hk)
    obtain ⟨a,ha,co,ap⟩ := h k hkp
    exact (hx a (mem_range.mpr ha) co).trans (mul_le_mul_of_nonneg_left
      (by exact_mod_cast rectangle hd hl hk hkj ha ap) hj.le)
  have hrow : ∀ k ∈ K, (Nat.log 2 X:ℝ) * ∑ l ∈ K,
      ((((targets d L X K).filter fun n => k ∈ powers X n) ∩
        ((targets d L X K).filter fun n => l ∈ powers X n)).card : ℝ) ≤ C * X := by
    intro k hk
    have hkj := (mem_Ico.mp (hK hk)).2
    have hnat : ∑ l ∈ K,
        (((targets d L X K).filter fun n => k ∈ powers X n) ∩
          ((targets d L X K).filter fun n => l ∈ powers X n)).card ≤
        ∑ n ∈ (Ioc X (2*X)).filter (fun n => k ∈ powers X n), (powers X n).card := by
      calc
        _ = ∑ n ∈ (targets d L X K).filter (fun n => k ∈ powers X n),
            (K.filter fun l => n ∈ (targets d L X K).filter fun n => l ∈ powers X n).card := by
          simp only [card_filter]
          rw [sum_comm]
          apply sum_congr rfl
          intro l _
          rw [← card_filter]
          congr 1
        _ ≤ ∑ n ∈ (targets d L X K).filter (fun n => k ∈ powers X n), (powers X n).card :=
          sum_le_sum fun n _ => card_le_card fun l hl =>
            (mem_filter.mp (mem_filter.mp hl).2).2
        _ ≤ _ := sum_le_sum_of_subset fun n hn =>
            mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hn).1).1, (mem_filter.mp hn).2⟩
    have hreal : (∑ l ∈ K,
        ((((targets d L X K).filter fun n => k ∈ powers X n) ∩
          ((targets d L X K).filter fun n => l ∈ powers X n)).card : ℝ)) ≤
        ∑ n ∈ (Ioc X (2*X)).filter (fun n => k ∈ powers X n), ((powers X n).card : ℝ) := by
      exact_mod_cast hnat
    exact (mul_le_mul_of_nonneg_left hreal hj.le).trans (he k hkj)
  have cov := OverlapBudget.scaledCoverage K
    (fun k => (targets d L X K).filter fun n => k ∈ powers X n)
    (s := (Nat.log 2 X:ℝ)) (a := b * X) (B := C * X) hj.le (by positivity) hE' hrow
  have hsub : (K.biUnion fun k => (targets d L X K).filter fun n => k ∈ powers X n) ⊆
      targets d L X K :=
    biUnion_subset.mpr fun _ _ => filter_subset _ _
  have hcard : ((K.biUnion fun k => (targets d L X K).filter fun n => k ∈ powers X n).card : ℝ)
      ≤ (targets d L X K).card := by exact_mod_cast card_le_card hsub
  have f1 := mul_le_mul_of_nonneg_right hsize (sq_nonneg (b * X))
  have f3 := mul_le_mul_of_nonneg_right hcard
    (by positivity : (0:ℝ) ≤ (Nat.log 2 X:ℝ) * (C * X))
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hC]
  apply le_of_mul_le_mul_left _ (mul_pos hj hX)
  linarith only [f1, cov, f3]

/-- The linear order in `manyThinLinear` is the true order of the target
count: a scale with `η log₂ X` exponents has at most `C η X` targets,
by Chebyshev's upper bound and a union bound over the exponents. -/
theorem targetsUpper :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ d L : ℕ, ∀ K : Finset ℕ, ∀ η : ℝ, 0 ≤ η →
      (K.card : ℝ) ≤ η * Nat.log 2 X → ((targets d L X K).card : ℝ) ≤ C * η * X := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let B := Real.log 4 + 1
  have hb : 0 < B := by unfold B; positivity
  refine ⟨2 * B / Real.log 2, by positivity, ?_⟩
  have h2 : Tendsto (fun X : ℕ => ((2 * X : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n two_pos) tendsto_id)
  filter_upwards [h2.eventually (Chebyshev.eventually_primeCounting_le
      (by norm_num : (0:ℝ) < 1)), eventually_ge_atTop 2] with X hpi hx2
  intro d L K η hη hK
  rw [Nat.floor_natCast] at hpi
  have hnat : (targets d L X K).card ≤ K.card * Nat.primeCounting (2 * X) := by
    unfold Nat.primeCounting Nat.primeCounting'
    rw [count_eq_card_filter_range, ← card_product]
    apply le_trans _ (card_image_le (f := fun a : ℕ × ℕ => 2^a.1 + a.2))
    apply card_le_card
    intro n hn
    obtain ⟨hw,⟨k,hk,p,hp,e⟩,_⟩ := mem_filter.mp hn
    have hup := (mem_Ioc.mp hw).2
    exact mem_image.mpr ⟨(k,p), mem_product.mpr ⟨hk, mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_add_left p (2^k)).trans (e ▸ hup))), hp⟩⟩,
      e.symm⟩
  have a : ((targets d L X K).card : ℝ) ≤ (K.card : ℝ) * ((2 * X).primeCounting : ℝ) := by
    exact_mod_cast hnat
  have hL : 0 < Real.log ((2 * X : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < 2 * X by omega))
  have c : ((2 * X).primeCounting : ℝ) * Real.log ((2 * X : ℕ) : ℝ) ≤
      B * ((2 * X : ℕ) : ℝ) := (le_div_iff₀ hL).mp hpi
  have d' : (Nat.log 2 X : ℝ) * Real.log 2 ≤ Real.log ((2 * X : ℕ) : ℝ) := by
    have hh := Real.log_le_log (by positivity : (0:ℝ) < 2 ^ Nat.log 2 X)
      (show (2:ℝ) ^ Nat.log 2 X ≤ ((2 * X : ℕ) : ℝ) by
        exact_mod_cast (Nat.pow_log_le_self 2 (by omega : X ≠ 0)).trans
          (Nat.le_mul_of_pos_left X two_pos))
    rwa [Real.log_pow] at hh
  have hpi0 : (0:ℝ) ≤ ((2 * X).primeCounting : ℝ) := Nat.cast_nonneg _
  have hJ0 : (0:ℝ) ≤ Nat.log 2 X := Nat.cast_nonneg _
  have hX0 : (0:ℝ) ≤ ((2 * X : ℕ) : ℝ) := Nat.cast_nonneg _
  have p1 := mul_le_mul_of_nonneg_right a (mul_nonneg hlog.le hL.le)
  have p2 := mul_le_mul_of_nonneg_right hK (mul_nonneg hpi0 (mul_nonneg hlog.le hL.le))
  have p3 := mul_le_mul_of_nonneg_left c (mul_nonneg (mul_nonneg hη hJ0) hlog.le)
  have p4 := mul_le_mul_of_nonneg_right d' (mul_nonneg hη (mul_nonneg hb.le hX0))
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hlog]
  apply le_of_mul_le_mul_right _ hL
  set Lg := Real.log ((2 * X : ℕ) : ℝ) with hLg
  have e2 : ((2 * X : ℕ) : ℝ) = 2 * (X : ℝ) := by push_cast; ring
  rw [e2] at p3 p4
  linarith only [p1, p2, p3, p4]

def localError (d : ℕ) (K : Finset ℕ) (P : ℕ → Prop) (n : ℕ) : Prop :=
  (U n ∧ ¬ P n) ∨ (express K n ∧ P n) ∨ (P n ∧ ¬ P (n+d))

noncomputable def failures (d X : ℕ) (K : Finset ℕ) (P : ℕ → Prop) :=
  (Ioc (X/2) (2*X)).filter (localError d K P)

private lemma broken {P : ℕ → Prop} {d m : ℕ} (K : Finset ℕ)
    (hu : U m) (t : ℕ) (h : ¬ P (m+d*t)) :
    ∃ j ≤ t, localError d K P (m+d*j) := by
  induction t with
  | zero =>
    simp only [mul_zero, add_zero] at h
    exact ⟨0,le_rfl,by rw [mul_zero,add_zero]; exact Or.inl ⟨hu,h⟩⟩
  | succ t ih =>
    by_cases hp : P (m+d*t)
    · rw [mul_succ, ← add_assoc] at h
      exact ⟨t,by omega,Or.inr (Or.inr ⟨hp,h⟩)⟩
    · obtain ⟨j,hj,hbad⟩ := ih hp
      exact ⟨j,by omega,hbad⟩

private theorem charge {d L X : ℕ} (hl : 0 < L) (hs : 2*(d*L) ≤ X)
    (K : Finset ℕ) (P : ℕ → Prop) :
    (targets d L X K).card ≤ (failures d X K P).card * L := by
  let f : ℕ × ℕ → ℕ := fun a => a.1+d*a.2
  have sub : targets d L X K ⊆ ((failures d X K P) ×ˢ range L).image f := by
    intro n hn
    obtain ⟨hw,hex,m,t,ht,hu,eq⟩ := mem_filter.mp hn
    obtain ⟨lo,up⟩ := mem_Ioc.mp hw
    by_cases hp : P n
    · exact mem_image.mpr ⟨(n,0),mem_product.mpr ⟨mem_filter.mpr
        ⟨mem_Ioc.mpr ⟨by omega,up⟩,Or.inr (Or.inl ⟨hex,hp⟩)⟩,
        mem_range.mpr hl⟩,by simp [f]⟩
    rw [eq] at hp
    obtain ⟨j,hj,hbad⟩ := broken K hu t hp
    have hdt := Nat.mul_le_mul_left d ht.le
    have hdj := Nat.mul_le_mul_left d hj
    refine mem_image.mpr ⟨(m+d*j,t-j),mem_product.mpr ⟨?_,mem_range.mpr ?_⟩,?_⟩
    · exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by dsimp; omega,by dsimp; omega⟩,hbad⟩
    · dsimp; omega
    · change m+d*j+d*(t-j) = n
      rw [add_assoc, ← mul_add, Nat.add_sub_of_le hj, ← eq]
  simpa using (card_le_card sub).trans card_image_le

theorem adaptive (E : Energy) (ps : Supply) (d : ℕ) (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
      ∀ K : Finset ℕ, K ⊆ Ico 1 (Nat.log 2 X) → ∀ η : ℝ, 0 ≤ η →
        η * Nat.log 2 X ≤ K.card → ∀ P : ℕ → Prop,
        c * η^2 * X ≤ ((failures d X K P).card : ℝ) := by
  obtain ⟨L,hl,b,hb,H⟩ := manyThin E ps d hd
  refine ⟨b/L,by positivity,?_⟩
  filter_upwards [H,eventually_ge_atTop (2*(d*L))] with X hx hs
  intro K hK η hη hsize P
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  exact (hx K hK η hη hsize).trans (by exact_mod_cast charge hl hs K P)

theorem adaptiveLinear (E : RowEnergy) (ps : Supply) (d : ℕ) (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
      ∀ K : Finset ℕ, K ⊆ Ico 1 (Nat.log 2 X) → ∀ η : ℝ, 0 ≤ η →
        η * Nat.log 2 X ≤ K.card → ∀ P : ℕ → Prop,
        c * η * X ≤ ((failures d X K P).card : ℝ) := by
  obtain ⟨L,hl,b,hb,H⟩ := manyThinLinear E ps d hd
  refine ⟨b/L,by positivity,?_⟩
  filter_upwards [H,eventually_ge_atTop (2*(d*L))] with X hx hs
  intro K hK η hη hsize P
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  exact (hx K hK η hη hsize).trans (by exact_mod_cast charge hl hs K P)

def avoids (A : Set ℕ) (n : ℕ) := Odd n ∧ ¬ ∃ k ∈ A, ∃ p : ℕ, p.Prime ∧ n = 2^k+p

noncomputable def changes (d X : ℕ) (A : Set ℕ) :=
  (Ioc (X/2) (2*X)).filter fun n => avoids A n ∧ ¬ avoids A (n+d)

theorem masked (E : Energy) (ps : Supply) (d : ℕ) (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
      ∀ A : Set ℕ, ∀ η : ℝ, 0 ≤ η →
        η * Nat.log 2 X ≤ ((Ico 1 (Nat.log 2 X)).filter (· ∈ A)).card →
        c * η^2 * X ≤ ((changes d X A).card : ℝ) := by
  obtain ⟨c,hc,H⟩ := adaptive E ps d hd
  refine ⟨c,hc,?_⟩
  filter_upwards [H] with X hx
  intro A η hη hsize
  apply (hx _ (filter_subset _ _) η hη hsize (avoids A)).trans
  norm_cast
  apply card_le_card
  intro n hn
  obtain ⟨hw,hb⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨hw,?_⟩
  rcases hb with ⟨hu,hn⟩ | ⟨⟨k,hk,p,hp,eq⟩,ha⟩ | last
  · exfalso
    apply hn
    refine ⟨hu.1,?_⟩
    rintro ⟨k,_,p,hp,eq⟩
    exact hu.2 ⟨k,p,hp,eq⟩
  · exact (ha.2 ⟨k,(mem_filter.mp hk).2,p,hp,eq⟩).elim
  · exact last

theorem maskedLinear (E : RowEnergy) (ps : Supply) (d : ℕ) (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
      ∀ A : Set ℕ, ∀ η : ℝ, 0 ≤ η →
        η * Nat.log 2 X ≤ ((Ico 1 (Nat.log 2 X)).filter (· ∈ A)).card →
        c * η * X ≤ ((changes d X A).card : ℝ) := by
  obtain ⟨c,hc,H⟩ := adaptiveLinear E ps d hd
  refine ⟨c,hc,?_⟩
  filter_upwards [H] with X hx
  intro A η hη hsize
  apply (hx _ (filter_subset _ _) η hη hsize (avoids A)).trans
  norm_cast
  apply card_le_card
  intro n hn
  obtain ⟨hw,hb⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨hw,?_⟩
  rcases hb with ⟨hu,hn⟩ | ⟨⟨k,hk,p,hp,eq⟩,ha⟩ | last
  · exfalso
    apply hn
    refine ⟨hu.1,?_⟩
    rintro ⟨k,_,p,hp,eq⟩
    exact hu.2 ⟨k,p,hp,eq⟩
  · exact (ha.2 ⟨k,(mem_filter.mp hk).2,p,hp,eq⟩).elim
  · exact last

end Escape
