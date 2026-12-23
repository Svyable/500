module

public import Erdos589Linear

/-! A logarithmic density criterion for both sides of Erdős 589. -/

@[expose] public section
open Finset Filter Asymptotics EuclideanGeometry Real
open LeanAportes.Furedi589 LeanAportes.VerstraeteWilson
open scoped Classical

namespace Erdos589.Book

/-- One inequality at every scale. Below t the right side is nonpositive. -/
def Dense (S : Finset Pt) (t : ℝ) : Prop :=
  ∀ U ⊆ S, (U.card : ℝ)^3 * log (U.card / t) ≤ t^2 * (((colSys U).edges.card - U.card : ℕ) : ℝ)

def Fits (n : ℕ) (t : ℝ) : Prop :=
  ∃ S : Finset Pt, S.card = n ∧ NonCollinearFor 4 (S : Set Pt) ∧ Dense S t

variable {S U : Finset Pt} {t : ℝ}

lemma no_edges (h : NonCollinearFor 3 (U : Set Pt)) : (colSys U).edges = ∅ := by
  apply eq_empty_of_forall_notMem
  intro e he
  obtain ⟨⟨hs,hc⟩,hf⟩ := mem_colSys_edges.mp he
  exact h e (coe_subset.mpr hs) (finite_toSet _) (by rwa [Set.ncard_coe_finset]) hf

lemma Dense.cap (ht : 0 < t) (h : Dense S t) (hu : U ⊆ S)
    (h3 : NonCollinearFor 3 (U : Set Pt)) : (U.card : ℝ) ≤ t := by
  by_contra! hlt
  have hp := log_pos ((one_lt_div ht).mpr hlt)
  have he := h U hu
  rw [no_edges h3,card_empty,Nat.zero_sub,Nat.cast_zero,mul_zero] at he
  have : 0 < (U.card : ℝ) := ht.trans hlt
  exact he.not_gt (by positivity)

/-- At most half the vertices can exceed d when the mean is at most d/2. -/
lemma trim (H : USystem Pt 3) {d : ℝ} (hd : 0 < d)
    (he : 6 * (H.edges.card : ℝ) ≤ d * H.verts.card) :
    ∃ L ⊆ H.verts, (H.verts.card : ℝ) ≤ 2 * L.card ∧
      ∀ v ∈ L, ((Triples.restrict H L).degree v : ℝ) ≤ d := by
  let B := H.verts.filter fun v => d < (H.degree v : ℝ)
  let L := H.verts \ B
  have hb : B ⊆ H.verts := filter_subset _ _
  have hsum : d * B.card ≤ 3 * (H.edges.card : ℝ) := calc
    _ = ∑ _v ∈ B, d := by simp [mul_comm]
    _ ≤ ∑ v ∈ B, (H.degree v : ℝ) :=
      sum_le_sum fun _ hv => (mem_filter.mp hv).2.le
    _ ≤ ∑ v ∈ H.verts, (H.degree v : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hb (by intros; positivity)
    _ = _ := by exact_mod_cast (Triples.three_mul_card_edges H).symm
  refine ⟨L,sdiff_subset,?_,?_⟩
  · have hc : (L.card : ℝ) + B.card = H.verts.card := by
      exact_mod_cast card_sdiff_add_card_eq_card hb
    have hh : 2 * (B.card : ℝ) ≤ H.verts.card := by
      apply le_of_mul_le_mul_left _ hd
      linarith
    linarith
  · intro v hv
    obtain ⟨hv',hn⟩ := mem_sdiff.mp hv
    have hh : (H.degree v : ℝ) ≤ d :=
      le_of_not_gt fun h => hn (mem_filter.mpr ⟨hv',h⟩)
    refine le_trans (Nat.cast_le.mpr ?_) hh
    apply card_le_card
    intro e he'
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp he').1).1,(mem_filter.mp he').2⟩

/-- Tune the maximum degree to the desired gain, keeping the logarithm. -/
lemma tune {D m e : ℝ} (ht : 0 < t) (hm : t < m) (hD : 6 ≤ D) (hl : exp 1 ≤ D)
    (he : t^2 * (e - m) ≤ m^3 * log (m/t)) :
    ∃ d : ℝ, D ≤ d ∧ 6 * e ≤ d * m ∧ t ≤ sqrt D * sqrt (log d / d) * m := by
  let r := m/t
  have hr : 1 < r := (one_lt_div ht).mpr hm
  have hrp : 0 < r := by linarith
  have hp := log_pos hr
  have hD' : 0 < D := by linarith
  have hm' := ht.trans hm
  let d := D * r^2 * (1 + log r)
  have hd : D ≤ d := by
    calc
      D ≤ D * r^2 := le_mul_of_one_le_right hD'.le (one_le_pow₀ hr.le)
      _ ≤ d := le_mul_of_one_le_right (by positivity) (by linarith)
  have hd' := hD'.trans_le hd
  have hlog : 1 + log r ≤ log d := by
    have hle : exp 1 * r ≤ d := calc
      _ ≤ D * r^2 := mul_le_mul hl (by nlinarith) hrp.le hD'.le
      _ ≤ d := le_mul_of_one_le_right (by positivity) (by linarith)
    simpa [log_mul (exp_pos 1).ne' hrp.ne'] using log_le_log (by positivity) hle
  refine ⟨d,hd,?_,?_⟩
  · have h₁ : e - m ≤ r^2 * log r * m := by
      apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht)
      convert he using 1
      unfold r
      field_simp
    have h₂ : m ≤ r^2 * m := le_mul_of_one_le_left hm'.le (one_le_pow₀ hr.le)
    calc
      6*e ≤ 6 * (r^2 * (1 + log r) * m) := by linarith
      _ ≤ D * (r^2 * (1 + log r) * m) := by gcongr
      _ = d*m := by unfold d; ring
  · have hl' : 0 < log d := by linarith
    have hsq : t^2 ≤ (sqrt D * sqrt (log d / d) * m)^2 := by
      rw [mul_pow,mul_pow,sq_sqrt hD'.le,sq_sqrt (by positivity),← mul_div_assoc,
        div_mul_eq_mul_div,le_div_iff₀ hd']
      calc
        t^2 * d = D * (1 + log r) * m^2 := by unfold d r; field_simp
        _ ≤ D * log d * m^2 := by gcongr
    exact le_of_sq_le_sq hsq (by positivity)

/-- Failure of the counting test on even one subset produces a large
general-position set inside that very subset. -/
theorem extract :
    ∃ K : ℝ, 0 < K ∧ ∀ (U : Finset Pt) (t : ℝ), 0 < t →
      NonCollinearFor 4 (U : Set Pt) →
      t^2 * (((colSys U).edges.card - U.card : ℕ) : ℝ) < (U.card : ℝ)^3 * log (U.card / t) →
      ∃ I ⊆ U, NonCollinearFor 3 (I : Set Pt) ∧ t < K * I.card := by
  obtain ⟨c,hc,D₀,donor⟩ := linear_indep (V := Pt)
  let D := max D₀ (max 6 (exp 1))
  have hD : 6 ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hl : exp 1 ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  have hD' : 0 < D := by linarith
  refine ⟨2 * sqrt D / c + 1,by positivity,?_⟩
  intro U t ht h4 h
  have hm : t < (U.card : ℝ) := by
    by_contra! hn
    have hlog := log_nonpos (by positivity) ((div_le_one ht).mpr hn)
    exact h.not_ge ((mul_nonpos_of_nonneg_of_nonpos (by positivity) hlog).trans (by positivity))
  have he : ((colSys U).edges.card : ℝ) - U.card ≤
      (((colSys U).edges.card - U.card : ℕ) : ℝ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show (colSys U).edges.card ≤ (colSys U).edges.card - U.card + U.card by omega)
  obtain ⟨d,hd,hdeg,hs⟩ := tune ht hm hD hl
    ((mul_le_mul_of_nonneg_left he (sq_nonneg t)).trans h.le)
  obtain ⟨L,hsL,hL,hb⟩ := trim (colSys U) (hD'.trans_le hd) hdeg
  obtain ⟨I,hI,hi⟩ := donor (Triples.restrict (colSys U) L) d
    ((le_max_left _ _).trans hd) (Triples.restrict_linear _ (colSys_linear h4) L) hb
  have h' := Triples.indep_of_restrict (colSys U) hsL hI
  refine ⟨I,h'.1,?_,?_⟩
  · intro A hA hf hA3 hcol
    have ha : hf.toFinset ⊆ I := fun _ hz => mem_coe.mp (hA (hf.mem_toFinset.mp hz))
    refine h'.2 _ (mem_colSys_edges.mpr ⟨⟨ha.trans h'.1,?_⟩,?_⟩) ha
    · rwa [← Set.ncard_eq_toFinset_card A hf]
    · rwa [Set.Finite.coe_toFinset]
  · change (U.card : ℝ) ≤ 2 * L.card at hL
    change c * sqrt (log d / d) * L.card ≤ I.card at hi
    have hb' : t ≤ 2 * sqrt D / c * I.card := calc
      _ ≤ sqrt D * sqrt (log d / d) * U.card := hs
      _ ≤ sqrt D * sqrt (log d / d) * (2 * L.card) := by gcongr
      _ = 2 * sqrt D / c * (c * sqrt (log d / d) * L.card) := by field_simp
      _ ≤ _ := by gcongr
    have hp : 0 < (I.card : ℝ) := by
      by_contra! hn
      exact ht.not_ge (hb'.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn))
    linarith

/-- The finite comparison has one absolute loss independent of both n and t. -/
theorem sandwich :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ), 4 ≤ n → ∀ (t : ℝ), 0 < t →
      (Fits n t → (g n : ℝ) ≤ t) ∧ (K * (g n : ℝ) ≤ t → Fits n t) := by
  obtain ⟨K,hK,hex⟩ := extract
  refine ⟨K,hK,?_⟩
  intro n hn t ht
  obtain ⟨x,E,hx,_,h4,hcap⟩ := (Linear.certificate_iff hn (g n)).mpr le_rfl
  obtain ⟨F,he⟩ := Linear.realize hx E
  rw [he] at h4 hcap
  constructor
  · rintro ⟨S,hs,hS,hd⟩
    let A : Set ℕ := {m | m ≤ n ∧ ∀ U : Finset Pt, U.card = n →
      NonCollinearFor 4 (U : Set Pt) →
      ∃ I ⊆ U, I.card = m ∧ NonCollinearFor 3 (I : Set Pt)}
    have ha : A.Nonempty := by
      refine ⟨0,Nat.zero_le _,fun U _ _ => ⟨∅,empty_subset _,rfl,?_⟩⟩
      intro B hB _ hc
      have he' : B = ∅ := Set.eq_empty_of_subset_empty (by simpa using hB)
      simp [he'] at hc
    have hg : g n ∈ A := Nat.sSup_mem ha ⟨n,fun _ h => h.1⟩
    obtain ⟨I,hi,hc,h3⟩ := hg.2 S hs hS
    rw [← hc]
    exact hd.cap ht hi h3
  · intro hb
    have hS := (Linear.avoid_iff F _ (by decide : 2 ≤ 4)).mp h4
    refine ⟨univ.map F,by simp,hS,?_⟩
    intro U hu
    by_contra! hlt
    have hu4 : NonCollinearFor 4 (U : Set Pt) :=
      fun A ha => hS A (ha.trans (coe_subset.mpr hu))
    obtain ⟨I,hi,h3,hgt⟩ := hex U t ht hu4 hlt
    obtain ⟨J,_,rfl⟩ := subset_map_iff.mp (hi.trans hu)
    rw [card_map] at hgt
    exact hgt.not_ge ((mul_le_mul_of_nonneg_left
      (hcap J ((Linear.avoid_iff F _ (by decide : 2 ≤ 3)).mpr h3)) hK.le).trans hb)
theorem order_iff (f : ℕ → ℝ) (hf : ∀ᶠ n in atTop, 0 < f n) :
    ((fun n => (g n : ℝ)) =Θ[atTop] f) ↔
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n in atTop,
      Fits n (C * f n) ∧ ¬ Fits n (c * f n) := by
  obtain ⟨K,hK,H⟩ := sandwich
  constructor
  · intro h
    obtain ⟨a,ha,hu⟩ := h.1.exists_pos
    obtain ⟨b,hb,hl⟩ := h.2.exists_pos
    refine ⟨1/(2*b),K*a,by positivity,by positivity,?_⟩
    filter_upwards [eventually_ge_atTop 4,hf,hu.bound,hl.bound] with n hn hp h₁ h₂
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg hp.le] at h₁ h₂
    constructor
    · apply (H n hn _ (by positivity)).2
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h₁ hK.le
    · intro he
      have hle := (H n hn _ (by positivity)).1 he
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < 2*b)] at hle
      linarith
  · rintro ⟨c,C,hc,hC,h⟩
    constructor
    · refine IsBigO.of_bound C ?_
      filter_upwards [eventually_ge_atTop 4,hf,h] with n hn hp hh
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg hp.le]
      exact (H n hn _ (by positivity)).1 hh.1
    · refine IsBigO.of_bound (K/c) ?_
      filter_upwards [eventually_ge_atTop 4,hf,h] with n hn hp hh
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg hp.le,
        div_mul_eq_mul_div,le_div_iff₀ hc,mul_comm (f n)]
      exact (lt_of_not_ge fun hl => hh.2 ((H n hn _ (by positivity)).2 hl)).le

theorem upper_iff (f : ℕ → ℝ) (hf : ∀ᶠ n in atTop, 0 < f n) :
    ((fun n => (g n : ℝ)) =O[atTop] f) ↔
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, Fits n (C * f n) := by
  obtain ⟨K,hK,H⟩ := sandwich
  constructor
  · intro h
    obtain ⟨a,ha,hu⟩ := h.exists_pos
    refine ⟨K*a,by positivity,?_⟩
    filter_upwards [eventually_ge_atTop 4,hf,hu.bound] with n hn hp h₁
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg hp.le] at h₁
    apply (H n hn _ (by positivity)).2
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h₁ hK.le
  · rintro ⟨C,hC,h⟩
    refine IsBigO.of_bound C ?_
    filter_upwards [eventually_ge_atTop 4,hf,h] with n hn hp hh
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg hp.le]
    exact (H n hn _ (by positivity)).1 hh

theorem matching_iff :
    ((fun n => (g n : ℝ)) =Θ[atTop] (fun n : ℕ => sqrt ((n : ℝ) * log n))) ↔
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, Fits n (C * sqrt ((n : ℝ) * log n)) := by
  have hp : ∀ᶠ n : ℕ in atTop, 0 < sqrt ((n : ℝ) * log n) := by
    filter_upwards [eventually_gt_atTop 1] with n hn
    have hl := log_pos (show (1 : ℝ) < n by exact_mod_cast hn)
    positivity
  exact ⟨fun h => (upper_iff _ hp).mp h.1,
    fun h => ⟨(upper_iff _ hp).mpr h,erdos_589.variants.furedi_lower_bound⟩⟩

/-- At the matching scale all polynomially larger restrictions must
have the density predicted by a quadratic number of triples. -/
theorem large_restrictions
    (h : (fun n => (g n : ℝ)) =Θ[atTop] (fun n : ℕ => sqrt ((n : ℝ) * log n))) :
    ∃ B : ℝ, 0 < B ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      ∃ S : Finset Pt, S.card = n ∧ NonCollinearFor 4 (S : Set Pt) ∧
        ∀ U ⊆ S, (n : ℝ) ^ ((1:ℝ)/2 + δ) ≤ U.card →
          δ * (U.card : ℝ)^3 ≤ B * n * (((colSys U).edges.card - U.card : ℕ) : ℝ) := by
  obtain ⟨C,hC,hw⟩ := matching_iff.mp h
  refine ⟨2*C^2,by positivity,?_⟩
  intro δ hδ
  have hl := (show Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop from
    tendsto_natCast_atTop_atTop).eventually (isLittleO_iff.mp (isLittleO_log_rpow_atTop hδ)
      (show 0 < 1/C^2 by positivity))
  filter_upwards [hw,eventually_gt_atTop 1,hl] with n hw' hn hl'
  obtain ⟨S,hs,h4,hd⟩ := hw'
  refine ⟨S,hs,h4,?_⟩
  intro U hu hm
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hp := log_pos hn'
  have hm0 : (0 : ℝ) < U.card := lt_of_lt_of_le (by positivity) hm
  let t := C * sqrt ((n : ℝ) * log n)
  have ht : 0 < t := by unfold t; positivity
  have hsq : t^2 = (n : ℝ) * (C^2 * log n) := by
    unfold t
    rw [mul_pow,sq_sqrt (by positivity)]
    ring
  have hl'' : C^2 * log n ≤ (n : ℝ)^δ := by
    change ‖log (n : ℝ)‖ ≤ 1/C^2 * ‖(n : ℝ)^δ‖ at hl'
    rw [Real.norm_of_nonneg hp.le,Real.norm_of_nonneg (by positivity),
      div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < C^2)] at hl'
    linarith
  have ht' := log_le_log (sq_pos_of_pos ht) (hsq.le.trans
    (mul_le_mul_of_nonneg_left hl'' hn0.le))
  rw [log_pow,log_mul hn0.ne' (by positivity),log_rpow hn0] at ht'
  push_cast at ht'
  have hm' := log_le_log (by positivity) hm
  rw [log_rpow hn0] at hm'
  have hr : δ * log n ≤ 2 * log (U.card / t) := by
    rw [log_div hm0.ne' ht.ne']
    linarith
  have hd' := hd U hu
  change (U.card : ℝ)^3 * log (U.card / t) ≤ t^2 * _ at hd'
  rw [hsq] at hd'
  apply le_of_mul_le_mul_right _ hp
  linarith [mul_le_mul_of_nonneg_left hr (pow_nonneg hm0.le 3)]

#print axioms Dense.cap
#print axioms extract
#print axioms sandwich
#print axioms upper_iff
#print axioms order_iff
#print axioms matching_iff
#print axioms large_restrictions

end Erdos589.Book
