module

public import Erdos589Book

/-! Phase labels on collinear triples, a conditional strict lower bound,
and an unconditional construction with arbitrarily slow density loss. -/

@[expose] public section
open Finset Filter Asymptotics EuclideanGeometry Real
open LeanAportes.Furedi589
open scoped Classical

namespace Erdos589.Book

/-- Labels modulo three. A collinear triple sums to zero modulo three,
but its three labels cannot coincide. Only the forward implication is used. -/
def Phases (U : Finset Pt) : Prop :=
  ∃ p : Pt → ℝ, (∀ x ∈ U, 0 ≤ p x ∧ p x < 3) ∧
    ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, a ≠ b → a ≠ c → b ≠ c →
      Collinear ℝ ({a,b,c} : Set Pt) →
      (∃ z : ℤ, p a + p b + p c = 3 * z) ∧ ¬ (p a = p b ∧ p b = p c)

/-- External geometric input, NOT assumed by the construction.
See Sarkar, arXiv:2612.21250, Thm. 1.1, and Green–Tao,
arXiv:1208.4714, §2, for the paper argument. -/
def Concentration : Prop :=
  ∀ d : ℝ, 0 < d → ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop,
    ∀ S : Finset Pt, S.card = n → NonCollinearFor 4 (S : Set Pt) →
      d * (n : ℝ)^2 ≤ (colSys S).edges.card →
      ∃ U ⊆ S, η * n ≤ U.card ∧ Phases U

lemma third {a b c : ℝ} {i z : ℤ}
    (ha : i ≤ a ∧ a < (i : ℝ) + 1) (hb : i ≤ b ∧ b < (i : ℝ) + 1)
    (hc : i ≤ c ∧ c < (i : ℝ) + 1) (hs : a+b+c = 3*z) :
    a = b ∧ b = c := by
  have he : z = i := by
    have h₁ : i ≤ z := by exact_mod_cast (show (i : ℝ) ≤ z by linarith)
    have h₂ : z < i+1 := by exact_mod_cast (show (z : ℝ) < i+1 by linarith)
    omega
  subst z
  constructor <;> linarith

theorem phase_cap {U : Finset Pt} (h : Phases U) :
    ∃ I ⊆ U, NonCollinearFor 3 (I : Set Pt) ∧ U.card ≤ 3 * I.card := by
  obtain ⟨p,hp,hs⟩ := h
  let B (i : ℕ) := U.filter fun x => (i : ℝ) ≤ p x ∧ p x < (i : ℝ)+1
  obtain ⟨i,_,hi⟩ := exists_max_image (range 3) (fun j => (B j).card) (by decide)
  refine ⟨B i,filter_subset _ _,?_,?_⟩
  · intro A ha hf hc hcol
    rw [Set.ncard_eq_toFinset_card A hf] at hc
    obtain ⟨a,b,c,hab,hac,hbc,he⟩ := card_eq_three.mp hc
    have he' : A = ({a,b,c} : Set Pt) := by
      rw [← hf.coe_toFinset,he]
      simp
    rw [he'] at ha hcol
    have hm (x) (hx : x ∈ ({a,b,c} : Set Pt)) :
        x ∈ U ∧ ((i : ℤ) : ℝ) ≤ p x ∧ p x < ((i : ℤ) : ℝ)+1 := by
      simpa [B] using (mem_coe.mp (ha hx) : x ∈ B i)
    obtain ⟨ha',h₁⟩ := hm a (by simp)
    obtain ⟨hb',h₂⟩ := hm b (by simp)
    obtain ⟨hc',h₃⟩ := hm c (by simp)
    obtain ⟨⟨z,hz⟩,hne⟩ := hs a ha' b hb' c hc' hab hac hbc hcol
    exact hne (third h₁ h₂ h₃ hz)
  · have cover : U ⊆ (range 3).biUnion B := by
      intro x hx
      obtain ⟨hl,hu⟩ := hp x hx
      refine mem_biUnion.mpr ⟨⌊p x⌋₊,mem_range.mpr ?_,mem_filter.mpr
        ⟨hx,Nat.floor_le hl,Nat.lt_floor_add_one _⟩⟩
      exact (Nat.floor_lt hl).mpr (by norm_num; exact hu)
    refine (card_le_card cover).trans (card_biUnion_le.trans ?_)
    simpa using sum_le_card_nsmul (range 3) (fun j => (B j).card) (B i).card hi


/-- Unconditional obstruction. A root-log witness would have quadratically
many triples, yet every phase-labelled restriction would be sublinear. -/
theorem obstruction {C : ℝ} (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ S : Finset Pt, S.card = n →
      Dense S (C * sqrt ((n : ℝ) * log n)) →
      1/(4*C^2) * (n : ℝ)^2 ≤ (colSys S).edges.card ∧
      ∀ U ⊆ S, Phases U → (U.card : ℝ) ≤ 3 * (C * sqrt ((n : ℝ) * log n)) := by
  have hl := (show Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop from
    tendsto_natCast_atTop_atTop).eventually
    (isLittleO_iff.mp (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2))
      (show 0 < 1/C^2 by positivity))
  filter_upwards [eventually_gt_atTop 1,hl] with n hn hl'
  intro S hs hd
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hp := log_pos hn'
  let t := C * sqrt ((n : ℝ) * log n)
  have ht : 0 < t := by unfold t; positivity
  constructor
  · have hsq : t^2 = (n : ℝ) * (C^2 * log n) := by
      unfold t
      rw [mul_pow,sq_sqrt (by positivity)]
      ring
    have hl'' : C^2 * log n ≤ (n : ℝ)^((1:ℝ)/2) := by
      change ‖log (n : ℝ)‖ ≤ 1/C^2 * ‖(n : ℝ)^((1:ℝ)/2)‖ at hl'
      rw [Real.norm_of_nonneg hp.le,Real.norm_of_nonneg (by positivity),
        div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < C^2)] at hl'
      linarith
    have ht' := log_le_log (sq_pos_of_pos ht) (hsq.le.trans
      (mul_le_mul_of_nonneg_left hl'' hn0.le))
    rw [log_pow,log_mul hn0.ne' (by positivity),log_rpow hn0] at ht'
    push_cast at ht'
    have hr : log n ≤ 4 * log ((n : ℝ) / t) := by
      rw [log_div hn0.ne' ht.ne']
      linarith
    have he := hd S (Subset.rfl)
    rw [hs] at he
    have hb : (n : ℝ)^3 * log (n / t) ≤ t^2 * (colSys S).edges.card :=
      he.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le _ _)) (sq_nonneg _))
    rw [hsq] at hb
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < 4*C^2)]
    apply le_of_mul_le_mul_right _ (show 0 < (n : ℝ) * log n by positivity)
    linarith [mul_le_mul_of_nonneg_left hr (pow_nonneg hn0.le 3)]
  · intro U hu hU
    obtain ⟨I,hi,h3,hc⟩ := phase_cap hU
    have hz : (U.card : ℝ) ≤ 3 * I.card := by exact_mod_cast hc
    exact hz.trans (mul_le_mul_of_nonneg_left (hd.cap ht (hi.trans hu) h3) (by norm_num))

/-- Unconditional quantitative inverse: only configurations of positive
quadratic density can obstruct a fixed multiple of the usual lower bound. -/
theorem sparse_gain :
    ∃ κ : ℝ, 0 < κ ∧ ∀ A : ℝ, 0 < A → ∀ᶠ n : ℕ in atTop,
      ∀ S : Finset Pt, S.card = n → NonCollinearFor 4 (S : Set Pt) →
      A^2 * ((colSys S).edges.card : ℝ) < κ * (n : ℝ)^2 →
      ∃ I ⊆ S, NonCollinearFor 3 (I : Set Pt) ∧
        A * sqrt ((n : ℝ) * log n) < I.card := by
  obtain ⟨K,hK,hex⟩ := extract
  refine ⟨1/(4*K^2),by positivity,?_⟩
  intro A hA
  filter_upwards [obstruction (mul_pos hK hA),eventually_gt_atTop 1] with n ho hn
  intro S hs h4 hsmall
  have hp := log_pos (show (1 : ℝ) < n by exact_mod_cast hn)
  have bad : ¬ Dense S (K*A*sqrt ((n : ℝ) * log n)) := by
    intro hd
    have h := mul_le_mul_of_nonneg_left (ho S hs hd).1 (sq_nonneg A)
    apply hsmall.not_ge
    convert h using 1
    field_simp
  unfold Dense at bad
  push Not at bad
  obtain ⟨U,hu,hbad⟩ := bad
  have hu4 : NonCollinearFor 4 (U : Set Pt) :=
    fun B hb => h4 B (hb.trans (coe_subset.mpr hu))
  obtain ⟨I,hi,h3,hgt⟩ := hex U _ (by positivity) hu4 hbad
  rw [mul_assoc] at hgt
  exact ⟨I,hi.trans hu,h3,lt_of_mul_lt_mul_left hgt hK.le⟩

/-- Conditional converse to the diagonal construction: no fixed positive
fraction of the quadratic count survives at a sublinear threshold. -/
theorem vanishing (h : Concentration) {d : ℝ} (hd : 0 < d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ S : Finset Pt, S.card = n → NonCollinearFor 4 (S : Set Pt) →
      ∀ t : ℝ, 0 < t → t ≤ δ * n → Dense S t →
        ((colSys S).edges.card : ℝ) < d * (n : ℝ)^2 := by
  obtain ⟨η,hη,hc⟩ := h d hd
  refine ⟨η/4,by positivity,?_⟩
  filter_upwards [hc,eventually_gt_atTop 0] with n hn hp
  intro S hs h4 t ht hsmall htest
  by_contra! he
  obtain ⟨U,hu,hsize,hp'⟩ := hn S hs h4 he
  obtain ⟨I,hi,h3,hc'⟩ := phase_cap hp'
  have hz : (U.card : ℝ) ≤ 3 * I.card := by exact_mod_cast hc'
  linarith [htest.cap ht (hi.trans hu) h3,mul_pos hη (Nat.cast_pos.mpr hp : (0 : ℝ) < n)]

theorem no_fit (h : Concentration) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, ¬ Fits n (C * sqrt ((n : ℝ) * log n)) := by
  obtain ⟨η,hη,hc⟩ := h (1/(4*C^2)) (by positivity)
  have hl := (show Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop from
    tendsto_natCast_atTop_atTop).eventually
    (isLittleO_iff.mp isLittleO_log_id_atTop (show 0 < (η/(6*C))^2 by positivity))
  filter_upwards [obstruction hC,hc,hl,eventually_gt_atTop 1] with n ho hh he hn
  rintro ⟨S,hs,h4,hd⟩
  obtain ⟨he',hb⟩ := ho S hs hd
  obtain ⟨U,hu,hsize,hU⟩ := hh S hs h4 he'
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hp := log_pos hn'
  change ‖log (n : ℝ)‖ ≤ (η/(6*C))^2 * ‖(n : ℝ)‖ at he
  rw [Real.norm_of_nonneg hp.le,Real.norm_of_nonneg hn0.le] at he
  have hsqrt : sqrt ((n : ℝ) * log n) ≤ η/(6*C)*n := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt (by positivity)]
    linarith [mul_le_mul_of_nonneg_left he hn0.le]
  have hle : η * n ≤ η * n / 2 := calc
    _ ≤ 3 * (C * sqrt ((n : ℝ) * log n)) := hsize.trans (hb U hu hU)
    _ ≤ 3 * (C * (η/(6*C)*n)) := by gcongr
    _ = _ := by field_simp; norm_num
  linarith [mul_pos hη hn0]

theorem strict_lower (h : Concentration) :
    (fun n : ℕ => sqrt ((n : ℝ) * log n)) =o[atTop] (fun n => (g n : ℝ)) := by
  obtain ⟨K,hK,H⟩ := sandwich
  rw [isLittleO_iff]
  intro ε hε
  filter_upwards [no_fit h (show 0 < K/ε by positivity),eventually_ge_atTop 4] with n hn hn'
  have hp := log_pos (show (1 : ℝ) < n by exact_mod_cast (show 1 < n by omega))
  rw [Real.norm_of_nonneg (sqrt_nonneg _),Real.norm_of_nonneg (Nat.cast_nonneg _)]
  by_contra! hlt
  apply hn
  apply (H n hn' _ (by positivity)).2
  rw [div_mul_eq_mul_div,le_div_iff₀ hε]
  linarith [mul_le_mul_of_nonneg_left hlt.le hK.le]

/-- Choose a single improving scale for all n, without passing to a subsequence. -/
lemma diagonal (P : ℕ → ℕ → Prop) (h : ∀ k, ∀ᶠ n in atTop, P n k) :
    ∃ r : ℕ → ℕ, Tendsto r atTop atTop ∧ ∀ᶠ n in atTop, P n (r n) := by
  let B (n : ℕ) := (range (n+1)).filter (P n)
  let r (n : ℕ) := (B n).sup id
  refine ⟨r,tendsto_atTop.2 ?_,?_⟩
  · intro k
    filter_upwards [h k,eventually_ge_atTop k] with n hn hk
    exact le_sup (f := id) (show k ∈ B n from mem_filter.mpr ⟨mem_range.mpr (by omega),hn⟩)
  · filter_upwards [h 0] with n hn
    obtain ⟨a,ha,he⟩ := exists_mem_eq_sup (B n)
      ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),hn⟩⟩ id
    change r n = a at he
    rw [he]
    exact (mem_filter.mp ha).2

/-- No prescribed diverging loss in the global quadratic triple count
is necessary for an o(n) cap. H may be chosen after both n and r. -/
theorem construct {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) :
    ∃ r : ℕ → ℕ, Tendsto r atTop atTop ∧ ∀ᶠ n : ℕ in atTop, ∀ H : ℕ,
      ∃ S : Finset Pt, S.card = n ∧ NonCollinearFor 4 (S : Set Pt) ∧
        Dense S ((n : ℝ) / (r n + 1 : ℝ)) ∧ n^2 ≤ L n * (longTriples H S).card := by
  obtain ⟨K,hK,hex⟩ := extract
  refine diagonal (fun n k => ∀ H : ℕ, ∃ S : Finset Pt,
    S.card = n ∧ NonCollinearFor 4 (S : Set Pt) ∧
    Dense S ((n : ℝ) / (k + 1 : ℝ)) ∧ n^2 ≤ L n * (longTriples H S).card) ?_
  intro k
  obtain ⟨C,_,he⟩ := dense_long_triples
    (show (0 : ℝ) < 1 / ((k+1 : ℝ)*K) by positivity)
  filter_upwards [he,hL.eventually (eventually_ge_atTop C),eventually_gt_atTop 0] with n hn hl hp
  intro H
  obtain ⟨S,hs,h4,hc,hm⟩ := hn H
  refine ⟨S,hs,h4,?_,hm.trans (Nat.mul_le_mul_right _ hl)⟩
  intro U hu
  by_contra! hbad
  have hu4 : NonCollinearFor 4 (U : Set Pt) :=
    fun A ha => h4 A (ha.trans (coe_subset.mpr hu))
  obtain ⟨I,hi,h3,hgt⟩ := hex U _ (by positivity) hu4 hbad
  have hlt := hc I (hi.trans hu) h3
  rw [div_mul_eq_mul_div,lt_div_iff₀ (by positivity : 0 < (k+1 : ℝ)*K)] at hlt
  rw [div_lt_iff₀ (by positivity : 0 < (k+1 : ℝ))] at hgt
  linarith

#print axioms phase_cap
#print axioms obstruction
#print axioms sparse_gain
#print axioms vanishing
#print axioms no_fit
#print axioms strict_lower
#print axioms construct

end Erdos589.Book
