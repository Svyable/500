module

public import LeanAportes.Furedi589.Solution
public import DensityHalesJewett.Main

/-! Füredi's sublinear upper bound for Erdős 589. The density theorem is
Gabriel Dahia's. We project without creating any new collinear triple. -/

@[expose] public section
open Finset Filter Asymptotics EuclideanGeometry
open scoped Classical
namespace Erdos589

variable {ι W : Type} [Fintype W]

/-- Each coefficient is chosen from 0 through the number of tests. At each
coordinate a nonzero entry forbids at most one choice per test. -/
lemma separate_aux (S : Finset (ι → ℝ)) (I : Finset ι) :
    ∃ f : (ι → ℝ) →ₗ[ℝ] ℝ, (∀ v ∈ S, f v = 0 → ∀ i ∈ I, v i = 0) ∧
      ∀ k (w : ι → Fin k), ∃ m : ℕ, m ≤ I.card * (S.card * k) ∧
        f (fun i => ((w i).val : ℝ)) = m := by
  induction I using Finset.induction_on with
  | empty => exact ⟨0, by simp, fun _ _ => ⟨0, by simp⟩⟩
  | @insert i I hi ih =>
    obtain ⟨f, hf, hb⟩ := ih
    let bad := S.image (fun v => -(f v) / v i)
    let choices := (Finset.range (S.card + 1)).image (fun m : ℕ => (m : ℝ))
    have hc : bad.card < choices.card := by
      have h : choices.card = S.card + 1 := by
        unfold choices
        rw [card_image_of_injective _ (Nat.cast_injective (R := ℝ)), card_range]
      rw [h]
      exact Nat.lt_succ_of_le card_image_le
    obtain ⟨z, hz, hbad⟩ := exists_mem_notMem_of_card_lt_card hc
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hz
    let p : (ι → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
    refine ⟨f + (t : ℝ) • p, ?_, ?_⟩
    · intro v hv h j hj
      change f v + (t : ℝ) * v i = 0 at h
      have h0 : v i = 0 := by
        by_contra hn
        exact hbad (mem_image.mpr ⟨v, hv, (div_eq_iff hn).mpr (by linarith)⟩)
      rw [h0, mul_zero, add_zero] at h
      rcases mem_insert.mp hj with rfl | hj
      · exact h0
      · exact hf v hv h j hj
    · intro k w
      obtain ⟨m, hm, he⟩ := hb k w
      refine ⟨m + t * (w i).val, ?_, ?_⟩
      · rw [card_insert_of_notMem hi, Nat.succ_mul]
        exact Nat.add_le_add hm (Nat.mul_le_mul (Nat.le_of_lt_succ (mem_range.mp ht)) (w i).isLt.le)
      · change f (fun j => ((w j).val : ℝ)) + (t : ℝ) * (w i).val = _
        rw [he, Nat.cast_add, Nat.cast_mul]

variable [Fintype ι]

lemma separate (S : Finset (ι → ℝ)) :
    ∃ f : (ι → ℝ) →ₗ[ℝ] ℝ, (∀ v ∈ S, f v = 0 → v = 0) ∧
      ∀ k (w : ι → Fin k), ∃ m : ℕ, m ≤ Fintype.card ι * (S.card * k) ∧
        f (fun i => ((w i).val : ℝ)) = m := by
  obtain ⟨f,hf,hb⟩ := separate_aux S univ
  exact ⟨f, fun v hv h => funext (fun i => hf v hv h i (mem_univ _)), by simpa using hb⟩

def InBox (B : ℕ) (p : ℝ²) : Prop := ∀ i, ∃ m : ℕ, m ≤ B ∧ p i = m

def side (k d : ℕ) := d * ((k ^ d) ^ 3 * k)

/-- On a finite configuration, one scalar coordinate separates the points.
A second detects any failure of the affine ratio fixed by the first. -/
theorem project (v : W → ι → ℝ) (hv : Function.Injective v) :
    ∃ P : (ι → ℝ) →ₗ[ℝ] ℝ²,
      (∀ k (w : ι → Fin k), InBox (Fintype.card ι * (Fintype.card W ^ 3 * k))
        (P (fun i => ((w i).val : ℝ)))) ∧ Function.Injective (fun w => P (v w)) ∧
      ∀ a b c : W, a ≠ b → ∀ t : ℝ,
        t • (P (v b) - P (v a)) + P (v a) = P (v c) →
        t • (v b - v a) + v a = v c := by
  obtain ⟨x, hx, bx⟩ := separate (univ.image (fun p : W × W => v p.1 - v p.2))
  have hinj : Function.Injective (fun a => x (v a)) := by
    intro a b h
    exact hv (sub_eq_zero.mp (hx _ (mem_image.mpr ⟨(a,b), mem_univ _, rfl⟩)
      (by change x (v a - v b) = 0; rw [map_sub, sub_eq_zero]; exact h)))
  let r := fun a b c => (x (v c) - x (v a)) / (x (v b) - x (v a))
  let D := fun a b c => r a b c • (v b - v a) + v a - v c
  obtain ⟨y, hy, byy⟩ := separate (univ.image (fun p : W × W × W => D p.1 p.2.1 p.2.2))
  let P : (ι → ℝ) →ₗ[ℝ] ℝ² := {
    toFun := fun u => WithLp.toLp 2 ![x u, y u]
    map_add' := by intro u w; ext i; fin_cases i <;> simp
    map_smul' := by intro t u; ext i; fin_cases i <;> simp }
  refine ⟨P, ?_, fun a b h => hinj (congrArg (fun q : ℝ² => q 0) h), ?_⟩
  · intro k w i
    fin_cases i
    · obtain ⟨m,hm,he⟩ := bx k w
      refine ⟨m, hm.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (card_image_le.trans ?_))), he⟩
      rw [card_univ, Fintype.card_prod, ← sq]
      by_cases h : Fintype.card W = 0
      · simp [h]
      · exact Nat.pow_le_pow_right (by omega) (by decide)
    · obtain ⟨m,hm,he⟩ := byy k w
      refine ⟨m, hm.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (card_image_le.trans ?_))), he⟩
      rw [card_univ, Fintype.card_prod, Fintype.card_prod]
      exact le_of_eq (by ring)
  intro a b c hab t h
  have h0 : t * (x (v b) - x (v a)) + x (v a) = x (v c) :=
    congrArg (fun q : ℝ² => q 0) h
  have h1 : t * (y (v b) - y (v a)) + y (v a) = y (v c) :=
    congrArg (fun q : ℝ² => q 1) h
  have ht : r a b c = t :=
    (div_eq_iff (sub_ne_zero.mpr (fun he => hab (hinj he.symm)))).mpr (by linarith)
  have hd : y (D a b c) = 0 := by
    simp only [D, ht, map_sub, map_add, map_smul, smul_eq_mul]
    linarith
  have := sub_eq_zero.mp (hy _ (mem_image.mpr ⟨(a,b,c), mem_univ _, rfl⟩) hd)
  simpa only [ht] using this

open Combinatorics

/-- A word grid in the real plane with at most k points on any line.
Every combinatorial line is still a geometric line. -/
theorem planar_grid (k d : ℕ) (hk : 1 ≤ k) :
    ∃ F : (Fin d → Fin k) ↪ ℝ²,
      (∀ w, InBox (side k d) (F w)) ∧
      (∀ J : Finset (Fin d → Fin k), Collinear ℝ (J.map F : Set ℝ²) → J.card ≤ k) ∧
      ∀ l : Combinatorics.Line (Fin k) (Fin d),
        Collinear ℝ (Set.range (fun a => F (l a))) := by
  let v := fun w : Fin d → Fin k => fun i => ((w i).val : ℝ)
  have hv : Function.Injective v := by
    intro a b h
    funext i
    exact Fin.ext (Nat.cast_injective (R := ℝ) (congrFun h i))
  obtain ⟨P, hbox, hi, hr⟩ := project v hv
  let F : (Fin d → Fin k) ↪ ℝ² := ⟨fun w => P (v w), hi⟩
  refine ⟨F, ?_, ?_, ?_⟩
  · intro w
    simpa [side, F, v] using hbox k w
  · intro J hJ
    by_cases h : J.card ≤ 1
    · exact h.trans hk
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (lt_of_not_ge h)
    obtain ⟨i, hne⟩ := Function.ne_iff.mp (hv.ne hab)
    have hmem : ∀ w ∈ J, F w ∈ (J.map F : Set ℝ²) :=
      fun _ hw => mem_coe.mpr (mem_map_of_mem _ hw)
    have he : ∀ w ∈ J, ∃ t : ℝ, t • (v b - v a) + v a = v w := by
      intro w hw
      obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp
        (hJ.mem_affineSpan_of_mem_of_ne (hmem a ha) (hmem b hb) (hmem w hw)
          (F.injective.ne hab))
      rw [AffineMap.lineMap_apply_module'] at ht
      exact ⟨t, hr a b w hab t ht⟩
    refine le_trans (b := (univ : Finset (Fin k)).card) ?_ (by simp)
    apply card_le_card_of_injOn (fun w => w i) (fun _ _ => mem_univ _)
    intro u hu w hw heq
    obtain ⟨s, hs⟩ := he u hu
    obtain ⟨t, ht⟩ := he w hw
    have heqi : v u i = v w i := by simp only [v, heq]
    rw [← hs, ← ht] at heqi
    change s * (v b i - v a i) + v a i = t * (v b i - v a i) + v a i at heqi
    have hst := mul_right_cancel₀ (sub_ne_zero.mpr hne.symm) (add_right_cancel heqi)
    exact hv (hs.symm.trans (hst ▸ ht))
  · intro l
    let base := fun i => ((l.idxFun i).elim (0 : ℝ) (fun a => (a.val : ℝ)))
    let dir := fun i => ((l.idxFun i).elim (1 : ℝ) (fun _ => 0))
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨P base, P dir, ?_⟩
    rintro _ ⟨a, rfl⟩
    refine ⟨(a.val : ℝ), ?_⟩
    change P (v (l a)) = (a.val : ℝ) • P dir + P base
    rw [← map_smul, ← map_add]
    congr 1
    funext i
    cases h : l.idxFun i <;> simp [v, base, dir, h]

/-- Finite transfer. Every n-point restriction of this grid has the
same absolute upper bound on the size of a subset avoiding k on a line. -/
theorem grid_transfer {k d n : ℕ} (hk : 1 ≤ k) (hn : n ≤ k ^ d)
    {δ : ℝ} (hδ : 0 < δ) (hd : ack (4 * k) (k + ⌈1 / δ⌉₊) ≤ d) :
    ∃ S : Finset ℝ², S.card = n ∧ (∀ p ∈ S, InBox (side k d) p) ∧
      NonCollinearFor (k+1) (S : Set ℝ²) ∧
      ∀ T ⊆ S, NonCollinearFor k (T : Set ℝ²) → (T.card : ℝ) < δ * (k : ℝ) ^ d := by
  obtain ⟨F, hbox, hF, hline⟩ := planar_grid k d hk
  have hu : (univ : Finset (Fin d → Fin k)).card = k ^ d := by simp
  obtain ⟨U, _, hU⟩ := exists_subset_card_eq (hn.trans_eq hu.symm)
  refine ⟨U.map F, by rwa [card_map], ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨w, _, rfl⟩ := mem_map.mp hp
    exact hbox w
  · intro A ha hfin hc hcol
    have hsub : hfin.toFinset ⊆ U.map F :=
      fun _ h => mem_coe.mp (ha (hfin.mem_toFinset.mp h))
    obtain ⟨J, _, hJ⟩ := subset_map_iff.mp hsub
    have hj := hF J (by rwa [← hJ, Set.Finite.coe_toFinset])
    rw [Set.ncard_eq_toFinset_card A hfin, hJ, card_map] at hc
    omega
  · intro T ht hnc
    obtain ⟨J, _, rfl⟩ := subset_map_iff.mp ht
    rw [card_map]
    by_contra! hlarge
    obtain ⟨l, hl⟩ := Combinatorics.Line.exists_of_density hδ
      (by simpa only [Fintype.card_fin] using hd) J
      (by simpa only [Fintype.card_fin] using hlarge)
    have hi : Function.Injective (fun a => F (l a)) := by
      intro a b h
      obtain ⟨i, hi⟩ := l.proper
      simpa [hi] using congrFun (F.injective h) i
    refine hnc _ ?_ (Set.finite_range _) ?_ (hline l)
    · rintro _ ⟨a, rfl⟩
      exact mem_coe.mpr (mem_map_of_mem _ (hl a))
    · rw [Set.ncard_range_of_injective hi, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The extra coordinate covers the gap between consecutive powers.
This works for each integer n beyond the explicit threshold. -/
theorem density_configuration {k n : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε)
    (hn : k ^ ack (4 * k) (k + ⌈1 / (ε / k)⌉₊) ≤ n) :
    ∃ S : Finset ℝ², S.card = n ∧ (∀ p ∈ S, InBox (side k (Nat.log k n + 1)) p) ∧
      NonCollinearFor (k+1) (S : Set ℝ²) ∧
      ∀ T ⊆ S, NonCollinearFor k (T : Set ℝ²) → (T.card : ℝ) < ε * n := by
  have hk0 : 0 < k := by omega
  have hn0 : 0 < n := lt_of_lt_of_le (pow_pos hk0 _) hn
  obtain ⟨S, hs, hb, hnc, ht⟩ := grid_transfer (by omega : 1 ≤ k)
    (Nat.lt_pow_succ_log_self hk n).le (div_pos hε (Nat.cast_pos.mpr hk0))
    ((Nat.le_log_of_pow_le hk hn).trans (Nat.le_succ _))
  refine ⟨S, hs, hb, hnc, fun T hT hfree => (ht T hT hfree).trans_le ?_⟩
  rw [pow_succ, mul_comm ((k : ℝ) ^ _), ← mul_assoc,
    div_mul_cancel₀ _ (by positivity : (k : ℝ) ≠ 0)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.pow_log_le_self k hn0.ne') hε.le

theorem sublinear_bound {ε : ℝ} (hε : 0 < ε) {n : ℕ}
    (hn : 3 ^ ack 12 (3 + ⌈1 / (ε / 3)⌉₊) ≤ n) : (g n : ℝ) < ε * n := by
  obtain ⟨S, hs, _, hnc, ht⟩ := density_configuration (by decide : 2 ≤ 3) hε
    (n := n) (by norm_num at hn ⊢; exact hn)
  let A : Set ℕ := {m | m ≤ n ∧ ∀ U : Finset ℝ², U.card = n →
    NonCollinearFor 4 (U : Set ℝ²) →
    ∃ T ⊆ U, T.card = m ∧ NonCollinearFor 3 (T : Set ℝ²)}
  have ha : A.Nonempty := by
    refine ⟨0, Nat.zero_le _, fun U _ _ => ⟨∅, empty_subset _, rfl, ?_⟩⟩
    intro B hb _ hc
    have he : B = ∅ := Set.eq_empty_of_subset_empty (by simpa using hb)
    simp [he] at hc
  have hg : g n ∈ A := Nat.sSup_mem ha ⟨n, fun _ h => h.1⟩
  obtain ⟨T, hT, hc, hf⟩ := hg.2 S hs hnc
  rw [← hc]
  exact ht T hT hf

theorem erdos_589.variants.sublinear :
    (fun n => (g n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [eventually_ge_atTop (3 ^ ack 12 (3 + ⌈1 / (ε / 3)⌉₊))] with n hn
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact (sublinear_bound hε hn).le

#print axioms project
#print axioms planar_grid
#print axioms grid_transfer
#print axioms density_configuration
#print axioms sublinear_bound
#print axioms erdos_589.variants.sublinear

end Erdos589
