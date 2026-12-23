import DisjointGolombRulersRefutation.Sound10
import DisjointGolombRulersRefutation.Cert57

namespace DisjointGolombRulersRefutation
open Finset Core
set_option maxHeartbeats 2000000

def witness57 : Finset ℕ := ((((Icc 1 61).erase 2).erase 3).erase 59).erase 60
theorem witness57_card : witness57.card = 57 := by decide +kernel

lemma witness57_mem {x : ℕ} (h : x ∈ witness57) :
    1 ≤ x ∧ x ≤ 61 ∧ x ≠ 2 ∧ x ≠ 3 ∧ x ≠ 59 ∧ x ≠ 60 := by
  simp only [witness57, mem_erase, mem_Icc] at h
  tauto

lemma packet_reject {mode : ℕ} {a : Fin 10 → ℕ}
    (hm : StrictMono a) (hs : IsSidon (Set.range a)) (ha : a 0 = 0)
    (hf : ∀ i, isForb10 mode (a i) = false)
    (hc : checkPair mode (a 9) = true) : False := by
  have h01 := hm (show (0 : Fin 10) < 1 by decide)
  have h12 := hm (show (1 : Fin 10) < 2 by decide)
  have h18 := hm (show (1 : Fin 10) < 8 by decide)
  have h78 := hm (show (7 : Fin 10) < 8 by decide)
  have h89 := hm (show (8 : Fin 10) < 9 by decide)
  obtain ⟨_, _, _, _, _, hlin, _, _, hin, _, _, _, _⟩ := sidon10_linear_bounds hm hs ha
  rw [ha, Nat.sub_zero] at hlin
  have c1 := allRange_eq_true hc (x := a 1) (by omega) (by omega)
  have c2 := allRange_eq_true c1 (x := a 9 - a 8) (by omega) (by omega)
  unfold check10ForLg1g9 at c2
  have hlt : ¬ a 9 ≤ a 9 - a 8 + a 1 := by omega
  have hh : ¬ 6 * a 9 - 300 < 3 * (a 1 + (a 9 - a 8)) + 2 := by omega
  have he : a 9 - (a 9 - a 8) = a 8 := by omega
  have hr : 2 ≤ min (6 * a 9 - 300 - 3 * (a 1 + (a 9 - a 8))) (3 * (a 8 - a 1) - 91) := by
    exact le_min (by omega) (by omega)
  simp only [hlt, ↓reduceIte, hh, he, not_lt.mpr hr] at c2
  exact fact10_seq hm hs ha hf (allRange_eq_true c2 (by omega) (by omega))

attribute [local irreducible] checkPair
lemma checkPair_transport {m n L K : ℕ} (hm : m = n) (hL : L = K)
    (h : checkPair n K = true) : checkPair m L = true := by
  subst m; subst L; exact h

lemma large_endpoints (m t L : ℕ)
    (hm : 1 ≤ m ∧ m ≤ 61 ∧ m ≠ 2 ∧ m ≠ 3 ∧ m ≠ 59 ∧ m ≠ 60)
    (ht : 1 ≤ t ∧ t ≤ 61 ∧ t ≠ 2 ∧ t ≠ 3 ∧ t ≠ 59 ∧ t ≠ 60)
    (hL : L = t - m) (hgt : ¬ L ≤ 54) :
    (m = 1 ∧ L = 55) ∨ (m = 6 ∧ L = 55) ∨
      (m = 1 ∧ L = 56) ∨ (m = 5 ∧ L = 56) ∨
      (m = 1 ∧ L = 57) ∨ (m = 4 ∧ L = 57) ∨
      (m = 1 ∧ L = 60) := by omega

lemma forbid57 (m x : ℕ) (hg : m ≤ x)
    (hx : 1 ≤ x ∧ x ≤ 61 ∧ x ≠ 2 ∧ x ≠ 3 ∧ x ≠ 59 ∧ x ≠ 60) :
    isForb10 (10 + m) (x - m) = false := by
  have h1 : (10 + m == 1) = false := by
    apply beq_eq_false_iff_ne.mpr
    omega
  have h2 : (10 + m == 2) = false := by
    apply beq_eq_false_iff_ne.mpr
    omega
  have h3 : 10 ≤ 10 + m := by omega
  have h4 : x - m + (10 + m - 10) = x := by omega
  simp only [isForb10, h1, h2, Bool.false_eq_true, ↓reduceIte, h3, h4,
    Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  exact ⟨⟨⟨hx.2.2.1, hx.2.2.2.1⟩, hx.2.2.2.2.1⟩, hx.2.2.2.2.2⟩

theorem not_hasDGRIn_witness57
    (cert52 : checkPair 0 52 = true) (cert53 : checkPair 0 53 = true) (cert54 : checkPair 0 54 = true)
    (cert155 : checkPair 11 55 = true) (cert655 : checkPair 16 55 = true)
    (cert156 : checkPair 11 56 = true) (cert556 : checkPair 15 56 = true)
    (cert157 : checkPair 11 57 = true) (cert457 : checkPair 14 57 = true)
    (cert160 : checkPair 11 60 = true) : ¬ HasDGRIn 1 10 witness57 := by
  rintro ⟨R, hRcard, hRmem, _⟩
  obtain ⟨r, rfl⟩ := card_eq_one.1 hRcard
  obtain ⟨hsub, hcard, hs⟩ := hRmem r (by simp)
  let e := r.orderEmbOfFin hcard
  have he_mem : ∀ i : Fin 10, 1 ≤ e i ∧ e i ≤ 61 ∧ e i ≠ 2 ∧ e i ≠ 3 ∧ e i ≠ 59 ∧ e i ≠ 60 :=
    fun i => witness57_mem (hsub (orderEmbOfFin_mem r hcard i))
  have he_ge0 : ∀ i : Fin 10, e 0 ≤ e i := fun i => e.monotone (Fin.zero_le i)
  let b : Fin 10 → ℕ := fun i => e i - e 0
  have hb_mono : StrictMono b := fun i j hij => by
    have h1 := e.strictMono hij; have h2 := he_ge0 i; dsimp only [b]; omega
  have hrange : Set.range e = (r : Set ℕ) := range_orderEmbOfFin r hcard
  have hb_range : Set.range b = (fun x => x - e 0) '' (r : Set ℕ) := by
    ext y; simp only [Set.mem_range, Set.mem_image, ← hrange]
    exact ⟨fun ⟨i, hi⟩ => ⟨e i, ⟨i, rfl⟩, hi⟩, fun ⟨_, ⟨i, rfl⟩, hi⟩ => ⟨i, hi⟩⟩
  have hb_sidon : IsSidon (Set.range b) := by
    rw [hb_range]
    refine isSidon_sub_const hs ?_
    intro x hx; rw [← hrange] at hx; obtain ⟨i, rfl⟩ := hx; exact he_ge0 i
  have hb0 : b 0 = 0 := Nat.sub_self _
  have h0 := he_mem 0
  have h9 := he_mem 9
  have hb9b : b 9 = e 9 - e 0 := rfl
  have hb9_hi : b 9 ≤ 60 := by omega
  have h01 := hb_mono (show (0 : Fin 10) < 1 by decide)
  have h12 := hb_mono (show (1 : Fin 10) < 2 by decide)
  have h78 := hb_mono (show (7 : Fin 10) < 8 by decide)
  have h89 := hb_mono (show (8 : Fin 10) < 9 by decide)
  obtain ⟨_, _, _, hs1, _, hlin, _, _, _, _, _, _, _⟩ := sidon10_linear_bounds hb_mono hb_sidon hb0
  have hlo : 52 ≤ b 9 := by omega
  by_cases hle : b 9 ≤ 54
  · apply packet_reject hb_mono hb_sidon hb0 (mode := 0) (fun _ => rfl)
    have hcases : b 9 = 52 ∨ b 9 = 53 ∨ b 9 = 54 := by omega
    rcases hcases with h | h | h
    · exact checkPair_transport rfl h cert52
    · exact checkPair_transport rfl h cert53
    · exact checkPair_transport rfl h cert54
  · have hf : ∀ i, isForb10 (10 + e 0) (b i) = false :=
      fun i => forbid57 (e 0) (e i) (he_ge0 i) (he_mem i)
    apply packet_reject hb_mono hb_sidon hb0 hf
    have hcases := large_endpoints (e 0) (e 9) (b 9) h0 h9 hb9b hle
    rcases hcases with h | h | h | h | h | h | h
    · exact checkPair_transport (congrArg (10 + ·) h.1) h.2 cert155
    · exact checkPair_transport (congrArg (10 + ·) h.1) h.2 cert655
    · exact checkPair_transport (congrArg (10 + ·) h.1) h.2 cert156
    · exact checkPair_transport (congrArg (10 + ·) h.1) h.2 cert556
    · exact checkPair_transport (congrArg (10 + ·) h.1) h.2 cert157
    · exact checkPair_transport (congrArg (10 + ·) h.1) h.2 cert457
    · exact checkPair_transport (congrArg (10 + ·) h.1) h.2 cert160

#print axioms not_hasDGRIn_witness57
#print axioms witness57_card
end DisjointGolombRulersRefutation
