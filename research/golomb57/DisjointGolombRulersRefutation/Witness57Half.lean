import DisjointGolombRulersRefutation.Witness57Mirror
namespace DisjointGolombRulersRefutation
open Finset Core
def checkPairHalf (mode L : ℕ) : Bool :=
  allRange 1 (2 * L - 102) fun g1 =>
    allRange 1 (2 * L - 101 - g1) fun g9 =>
      if g1 < g9 then check10ForLg1g9 mode L g1 g9 else true
lemma packet_reject_half {mode : ℕ} {a : Fin 10 → ℕ}
    (hm : StrictMono a) (hs : IsSidon (Set.range a)) (ha : a 0 = 0)
    (hf : ∀ i, isForb10 mode (a i) = false)
    (hgap : a 1 < a 9 - a 8)
    (hc : checkPairHalf mode (a 9) = true) : False := by
  have h01 := hm (show (0 : Fin 10) < 1 by decide)
  have h12 := hm (show (1 : Fin 10) < 2 by decide)
  have h18 := hm (show (1 : Fin 10) < 8 by decide)
  have h78 := hm (show (7 : Fin 10) < 8 by decide)
  have h89 := hm (show (8 : Fin 10) < 9 by decide)
  obtain ⟨_, _, _, _, _, hlin, _, _, hin, _, _, _, _⟩ := sidon10_linear_bounds hm hs ha
  rw [ha, Nat.sub_zero] at hlin
  have c1 := allRange_eq_true hc (x := a 1) (by omega) (by omega)
  have c2 := allRange_eq_true c1 (x := a 9 - a 8) (by omega) (by omega)
  simp only [hgap, ↓reduceIte] at c2
  unfold check10ForLg1g9 at c2
  have hlt : ¬ a 9 ≤ a 9 - a 8 + a 1 := by omega
  have hh : ¬ 6 * a 9 - 300 < 3 * (a 1 + (a 9 - a 8)) + 2 := by omega
  have he : a 9 - (a 9 - a 8) = a 8 := by omega
  have hr : 2 ≤ min (6 * a 9 - 300 - 3 * (a 1 + (a 9 - a 8))) (3 * (a 8 - a 1) - 91) := by
    exact le_min (by omega) (by omega)
  simp only [hlt, ↓reduceIte, hh, he, not_lt.mpr hr] at c2
  exact fact10_seq hm hs ha hf (allRange_eq_true c2 (by omega) (by omega))


attribute [local irreducible] checkPair checkPairHalf
set_option maxHeartbeats 2000000
theorem not_hasDGRIn_witness57_half
    (cert52 : checkPair 0 52 = true) (cert53 : checkPair 0 53 = true) (cert54 : checkPair 0 54 = true)
    (cert155 : checkPair 11 55 = true)
    (cert156 : checkPair 11 56 = true)
    (cert157 : checkPair 11 57 = true)
    (cert160 : checkPairHalf 11 60 = true) : ¬ HasDGRIn 1 10 witness57 := by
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
    have hcases := large_endpoints (e 0) (e 9) (b 9) h0 h9 hb9b hle
    obtain ⟨hc_mono, hcS, hc0, hc9, _, _⟩ := sidon10_reflect_seq hb_mono hb_sidon hb0
    have hfMirror (hend : e 9 = 61) : ∀ i, isForb10 11 (reflect10 b i) = false := by
      intro i
      have hi := he_mem i.rev
      have hge := he_ge0 i.rev
      have hx : 1 ≤ 62 - e i.rev ∧ 62 - e i.rev ≤ 61 ∧
          62 - e i.rev ≠ 2 ∧ 62 - e i.rev ≠ 3 ∧
          62 - e i.rev ≠ 59 ∧ 62 - e i.rev ≠ 60 := by omega
      have eqx : reflect10 b i = 62 - e i.rev - 1 := by
        change (e 9 - e 0) - (e i.rev - e 0) = _
        omega
      rw [eqx]
      exact forbid57 1 _ hx.1 hx
    rcases hcases with h | h | h | h | h | h | h
    · exact packet_reject hb_mono hb_sidon hb0 hf (checkPair_transport (congrArg (10 + ·) h.1) h.2 cert155)
    · have hend : e 9 = 61 := by omega
      exact packet_reject hc_mono hcS hc0 (hfMirror hend) (checkPair_transport rfl (hc9.trans h.2) cert155)
    · exact packet_reject hb_mono hb_sidon hb0 hf (checkPair_transport (congrArg (10 + ·) h.1) h.2 cert156)
    · have hend : e 9 = 61 := by omega
      exact packet_reject hc_mono hcS hc0 (hfMirror hend) (checkPair_transport rfl (hc9.trans h.2) cert156)
    · exact packet_reject hb_mono hb_sidon hb0 hf (checkPair_transport (congrArg (10 + ·) h.1) h.2 cert157)
    · have hend : e 9 = 61 := by omega
      exact packet_reject hc_mono hcS hc0 (hfMirror hend) (checkPair_transport rfl (hc9.trans h.2) cert157)
    · have hn : b 1 ≠ b 9 - b 8 := sidon10_outer_gaps_ne hb_mono hb_sidon hb0
      rcases lt_or_gt_of_ne hn with hl | hr
      · have hcert : checkPairHalf (10 + e 0) (b 9) = true := by
          rw [h.1, h.2]; exact cert160
        exact packet_reject_half hb_mono hb_sidon hb0 hf hl hcert
      · have hend : e 9 = 61 := by omega
        have hflip := sidon10_reflect_seq hb_mono hb_sidon hb0
        have hg : reflect10 b 1 < reflect10 b 9 - reflect10 b 8 := by
          rw [hflip.2.2.2.2.1, hflip.2.2.2.2.2]
          exact hr
        have hcert : checkPairHalf 11 (reflect10 b 9) = true := by
          rw [hc9, h.2]
          exact cert160
        exact packet_reject_half hc_mono hcS hc0 (hfMirror hend) hg hcert


#print axioms not_hasDGRIn_witness57_half
end DisjointGolombRulersRefutation
