import DisjointGolombRulersRefutation.Witness57
import DisjointGolombRulersRefutation.Reflection
namespace DisjointGolombRulersRefutation
open Finset Core
set_option maxHeartbeats 2000000
attribute [local irreducible] checkPair
theorem not_hasDGRIn_witness57_mirror
    (cert52 : checkPair 0 52 = true) (cert53 : checkPair 0 53 = true) (cert54 : checkPair 0 54 = true)
    (cert155 : checkPair 11 55 = true)
    (cert156 : checkPair 11 56 = true)
    (cert157 : checkPair 11 57 = true)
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
    · exact packet_reject hb_mono hb_sidon hb0 hf (checkPair_transport (congrArg (10 + ·) h.1) h.2 cert160)

#print axioms not_hasDGRIn_witness57_mirror
end DisjointGolombRulersRefutation
