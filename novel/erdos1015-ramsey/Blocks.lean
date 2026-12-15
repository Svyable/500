import Upper

/-!
# A single-exponential threshold for monochromatic clique packing

Hold back small monochromatic blocks instead of one large clique. Their
colours are independent. Starting from a greedy packing, return one block
at a time. A block of order congruent to −1 modulo t only needs to force
one tile meeting the old remainder. After packing the rest of the block
this reduces the remainder by at least one.
-/

open Finset SimpleGraph

namespace Erdos1015

variable {V : Type} [DecidableEq V] {t c : ℕ}

/-- Each returned block removes at least one unit from the excess over
the target. The parameter m counts blocks, not vertices. -/
theorem pack_blocks (G : SimpleGraph V) (ht : 3 ≤ t)
    (hc : (t - 1) * (t - 2) < c) (hd : t ∣ c + 1)
    (m : ℕ) (S : Finset V) (hs : classicalRamsey c c + m * c ≤ S.card) :
    ∃ P : Finset (Finset V), (P : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ K ∈ P, G.IsNClique t K ∨ Gᶜ.IsNClique t K) ∧ P.biUnion id ⊆ S ∧
      S.card - (P.biUnion id).card <
        max (classicalRamsey t (t - 1)) (classicalRamsey t t - m) - 1 + t := by
  induction m generalizing S with
  | zero => exact pack_greedy G ht S
  | succ m ih =>
    rw [Nat.succ_mul] at hs
    obtain ⟨A, hA, hcolour, ha⟩ :
        ∃ A ⊆ S, (G.IsClique A ∨ Gᶜ.IsClique A) ∧ A.card = c := by
      rcases ramsey G S c c (by omega) with ⟨A, hA, h⟩ | ⟨A, hA, h⟩
      · exact ⟨A, hA, Or.inl h.isClique, h.card_eq⟩
      · exact ⟨A, hA, Or.inr h.isClique, h.card_eq⟩
    have hpart := card_sdiff_add_card_eq_card hA
    obtain ⟨P, hP, hp, hps, small⟩ := ih (S \ A) (by omega)
    obtain ⟨hPsub, hPdis⟩ := subset_sdiff.mp hps
    have hleft : A ⊆ S \ P.biUnion id := subset_sdiff.mpr ⟨hA, hPdis.symm⟩
    obtain ⟨Q, hQ, hq, hqs, shrinks⟩ :=
      pack_one_block ht hleft hcolour (by rwa [ha]) (by rwa [ha])
    obtain ⟨hQsub, hQdis⟩ := subset_sdiff.mp hqs
    refine ⟨P ∪ Q, ?_, ?_, ?_, ?_⟩
    · rw [coe_union]
      refine hP.union hQ fun K hK L hL _ => ?_
      exact hQdis.symm.mono (fun x hx => mem_biUnion.mpr ⟨K, hK, hx⟩)
        (fun x hx => mem_biUnion.mpr ⟨L, hL, hx⟩)
    · intro K hK
      exact (mem_union.mp hK).elim (hp K) (hq K)
    · rw [union_biUnion]
      exact union_subset hPsub hQsub
    · rw [union_biUnion, card_union_of_disjoint hQdis.symm]
      rw [card_sdiff_of_subset hleft, card_sdiff_of_subset hPsub] at shrinks
      have := ramsey_pos t (t - 1) (by omega) (by omega)
      omega

/-- Block threshold with a free choice of congruent block size. -/
theorem erdos_1015_blocks {n : ℕ} (ht : 3 ≤ t)
    (hc : (t - 1) * (t - 2) < c) (hd : t ∣ c + 1)
    (h₁ : classicalRamsey t (t - 1) - 1 ≤ n)
    (h₂ : classicalRamsey c c + (classicalRamsey t t - classicalRamsey t (t - 1)) * c ≤ n) :
    f t n = erdos_1015.answer t n := by
  have h : CanLeave t n (erdos_1015.answer t n) := by
    intro G
    obtain ⟨P, hp, hp', hs, hh⟩ := pack_blocks G ht hc hd
      (classicalRamsey t t - classicalRamsey t (t - 1)) univ (by simpa using h₂)
    have hx := card_le_card hs
    rw [card_univ, Fintype.card_fin] at hh hx
    refine ⟨P, hp, hp', round_bound hx ?_ ?_⟩
    · rw [packed_card hp hp']
      exact dvd_mul_left ..
    · omega
  exact le_antisymm (Nat.sInf_le (s := {b | CanLeave t n b}) h)
    (lower ht h₁ (Nat.sInf_mem (s := {b | CanLeave t n b}) ⟨_, h⟩))

/-- Explicit threshold depending only on t, free of Ramsey numbers. -/
theorem erdos_1015_exp {t n : ℕ} (ht : 3 ≤ t)
    (hn : 2 ^ (2 * (t * (t - 1) - 1)) + 2 ^ (2 * t) * (t * (t - 1) - 1) ≤ n) :
    f t n = erdos_1015.answer t n := by
  let c := t * (t - 1) - 1
  have hc : (t - 1) * (t - 2) < c := by
    unfold c
    rw [mul_comm (t - 1) (t - 2), Nat.sub_mul, two_mul]
    have := Nat.mul_le_mul ht (show 2 ≤ t - 1 by omega)
    omega
  have hd : t ∣ c + 1 := by
    unfold c
    rw [Nat.sub_add_cancel (by omega)]
    exact dvd_mul_right ..
  rw [two_mul, two_mul] at hn
  have hD := ramsey_le t t
  have hR := (ramsey_le t (t - 1)).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show t + (t - 1) ≤ t + t by omega))
  have hB := ramsey_le c c
  have h1 := Nat.mul_le_mul_left (2 ^ (t + t)) (show 1 ≤ c by omega)
  rw [Nat.mul_one] at h1
  have h2 := Nat.mul_le_mul_right c hD
  have h3 := Nat.mul_le_mul_right c (Nat.sub_le (classicalRamsey t t)
    (classicalRamsey t (t - 1)))
  change 2 ^ (c + c) + 2 ^ (t + t) * c ≤ n at hn
  exact erdos_1015_blocks ht hc hd (by omega) (by omega)

end Erdos1015

#print axioms Erdos1015.pack_blocks
#print axioms Erdos1015.erdos_1015_blocks
#print axioms Erdos1015.erdos_1015_exp
