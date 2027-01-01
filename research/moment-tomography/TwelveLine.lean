import TwelveBase

namespace MomentTomography

private def pack12 (a b c d e f g h i j k l : Bool) (n : Fin 12) : Bool :=
  match n.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | 5 => f
  | 6 => g
  | 7 => h
  | 8 => i
  | 9 => j
  | 10 => k
  | _ => l

set_option maxHeartbeats 5000000 in
private theorem table12 : ∀ a b c d e f g h i j k l : Bool,
    bit a + bit b + bit c + bit d + bit e + bit f + bit g + bit h +
      bit i + bit j + bit k + bit l = 6 →
    bit b + bit c * 2 + bit d * 3 + bit e * 4 + bit f * 5 + bit g * 6 + bit h * 7 +
      bit i * 8 + bit j * 9 + bit k * 10 + bit l * 11 = 30 →
    bit b + bit c * 4 + bit d * 9 + bit e * 16 + bit f * 25 + bit g * 36 + bit h * 49 +
      bit i * 64 + bit j * 81 + bit k * 100 + bit l * 121 = 220 →
    (∀ n, pack12 a b c d e f g h i j k l n = hard12.base n) ∨
    ∃ p, ∀ n, pack12 a b c d e f g h i j k l n = hard12.alt p n := by
  decide +kernel

/-- Only five binary words have the three moments of the alternating line. -/
theorem classify_base12 (v : Fin 12 → Bool)
    (h : ZeroMoments (fun i => bit (hard12.base i) - bit (v i))) :
    v = hard12.base ∨ ∃ p, v = hard12.alt p := by
  rcases h with ⟨h0, h1, h2⟩
  rw [moment_sub] at h0 h1 h2
  have b0 : moment (fun i => bit (hard12.base i)) 0 = 6 := by decide +kernel
  have b1 : moment (fun i => bit (hard12.base i)) 1 = 30 := by decide +kernel
  have b2 : moment (fun i => bit (hard12.base i)) 2 = 220 := by decide +kernel
  rw [b0] at h0
  rw [b1] at h1
  rw [b2] at h2
  norm_num [moment, Fin.sum_univ_succ] at h0 h1 h2
  have ht := table12 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)
    (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) (by omega) (by omega) (by omega)
  have hv : pack12 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)
      (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) = v := by
    funext i
    fin_cases i <;> rfl
  rw [hv] at ht
  rcases ht with h | ⟨p, h⟩
  · exact Or.inl (funext h)
  · exact Or.inr ⟨p, funext h⟩

#print axioms classify_base12

end MomentTomography
