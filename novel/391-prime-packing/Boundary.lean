import Model
import SinglePrime

/-! Uniform obstruction on the same sequence that gives recurrent windows. -/
namespace PrimePatterns.Selection
open Finset Intervals
open Window (pi)

/-- The full interval alone excludes a thinning at these rates. -/
theorem no_thinning {H : Finset ℕ} {w a b : ℕ}
    (hw : 2 ≤ w) (hi : ∀ t ∈ H, 1 ≤ t ∧ t ≤ w)
    (gap : a*H.card < b*(H.card - pi w)) : ¬ Feasible cap a b H := by
  rintro ⟨B,hs,hg,hl⟩
  have he : part B 1 (w+1) = B := by
    ext t
    constructor
    · exact fun h => (mem_filter.mp h).1
    intro h
    have := hi _ (hs h)
    exact mem_filter.mpr ⟨h,by omega⟩
  have le := hg 1 (w+1)
  rw [he, Nat.add_sub_cancel, cap_eq hw] at le
  exact gap.not_ge ((Nat.mul_le_mul_left b (Nat.sub_le_sub_left le _)).trans hl)

/-- If a single test sequence forces recurrent hits, any impossible
thinning of the seed is eventually impossible even on the test sets. -/
theorem uniform_loss {H : Finset ℕ} {U : ℕ → Finset ℕ} {e c : ℕ → ℕ}
    (hc : Monotone c) (inf : ∀ k, ∃ w, k ≤ c w)
    (hu : ∃ K, ∀ k ≥ K, Fits e k (U k))
    (pull : ∀ P a b, AlongRate U P a b → CubeHits P a b H)
    (a b : ℕ) (gap : ¬ Feasible c a b H) :
    ∃ K, ∀ k ≥ K, ¬ Feasible c a b (U k) := by
  obtain ⟨P,_,hp,hc'⟩ := complete_target hc inf
  obtain ⟨K,hK⟩ := hu
  by_contra! h
  apply gap
  apply CubeHits.feasible _ hp
  apply pull P a b
  intro d L
  obtain ⟨k,hk,hf⟩ := h (max K L)
  obtain ⟨hcard,ha,_⟩ := hK k ((le_max_left _ _).trans hk)
  obtain ⟨z,_,hz⟩ := hc'.realize ha hf 0
  rw [Good,hcard] at hz
  exact ⟨k,(le_max_right _ _).trans hk,z,
    (Nat.mul_le_mul_left d hz).trans (Nat.le_add_right _ _)⟩

theorem both_directions {H : Finset ℕ} {w : ℕ} (hw : 2 ≤ w)
    (ha : Admissible H) (hn : 0 < H.card) (hi : ∀ t ∈ H, 1 ≤ t ∧ t ≤ w)
    (e : ℕ → ℕ) (growth : ∀ b, ∃ L, ∀ k ≥ L, b ≤ e k) :
    ∃ U : ℕ → Finset ℕ, (∃ K, ∀ k ≥ K, Fits e k (U k)) ∧
      (∀ P a b, AlongRate U P a b → CubeHits P a b H) ∧
      (∀ a b r : ℕ, a*H.card + b*(pi w+r) < b*(H.card+1) →
        PrimeRate U a b → ExcessAt w r) ∧
      (∀ a b : ℕ, a*H.card < b*(H.card - pi w) →
        ∃ K, ∀ k ≥ K, ∀ B ⊆ U k, Legal cap B → a*k < b*(k-B.card)) := by
  obtain ⟨U,hu,pull⟩ := single_rate (H := H) ⟨ha,fun t h => (hi t h).1⟩ hn e growth
  refine ⟨U,hu,pull,fun a b r gap h =>
    (pull Nat.Prime a b ((prime_rate_iff U a b).mp h)).excess hi gap,?_⟩
  intro a b gap
  obtain ⟨L,hL⟩ := uniform_loss cap_mono cap_unbounded hu pull a b (no_thinning hw hi gap)
  obtain ⟨K,hK⟩ := hu
  refine ⟨max K L,?_⟩
  intro k hk B hs hg
  apply Nat.lt_of_not_ge
  intro h
  apply hL k ((le_max_right _ _).trans hk)
  refine ⟨B,hs,hg,?_⟩
  rwa [(hK k ((le_max_left _ _).trans hk)).1]

/-- Below the critical fraction every legal thinning eventually costs more.
At the same rate, approximate prime hits would force recurring violations. -/
theorem finite_rates {H : Finset ℕ} (ha : Admissible H)
    (hi : ∀ t ∈ H, 1 ≤ t ∧ t ≤ 3998105) (hc : H.card = 290694)
    (hp : pi 3998105 ≤ 283017) (e : ℕ → ℕ) (growth : ∀ b, ∃ L, ∀ k ≥ L, b ≤ e k) :
    ∃ U : ℕ → Finset ℕ, (∃ K, ∀ k ≥ K, Fits e k (U k)) ∧
      (PrimeRate U 1 38 → RecurrentExcess) ∧
      (PrimeRate U 1 39 → ExcessAt 3998105 224) ∧
      ∀ a b : ℕ, a*290694 < b*7677 →
        (PrimeRate U a b → ExcessAt 3998105 1) ∧
        ∃ K, ∀ k ≥ K, ∀ B ⊆ U k, Legal cap B → a*k < b*(k-B.card) := by
  have hn : 0 < H.card := by omega
  obtain ⟨U,hu,_,hit,loss⟩ := both_directions (w := 3998105) (by decide) ha hn hi e growth
  have num (n m : ℕ) (he : n = 290694) (hm : m ≤ 283017) :
      1*n + 38*(m+28) < 38*(n+1) ∧ 1*n + 39*(m+224) < 39*(n+1) := by omega
  obtain ⟨p38,p39⟩ := num _ _ hc hp
  refine ⟨U,hu,hit 1 38 28 p38,hit 1 39 224 p39,?_⟩
  intro a b gap
  refine ⟨hit a b 1 ?_,loss a b ?_⟩
  · rw [hc]
    calc
      _ < b*7677 + b*(pi 3998105+1) := Nat.add_lt_add_right gap _
      _ = b*(7677+(pi 3998105+1)) := (Nat.mul_add _ _ _).symm
      _ ≤ b*(290694+1) := Nat.mul_le_mul_left _ (by omega)
  · rw [hc]
    exact lt_of_lt_of_le gap (Nat.mul_le_mul_left _ (by omega))

end PrimePatterns.Selection
