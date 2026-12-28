import Shifted
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-! # Large `n`: one replacement inside the Dirichlet configuration

The even speeds `2, 4, …, 2N` with zero phases cover every time within
`δ = 1/(N+1)`: this is Dirichlet's approximation theorem for `ξ = 2t`.
Poliakova (arXiv 2609.23952, Section 3) gives a rule that removes the three
speeds `8, 32, 192`, adds the odd speeds `3, 9` at phase `1/4`, and rephases
`12, 24, 48, 96` to `(1+δ)/2` and `16, 64` to `-δ`. The rule keeps the cover
for every `N ≥ 96`. The cover then uses `N - 1` runners within
`1/(N+1) < 1/N`, which refutes the shifted statement for `n = N - 1 ≥ 95`.

The proof follows hers. For a time `t`, take the smallest `k` with
`|2k t - j| ≤ δ`. If the speed `2k` is untouched it still covers `t`. If it is
touched it is divisible by four, so `j` is odd by minimality, and a rephased or
added runner covers `t`. -/

namespace Runner.Shifted

/-- A cover of every time by speeds from a finite set refutes the statement for
the size of that set. -/
theorem refutes_of_cover (S : Finset ℕ) (α : ℕ → ℝ) (δ : ℝ)
    (hpos : ∀ s ∈ S, 0 < s) (hδ : δ < 1 / (S.card + 1))
    (hcov : ∀ t : ℝ, ∃ s ∈ S, ∃ m : ℤ, |α s + s * t - m| ≤ δ) :
    ¬ ShiftedLonely S.card := by
  intro H
  obtain ⟨t, ht⟩ := H (fun i => (S.equivFin.symm i).1) (fun i => α (S.equivFin.symm i).1)
    (fun i j h => S.equivFin.symm.injective (Subtype.ext h))
    (fun i => hpos _ (S.equivFin.symm i).2)
  obtain ⟨s, hs, m, hm⟩ := hcov t
  have := ht (S.equivFin ⟨s, hs⟩) m
  simp only [Equiv.symm_apply_apply] at this
  linarith

/-- The touched speeds. -/
def touched : Finset ℕ := {8, 16, 32, 64, 12, 24, 48, 96, 192}

/-- The speeds after the replacement. -/
def speeds (N : ℕ) : Finset ℕ :=
  ((Finset.Icc 1 N).image (2 * ·) \ {8, 32, 192}) ∪ {3, 9}

/-- The phases after the replacement, with `δ = 1/(N+1)`. -/
noncomputable def phase (δ : ℝ) (s : ℕ) : ℝ :=
  if s = 12 ∨ s = 24 ∨ s = 48 ∨ s = 96 then (1 + δ) / 2
  else if s = 16 ∨ s = 64 then -δ
  else if s = 3 ∨ s = 9 then 1 / 4
  else 0

theorem mem_speeds {N s : ℕ} (_hN : 96 ≤ N) :
    s ∈ speeds N ↔ (s % 2 = 0 ∧ 2 ≤ s ∧ s ≤ 2 * N ∧ s ≠ 8 ∧ s ≠ 32 ∧ s ≠ 192) ∨ s = 3 ∨ s = 9 := by
  simp only [speeds, Finset.mem_union, Finset.mem_sdiff, Finset.mem_image, Finset.mem_Icc,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (⟨⟨k, ⟨h1, h2⟩, rfl⟩, h⟩ | h | h)
    · left; omega
    · right; left; exact h
    · right; right; exact h
  · rintro (⟨h0, h1, h2, h3, h4, h5⟩ | h | h)
    · left; exact ⟨⟨s / 2, ⟨by omega, by omega⟩, by omega⟩, by omega⟩
    · right; left; exact h
    · right; right; exact h

theorem card_speeds {N : ℕ} (hN : 96 ≤ N) : (speeds N).card = N - 1 := by
  have himg : ((Finset.Icc 1 N).image (2 * ·)).card = N := by
    rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h)]; simp
  have hsub : ({8, 32, 192} : Finset ℕ) ⊆ (Finset.Icc 1 N).image (2 * ·) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_image, Finset.mem_Icc]
    rcases hx with rfl | rfl | rfl
    · exact ⟨4, ⟨by omega, by omega⟩, rfl⟩
    · exact ⟨16, ⟨by omega, by omega⟩, rfl⟩
    · exact ⟨96, ⟨by omega, by omega⟩, rfl⟩
  have hdis : Disjoint ((Finset.Icc 1 N).image (2 * ·) \ {8, 32, 192}) ({3, 9} : Finset ℕ) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_sdiff, Finset.mem_image] at hx
    obtain ⟨⟨k, -, rfl⟩, -⟩ := hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    omega
  rw [speeds, Finset.card_union_of_disjoint hdis, Finset.card_sdiff_of_subset hsub, himg]
  simp
  omega

/-- One runner within `δ`. -/
private theorem near {x δ : ℝ} (m : ℤ) (h : |x - m| ≤ δ) : ∃ m : ℤ, |x - m| ≤ δ := ⟨m, h⟩

/-- The replacement keeps the cover. -/
theorem cover (N : ℕ) (hN : 96 ≤ N) (t : ℝ) :
    ∃ s ∈ speeds N, ∃ m : ℤ, |phase (1 / (N + 1)) s + s * t - m| ≤ 1 / (N + 1) := by
  set δ : ℝ := 1 / (N + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  have hNpos : 0 < N := by omega
  -- Dirichlet: some `k ≤ N` has `2k t` within `δ` of an integer
  have hex : ∃ k : ℕ, 0 < k ∧ k ≤ N ∧ ∃ j : ℤ, |(k : ℝ) * (2 * t) - j| ≤ δ := by
    obtain ⟨j, k, hk0, hkN, h⟩ := Real.exists_int_int_abs_mul_sub_le (2 * t) hNpos
    refine ⟨k.toNat, by omega, by omega, j, ?_⟩
    have : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk0.le
    rw [this]; exact h
  classical
  let k := Nat.find hex
  obtain ⟨hk0, hkN, j, hj⟩ := Nat.find_spec hex
  have hmin : ∀ k' < k, ¬ (0 < k' ∧ k' ≤ N ∧ ∃ j : ℤ, |(k' : ℝ) * (2 * t) - j| ≤ δ) :=
    fun k' hk' => Nat.find_min hex hk'
  set e : ℝ := (k : ℝ) * (2 * t) - j with he
  have hel : -δ ≤ e := (abs_le.mp hj).1
  have heu : e ≤ δ := (abs_le.mp hj).2
  -- an even `j` for an even `k` contradicts minimality
  have odd_of : ∀ k₁ : ℕ, k = 2 * k₁ → j % 2 = 1 := by
    intro k₁ hk₁
    by_contra hj2
    have hk1 : 0 < k₁ := by omega
    apply hmin k₁ (by omega) ⟨hk1, by omega, j / 2, ?_⟩
    have hjj : (j : ℝ) = 2 * ((j / 2 : ℤ) : ℝ) := by
      have : j = 2 * (j / 2) := by omega
      exact_mod_cast this
    have hkk : (k : ℝ) = 2 * k₁ := by exact_mod_cast hk₁
    have : (k₁ : ℝ) * (2 * t) - ((j / 2 : ℤ) : ℝ) = e / 2 := by
      rw [he, hkk, hjj]; ring
    rw [this, abs_div, abs_two]
    have : |e| ≤ δ := hj
    linarith
  by_cases hT : 2 * k ∈ touched
  swap
  · simp only [touched, Finset.mem_insert, Finset.mem_singleton] at hT
    have hq : 2 * k ∈ speeds N := by rw [mem_speeds hN]; omega
    refine ⟨2 * k, hq, j, ?_⟩
    have hph : phase δ (2 * k) = 0 := by
      unfold phase; split_ifs <;> first | rfl | omega
    rw [hph]
    have : (0 : ℝ) + ((2 * k : ℕ) : ℝ) * t - j = e := by rw [he]; push_cast; ring
    rw [this]; exact hj
  · -- `2k` is touched
    have hq := hT
    have mem : ∀ s, s ∈ ({12, 24, 48, 96, 16, 64, 3, 9} : Finset ℕ) → s ∈ speeds N := by
      intro s hs
      rw [mem_speeds hN]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      omega
    simp only [touched, Finset.mem_insert, Finset.mem_singleton] at hq
    -- position of a runner of speed `c * 2k / 2`, written through `j` and `e`
    have pos : ∀ (s : ℕ) (r : ℝ), (s : ℝ) = r * k → (s : ℝ) * t = r * (j + e) / 2 := by
      intro s r hs
      rw [hs, he]; ring
    rcases hq with h | h | h | h | h | h | h | h | h
    · -- `2k = 8`: speeds 12 and 16
      have hj1 := odd_of 2 (by omega)
      have hk : (k : ℝ) = 4 := by exact_mod_cast (by omega : k = 4)
      obtain ⟨i, hi⟩ : ∃ i : ℤ, j = 2 * i + 1 := ⟨j / 2, by omega⟩
      by_cases hz : e ≤ δ / 3
      · refine ⟨12, mem 12 (by simp), 3 * i + 2, ?_⟩
        have hp : phase δ 12 = (1 + δ) / 2 := by simp [phase]
        rw [hp, pos 12 3 (by rw [hk]; norm_num), hi]; push_cast
        rw [abs_le]; constructor <;> nlinarith
      · refine ⟨16, mem 16 (by simp), 2 * j, ?_⟩
        have hp : phase δ 16 = -δ := by simp [phase]
        rw [hp, pos 16 4 (by rw [hk]; norm_num)]; push_cast
        rw [abs_le]; constructor <;> nlinarith
    · -- `2k = 16`: speeds 24 and 16
      have hj1 := odd_of 4 (by omega)
      have hk : (k : ℝ) = 8 := by exact_mod_cast (by omega : k = 8)
      obtain ⟨i, hi⟩ : ∃ i : ℤ, j = 2 * i + 1 := ⟨j / 2, by omega⟩
      by_cases hz : e ≤ δ / 3
      · refine ⟨24, mem 24 (by simp), 3 * i + 2, ?_⟩
        have hp : phase δ 24 = (1 + δ) / 2 := by simp [phase]
        rw [hp, pos 24 3 (by rw [hk]; norm_num), hi]; push_cast
        rw [abs_le]; constructor <;> nlinarith
      · refine ⟨16, mem 16 (by simp), j, ?_⟩
        have hp : phase δ 16 = -δ := by simp [phase]
        rw [hp, pos 16 2 (by rw [hk]; norm_num)]
        rw [abs_le]; constructor <;> nlinarith
    · -- `2k = 32`: speeds 48 and 64
      have hj1 := odd_of 8 (by omega)
      have hk : (k : ℝ) = 16 := by exact_mod_cast (by omega : k = 16)
      obtain ⟨i, hi⟩ : ∃ i : ℤ, j = 2 * i + 1 := ⟨j / 2, by omega⟩
      by_cases hz : e ≤ δ / 3
      · refine ⟨48, mem 48 (by simp), 3 * i + 2, ?_⟩
        have hp : phase δ 48 = (1 + δ) / 2 := by simp [phase]
        rw [hp, pos 48 3 (by rw [hk]; norm_num), hi]; push_cast
        rw [abs_le]; constructor <;> nlinarith
      · refine ⟨64, mem 64 (by simp), 2 * j, ?_⟩
        have hp : phase δ 64 = -δ := by simp [phase]
        rw [hp, pos 64 4 (by rw [hk]; norm_num)]; push_cast
        rw [abs_le]; constructor <;> nlinarith
    · -- `2k = 64`: speeds 96 and 64
      have hj1 := odd_of 16 (by omega)
      have hk : (k : ℝ) = 32 := by exact_mod_cast (by omega : k = 32)
      obtain ⟨i, hi⟩ : ∃ i : ℤ, j = 2 * i + 1 := ⟨j / 2, by omega⟩
      by_cases hz : e ≤ δ / 3
      · refine ⟨96, mem 96 (by simp), 3 * i + 2, ?_⟩
        have hp : phase δ 96 = (1 + δ) / 2 := by simp [phase]
        rw [hp, pos 96 3 (by rw [hk]; norm_num), hi]; push_cast
        rw [abs_le]; constructor <;> nlinarith
      · refine ⟨64, mem 64 (by simp), j, ?_⟩
        have hp : phase δ 64 = -δ := by simp [phase]
        rw [hp, pos 64 2 (by rw [hk]; norm_num)]
        rw [abs_le]; constructor <;> nlinarith
    · -- `2k = 12`: speeds 3 and 9
      have hj1 := odd_of 3 (by omega)
      have hk : (k : ℝ) = 6 := by exact_mod_cast (by omega : k = 6)
      have hp3 : phase δ 3 = 1 / 4 := by simp [phase]
      have hp9 : phase δ 9 = 1 / 4 := by simp [phase]
      rcases (by omega : j % 4 = 3 ∨ j % 4 = 1) with h4 | h4
      · obtain ⟨i, hi⟩ : ∃ i : ℤ, j = 4 * i + 3 := ⟨j / 4, by omega⟩
        refine ⟨3, mem 3 (by simp), i + 1, ?_⟩
        rw [hp3, pos 3 (1 / 2) (by rw [hk]; norm_num), hi]; push_cast
        rw [abs_le]; constructor <;> nlinarith
      · obtain ⟨i, hi⟩ : ∃ i : ℤ, j = 4 * i + 1 := ⟨j / 4, by omega⟩
        refine ⟨9, mem 9 (by simp), 3 * i + 1, ?_⟩
        rw [hp9, pos 9 (3 / 2) (by rw [hk]; norm_num), hi]; push_cast
        rw [abs_le]; constructor <;> nlinarith
    all_goals
      -- `2k ∈ {24, 48, 96, 192}`: the speed `k` at phase `(1+δ)/2`
      have hk2 : ∃ k₁, k = 2 * k₁ := ⟨k / 2, by omega⟩
      obtain ⟨k₁, hk₁⟩ := hk2
      have hj1 := odd_of k₁ hk₁
      obtain ⟨i, hi⟩ : ∃ i : ℤ, j = 2 * i + 1 := ⟨j / 2, by omega⟩
      have hkm : k ∈ ({12, 24, 48, 96} : Finset ℕ) := by simp; omega
      refine ⟨k, mem k (by simp at hkm ⊢; omega), i + 1, ?_⟩
      have hp : phase δ k = (1 + δ) / 2 := by
        simp at hkm; unfold phase; split_ifs; rfl
      rw [hp, pos k 1 (by ring), hi]; push_cast
      rw [abs_le]; constructor <;> nlinarith

/-- The shifted statement fails for every `n ≥ 95`. -/
theorem large (n : ℕ) (hn : 95 ≤ n) : ¬ ShiftedLonely n := by
  have hN : 96 ≤ n + 1 := by omega
  have h := refutes_of_cover (speeds (n + 1)) (phase (1 / ((n + 1 : ℕ) + 1))) (1 / ((n + 1 : ℕ) + 1))
    (by
      intro s hs
      rw [mem_speeds hN] at hs
      omega)
    (by
      rw [card_speeds hN]
      have : ((n + 1 - 1 : ℕ) : ℝ) = n := by simp
      rw [this]
      apply one_div_lt_one_div_of_lt (by positivity)
      push_cast; linarith)
    (fun t => by simpa using cover (n + 1) hN t)
  rwa [card_speeds hN, show n + 1 - 1 = n by omega] at h

end Runner.Shifted
