import Transfer

namespace PrimePatterns.Selection
open Finset
open scoped Classical

/-- A coloring whose every translate of H sees every color. -/
def Rainbow (H : Finset ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ z : ℕ, ∀ c < H.card, ∃ a ∈ H, f (z+a) = c

theorem local_rainbow_bound {H W : Finset ℕ} {p q : ℕ} {f : ℕ → ℕ}
    (h0 : 0 ∈ H) (hf : ∀ z : ℕ, (∀ a ∈ H, z+a ∈ W) →
      ∀ c < H.card, ∃ a ∈ H, f (z+a) = c)
    (hW : ∀ B ⊆ W, ¬ Contains B H → p*W.card < q*(W \ B).card) :
    H.card*p < q := by
  let C := range H.card
  let F := fun c => W.filter fun a => f a = c
  have per (c) (hc : c ∈ C) : p*W.card < q*(F c).card := by
    have hn : ¬ Contains (W \ F c) H := by
      rintro ⟨z,hz⟩
      obtain ⟨a,ha,he⟩ := hf z (fun a ham => (mem_sdiff.mp (hz a ham)).1) c (mem_range.mp hc)
      obtain ⟨ham,hno⟩ := mem_sdiff.mp (hz a ha)
      exact hno (mem_filter.mpr ⟨ham,he⟩)
    have h := hW _ sdiff_subset hn
    rwa [Finset.sdiff_sdiff_eq_self (show F c ⊆ W from filter_subset _ _)] at h
  have cnt : (∑ c ∈ C, (F c).card) ≤ W.card := by
    simp only [F,card_filter]
    rw [sum_comm]
    calc
      _ ≤ ∑ _a ∈ W, (1 : ℕ) := by
        apply sum_le_sum
        intro a _
        simp
        split <;> omega
      _ = _ := by simp
  have cn : C.Nonempty := ⟨0,mem_range.mpr (card_pos.mpr ⟨0,h0⟩)⟩
  have h := sum_lt_sum_of_nonempty cn per
  rw [sum_const,Nat.nsmul_eq_mul,show C.card = H.card from card_range _,← Nat.mul_assoc,
    ← Finset.mul_sum] at h
  exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h (Nat.mul_le_mul_left q cnt))

theorem rainbow_bound {H : Finset ℕ} {p q : ℕ} {f : ℕ → ℕ}
    (h0 : 0 ∈ H) (hf : Rainbow H f) (hw : Witness H p q) :
    H.card*p < q := by
  obtain ⟨_,_,hW⟩ := hw
  exact local_rainbow_bound (f := f) h0 (fun z _ => hf z) hW

theorem rainbow_iff {H : Finset ℕ} {f : ℕ → ℕ} (ha : Admissible H)
    (h0 : 0 ∈ H) {d : ℕ} (hd : d ∈ H) (hdp : 0 < d) (hf : Rainbow H f)
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (e : ℕ → ℕ) (growth : ∀ b, ∃ L, ∀ k ≥ L, b ≤ e k) :
    Achievable H p q e ↔ H.card*p < q := by
  rw [finite_iff h0 hd hdp hp hq e growth]
  refine ⟨rainbow_bound h0 hf,?_⟩
  intro h
  refine ⟨H,ha,?_⟩
  intro B _ hn
  have hn' : ¬ H ⊆ B := fun hs => hn ⟨0,fun a ham => by simpa using hs ham⟩
  have hl : 1 ≤ (H \ B).card := card_pos.mpr (sdiff_nonempty.mpr hn')
  rw [Nat.mul_comm p]
  exact lt_of_lt_of_le h (Nat.le_mul_of_pos_right _ hl)

theorem gap_iff {d : ℕ} (hd : 0 < d) (he : 2 ∣ d)
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (e : ℕ → ℕ) (growth : ∀ b, ∃ L, ∀ k ≥ L, b ≤ e k) :
    Achievable {0,d} p q e ↔ 2*p < q := by
  have hc : ({0,d} : Finset ℕ).card = 2 := card_pair hd.ne
  have hf : Rainbow {0,d} (fun a => a / d % 2) := by
    intro z c hc'
    rw [hc] at hc'
    by_cases h : z/d%2 = c
    · exact ⟨0,by simp,by simpa using h⟩
    refine ⟨d,by simp,?_⟩
    change (z+d)/d%2 = c
    rw [Nat.add_div_right _ hd]
    omega
  rw [rainbow_iff (pair_admissible he) (by simp) (show d ∈ ({0,d} : Finset ℕ) by simp)
    hd hf hp hq e growth,hc]

theorem gap_prime {d : ℕ} (hd : 0 < d) (he : 2 ∣ d)
    {p q : ℕ} (hp : 0 < p) (hlt : 2*p < q)
    (e : ℕ → ℕ) (growth : ∀ b, ∃ L, ∀ k ≥ L, b ≤ e k) :
    ∃ U : TestSeq, (∃ K, ∀ k ≥ K, Fits e k (U k)) ∧ TestsAll U ∧
      ((∀ L, ∃ k ≥ L, ∃ x, q * (misses (U k) x).card < p*k) → PrimePairs d) := by
  obtain ⟨U,hf,hu,ht⟩ := (gap_iff hd he hp (by omega : 0 < q) e growth).mpr hlt
  refine ⟨U,hf,hu,?_⟩
  intro h N
  have eq (k x : ℕ) : toll (U k) (fun a => ¬ Nat.Prime (x+a)) = (misses (U k) x).card := by
    unfold toll misses
    exact congrArg Finset.card (Finset.ext fun a => by simp)
  obtain ⟨z,hz,hit⟩ := ht Nat.Prime (by simpa only [Near,eq] using h) N
  exact ⟨z,hz,by simpa using hit 0 (by simp),hit d (by simp)⟩

end PrimePatterns.Selection
