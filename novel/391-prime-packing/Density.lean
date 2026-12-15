import Dilation

namespace PrimePatterns.Selection
open Finset
open scoped Classical

/-- Average the finite deletion inequality over every translate with
start below m. The right boundary costs only the span of W. -/
theorem slide {H W B : Finset ℕ} {p q : ℕ} (hw : Costs H W p q)
    (hn : ¬ Contains B H) (m : ℕ) :
    m * (p*W.card+1) ≤ q * (W.card * (range (m+W.sup id) \ B).card) := by
  let f := fun i a : ℕ => if i+a ∉ B then 1 else 0
  have low (i : ℕ) (_ : i ∈ range m) : p*W.card+1 ≤ q * ∑ a ∈ W, f i a := by
    let C := W.filter fun a => i+a ∈ B
    have no : ¬ Contains C H := by
      rintro ⟨z,hz⟩
      exact hn ⟨i+z,fun a ha => by rw [Nat.add_assoc]; exact (mem_filter.mp (hz a ha)).2⟩
    have h := hw C (filter_subset _ _) no
    have he : W \ C = W.filter (fun a => i+a ∉ B) := by
      ext a
      simp only [C,mem_sdiff,mem_filter]
      exact ⟨fun h => ⟨h.1,fun he => h.2 ⟨h.1,he⟩⟩,
        fun h => ⟨h.1,fun he => h.2 he.2⟩⟩
    rw [he,card_filter] at h
    exact h
  have high (a : ℕ) (ha : a ∈ W) :
      (∑ i ∈ range m, f i a) ≤ (range (m+W.sup id) \ B).card := by
    unfold f
    rw [← card_filter]
    apply card_le_card_of_injOn (fun i => i+a)
    · intro i hi
      obtain ⟨him,hno⟩ := mem_filter.mp hi
      exact mem_sdiff.mpr ⟨mem_range.mpr (Nat.add_lt_add_of_lt_of_le
        (mem_range.mp him) (le_sup (f := id) ha)),hno⟩
    · exact fun _ _ _ _ he => Nat.add_right_cancel he
  have hl := sum_le_sum low
  rw [sum_const,card_range,Nat.nsmul_eq_mul,← Finset.mul_sum,sum_comm] at hl
  have hh := sum_le_sum high
  rw [sum_const,Nat.nsmul_eq_mul] at hh
  exact hl.trans (Nat.mul_le_mul_left q hh)

/-- A witness of size s gives a uniform margin of at least 1/(2qs)
on all sufficiently long intervals. -/
theorem uniform_margin {H W : Finset ℕ} {p q : ℕ} (hw : Costs H W p q) :
    ∃ K, ∀ n ≥ K, ∀ B : Finset ℕ, ¬ Contains B H →
      n + 2*(p*W.card*n) ≤ 2*(q*(W.card*(range n \ B).card)) := by
  let w := W.sup id
  let c := p*W.card
  refine ⟨2*(c*w+w),?_⟩
  intro n hn B hb
  have h := slide hw hb (n-w)
  change (n-w)*(c+1) ≤ q*(W.card*(range (n-w+w) \ B).card) at h
  rw [Nat.sub_add_cancel (by omega : w ≤ n),Nat.mul_succ,Nat.mul_comm (n-w) c,
    Nat.mul_sub] at h
  change n + 2*(c*n) ≤ _
  omega

theorem interval_iff {H : Finset ℕ} (h0 : 0 ∈ H) {a : ℕ} (ha : a ∈ H)
    (ha0 : 0 < a) {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (e : ℕ → ℕ) (growth : ∀ b, ∃ L, ∀ k ≥ L, b ≤ e k) :
    (∃ d : ℕ, 0 < d ∧ Achievable (dilate d H) p q e) ↔
      ∃ K, ∀ n ≥ K, Costs H (range n) p q := by
  rw [dilation_iff h0 ha ha0 hp hq e growth]
  constructor
  · rintro ⟨W,hw⟩
    obtain ⟨K,hK⟩ := uniform_margin hw
    refine ⟨K+1,?_⟩
    intro n hn B _ hb
    have h := hK n (by omega) B hb
    rw [card_range]
    apply Nat.lt_of_mul_lt_mul_left (a := W.card)
    rw [← Nat.mul_assoc,Nat.mul_comm W.card p,Nat.mul_left_comm W.card q]
    omega
  rintro ⟨K,hK⟩
  exact ⟨range K,hK K le_rfl⟩

end PrimePatterns.Selection
