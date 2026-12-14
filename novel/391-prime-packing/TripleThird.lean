import TripleGeneral
import Spectrum

namespace PrimePatterns.Triples
open Finset PrimePatterns.Selection

theorem shape_card {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : (shape a b).card = 3 := by
  unfold shape
  rw [card_insert_of_notMem (by simp; omega),card_pair (by omega)]

/-- If two offsets coincide modulo three and a third differs, admissibility
reserves one color for the singleton. Alternate on the other two offsets. -/
theorem local_third {H W : Finset ℕ} {u v s p q : ℕ}
    (h0 : 0 ∈ H) (size : H.card = 3) (hu : u ∈ H) (hv : v ∈ H) (hs : s ∈ H)
    (lt : u < v) (same : u%3 = v%3) (diff : u%3 ≠ s%3)
    (ha : Admissible W) (hw : Costs H W p q) : 3*p < q := by
  obtain ⟨r,hr,miss⟩ := ha 3 (by decide)
  let f := fun x => if (x+s+2*u)%3 = r then 2 else x/(v-u)%2
  rw [← size]
  apply local_rainbow_bound (f := f) h0 _ hw
  intro z hz c hc
  rw [size] at hc
  have h1 := miss _ (hz u hu)
  have h2 := miss _ (hz s hs)
  have e1 : (z+u+s+2*u)%3 ≠ r := by omega
  have e2 : (z+v+s+2*u)%3 ≠ r := by omega
  have hA : (z+u)%3 ≠ (z+s)%3 := by omega
  have hB : (z+s+s+2*u)%3 ≠ (z+s)%3 := by omega
  have hC : (z+s+s+2*u)%3 ≠ (z+u)%3 := by omega
  have e3 : (z+s+s+2*u)%3 = r := by omega
  by_cases he : c = 2
  · exact ⟨s,hs,by unfold f; rw [ite_eq_left e3,he]⟩
  by_cases eq : (z+u)/(v-u)%2 = c
  · exact ⟨u,hu,by unfold f; rw [ite_eq_right e1,eq]⟩
  refine ⟨v,hv,?_⟩
  unfold f
  rw [ite_eq_right e2,show z+v = z+u+(v-u) by omega,
    Nat.add_div_right _ (show 0 < v-u by omega)]
  omega

theorem third_iff {a b p q : ℕ} (ha : 0 < a) (hb : 0 < b)
    (res : a%3 ≠ 0 ∨ b%3 ≠ 0) (hp : 0 < p) (hq : 0 < q)
    (e : ℕ → ℕ) (growth : ∀ b, ∃ L, ∀ k ≥ L, b ≤ e k) :
    Achievable (shape a b) p q e ↔ Admissible (shape a b) ∧ 3*p < q := by
  have h0 : 0 ∈ shape a b := by simp [shape]
  have h1 : a ∈ shape a b := by simp [shape]
  have h2 : a+b ∈ shape a b := by simp [shape]
  have size := shape_card ha hb
  rw [finite_iff h0 h1 ha hp hq e growth]
  constructor
  · rintro ⟨W,adm,cost⟩
    have hit : Contains W (shape a b) := by
      by_contra hno
      have := cost W (Subset.refl _) hno
      simp at this
    obtain ⟨z,hz⟩ := hit
    have ok : Admissible (shape a b) := by
      intro l hl
      obtain ⟨r,hr,miss⟩ := adm l hl
      refine ⟨(r+l-z%l)%l,Nat.mod_lt _ hl.pos,?_⟩
      intro x hx he
      apply miss _ (hz x hx)
      have := Nat.mod_lt z hl.pos
      rw [← Nat.add_mod_mod,he,Nat.add_mod_mod,← Nat.mod_add_mod,
        show z%l+(r+l-z%l) = r+l by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hr]
    refine ⟨ok,?_⟩
    obtain ⟨r,hr,miss⟩ := ok 3 (by decide)
    have := miss _ h0
    have := miss _ h1
    have := miss _ h2
    have cases : a%3 = 0 ∨ b%3 = 0 ∨ (a+b)%3 = 0 := by omega
    rcases cases with h|h|h
    · exact local_third h0 size h0 h1 h2 ha (by omega) (by omega) adm cost
    · exact local_third h0 size h1 h2 h0 (by omega) (by omega) (by omega) adm cost
    · exact local_third h0 size h0 h2 h1 (by omega) (by omega) (by omega) adm cost
  rintro ⟨ok,lt⟩
  refine ⟨_,ok,?_⟩
  intro B _ hn
  have hn' : ¬ shape a b ⊆ B := fun hs => hn ⟨0,fun x hx => by simpa using hs hx⟩
  have hl : 1 ≤ (shape a b \ B).card := card_pos.mpr (sdiff_nonempty.mpr hn')
  rw [size,Nat.mul_comm p]
  exact lt_of_lt_of_le lt (Nat.le_mul_of_pos_right _ hl)

end PrimePatterns.Triples
