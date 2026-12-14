import Universal

namespace PrimePatterns.Selection
open Finset
open scoped Classical

def motif : Finset ℕ := {0,4,6,12}

theorem motif_ok : Admissible motif := by
  intro p hp
  by_cases h : 4 < p
  · exact large_prime (by rw [show motif.card = 4 by decide]; exact h)
  have := hp.two_le
  have hn : p ≠ 4 := by intro he; subst p; exact (by decide : ¬ Nat.Prime 4) hp
  have : p = 2 ∨ p = 3 := by omega
  rcases this with rfl | rfl
  · exact ⟨1,by decide,by simp [motif]⟩
  · exact ⟨2,by decide,by simp [motif]⟩

theorem isolated {A : Finset ℕ} (ha : Admissible A) {z : ℕ}
    (hz : ∀ a ∈ motif, z+a ∈ A) :
    z+2 ∉ A ∧ ∀ y ∈ A, y+2 ≠ z := by
  have h0 : z ∈ A := by simpa using hz 0 (by simp [motif])
  have h4 := hz 4 (by simp [motif])
  constructor
  · intro h
    obtain ⟨r,hr,hm⟩ := ha 3 (by decide)
    have := hm _ h0
    have := hm _ h4
    have := hm _ h
    omega
  · intro y hy he
    obtain ⟨r,hr,hm⟩ := ha 5 (by decide)
    have := hm _ h0
    have := hm _ h4
    have := hm _ (hz 6 (by simp [motif]))
    have := hm _ (hz 12 (by simp [motif]))
    have := hm _ hy
    omega

def starts (A : Finset ℕ) := A.filter fun a => a+2 ∈ A
def ends (A : Finset ℕ) := (starts A).image (· + 2)
def lonely (A : Finset ℕ) := A \ (starts A ∪ ends A)

theorem count_pairs {A : Finset ℕ} (ha : Admissible A) :
    2 * (starts A).card + (lonely A).card = A.card := by
  have hd : Disjoint (starts A) (ends A) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,ham,rfl⟩ := mem_image.mp hy
    obtain ⟨r,hr,hm⟩ := ha 3 (by decide)
    have := hm _ (mem_filter.mp ham).1
    have := hm _ (mem_filter.mp hx).1
    have := hm _ (mem_filter.mp hx).2
    omega
  have hs : starts A ∪ ends A ⊆ A := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · exact (mem_filter.mp h).1
    obtain ⟨a,ham,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp ham).2
  have he : (ends A).card = (starts A).card :=
    card_image_of_injective _ (fun _ _ => Nat.add_right_cancel)
  have hl := card_le_card hs
  unfold lonely
  rw [card_sdiff_of_subset hs,card_union_of_disjoint hd,he]
  rw [card_union_of_disjoint hd,he] at hl
  omega

theorem breaks_motif {A : Finset ℕ} (ha : Admissible A) (z : ℕ) :
    ∃ a ∈ motif, z+a ∉ A ∨ z+a ∈ lonely A := by
  by_contra! h
  have hz := isolated ha (z := z) (fun a hm => (h a hm).1)
  have hn : z ∈ A ∧ z ∉ lonely A := by simpa using h 0 (by simp [motif])
  apply hn.2
  refine mem_sdiff.mpr ⟨hn.1,?_⟩
  intro hh
  rcases mem_union.mp hh with h1 | h2
  · exact hz.1 (mem_filter.mp h1).2
  obtain ⟨a,ham,he⟩ := mem_image.mp h2
  exact hz.2 a (mem_filter.mp ham).1 he

theorem pair_ceiling {e : ℕ → ℕ} {U : ℕ → Finset ℕ} {c : ℕ}
    (hf : ∃ K, ∀ k ≥ K, Fits e k (U k)) (hg : Guard c U) :
    ∃ K, ∀ k ≥ K, 2*(starts (U k)).card < k ∧
      k ≤ c*8^13*(k-2*(starts (U k)).card) := by
  obtain ⟨L,hL⟩ := hf
  obtain ⟨M,hM⟩ := hg 13 0
  refine ⟨L+M+1,?_⟩
  intro k hk
  obtain ⟨hc,ha,_⟩ := hL k (by omega)
  have h := hM k (by omega) motif (by decide) motif_ok
    (fun a => a ∉ U k ∨ a ∈ lonely (U k)) (fun z _ => breaks_motif ha z)
  have ht : toll (U k) (fun a => a ∉ U k ∨ a ∈ lonely (U k)) = (lonely (U k)).card := by
    have aux (bad : ℕ → Prop) (he : ∀ a, a ∈ U k ∧ bad a ↔ a ∈ lonely (U k)) :
        toll (U k) bad = (lonely (U k)).card := by
      unfold toll
      exact congrArg Finset.card (Finset.ext fun a => mem_filter.trans (he a))
    apply aux
    intro a
    exact ⟨fun h => h.2.resolve_left (not_not.mpr h.1),fun h => ⟨(mem_sdiff.mp h).1,Or.inr h⟩⟩
  rw [ht] at h
  have hcnt := count_pairs ha
  have hp : 0 < (lonely (U k)).card := by
    by_contra! hzero
    rw [Nat.eq_zero_of_le_zero hzero,Nat.mul_zero] at h
    omega
  rw [show k - 2*(starts (U k)).card = (lonely (U k)).card by omega]
  exact ⟨by omega,h⟩

end PrimePatterns.Selection
