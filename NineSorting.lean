module
public import NineNumeric
public import NineThreshold
public import Mathlib.Data.Fin.Tuple.Sort
@[expose] public section
namespace NinePiles
open Finset

def rankLong (p : Equiv.Perm Rank) : Prop := ∃ m : Mask, 4 ≤ m.card ∧ rankChain p m

/-- Stable sorting transports an increasing weak chain to an increasing strict
rank chain, even when piles have ties. -/
theorem sorted_long (x : Rank → ℤ) (u : Mask)
    (hu : Piles.Chain (Piles.up (k := 3) x) u) (h4 : 4 ≤ u.card) :
    rankLong (Tuple.sort x) := by
  let p := Tuple.sort x
  let m := u.map p.symm.toEmbedding
  have hsorted := (Tuple.eq_sort_iff (f := x) (σ := p)).mp rfl
  refine ⟨m,by simpa [m] using h4,Or.inl ?_⟩
  intro i hi j hj hij
  have hup : p i ∈ u := by
    obtain ⟨v,hv,he⟩ := mem_map.mp hi
    change p.symm v = i at he
    simpa [← he] using hv
  have hvp : p j ∈ u := by
    obtain ⟨v,hv,he⟩ := mem_map.mp hj
    change p.symm v = j at he
    simpa [← he] using hv
  have hn : p i ≠ p j := p.injective.ne hij.ne
  rcases hu _ hup _ hvp hn with h | h
  · exact h.1
  · have he : x (p i) = x (p j) := le_antisymm (hsorted.1 hij.le) h.2
    exact hsorted.2 i j hij he

theorem reverse_cap (x : Rank → ℤ) (S : ℤ)
    (cap : Piles.Cap (k := 3) x S) : Piles.Cap (k := 3) (x ∘ Fin.revPerm) S := by
  intro u hu
  let v := u.map Fin.revPerm.toEmbedding
  have he : ∑ i ∈ u, (x ∘ Fin.revPerm) i = ∑ j ∈ v, x j := by simp [v,sum_map]
  rw [he]
  apply cap v
  rcases hu with h | h
  · right
    intro a ha b hb ne
    obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hb
    have hn : i ≠ j := fun e => ne (congrArg Fin.revPerm e)
    rcases h _ hi _ hj hn with h | h
    · exact Or.inr ⟨by simpa using h.1, h.2⟩
    · exact Or.inl ⟨by simpa using h.1, h.2⟩
  · left
    intro a ha b hb ne
    obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hb
    have hn : i ≠ j := fun e => ne (congrArg Fin.revPerm e)
    rcases h _ hi _ hj hn with h | h
    · exact Or.inr ⟨by simpa using h.1, h.2⟩
    · exact Or.inl ⟨by simpa using h.1, h.2⟩

theorem reverse_up (x : Rank → ℤ) (u : Mask)
    (h : Piles.Chain (Piles.down (k := 3) x) u) :
    Piles.Chain (Piles.up (k := 3) (x ∘ Fin.revPerm)) (u.map Fin.revPerm.toEmbedding) := by
  intro a ha b hb ne
  obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hb
  have hn : i ≠ j := fun e => ne (congrArg Fin.revPerm e)
  rcases h _ hi _ hj hn with h | h
  · exact Or.inr ⟨by simpa using h.1,by simpa using h.2⟩
  · exact Or.inl ⟨by simpa using h.1,by simpa using h.2⟩

/-- The sole finite rank-coverage obligation needed for the B≥19 branch. -/
def rankCoverage : Prop :=
  ∀ p : Equiv.Perm Rank, rankLong p →
    ∃ t : Terms, goodRank t ∧ ∀ i : Fin t.length, rankChain p (packetMask t i)

theorem ratio_from_coverage (hcover : rankCoverage) (x : Rank → ℤ)
    (hx : ∀ i, 0 ≤ x i) (S : ℤ) (cap : Piles.Cap (k := 3) x S)
    (u : Mask) (h4 : 4 ≤ u.card)
    (hu : Piles.Chain (Piles.up (k := 3) x) u ∨ Piles.Chain (Piles.down (k := 3) x) u) :
    6 * (∑ i, x i) ≤ 17 * S := by
  have inc (y : Rank → ℤ) (hy : ∀ i, 0 ≤ y i) (hycap : Piles.Cap (k := 3) y S)
      (v : Mask) (hv4 : 4 ≤ v.card) (hv : Piles.Chain (Piles.up (k := 3) y) v) :
      6 * (∑ i, y i) ≤ 17 * S := by
    obtain ⟨t,ht,hchain⟩ := hcover (Tuple.sort y) (sorted_long y v hv hv4)
    exact goodRank_sound t ht (Tuple.sort y) y hy (Tuple.monotone_sort y) S hycap hchain
  rcases hu with h | h
  · exact inc x hx cap u h4 h
  · have hh := inc (x ∘ Fin.revPerm) (fun i => hx (Fin.revPerm i)) (reverse_cap x S cap)
      (u.map Fin.revPerm.toEmbedding) (by simpa using h4) (reverse_up x u h)
    change 6 * (∑ i, x (Fin.revPerm i)) ≤ 17 * S at hh
    rwa [Equiv.sum_comp Fin.revPerm x] at hh

theorem exact19_of_coverage (H : rankCoverage) (B : ℤ) (r : ℕ) (hb : 19 ≤ B) (hr : r < 9) :
    IsLeast (payout (9*B+r)) (predicted (9*B+r)) := by
  refine ⟨attain_prediction B r (by omega) hr,?_⟩
  rintro S ⟨x,hx,hm,hcap⟩
  let s : ℕ := if r = 0 then 0 else if r = 1 then 1 else if r ≤ 4 then 2 else 3
  have hs : s ≤ 3 := by unfold s; split_ifs <;> omega
  have hleast (t : ℕ) (ht : t < s) : t*t < r := by
    have ht' : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases ht' with rfl|rfl|rfl <;> unfold s at ht <;> split_ifs at ht <;> omega
  have he : predicted (9*B+r) = (↑(3:ℕ):ℤ)*B+Piles.tri 3+s := by
    rw [Piles.tri_eq]
    unfold predicted s
    have hdiv : (9*B+(r:ℤ))/9 = B := by omega
    have hmod : (9*B+(r:ℤ))%9 = r := by omega
    rw [hdiv,hmod]
    split_ifs <;> omega
  rw [he]
  by_contra! bad
  have hsmall : ∀ u, Piles.Chain (Piles.up (k := 3) x) u ∨ Piles.Chain (Piles.down (k := 3) x) u → u.card ≤ 3 := by
    intro u hu
    by_contra! hbig
    have hratio := ratio_from_coverage H x hx S hcap u (by omega) hu
    rw [hm] at hratio
    have ht : Piles.tri 3 = 3 := by decide
    rw [ht] at bad
    unfold s at bad
    split_ifs at bad <;> omega
  exact (not_le_of_gt bad) (Piles.grid_bound (k := 3) (by decide) hx (by simpa using hm) hcap hsmall hs hleast)

#print axioms exact19_of_coverage
#print axioms sorted_long
#print axioms ratio_from_coverage
end NinePiles
