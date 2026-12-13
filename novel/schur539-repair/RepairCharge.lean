import Mathlib

namespace SchurRepair

/-- Disjoint finite obligations, each hit by a repair, consume distinct repairs. -/
theorem disjoint_hit_card {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (I : Finset ι) (S : ι → Finset α) (D : Finset α)
    (hdis : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (S i) (S j))
    (hhit : ∀ i ∈ I, ∃ x, x ∈ S i ∧ x ∈ D) :
    I.card ≤ D.card := by
  classical
  let f : I → α := fun i => Classical.choose (hhit i.1 i.2)
  have hf (i : I) : f i ∈ S i.1 ∧ f i ∈ D :=
    Classical.choose_spec (hhit i.1 i.2)
  let g : I → D := fun i => ⟨f i, (hf i).2⟩
  apply Finset.card_le_card_of_injective (f := g)
  intro i j hij
  apply Subtype.ext
  by_contra hn
  have heq : f i = f j := congrArg Subtype.val hij
  have hj : f i ∈ S j.1 := by
    rw [heq]
    exact (hf j).1
  exact Finset.disjoint_left.mp (hdis i.1 i.2 j.1 j.2 hn) (hf i).1 hj

/-- If obligations lie in distinct old color classes, their repair bills add. -/
theorem two_color_charge {ι κ α χ : Type*}
    [DecidableEq ι] [DecidableEq κ] [DecidableEq α] [DecidableEq χ]
    (I : Finset ι) (J : Finset κ) (S : ι → Finset α) (T : κ → Finset α)
    (D : Finset α) (old : α → χ) (j k : χ) (hjk : j ≠ k)
    (hSdis : ∀ i ∈ I, ∀ i' ∈ I, i ≠ i' → Disjoint (S i) (S i'))
    (hTdis : ∀ i ∈ J, ∀ i' ∈ J, i ≠ i' → Disjoint (T i) (T i'))
    (hScolor : ∀ i ∈ I, ∀ x ∈ S i, old x = j)
    (hTcolor : ∀ i ∈ J, ∀ x ∈ T i, old x = k)
    (hShit : ∀ i ∈ I, ∃ x, x ∈ S i ∧ x ∈ D)
    (hThit : ∀ i ∈ J, ∃ x, x ∈ T i ∧ x ∈ D) :
    I.card + J.card ≤ D.card := by
  classical
  let Dj := D.filter fun x => old x = j
  let Dk := D.filter fun x => old x = k
  have hSj : I.card ≤ Dj.card := by
    apply disjoint_hit_card I S Dj hSdis
    intro i hi
    obtain ⟨x, hx, hd⟩ := hShit i hi
    exact ⟨x, hx, Finset.mem_filter.mpr ⟨hd, hScolor i hi x hx⟩⟩
  have hTk : J.card ≤ Dk.card := by
    apply disjoint_hit_card J T Dk hTdis
    intro i hi
    obtain ⟨x, hx, hd⟩ := hThit i hi
    exact ⟨x, hx, Finset.mem_filter.mpr ⟨hd, hTcolor i hi x hx⟩⟩
  have hdis : Disjoint Dj Dk := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact hjk ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)
  have hsub : Dj ∪ Dk ⊆ D := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact (Finset.mem_filter.mp hx).1
    · exact (Finset.mem_filter.mp hx).1
  calc
    I.card + J.card ≤ Dj.card + Dk.card := Nat.add_le_add hSj hTk
    _ = (Dj ∪ Dk).card := (Finset.card_union_of_disjoint hdis).symm
    _ ≤ D.card := Finset.card_le_card hsub

def Valid (n : ℕ) (d : ℕ → Fin 6) : Prop :=
  ∀ x y : ℕ, 1 ≤ x → 1 ≤ y → x + y ≤ n →
    ¬ (d x = d y ∧ d y = d (x + y))

/-- A complementary pair of the newly appended color must be hit. -/
theorem complement_hit {n x y : ℕ} {c d : ℕ → Fin 6} {j : Fin 6}
    (h : Valid n d) (hx : 1 ≤ x) (hy : 1 ≤ y) (hs : x + y = n)
    (hcx : c x = j) (hcy : c y = j) (hdn : d n = j) :
    d x ≠ c x ∨ d y ≠ c y := by
  by_cases hx' : d x = c x
  · right
    intro hy'
    have hdx := hx'.trans hcx
    have hdy := hy'.trans hcy
    apply h x y hx hy (by omega)
    refine ⟨hdx.trans hdy.symm, ?_⟩
    rw [hs]
    exact hdy.trans hdn.symm
  · exact Or.inl hx'

/-- A changed endpoint with a new color forces a hit in every old blocking pair.
The singleton case covers a doubled summand at the changed endpoint. -/
theorem recolor_hit {n x a b : ℕ} {c d : ℕ → Fin 6} {k : Fin 6}
    (h : Valid n d) (hx : 1 ≤ x) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hxn : x ≤ n) (han : a ≤ n) (hbn : b ≤ n)
    (hdx : d x = k) (hca : c a = k) (hcb : c b = k)
    (he : a + b = x ∨ a + x = b ∨ (a = b ∧ x + x = a)) :
    d a ≠ c a ∨ d b ≠ c b := by
  by_cases ha' : d a = c a
  · right
    intro hb'
    have hda := ha'.trans hca
    have hdb := hb'.trans hcb
    rcases he with he | he | ⟨_, he⟩
    · apply h a b ha hb (by omega)
      refine ⟨hda.trans hdb.symm, ?_⟩
      rw [he]
      exact hdb.trans hdx.symm
    · apply h a x ha hx (by omega)
      refine ⟨hda.trans hdx.symm, ?_⟩
      rw [he]
      exact hdx.trans hdb.symm
    · apply h x x hx hx (by omega)
      refine ⟨rfl, ?_⟩
      rw [he]
      exact hdx.trans hda.symm
  · exact Or.inl ha'

end SchurRepair

#print axioms SchurRepair.disjoint_hit_card
#print axioms SchurRepair.two_color_charge
#print axioms SchurRepair.complement_hit
#print axioms SchurRepair.recolor_hit
