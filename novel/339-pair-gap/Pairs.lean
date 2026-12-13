module

public import Frame

@[expose] public section

namespace MatchingGap.Pairs
open Finset
open scoped Classical
attribute [local instance] MatchingGap.Frame.perms

variable {X : Type} [DecidableEq X]

/-- Ordered pairs of disjoint selected r-sets. -/
noncomputable def ordered (P : Finset X → Prop) (V : Finset X) (r : ℕ) :=
  ∑ a ∈ V.powersetCard r, ∑ b ∈ (V \ a).powersetCard r, flag (P a ∧ P b)

theorem mapped {Y : Type} [DecidableEq Y] (P : Finset Y → Prop) (f : X ↪ Y) (V : Finset X) (r : ℕ) :
    ordered P (V.map f) r = ordered (fun e => P (e.map f)) V r := by
  unfold ordered
  rw [powersetCard_map,sum_map]
  apply sum_congr rfl
  intro a _
  change (∑ b ∈ (V.map f \ a.map f).powersetCard r, flag (P (a.map f) ∧ P b)) = _
  rw [← map_sdiff,powersetCard_map,sum_map]
  rfl

variable [Fintype X]

private theorem transport {a b c d : Finset X} (ab : Disjoint a b) (cd : Disjoint c d)
    (ac : a.card = c.card) (bd : b.card = d.card) :
    ∃ σ : Equiv.Perm X, a.map σ.toEmbedding = c ∧ b.map σ.toEmbedding = d := by
  let u := (a : Set X) ∪ (b : Set X)
  let v := (c : Set X) ∪ (d : Set X)
  have hu := disjoint_coe.mpr ab
  have hv := disjoint_coe.mpr cd
  let f : (a : Set X) ≃ (c : Set X) := equivOfCardEq ac
  let g : (b : Set X) ≃ (d : Set X) := equivOfCardEq bd
  let e : u ≃ v := (Equiv.Set.union hu).trans ((Equiv.sumCongr f g).trans (Equiv.Set.union hv).symm)
  let z : ↥uᶜ ≃ ↥vᶜ := Fintype.equivOfCardEq (by
    rw [Fintype.card_compl_set, Fintype.card_compl_set, Fintype.card_congr e])
  let σ := (Equiv.Set.sumCompl u).symm.trans ((Equiv.sumCongr e z).trans (Equiv.Set.sumCompl v))
  refine ⟨σ,eq_of_subset_of_card_le ?_ (by rw [card_map,ac]),
    eq_of_subset_of_card_le ?_ (by rw [card_map,bd])⟩
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
    change σ i ∈ c
    have iu : i ∈ u := Or.inl hi
    have step : (Equiv.Set.union hu) ⟨i,iu⟩ = Sum.inl ⟨i,hi⟩ :=
      Equiv.Set.union_apply_left hu hi
    unfold σ
    rw [Equiv.trans_apply,Equiv.Set.sumCompl_symm_apply_of_mem iu]
    change (e ⟨i,iu⟩).val ∈ c
    unfold e
    rw [Equiv.trans_apply,step]
    exact (f ⟨i,hi⟩).property
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
    change σ i ∈ d
    have iu : i ∈ u := Or.inr hi
    have step : (Equiv.Set.union hu) ⟨i,iu⟩ = Sum.inr ⟨i,hi⟩ :=
      Equiv.Set.union_apply_right hu hi
    unfold σ
    rw [Equiv.trans_apply,Equiv.Set.sumCompl_symm_apply_of_mem iu]
    change (e ⟨i,iu⟩).val ∈ d
    unfold e
    rw [Equiv.trans_apply,step]
    exact (g ⟨i,hi⟩).property

noncomputable def mass (P : Finset X → Prop) (a b : Finset X) :=
  ∑ σ : Equiv.Perm X, flag (P (a.map σ.toEmbedding) ∧ P (b.map σ.toEmbedding))

theorem uniform (P : Finset X → Prop) {a b : Finset X} {r : ℕ}
    (ab : Disjoint a b) (ha : a.card = r) (hb : b.card = r) :
    (Fintype.card X).choose r * ((Fintype.card X - r).choose r * mass P a b) =
      Fintype.card (Equiv.Perm X) * ordered P univ r := by
  let U := (univ : Finset X).powersetCard r
  have eq {c d : Finset X} (hc : c ∈ U) (hd : d ∈ (univ \ c).powersetCard r) :
      mass P a b = mass P c d := by
    obtain ⟨σ,rfl,rfl⟩ := transport ab (subset_sdiff.mp (mem_powersetCard.mp hd).1).2.symm
      (ha.trans (mem_powersetCard.mp hc).2.symm) (hb.trans (mem_powersetCard.mp hd).2.symm)
    symm
    unfold mass
    simp_rw [map_map]
    exact (Equiv.equivCongr σ.symm (Equiv.refl X)).sum_comp
      (fun τ : Equiv.Perm X => flag (P (a.map τ.toEmbedding) ∧ P (b.map τ.toEmbedding)))
  calc
    _ = ∑ _ ∈ U, (Fintype.card X - r).choose r * mass P a b := by simp [U]
    _ = ∑ c ∈ U, ∑ d ∈ (univ \ c).powersetCard r, mass P c d := by
      apply sum_congr rfl
      intro c hc
      have z := (mem_powersetCard.mp hc).2
      rw [sum_congr rfl (fun d hd => (eq hc hd).symm)]
      simp [card_sdiff_of_subset (subset_univ c),z]
    _ = _ := by
      unfold mass
      simp_rw [sum_comm (s := ((univ : Finset X) \ _).powersetCard r) (t := univ)]
      rw [sum_comm]
      have same (σ : Equiv.Perm X) : ordered (fun e => P (e.map σ.toEmbedding)) univ r =
          ordered P univ r := by
        rw [← mapped,show univ.map σ.toEmbedding = univ from
          eq_of_subset_of_card_le (subset_univ _) (by rw [card_map])]
      change (∑ σ : Equiv.Perm X, ordered (fun e => P (e.map σ.toEmbedding)) univ r) = _
      simp [same]

end MatchingGap.Pairs
