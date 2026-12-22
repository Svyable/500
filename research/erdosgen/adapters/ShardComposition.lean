module
public import Verifier
@[expose] public section

namespace ProofAtlas500.MatchingR8Verifier

/-- Coverage is explicit: the decoded rows are exactly the ordered flattening of
all indexed chunks. The per-chunk proof cannot silently skip an index. -/
theorem storedOK_shards {N : Nat} (chunks : Fin N → List PackedRow)
    (h : ∀ i, (chunks i).all packedRowOKB = true) :
    ∀ s ∈ (List.ofFn chunks).flatten.map decodePackedRow, StoredOK s := by
  intro s hs
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
  obtain ⟨chunk, hc, hp⟩ := List.mem_flatten.mp hp
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
  apply storedOK_of_packedRowOKB
  exact List.all_eq_true.mp (h i) p hp

abbrev decodedShards {N : Nat} (chunks : Fin N → List PackedRow) :
    List StoredRow := (List.ofFn chunks).flatten.map decodePackedRow

/-- Actual merged certificate interface; the dual bound premise stays explicit. -/
theorem bounded_from_shards {F : Edge → Prop} {N : Nat}
    (hm : NoThree F) (hv : ∀ e, F e → Valid e)
    (chunks : Fin N → List PackedRow)
    (hcheck : ∀ i, (chunks i).all packedRowOKB = true)
    {D : Int} (hD : 0 < D)
    (hbound : Rhs ((decodedShards chunks).map StoredRow.translate)
      + (eEdges.map fun e =>
          max 0 (D - Acoef ((decodedShards chunks).map StoredRow.translate) e)).sum
      < D * 591262) :
    (allEdges.map (ind F)).sum ≤ 591261 :=
  family_bound_stored_unshifted hm hv (decodedShards chunks)
    (storedOK_shards chunks hcheck) hD hbound

-- Every indexed chunk must have its exact expected length. This is the
-- count guard for the particular 1,915,570-row certificate, not a substitute
-- for the exact byte/row identity or the dual bound.
def fullCensus (chunks : Fin 639 → List PackedRow) : Prop :=
  ∀ i, (chunks i).length = if i.val < 638 then 3000 else 1570

#print axioms storedOK_shards
#print axioms bounded_from_shards
end ProofAtlas500.MatchingR8Verifier

namespace ProofAtlas500.MatchingR8Verifier

theorem storedOK_list_shards (chunks : List (List PackedRow))
    (h : chunks.all (fun c => c.all packedRowOKB) = true) :
    ∀ s ∈ chunks.flatten.map decodePackedRow, StoredOK s := by
  intro s hs
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
  obtain ⟨chunk, hc, hp⟩ := List.mem_flatten.mp hp
  exact storedOK_of_packedRowOKB (List.all_eq_true.mp (List.all_eq_true.mp h chunk hc) p hp)

theorem bounded_from_list_shards {F : Edge → Prop}
    (hm : NoThree F) (hv : ∀ e, F e → Valid e)
    (chunks : List (List PackedRow))
    (hcheck : chunks.all (fun c => c.all packedRowOKB) = true)
    {D : Int} (hD : 0 < D)
    (hbound : Rhs ((chunks.flatten.map decodePackedRow).map StoredRow.translate)
      + (eEdges.map fun e =>
          max 0 (D - Acoef ((chunks.flatten.map decodePackedRow).map StoredRow.translate) e)).sum
      < D * 591262) :
    (allEdges.map (ind F)).sum ≤ 591261 :=
  family_bound_stored_unshifted hm hv (chunks.flatten.map decodePackedRow)
    (storedOK_list_shards chunks hcheck) hD hbound

#print axioms storedOK_list_shards
#print axioms bounded_from_list_shards
end ProofAtlas500.MatchingR8Verifier
