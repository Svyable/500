import Pairs

namespace ProofAtlas500.PropertyB

variable {n : Nat}

private def universe10 : List (Nat × Nat) :=
  (List.range 10).flatMap fun y => (List.range y).map fun x => (x,y)

private def edge (x y : Fin n) : Nat × Nat :=
  if x.val < y.val then (x.val, y.val) else (y.val, x.val)

private def edges : List (Fin n) → List (Nat × Nat)
  | [x,y,z] => [edge x y, edge x z, edge y z]
  | _ => []

private theorem three {T : List (Fin n)} (h : T.length = 3) :
    ∃ x y z, T = [x,y,z] := by
  cases T with
  | nil => simp at h
  | cons x t =>
    cases t with
    | nil => simp at h
    | cons y t =>
      cases t with
      | nil => simp at h
      | cons z t =>
        cases t with
        | nil => exact ⟨x,y,z,rfl⟩
        | cons w t => simp at h

private theorem edge_budget (S : Family n) (hs : Triples S) :
    (S.flatMap edges).length = 3 * S.length := by
  induction S with
  | nil => rfl
  | cons T S ih =>
    obtain ⟨x,y,z,rfl⟩ := three (hs T (by simp)).1
    have recS := ih (fun t ht => hs t (List.mem_cons_of_mem _ ht))
    rw [List.flatMap_cons, List.length_append, recS, List.length_cons, Nat.mul_succ]
    change 3 + _ = _
    omega

private theorem miss (A B : Family n) (ha : Triples A) (hb : Triples B)
    (le : A.length + B.length ≤ 13) :
    ∃ x y : Nat, x < y ∧ y < 10 ∧ (x,y) ∉ A.flatMap edges ++ B.flatMap edges := by
  have big : universe10.length = 45 := by decide +kernel
  have nd : universe10.Nodup := by decide +kernel
  have no : ¬ universe10 ⊆ A.flatMap edges ++ B.flatMap edges := by
    intro sub
    have h := nd.length_le_of_subset sub
    rw [big, List.length_append, edge_budget A ha, edge_budget B hb] at h
    omega
  apply Classical.byContradiction
  intro h
  apply no
  intro p hp
  obtain ⟨y, hy, hx⟩ := List.mem_flatMap.mp hp
  obtain ⟨x, hxRange, rfl⟩ := List.mem_map.mp hx
  exact Classical.byContradiction fun hn =>
    h ⟨x,y,List.mem_range.mp hxRange,List.mem_range.mp hy,hn⟩

private def collapse (a b : Nat) (lt : a < b) (hb : b < n+1) (z : Fin (n+1)) : Fin n :=
  ⟨if z.val = b then a else if z.val < b then z.val else z.val-1, by
    split
    · omega
    · split <;> omega⟩

private theorem keep {a b : Nat} (lt : a < b) (hb : b < n+1)
    (x y : Fin (n+1)) (ne : x ≠ y) (ok : (a,b) ≠ edge x y) :
    collapse a b lt hb x ≠ collapse a b lt hb y := by
  intro he
  have hv := congrArg Fin.val he
  change (if x.val = b then a else if x.val < b then x.val else x.val-1) =
    (if y.val = b then a else if y.val < b then y.val else y.val-1) at hv
  have ne' : x.val ≠ y.val := fun h => ne (Fin.ext h)
  apply ok
  unfold edge
  split <;> apply Prod.ext
  all_goals split at hv
  all_goals try split at hv
  all_goals try split at hv
  all_goals try split at hv
  all_goals omega

private theorem preserves {a b : Nat} (lt : a < b) (hb : b < n+1)
    (A : Family (n+1)) (ha : Triples A) (ok : (a,b) ∉ A.flatMap edges) :
    Triples (A.map (List.map (collapse a b lt hb))) := by
  intro t ht
  obtain ⟨T,hT,rfl⟩ := List.mem_map.mp ht
  obtain ⟨x,y,z,rfl⟩ := three (ha T hT).1
  have old := (ha _ hT).2
  have clean : (a,b) ∉ edges [x,y,z] :=
    fun h => ok (List.mem_flatMap_of_mem hT h)
  have xy : x ≠ y := fun h => (List.nodup_cons.mp old).1 (by simp [h])
  have xz : x ≠ z := fun h => (List.nodup_cons.mp old).1 (by simp [h])
  have yz : y ≠ z := fun h =>
    (List.nodup_cons.mp (List.nodup_cons.mp old).2).1 (by simp [h])
  have hxy := keep lt hb x y xy (fun h => clean (List.mem_cons.mpr (Or.inl h)))
  have hxz := keep lt hb x z xz (fun h => clean (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl h)))))
  have hyz := keep lt hb y z yz (fun h => clean (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl h)))))))
  exact ⟨rfl, by simp [hxy, hxz, hyz]⟩

private theorem liftChoice {m : Nat} (g : Fin n → Fin m) (A B : Family n)
    (h : ListColouring (A.map (List.map g)) (B.map (List.map g))) :
    ListColouring A B := by
  obtain ⟨χ, hl, hr⟩ := (listColouring_iff _ _).mp h
  have push (C : Family n) (c : Bool) (hc : HasTriple C (χ ∘ g) c) :
      HasTriple (C.map (List.map g)) χ c := by
    obtain ⟨T, ht, mono⟩ := hc
    refine ⟨T.map g, List.mem_map.mpr ⟨T, ht, rfl⟩, ?_⟩
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact mono y hy
  exact (listColouring_iff A B).mpr ⟨χ ∘ g, fun hh => hl (push A true hh),
    fun hh => hr (push B false hh)⟩

def SmallPalette : Prop :=
  ∀ {k : Nat}, k ≤ 9 → ∀ (A B : Family k), Triples A → Triples B →
    A.length + B.length ≤ 13 → ListColouring A B

/-- A failure of the 13-list theorem compresses to at most nine colours. -/
theorem reduce_palette : Choosable13 ↔ SmallPalette := by
  constructor
  · intro big k _
    exact big
  intro small k
  induction k with
  | zero => exact small (by decide)
  | succ n ih =>
    intro A B ha hb le
    by_cases hi : n+1 ≤ 9
    · exact small hi A B ha hb le
    obtain ⟨a,b,lt,b10,ok⟩ := miss A B ha hb le
    have bn : b < n+1 := by omega
    apply liftChoice (collapse a b lt bn) A B
    exact ih _ _ (preserves lt bn A ha (fun h => ok (List.mem_append.mpr (Or.inl h))))
      (preserves lt bn B hb (fun h => ok (List.mem_append.mpr (Or.inr h))))
      (by simpa using le)

end ProofAtlas500.PropertyB

#print axioms ProofAtlas500.PropertyB.reduce_palette
