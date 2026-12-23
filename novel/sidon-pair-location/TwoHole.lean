import InsertionRepair

/-! Two individually feasible insertions cost at most two further deletions.
Deletion lists have the same budget semantics as in MatchingRepair. -/
namespace SidonInsertionRepair
open SidonPairLocation

private theorem clean {A : List Nat} {x y : Nat}
    (hne : x ≠ y) (hx : IsSidon (x :: A)) (hy : IsSidon (y :: A))
    (s : ∀ a ∈ A, ∀ b ∈ A, x+y ≠ a+b)
    (d : ∀ a ∈ A, ∀ b ∈ A, x+a ≠ y+b)
    (l : ∀ a ∈ A, x+x ≠ y+a) (r : ∀ a ∈ A, y+y ≠ x+a) :
    IsSidon (x :: y :: A) := by
  intro a ha b hb c hc e he h
  simp only [List.mem_cons] at ha hb hc he
  rcases ha with rfl|rfl|ha <;> rcases hb with rfl|rfl|hb <;>
    rcases hc with rfl|rfl|hc <;> rcases he with rfl|rfl|he
  all_goals first
    | (apply hx _ _ _ _ _ _ _ _ h <;> first | exact .head _ | exact .tail _ (by assumption))
    | (apply hy _ _ _ _ _ _ _ _ h <;> first | exact .head _ | exact .tail _ (by assumption))
    | grind

theorem two_hole {A D E : List Nat} {x y : Nat} (hne : x ≠ y)
    (nx : x ∉ A) (ny : y ∉ A)
    (hx : IsSidon (x :: remaining A D)) (hy : IsSidon (y :: remaining A E)) :
    ∃ F : List Nat, F.length ≤ D.length + E.length + 2 ∧
      IsSidon (x :: y :: remaining A F) := by
  let B := remaining A (D ++ E)
  have X : IsSidon (x :: B) := isSidon_of_subset (by
    intro a ha
    simp [B, remaining] at ha ⊢
    grind) hx
  have Y : IsSidon (y :: B) := isSidon_of_subset (by
    intro a ha
    simp [B, remaining] at ha ⊢
    grind) hy
  have N : ∀ a ∈ B, a ≠ x ∧ a ≠ y := by
    intro a ha
    simp [B, remaining] at ha
    grind
  have U : IsSidon B := isSidon_of_subset (fun _ h => .tail _ h) X
  have sumHit : ∃ p : Nat, ∀ a ∈ B, ∀ b ∈ B, x+y = a+b → a = p ∨ b = p := by
    by_cases h : ∃ a ∈ B, ∃ b ∈ B, x+y = a+b
    · obtain ⟨p,hp,q,hq,hpq⟩ := h
      refine ⟨p, fun a ha b hb hab => ?_⟩
      have := U a ha b hb p hp q hq (by omega)
      omega
    · exact ⟨0, fun a ha b hb e => False.elim (h ⟨a,ha,b,hb,e⟩)⟩
  obtain ⟨p,hp⟩ := sumHit
  suffices H : ∃ u v : Nat,
      (∀ a ∈ B, ∀ b ∈ B, x+y = a+b → a=u ∨ b=u ∨ a=v ∨ b=v) ∧
      (∀ a ∈ B, ∀ b ∈ B, x+a = y+b → a=u ∨ b=u ∨ a=v ∨ b=v) ∧
      (∀ a ∈ B, x+x = y+a → a=u ∨ a=v) ∧
      (∀ a ∈ B, y+y = x+a → a=u ∨ a=v) by
    obtain ⟨u,v,s,d,l,r⟩ := H
    refine ⟨u :: v :: (D ++ E), by simp, ?_⟩
    have sub : ∀ a ∈ remaining A (u :: v :: (D ++ E)), a ∈ B ∧ a ≠ u ∧ a ≠ v := by
      simp [B, remaining]
      grind
    have lift : ∀ z, IsSidon (z :: B) → IsSidon (z :: remaining A (u :: v :: (D ++ E))) := by
      intro z
      apply isSidon_of_subset
      intro a ha
      simp only [List.mem_cons] at *
      grind
    apply clean hne (lift x X) (lift y Y) <;> grind
  by_cases dist : ∃ a ∈ B, ∃ b ∈ B, x+a = y+b
  · obtain ⟨c,hc,e,he,ce⟩ := dist
    refine ⟨p,c,?_,?_,?_,?_⟩
    · grind
    · intro a ha b hb eq
      have := U a ha e he c hc b hb (by omega)
      omega
    · intro a ha eq
      have := X x (.head _) e (.tail _ he) a (.tail _ ha) c (.tail _ hc) (by omega)
      have := N a ha
      have := N c hc
      omega
    · intro a ha eq
      have := Y y (.head _) c (.tail _ hc) a (.tail _ ha) e (.tail _ he) (by omega)
      have := N a ha
      have := N e he
      omega
  by_cases L : ∃ a ∈ B, x+x = y+a
  · obtain ⟨a,ha,ea⟩ := L
    by_cases R : ∃ b ∈ B, y+y = x+b
    · obtain ⟨b,hb,eb⟩ := R
      refine ⟨a,b,?_,by grind,by grind,by grind⟩
      intro c hc e he eq
      have := U c hc e he a ha b hb (by omega)
      omega
    · exact ⟨p,a,by grind,by grind,by grind,by grind⟩
  · exact ⟨p,y+y-x,by grind,by grind,by grind,by grind⟩

theorem two_hole_sharp :
    IsSidon [1,0,3] ∧ IsSidon [2,0,3] ∧
    ∀ F : List Nat, IsSidon (1 :: 2 :: remaining [0,3] F) → 2 ≤ F.length := by
  refine ⟨(checkSidon_iff.mp (by decide)).2, (checkSidon_iff.mp (by decide)).2, ?_⟩
  intro F h
  have zero : 0 ∈ F := by
    apply Classical.byContradiction
    intro hn
    have z : 0 ∈ remaining [0,3] F := by simp [remaining, hn]
    have := h 1 (by simp) 1 (by simp) 2 (by simp) 0 (by simp [z]) rfl
    omega
  have three : 3 ∈ F := by
    apply Classical.byContradiction
    intro hn
    have z : 3 ∈ remaining [0,3] F := by simp [remaining, hn]
    have := h 2 (by simp) 2 (by simp) 1 (by simp) 3 (by simp [z]) rfl
    omega
  cases F with
  | nil => simp at zero
  | cons a t => cases t <;> simp_all <;> omega

#print axioms two_hole
#print axioms two_hole_sharp
end SidonInsertionRepair
