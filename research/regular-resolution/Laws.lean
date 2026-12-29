import Model

/-! Fair branching in a regular resolution tree yields a probability law on
input clauses. All literals on already used pivots must survive to the
current clause, so any variable of an input clause halves the possible mass
when it is first queried. -/
namespace Fair
open Finset

variable {V C : Type} [DecidableEq V] [DecidableEq C]
  {F : C → Clause V} {A : Finset V} {L : Clause V} {p : C → ℝ}

/-- A literal on an unavailable pivot cannot be removed in this subtree. -/
private theorem survive (d : Derives F A L p) (c : C) (hp : p c ≠ 0)
    (l : V × Bool) (hl : l ∈ F c) (ha : l.1 ∈ A) : l ∈ L := by
  induction d with
  | leaf A i =>
    by_cases h : c = i
    · simpa [h] using hl
    · simp [point,h] at hp
  | @step A v L R p q fresh _ _ _ ihp ihq =>
    have ne : l.1 ≠ v := fun e => fresh (e ▸ ha)
    by_cases h : p c = 0
    · have hq : q c ≠ 0 := by
        intro e
        simp [avg,h,e] at hp
      refine mem_union.mpr (.inr ?_)
      exact (mem_insert.mp (ihq hq (mem_insert_of_mem ha))).resolve_left
        (fun e => ne (congrArg Prod.fst e))
    · refine mem_union.mpr (.inl ?_)
      exact (mem_insert.mp (ihp h (mem_insert_of_mem ha))).resolve_left
        (fun e => ne (congrArg Prod.fst e))

/-- A leaf label mentioning the pivot can occur on only one side. -/
private theorem exclusive {v : V} {R : Clause V} {q : C → ℝ}
    (clean : v ∉ supp (L ∪ R))
    (left : Derives F (insert v A) (insert (v,true) L) p)
    (right : Derives F (insert v A) (insert (v,false) R) q)
    (c : C) (hc : v ∈ supp (F c)) : p c = 0 ∨ q c = 0 := by
  obtain ⟨l,hl,he⟩ := mem_image.mp hc
  have hm : l.1 ∈ insert v A := mem_insert.mpr (.inl he)
  have no : l ∉ L ∪ R := fun u => clean (mem_image.mpr ⟨l,u,he⟩)
  by_contra! h
  have le := (mem_insert.mp (survive left c h.1 l hl hm)).resolve_right
    (fun m => no (mem_union.mpr (.inl m)))
  have re := (mem_insert.mp (survive right c h.2 l hl hm)).resolve_right
    (fun m => no (mem_union.mpr (.inr m)))
  have bad : true = false := congrArg Prod.snd (le.symm.trans re)
  contradiction

private theorem childSupp {v : V} {b : Bool} (h : supp L ⊆ A) :
    supp (insert (v,b) L) ⊆ insert v A := by
  intro w hw
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hw
  rcases mem_insert.mp hl with rfl | m
  · exact mem_insert_self _ _
  · exact mem_insert_of_mem (h (mem_image_of_mem Prod.fst m))

/-- A regular proof evaluated at a node where all literals have been queried
gives an input probability law. At an empty root its cap is 2^(-width). -/
theorem Derives.laws [Fintype C] (d : Derives F A L p) (h : supp L ⊆ A) :
    (∀ c, 0 ≤ p c) ∧ (∑ c, p c = 1) ∧
    (∀ c, p c * 2 ^ (supp (F c) \ A).card ≤ 1) := by
  induction d with
  | leaf A i =>
    refine ⟨fun c => by simp [point]; split <;> norm_num, by simp [point], ?_⟩
    intro c
    by_cases e : c = i
    · subst c
      simp [point,sdiff_eq_empty_iff_subset.mpr h]
    · simp [point,e]
  | @step A v L R p q fresh clean left right ihp ihq =>
    have subL : supp L ⊆ A := fun _ m =>
      h (image_subset_image (subset_union_left (s₁ := L) (s₂ := R)) m)
    have subR : supp R ⊆ A := fun _ m =>
      h (image_subset_image (subset_union_right (s₁ := L) (s₂ := R)) m)
    obtain ⟨np,sp,bp⟩ := ihp (childSupp subL)
    obtain ⟨nq,sq,bq⟩ := ihq (childSupp subR)
    refine ⟨fun c => div_nonneg (add_nonneg (np c) (nq c)) (by norm_num), ?_, ?_⟩
    · simp only [avg,div_eq_mul_inv,← sum_mul,sum_add_distrib,sp,sq]
      norm_num
    intro c
    specialize bp c
    specialize bq c
    unfold avg
    by_cases e : v ∈ supp (F c)
    · have eq : (supp (F c) \ insert v A).card + 1 = (supp (F c) \ A).card := by
        rw [sdiff_insert]
        exact card_erase_add_one (mem_sdiff.mpr ⟨e,fresh⟩)
      rw [← eq,pow_succ]
      rcases exclusive clean left right c e with h | h
      · rw [h]
        linarith only [bq]
      · rw [h]
        linarith only [bp]
    · rw [sdiff_insert_of_notMem e] at bp bq
      linarith only [bp,bq]
end Fair
