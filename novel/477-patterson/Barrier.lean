import AllDoubled
namespace Patterson
open Mixed Rofa
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 100000

/-- An inverse tip join would have to replace the cut weight by the
distance from the old tip to the hub. -/
def Cuttable422 (f : Lab) :=
  (∃ j, 2≤j ∧ j≤4 ∧ edge [4,2,2] f j=dist (f 0) (f 4)) ∨
  edge [4,2,2] f 6=dist (f 0) (f 6) ∨ edge [4,2,2] f 8=dist (f 0) (f 8)

-- Check the path toward the zero first, then each two-edge leg.
private theorem screen :
    ∀ x3 : Fin 9, x3.val≠0 →
    ∀ x2 : Fin 9, x2.val≠0 → x2.val≠x3.val →
    dist x2.val x3.val≠dist x3.val 0 →
    ∀ x1 : Fin 9, x1.val≠0 → x1.val≠x3.val → x1.val≠x2.val →
    dist x1.val x2.val≠dist x3.val 0 →
    dist x1.val x2.val≠dist x2.val x3.val →
    ∀ x0 : Fin 9, x0.val≠0 → x0.val≠x3.val → x0.val≠x2.val → x0.val≠x1.val →
    dist x0.val x1.val≠dist x3.val 0 →
    dist x0.val x1.val≠dist x2.val x3.val →
    dist x0.val x1.val≠dist x1.val x2.val →
    ∀ x5 : Fin 9, x5.val≠0 → x5.val≠x3.val → x5.val≠x2.val → x5.val≠x1.val → x5.val≠x0.val →
    dist x0.val x5.val≠dist x3.val 0 →
    dist x0.val x5.val≠dist x2.val x3.val →
    dist x0.val x5.val≠dist x1.val x2.val →
    dist x0.val x5.val≠dist x0.val x1.val →
    ∀ x6 : Fin 9, x6.val≠0 → x6.val≠x3.val → x6.val≠x2.val → x6.val≠x1.val → x6.val≠x0.val → x6.val≠x5.val →
    dist x5.val x6.val≠dist x3.val 0 →
    dist x5.val x6.val≠dist x2.val x3.val →
    dist x5.val x6.val≠dist x1.val x2.val →
    dist x5.val x6.val≠dist x0.val x1.val →
    dist x5.val x6.val≠dist x0.val x5.val →
    ∀ x7 : Fin 9, x7.val≠0 → x7.val≠x3.val → x7.val≠x2.val → x7.val≠x1.val → x7.val≠x0.val → x7.val≠x5.val → x7.val≠x6.val →
    dist x0.val x7.val≠dist x3.val 0 →
    dist x0.val x7.val≠dist x2.val x3.val →
    dist x0.val x7.val≠dist x1.val x2.val →
    dist x0.val x7.val≠dist x0.val x1.val →
    dist x0.val x7.val≠dist x0.val x5.val →
    dist x0.val x7.val≠dist x5.val x6.val →
    ∀ x8 : Fin 9, x8.val≠0 → x8.val≠x3.val → x8.val≠x2.val → x8.val≠x1.val → x8.val≠x0.val → x8.val≠x5.val → x8.val≠x6.val → x8.val≠x7.val →
    dist x7.val x8.val≠dist x3.val 0 →
    dist x7.val x8.val≠dist x2.val x3.val →
    dist x7.val x8.val≠dist x1.val x2.val →
    dist x7.val x8.val≠dist x0.val x1.val →
    dist x7.val x8.val≠dist x0.val x5.val →
    dist x7.val x8.val≠dist x5.val x6.val →
    dist x7.val x8.val≠dist x0.val x7.val →
    ¬ (dist x1.val x2.val=dist x0.val 0 ∨
      dist x2.val x3.val=dist x0.val 0 ∨
      dist x3.val 0=dist x0.val 0 ∨
      dist x5.val x6.val=dist x0.val x6.val ∨
      dist x7.val x8.val=dist x0.val x8.val) := by
  decide +kernel

theorem noSingleCut (f : Lab) (h : Graceful [4,2,2] f) (z : f 4=0) :
    ¬ Cuttable422 f := by
  obtain ⟨b,u,w⟩ := h
  let node (i) (hi : i≤8) : Fin 9 := ⟨f i,Nat.lt_succ_of_le (b i hi)⟩
  have v (i j) (a : i≤8) (c : j≤8) (e : i≠j) : f i≠f j :=
    fun t => e (u i j a c t)
  have d (i j) (a : 0<i) (c : 0<j) (l : i≤8) (r : j≤8) (e : i≠j) :
      edge [4,2,2] f i ≠ edge [4,2,2] f j := fun t => e (w i j a c l r t)
  -- Align the literal zero with the leaf.
  have branch := @screen
  rw [← z] at branch
  have reject := branch
    (node 3 (by decide))
    (v 3 4 (by decide) (by decide) (by decide))
    (node 2 (by decide))
    (v 2 4 (by decide) (by decide) (by decide))
    (v 2 3 (by decide) (by decide) (by decide))
    (d 3 4 (by decide) (by decide) (by decide) (by decide) (by decide))
    (node 1 (by decide))
    (v 1 4 (by decide) (by decide) (by decide))
    (v 1 3 (by decide) (by decide) (by decide))
    (v 1 2 (by decide) (by decide) (by decide))
    (d 2 4 (by decide) (by decide) (by decide) (by decide) (by decide))
    (d 2 3 (by decide) (by decide) (by decide) (by decide) (by decide))
    (node 0 (by decide))
    (v 0 4 (by decide) (by decide) (by decide))
    (v 0 3 (by decide) (by decide) (by decide))
    (v 0 2 (by decide) (by decide) (by decide))
    (v 0 1 (by decide) (by decide) (by decide))
    (d 1 4 (by decide) (by decide) (by decide) (by decide) (by decide))
    (d 1 3 (by decide) (by decide) (by decide) (by decide) (by decide))
    (d 1 2 (by decide) (by decide) (by decide) (by decide) (by decide))
    (node 5 (by decide))
    (v 5 4 (by decide) (by decide) (by decide))
    (v 5 3 (by decide) (by decide) (by decide))
    (v 5 2 (by decide) (by decide) (by decide))
    (v 5 1 (by decide) (by decide) (by decide))
    (v 5 0 (by decide) (by decide) (by decide))
    (d 5 4 (by decide) (by decide) (by decide) (by decide) (by decide))
    (d 5 3 (by decide) (by decide) (by decide) (by decide) (by decide))
    (d 5 2 (by decide) (by decide) (by decide) (by decide) (by decide))
    (d 5 1 (by decide) (by decide) (by decide) (by decide) (by decide))
    (node 6 (by decide))
    (v 6 4 (by decide) (by decide) (by decide))
    (v 6 3 (by decide) (by decide) (by decide))
    (v 6 2 (by decide) (by decide) (by decide))
    (v 6 1 (by decide) (by decide) (by decide))
    (v 6 0 (by decide) (by decide) (by decide))
    (v 6 5 (by decide) (by decide) (by decide))
    (d 6 4 (by decide) (by decide) (by decide) (by decide) (by decide))
    (d 6 3 (by decide) (by decide) (by decide) (by decide) (by decide))
    (d 6 2 (by decide) (by decide) (by decide) (by decide) (by decide))
    (d 6 1 (by decide) (by decide) (by decide) (by decide) (by decide))
    (d 6 5 (by decide) (by decide) (by decide) (by decide) (by decide))
    (node 7 (by decide))
    (v 7 4 (by decide) (by decide) (by decide))
    (v 7 3 (by decide) (by decide) (by decide))
    (v 7 2 (by decide) (by decide) (by decide))
    (v 7 1 (by decide) (by decide) (by decide))
    (v 7 0 (by decide) (by decide) (by decide))
    (v 7 5 (by decide) (by decide) (by decide))
    (v 7 6 (by decide) (by decide) (by decide))
    (d 7 4 (by decide) (by decide) (by decide) (by decide) (by decide))
    (d 7 3 (by decide) (by decide) (by decide) (by decide) (by decide))
    (d 7 2 (by decide) (by decide) (by decide) (by decide) (by decide))
    (d 7 1 (by decide) (by decide) (by decide) (by decide) (by decide))
    (d 7 5 (by decide) (by decide) (by decide) (by decide) (by decide))
    (d 7 6 (by decide) (by decide) (by decide) (by decide) (by decide))
    (node 8 (by decide))
    (v 8 4 (by decide) (by decide) (by decide))
    (v 8 3 (by decide) (by decide) (by decide))
    (v 8 2 (by decide) (by decide) (by decide))
    (v 8 1 (by decide) (by decide) (by decide))
    (v 8 0 (by decide) (by decide) (by decide))
    (v 8 5 (by decide) (by decide) (by decide))
    (v 8 6 (by decide) (by decide) (by decide))
    (v 8 7 (by decide) (by decide) (by decide))
    (d 8 4 (by decide) (by decide) (by decide) (by decide) (by decide))
    (d 8 3 (by decide) (by decide) (by decide) (by decide) (by decide))
    (d 8 2 (by decide) (by decide) (by decide) (by decide) (by decide))
    (d 8 1 (by decide) (by decide) (by decide) (by decide) (by decide))
    (d 8 5 (by decide) (by decide) (by decide) (by decide) (by decide))
    (d 8 6 (by decide) (by decide) (by decide) (by decide) (by decide))
    (d 8 7 (by decide) (by decide) (by decide) (by decide) (by decide))
  rintro (⟨j,l,r,e⟩|e|e)
  · have : j=2 ∨ j=3 ∨ j=4 := by omega
    rcases this with rfl|rfl|rfl
    · exact reject (.inl e)
    · exact reject (.inr (.inl e))
    · exact reject (.inr (.inr (.inl e)))
  · exact reject (.inr (.inr (.inr (.inl e))))
  · exact reject (.inr (.inr (.inr (.inr e))))
