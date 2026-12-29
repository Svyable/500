/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0 -/
module
public import C9NineFourModel
@[expose] public section
namespace C9NineFour
open C9Loss4

def ppArcMask (d : Data) (pp : List Edge) (e : Edge) : Nat :=
  d.a4.getD e.1 0 ||| d.a4.getD e.2 0 |||
    unionAt d.a2 (removeLabel (neighbours pp e.1) e.2 ++
      removeLabel (neighbours pp e.2) e.1)

def coversNine (a : Nat) : Bool :=
  (List.finRange 9).all fun i=>a.testBit i.val

theorem all9_bit (i : Fin 9) : all9.testBit i.val=true := by
  have h : ∀ j : Fin 9, all9.testBit j.val=true := by decide +kernel
  exact h i

theorem union_fold_bit (ms ls : List Nat) (i acc : Nat) :
    ((ls.foldl (fun a x=>a ||| ms.getD x 0) acc).testBit i=true) ↔
      acc.testBit i=true ∨ ∃ x∈ls,(ms.getD x 0).testBit i=true := by
  induction ls generalizing acc with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih,Nat.testBit_or,Bool.or_eq_true_iff]
    constructor
    · rintro ((h|h)|⟨u,hu,hb⟩)
      · exact Or.inl h
      · exact Or.inr ⟨x,List.mem_cons.mpr (Or.inl rfl),h⟩
      · exact Or.inr ⟨u,List.mem_cons.mpr (Or.inr hu),hb⟩
    · rintro (h|⟨u,hu,hb⟩)
      · exact Or.inl (Or.inl h)
      · rcases List.mem_cons.mp hu with hu|hu
        · subst u; exact Or.inl (Or.inr hb)
        · exact Or.inr ⟨u,hu,hb⟩

theorem unionAt_bit_mono (ms s t : List Nat) (i : Nat)
    (hin : ∀ x∈s,x∈t) (h : (unionAt ms s).testBit i=true) :
    (unionAt ms t).testBit i=true := by
  unfold unionAt at h ⊢
  rw [union_fold_bit] at h ⊢
  rcases h with h|⟨x,hx,hb⟩
  · exact Or.inl h
  · exact Or.inr ⟨x,hin x hx,hb⟩

theorem neighbour_mem_mono (s t : List Edge) (u v : Nat)
    (h : ∀ e∈s,e∈t) (hv : v∈neighbours s u) :
    v∈neighbours t u := by
  simp only [neighbours,List.mem_flatMap] at hv ⊢
  obtain ⟨e,he,hv⟩ := hv
  exact ⟨e,h e he,hv⟩

theorem removedNeighbour_mem_mono (s t : List Edge) (u v w : Nat)
    (h : ∀ e∈s,e∈t) (hv : w∈removeLabel (neighbours s u) v) :
    w∈removeLabel (neighbours t u) v := by
  simp only [removeLabel,List.mem_filter] at hv ⊢
  exact ⟨neighbour_mem_mono s t u w h hv.1,hv.2⟩

theorem ppArcMask_bit_mono (d : Data) (s t : List Edge) (e : Edge) (i : Nat)
    (h : ∀ e∈s,e∈t) (hb : (ppArcMask d s e).testBit i=true) :
    (ppArcMask d t e).testBit i=true := by
  unfold ppArcMask at hb ⊢
  simp only [Nat.testBit_or,Bool.or_eq_true_iff] at hb ⊢
  rcases hb with (h₁|h₂)|hu
  · exact Or.inl (Or.inl h₁)
  · exact Or.inl (Or.inr h₂)
  · apply Or.inr
    apply unionAt_bit_mono _ _ _ _ _ hu
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact List.mem_append.mpr (Or.inl (removedNeighbour_mem_mono _ _ _ _ _ h hx))
    · exact List.mem_append.mpr (Or.inr (removedNeighbour_mem_mono _ _ _ _ _ h hx))

/-- Every already selected edge must have all nine arcs potentially
covered even in the optimistic superlist of its possible completion.
Unlike exact equality of masks, this necessary test needs no width premise. -/
def prefixArcOK (d : Data) (pre possible : List Edge) : Bool :=
  pre.all fun e=>coversNine (ppArcMask d (pre++possible) e)

theorem prefixArcOK_necessary (d : Data) (pre possible pp : List Edge)
    (hpre : ∀ e∈pre,e∈pp)
    (hsuper : ∀ e∈pp,e∈pre++possible)
    (hcover : pp.all (ppCover d pp)=true) :
    prefixArcOK d pre possible=true := by
  simp only [prefixArcOK,List.all_eq_true,coversNine] at hcover ⊢
  intro e he i hi
  have hc := hcover e (hpre e he)
  have hmask : ppArcMask d pp e=all9 := by
    simpa [ppArcMask,ppCover,beq_iff_eq] using hc
  apply ppArcMask_bit_mono d pp (pre++possible) e i.val hsuper
  rw [hmask]
  exact all9_bit i

#print axioms union_fold_bit
#print axioms unionAt_bit_mono
#print axioms neighbour_mem_mono
#print axioms removedNeighbour_mem_mono
#print axioms ppArcMask_bit_mono
#print axioms prefixArcOK_necessary
end C9NineFour
