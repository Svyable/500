import Density
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Trifference.ThreeBlock
open Finset
open scoped Classical

variable {W A B : Type*} {s : Finset W} {a : W → A} {b : W → B} {c : W → Fin 3}

private theorem flipSep (h : Separates s a b c) : Separates s b a c := by
  intro x hx y hy z hz i j k
  rcases h x hx y hy z hz i j k with p|p|p
  · exact Or.inr (.inl p)
  · exact Or.inl p
  · exact Or.inr (.inr p)

private theorem different (h : Separates s a b c) (f : Faithful s a b c)
    {x y : W} (hx : x ∈ core s a b) (hy : y ∈ s) (ne : x ≠ y)
    (eq : a x = a y) : c x ≠ c y := by
  have h' : Separates s a c b := fun i hi j hj k hk u v w =>
    (h i hi j hj k hk u v w).imp_right Or.symm
  have f' : Faithful s a c b := fun i hi j hj u v w => f i hi j hj u w v
  exact fun e => private_of_collision h' f' (mem_filter.mp hx).1 hy ne eq e
    (mem_filter.mp hx).2.2

private theorem fourth {i j k l : Fin 3} (u : i ≠ j) (v : i ≠ k) (w : j ≠ k)
    (p : i ≠ l) (q : j ≠ l) (r : k ≠ l) : False := by omega

/-- A third word at the same row forces the two core words to be parallel. -/
theorem parallel (h : Separates s a b c) (f : Faithful s a b c)
    {x y z : W} (hx : x ∈ core s a b) (hy : y ∈ core s a b) (hz : z ∈ s)
    (i : x ≠ y) (j : x ≠ z) (k : y ≠ z) (u : a x = a y) (v : a x = a z) :
    b x = b y := by
  have xs := (mem_filter.mp hx).1
  have ys := (mem_filter.mp hy).1
  have ij := different h f hx ys i u
  have ik := different h f hx hz j v
  have jk := different h f hy hz k (u.symm.trans v)
  have hit (t : W) (ht : t ∈ s) (xt : x ≠ t) (yt : y ≠ t) (zt : z ≠ t)
      (bt : b x = b t ∨ b y = b t) : False := by
    have one := h x xs y ys t ht i xt yt
    have two := h x xs z hz t ht j xt zt
    have three := h y ys z hz t ht k yt zt
    apply fourth (l := c t) ij ik jk <;> unfold Apart at one two three <;> grind
  obtain ⟨p,hp,xp,bp⟩ := (mem_filter.mp hx).2.2
  obtain ⟨q,hq,yq,bq⟩ := (mem_filter.mp hy).2.2
  by_contra ne
  have zp : z = p := by
    by_contra e
    exact hit p hp xp (by grind) e (.inl bp)
  have zq : z = q := by
    by_contra e
    exact hit q hq (by grind) yq e (.inr bq)
  grind

private theorem local_cap (h : Separates s a b c) (f : Faithful s a b c)
    (hs : 3 < s.card) (r : A) :
    ((core s a b).filter (fun x => a x = r)).card ≤ 2 := by
  by_contra! bad
  obtain ⟨x,y,z,hx,hy,hz,i,j,k⟩ := two_lt_card_iff.mp bad
  obtain ⟨X,ex⟩ := mem_filter.mp hx
  obtain ⟨Y,ey⟩ := mem_filter.mp hy
  obtain ⟨Z,ez⟩ := mem_filter.mp hz
  have xs := (mem_filter.mp X).1
  have ys := (mem_filter.mp Y).1
  have zs := (mem_filter.mp Z).1
  have xy := parallel h f X Y zs i j k (ex.trans ey.symm) (ex.trans ez.symm)
  have xz := parallel h f X Z ys j i k.symm (ex.trans ez.symm) (ex.trans ey.symm)
  have sub : s ⊆ ({x,y,z} : Finset W) := by
    intro t ht
    simp only [mem_insert, mem_singleton]
    by_contra! nt
    have one := h x xs y ys t ht i nt.1.symm nt.2.1.symm
    have two := h x xs z zs t ht j nt.1.symm nt.2.2.symm
    have three := h y ys z zs t ht k nt.2.1.symm nt.2.2.symm
    apply fourth (i := c x) (j := c y) (k := c z) (l := c t) <;>
      unfold Apart at one two three <;> grind
  exact (not_le_of_gt hs) ((card_le_card sub).trans card_le_three)

noncomputable def leaves (s : Finset W) (a : W → A) :=
  s.filter fun x => ¬ Shared s a x

private theorem account [Fintype A] (h : Separates s a b c) (f : Faithful s a b c)
    (hs : 3 < s.card) :
    2 * (leaves s a).card + (core s a b).card ≤ 2 * Fintype.card A := by
  let U := leaves s a
  let V := core s a b
  have key (r : A) :
      2 * (U.filter fun x => a x = r).card + (V.filter fun x => a x = r).card ≤ 2 := by
    by_cases e : (U.filter fun x => a x = r).Nonempty
    · obtain ⟨x,hx⟩ := e
      obtain ⟨ux,ex⟩ := mem_filter.mp hx
      have only (y : W) (hy : y ∈ s) (ey : a y = r) : x = y := by
        by_contra ne
        exact (mem_filter.mp ux).2 ⟨y,hy,ne,ex.trans ey.symm⟩
      have sub : (U.filter fun x => a x = r) ⊆ {x} := by
        intro y hy
        obtain ⟨uy,ey⟩ := mem_filter.mp hy
        exact mem_singleton.mpr (only y (mem_filter.mp uy).1 ey).symm
      have nil : (V.filter fun x => a x = r) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro y hy
        obtain ⟨vy,ey⟩ := mem_filter.mp hy
        have eq := only y (mem_filter.mp vy).1 ey
        subst y
        exact (mem_filter.mp ux).2 (mem_filter.mp vy).2.1
      have bound := card_le_card sub
      rw [card_singleton] at bound
      rw [nil, card_empty]
      omega
    · rw [not_nonempty_iff_eq_empty.mp e, card_empty, mul_zero, zero_add]
      exact local_cap h f hs r
  have total := sum_le_sum (s := (univ : Finset A)) (fun r _ => key r)
  rw [sum_add_distrib, ← mul_sum, sum_card_fiberwise_eq_card_filter,
    sum_card_fiberwise_eq_card_filter] at total
  simpa [U, V, Nat.mul_comm] using total

theorem ternary_cap [Fintype A] [Fintype B] (h : Separates s a b c)
    (f : Faithful s a b c) (hs : 3 < s.card) :
    s.card ≤ Fintype.card A + Fintype.card B := by
  have u := account h f hs
  have v := account (flipSep h) (fun i hi j hj p q r => f i hi j hj q p r) hs
  have eq : core s b a = core s a b := by simp [core, and_comm]
  rw [eq] at v
  have sub : s ⊆ leaves s a ∪ leaves s b ∪ core s a b := by
    intro i hi
    simp only [leaves, core, mem_union, mem_filter]
    grind
  have w := card_le_card sub
  have x := card_union_le (leaves s a) (leaves s b)
  have y := card_union_le (leaves s a ∪ leaves s b) (core s a b)
  omega

#print axioms parallel
#print axioms ternary_cap
end Trifference.ThreeBlock
