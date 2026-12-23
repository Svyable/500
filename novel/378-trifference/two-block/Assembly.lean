import Pivot

namespace Trifference.ThreeBlock
open Finset

variable {W : Type*}

private theorem linear_survivors {s t : Finset W} {a b c : W → Fin 10}
    (h : Separates s a b c) (f : Faithful s a b c)
    (ht : ∀ x ∈ t, x ∈ s ∧ Shared s a x ∧ Shared s b x ∧ Shared s c x) :
    Matrix.Linear t a b c := by
  have h' : Separates s a c b := fun x hx y hy z hz i j k =>
    (h x hx y hy z hz i j k).imp_right Or.symm
  have h'' : Separates s b c a := by
    intro x hx y hy z hz i j k
    rcases h x hx y hy z hz i j k with p|p|p
    · exact .inr (.inr p)
    · exact .inl p
    · exact .inr (.inl p)
  have ab (x : W) (xt : x ∈ t) (y : W) (yt : y ∈ t)
      (i : a x = a y) (j : b x = b y) : x = y := by
    by_contra ne
    exact private_of_collision h f (ht x xt).1 (ht y yt).1 ne i j (ht x xt).2.2.2
  have ac (x : W) (xt : x ∈ t) (y : W) (yt : y ∈ t)
      (i : a x = a y) (j : c x = c y) : x = y := by
    by_contra ne
    exact private_of_collision h' (fun p hp q hq u v w => f p hp q hq u w v)
      (ht x xt).1 (ht y yt).1 ne i j (ht x xt).2.2.1
  refine ⟨ab,ac,?_,?_⟩
  · intro x xt y yt i j
    by_contra ne
    exact private_of_collision h'' (fun p hp q hq u v w => f p hp q hq w u v)
      (ht x xt).1 (ht y yt).1 ne i j (ht x xt).2.1
  · intro x xt y yt z zt i j k
    by_contra ne
    have xz : x ≠ z := by rintro rfl; exact ne (ab x xt y yt i j.symm)
    have yz : y ≠ z := by rintro rfl; exact ne (ac x xt y yt i k.symm)
    rcases h x (ht x xt).1 y (ht y yt).1 z (ht z zt).1 ne xz yz with p|p|p
    · exact p.1 i
    · exact p.2.2 j
    · exact p.2.1 k.symm

theorem ten_from_tables (tables : Matrix.Tables) {s : Finset W} {a b c : W → Fin 10}
    (h : Separates s a b c) (f : Faithful s a b c) : s.card ≤ 44 := by
  apply ten_bound_44_of_local (Fintype.card_fin 10) h f
  intro t ht
  have H := linear_survivors h f ht
  exact ⟨Matrix.localCaps (Fintype.card_fin 10) tables H,
    Matrix.localCaps (Fintype.card_fin 10) tables H.rotate,
    Matrix.localCaps (Fintype.card_fin 10) tables H.rotate.rotate⟩

end Trifference.ThreeBlock
