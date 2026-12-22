import Sharp

namespace Hex
variable {V : Type} {E : V → V → Prop}

/-- The point list omits the first point. One step uses a block and
then visits the next point. The final point is an explicit index. -/
inductive Path (E : V → V → Prop) : V → V → List V → List V → Prop
  | stop (x : V) : Path E x x [] []
  | step {x y z : V} {xs bs : List V} {b : V} :
    E x b → E y b → Path E y z xs bs → Path E x z (y::xs) (b::bs)

variable {x z c : V} {xs bs : List V}

theorem Path.close (p : Path E x z xs bs) (t : V) (ec : E z c) (et : E t c) :
    links E t (x::xs) (bs ++ [c]) := by
  induction p with
  | stop => exact ⟨ec,et⟩
  | step e f _ ih => exact ⟨e,f,ih ec⟩

theorem Path.size (p : Path E x z xs bs) (u : (x::xs).Nodup) (w : bs.Nodup)
    (fresh : c ∉ bs) (ex : E x c) (ez : E z c) :
    Sized E (xs.length + 1) := by
  have nd : (bs ++ [c]).Nodup := by
    rw [List.nodup_append]
    refine ⟨w,by simp,?_⟩
    intro i hi j hj
    simp only [List.mem_singleton] at hj
    subst j
    exact fun he => fresh (he ▸ hi)
  exact ⟨x,xs,bs ++ [c],rfl,u,nd,p.close x ez ex⟩

/-- Applies in every completion containing the displayed old path.
The additional length-four rejection requires absence of hexagons. -/
theorem prune (hn : ¬ Hit E) (p : Path E x z xs bs)
    (u : (x::xs).Nodup) (w : bs.Nodup) (fresh : c ∉ bs)
    (len : xs.length = 1 ∨ xs.length = 3 ∨ xs.length = 7 ∨
      (xs.length = 2 ∧ ¬ Sized E 3)) : ¬ (E x c ∧ E z c) := by
  rintro ⟨ex,ez⟩
  have s := p.size u w fresh ex ez
  by_cases e : xs.length = 2
  · have h : ¬ Sized E 3 := by simpa [e] using len
    rw [e] at s
    exact h s
  obtain ⟨i,is,js,k,a,b,h⟩ := s
  exact hn (.inl ⟨i,is,js,by omega,a,b,h⟩)

#print axioms prune
end Hex
