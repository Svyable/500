module

public import Rates

@[expose] public section

/-! Simultaneous collisions of the hit-set map. Each fiber of size two
has a disagreement set that separates it from the entire rest of the code. -/
set_option autoImplicit false
namespace Contact399
open Finset
open scoped Classical
variable {n : ℕ} {C : Finset (W n)} {x y u v q : W n}

def hits (q x : W n) : Finset (Fin n) := agreements q x

def partners (x y : W n) : Finset (W n) := univ.filter fun q => hits q x = hits q y

theorem compatible : q ∈ partners x y ↔ ∀ i, q i = x i ↔ q i = y i := by
  simp [partners,hits,agreements,Finset.ext_iff]

theorem partner_count (x y : W n) : (partners x y).card = 3^(agreements x y).card := by
  let S := fun i => univ.filter fun t : Fin 3 => (t = x i ↔ t = y i)
  have e : partners x y = Fintype.piFinset S := by
    ext q
    simp [S,compatible,Fintype.mem_piFinset]
  have aux : ∀ a b : Fin 3, (univ.filter fun t => (t = a ↔ t = b)).card =
      if a = b then 3 else 1 := by decide +kernel
  rw [e,Fintype.card_piFinset]
  simp only [S,aux,← prod_filter,prod_const,agreements]

theorem partner_symm (x y : W n) : partners x y = partners y x := by
  ext q
  simp [partners,eq_comm]

/-- The two endpoints occupy exactly the same positions of the mask.
Every third word hits the mask on their disagreement set. -/
theorem isolate (h : Trifferent C) (mx : x ∈ C) (my : y ∈ C) (xy : x ≠ y)
    (e : q ∈ partners x y) (mu : u ∈ C) (ux : u ≠ x) (uy : u ≠ y) :
    ∃ i ∈ hits q u, i ∉ agreements x y := by
  obtain ⟨i,a,b,c⟩ := h x mx y my u mu xy ux.symm uy.symm
  have he := compatible.mp e i
  exact ⟨i,mem_filter.mpr ⟨mem_univ _,by omega⟩,fun m => a (mem_filter.mp m).2⟩

theorem private_fiber (h : Trifferent C) (mx : x ∈ C) (my : y ∈ C) (xy : x ≠ y)
    (e : q ∈ partners x y) (mu : u ∈ C) :
    hits q u ⊆ agreements x y ↔ u = x ∨ u = y := by
  constructor
  · intro sub
    by_contra! ne
    obtain ⟨i,m,a⟩ := isolate h mx my xy e mu ne.1 ne.2
    exact a (sub m)
  rintro (rfl|rfl) i mi <;> have he := compatible.mp e i <;>
    have m := (mem_filter.mp mi).2 <;> exact mem_filter.mpr ⟨mem_univ _, by omega⟩

theorem matched (h : Trifferent C) (mx : x ∈ C) (my : y ∈ C) (xy : x ≠ y)
    (e : q ∈ partners x y) (mu : u ∈ C) (xu : x ≠ u) (f : q ∈ partners x u) : u = y := by
  have eq : hits q x = hits q u := (mem_filter.mp f).2
  have he := (private_fiber h mx my xy e mx).mpr (.inl rfl)
  rw [eq] at he
  exact ((private_fiber h mx my xy e mu).mp he).resolve_left xu.symm

/-- If u is outside the pair, every set between its hit set and its
agreement set (for another such pair) lies outside the first interval. -/
theorem disjoint_intervals (h : Trifferent C) (mx : x ∈ C) (my : y ∈ C) (xy : x ≠ y)
    (e : q ∈ partners x y) (mu : u ∈ C) (ux : u ≠ x) (uy : u ≠ y) (v : W n) :
    Disjoint (Set.Icc (hits q x) (agreements x y)) (Set.Icc (hits q u) (agreements u v)) := by
  apply Set.disjoint_left.mpr
  intro s a b
  have sub := b.1.trans a.2
  exact ((private_fiber h mx my xy e mu).mp sub).elim ux uy

/-- A fixed pair disagrees on a vertex cover of the graph of all other
two-hit words. The same statement works for edges of arbitrary size. -/
theorem cover (h : Trifferent C) (mx : x ∈ C) (my : y ∈ C) (xy : x ≠ y)
    (e : q ∈ partners x y) (mu : u ∈ C) (ux : u ≠ x) (uy : u ≠ y)
    {i j : Fin n} (twoHits : hits q u = {i,j}) :
    x i ≠ y i ∨ x j ≠ y j := by
  obtain ⟨k,m,a⟩ := isolate h mx my xy e mu ux uy
  rw [twoHits,mem_insert,mem_singleton] at m
  rcases m with rfl|rfl
  · exact .inl fun eq => a (mem_filter.mpr ⟨mem_univ _,eq⟩)
  · exact .inr fun eq => a (mem_filter.mpr ⟨mem_univ _,eq⟩)

end Contact399
