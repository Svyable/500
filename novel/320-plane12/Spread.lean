import Six

/-! Necessary spread condition and the exact remaining finite implication. -/
namespace ProofAtlas500.Plane12.Design
open Finset
variable {P : Type} [DecidableEq P] (K : Design P)

/-- A spread is a set of lines partitioning the points. -/
def Spread (S : Finset (Finset P)) : Prop :=
  S ⊆ K.lines ∧ ∀ x ∈ K.X, ∃! L, L ∈ S ∧ x ∈ L

def PairExtension : Prop :=
  ∀ L ∈ K.lines, ∀ M ∈ K.lines, Disjoint L M →
    ∃ S, K.Spread S ∧ L ∈ S ∧ M ∈ S

/-- Only the ambient incidence facts used to obtain spreads. The point
type includes external points. No assumption about subplanes is needed. -/
structure Ambient (K : Design P) where
  lines : Finset (Finset P)
  lift : ∀ L ∈ K.lines, ∃ B ∈ lines, B ∩ K.X = L
  trace : ∀ B ∈ lines, (B ∩ K.X).Nonempty → B ∩ K.X ∈ K.lines
  meet : ∀ A ∈ lines, ∀ B ∈ lines, A ≠ B → (A ∩ B).Nonempty
  join : ∀ A ∈ lines, ∀ z ∈ A, z ∉ K.X → ∀ x ∈ K.X,
    ∃! B, B ∈ lines ∧ z ∈ B ∧ x ∈ B

/-- The intersection of lifts of two disjoint traces is exterior. The
nonempty traces of the pencil through it partition the arc. -/
theorem ambient_extension (H : K.Ambient) : K.PairExtension := by
  intro L hl M hm dis
  obtain ⟨A,ha,ea⟩ := H.lift L hl
  obtain ⟨B,hb,eb⟩ := H.lift M hm
  have ne : A ≠ B := by
    intro e
    have eq : L = M := by rw [← ea,← eb,e]
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < L.card by rw [K.four L hl]; decide)
    exact disjoint_left.mp dis hx (eq ▸ hx)
  obtain ⟨z,hz⟩ := H.meet A ha B hb ne
  obtain ⟨za,zb⟩ := mem_inter.mp hz
  have out : z ∉ K.X := by
    intro zx
    exact disjoint_left.mp dis (show z ∈ L by rw [← ea]; exact mem_inter.mpr ⟨za,zx⟩)
      (show z ∈ M by rw [← eb]; exact mem_inter.mpr ⟨zb,zx⟩)
  let pencil := H.lines.filter fun C => z ∈ C ∧ (C ∩ K.X).Nonempty
  let S := pencil.image fun C => C ∩ K.X
  have inS : ∀ C ∈ H.lines, z ∈ C → ∀ U ∈ K.lines, C ∩ K.X = U → U ∈ S := by
    intro C hc zc U hu e
    have h : (C ∩ K.X).Nonempty := card_pos.mp (by rw [e,K.four U hu]; decide)
    exact mem_image.mpr ⟨C,mem_filter.mpr ⟨hc,zc,h⟩,e⟩
  refine ⟨S,⟨?_,?_⟩,inS A ha za L hl ea,inS B hb zb M hm eb⟩
  · intro U hu
    obtain ⟨C,hc,rfl⟩ := mem_image.mp hu
    obtain ⟨hc,_,h⟩ := mem_filter.mp hc
    exact H.trace C hc h
  · intro x hx
    obtain ⟨C,⟨hc,zc,xc⟩,uniq⟩ := H.join A ha z za out x hx
    have xtr : x ∈ C ∩ K.X := mem_inter.mpr ⟨xc,hx⟩
    refine ⟨C ∩ K.X,⟨inS C hc zc _ (H.trace C hc ⟨x,xtr⟩) rfl,xtr⟩,?_⟩
    rintro U ⟨hu,xu⟩
    obtain ⟨V,hv,rfl⟩ := mem_image.mp hu
    obtain ⟨hv,zv,_⟩ := mem_filter.mp hv
    rw [uniq V ⟨hv,zv,(mem_inter.mp xu).1⟩]

def BoundedLines (T : Finset (Finset P)) : Prop :=
  ∀ L ∈ K.lines, (T.filter fun A => L ⊆ A).card ≤ 2

/-- The C++ enumeration targets this predicate. The capacity on the
complete family is stronger than the capacity on the six selected flats. -/
def SixExclusion : Prop :=
  ∀ T : Finset (Finset P), (∀ A, A ∈ T ↔ K.Flat A) → K.BoundedLines T →
    ∀ U ⊆ T, U.card = 6 → ¬ K.PairExtension

/-- This reduction exposes the finite exclusion as a premise. -/
theorem five_of_exclusion (H : K.Ambient) (finite_step : K.SixExclusion)
    (T : Finset (Finset P)) (all : ∀ A, A ∈ T ↔ K.Flat A)
    (cap : K.BoundedLines T) : T.card ≤ 5 := by
  by_contra bad
  obtain ⟨U,sub,six⟩ := exists_subset_card_eq (show 6 ≤ T.card by omega)
  exact finite_step T all cap U sub six (K.ambient_extension H)

#print axioms ambient_extension
#print axioms five_of_exclusion
end ProofAtlas500.Plane12.Design
