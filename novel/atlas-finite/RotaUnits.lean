/-! Uniqueness of the two- and three-cell tensors from their diagonal entries.
Apply to the difference between a signed contraction and its trace polynomial.
All tensors here are tables on tuples of matrix units E_ab. -/
namespace Atlas.Rota.Units
open Lean.Grind
variable {J K : Type} [DecidableEq J] [Field K]

/-- Evaluation against [E_ij,E_ab] in the indicated slot. -/
def bracket (i j a b : J) (g : J × J → K) : K :=
  (if j = a then g (i,b) else 0) - (if b = i then g (a,j) else 0)

abbrev Two (J K : Type) := J × J → J × J → K
abbrev Three (J K : Type) := J × J → J × J → J × J → K

def Inf2 (F : Two J K) :=
  ∀ i j a b c d, i ≠ j →
    bracket i j a b (fun X => F X (c,d)) +
    bracket i j c d (fun Y => F (a,b) Y) = 0

def Inf3 (F : Three J K) :=
  ∀ i j a b c d e f, i ≠ j →
    bracket i j a b (fun X => F X (c,d) (e,f)) +
    bracket i j c d (fun Y => F (a,b) Y (e,f)) +
    bracket i j e f (fun Z => F (a,b) (c,d) Z) = 0

def Balanced (i j k a b c : J) :=
  (a=i ∧ b=j ∧ c=k) ∨ (a=j ∧ b=i ∧ c=k) ∨ (a=k ∧ b=j ∧ c=i) ∨
  (a=i ∧ b=k ∧ c=j) ∨ (a=j ∧ b=k ∧ c=i) ∨ (a=k ∧ b=i ∧ c=j)

/-- With balanced support, diagonal agreement and infinitesimal invariance
already force agreement everywhere at order two. -/
theorem two (F : Two J K) (inf : Inf2 F)
    (support : ∀ i j a b, F (i,a) (j,b) ≠ 0 → (a=i ∧ b=j) ∨ (a=j ∧ b=i))
    (diag : ∀ i j, F (i,i) (j,j) = 0) : ∀ X Y, F X Y = 0 := by
  rintro ⟨i,a⟩ ⟨j,b⟩
  apply Classical.byContradiction
  intro ne
  rcases support i j a b ne with ⟨ha,hb⟩|⟨ha,hb⟩ <;> subst a <;> subst b
  · exact ne (diag _ _)
  by_cases h : i=j
  · subst j; exact ne (diag _ _)
  have q := inf j i i j j j (Ne.symm h)
  simp only [bracket, h, ↓reduceIte, diag] at q
  grind

/-- For three slots it suffices to rotate the slots and exchange the first two. -/
theorem three (odd : (2:K) ≠ 0) (F : Three J K) (inf : Inf3 F)
    (support : ∀ i j k a b c, F (i,a) (j,b) (k,c) ≠ 0 → Balanced i j k a b c)
    (diag : ∀ i j k, F (i,i) (j,j) (k,k) = 0)
    (swap : ∀ X Y Z, F X Y Z = F Y X Z)
    (rot : ∀ X Y Z, F X Y Z = F Y Z X) : ∀ X Y Z, F X Y Z = 0 := by
  have same (i j : J) (h : i ≠ j) : F (j,i) (i,j) (i,i) = 0 := by
    have q := inf i j j i i i i i h
    simp only [bracket, Ne.symm h, ↓reduceIte, diag] at q
    have eq : F (j,i) (i,i) (i,j) = F (j,i) (i,j) (i,i) :=
      (rot _ _ _).trans ((rot _ _ _).trans (swap _ _ _))
    rw [eq] at q
    have z : (2:K) * F (j,i) (i,j) (i,i) = 0 := by grind
    exact (Field.of_mul_eq_zero z).resolve_left odd
  have trans (i j k : J) : F (j,i) (i,j) (k,k) = 0 := by
    by_cases h : i=j
    · subst j; exact diag _ _ _
    by_cases u : k=i
    · subst k; exact same i j h
    by_cases v : j=k
    · subst k; rw [swap]; exact same j i (Ne.symm h)
    have q := inf i j j i i i k k h
    simp only [bracket, Ne.symm h, u, v, ↓reduceIte, diag] at q
    grind
  have cycle (i j k : J) : F (j,k) (k,i) (i,j) = 0 := by
    by_cases h : i=j
    · subst j; exact trans k i i
    by_cases u : k=i
    · subst k
      rw [rot,rot]
      exact trans j i i
    by_cases v : j=k
    · subst k
      rw [rot]
      exact trans i j j
    have q := inf i j j k k i i i h
    simp only [bracket, Ne.symm h, u, v, ↓reduceIte] at q
    rw [trans k i i, trans k j i] at q
    grind
  rintro ⟨i,a⟩ ⟨j,b⟩ ⟨k,c⟩
  apply Classical.byContradiction
  intro ne
  rcases support i j k a b c ne with
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact ne (diag _ _ _)
  · exact ne (trans _ _ _)
  · apply ne; rw [rot,rot]; exact trans _ _ _
  · apply ne; rw [rot]; exact trans _ _ _
  · exact ne (cycle _ _ _)
  · apply ne; rw [swap]; exact cycle _ _ _

#print axioms two
#print axioms three
end Atlas.Rota.Units
