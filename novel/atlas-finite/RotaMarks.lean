import Rota

/-! Rank six in characteristic five. A two-row slice of the marked
contractions suffices. The exterior algebra identities are explicit inputs
to the placement corollary only. See RotaMarks.md. -/
namespace Atlas.Rota.Marks
open Lean.Grind
abbrev I := Fin 6
variable {K : Type} [Field K] [IsCharP K 5]

def pair (u r : K) := 1 - u*r
def triple (u r v s w t : K) := 3 * (u*r + v*s + w*t + u*v*w + t*s*r)

theorem repeated_root (x y : K) (h : x*y = 1) (e : 3*(1+1+1+x+y) = 0) :
    x = 1 := by
  have sq : (x-1)*(x-1) = 0 := by grind
  by_cases z : x-1 = 0
  · grind
  have inv := Field.mul_inv_cancel z
  have one := congrArg (fun a : K => (x-1)*a) inv
  rw [← Semiring.mul_assoc, sq, Semiring.zero_mul, Semiring.mul_one] at one
  exact False.elim (z one.symm)

theorem rigid (u r v s w t : K) (a : pair u r = 0) (b : pair v s = 0)
    (c : pair w t = 0) (d : triple u r v s w t = 0) : u*v*w = 1 := by
  unfold pair at a b c
  have p : u*r = 1 := by grind
  have q : v*s = 1 := by grind
  have l : w*t = 1 := by grind
  apply repeated_root (y := t*s*r)
  · calc
      _ = (u*r)*(v*s)*(w*t) := by grind
      _ = 1 := by rw [p,q,l,Semiring.mul_one,Semiring.mul_one]
  · unfold triple at d
    rwa [p,q,l] at d

/-- U,R stand for A⁻¹B,B⁻¹A. Only column 0 of B⁻¹C and row 0 of C⁻¹A,
and their reverse transitions, are needed. -/
structure Slice (K : Type) where
  u : I → I → K
  r : I → I → K
  v : I → K
  s : I → K
  w : I → K
  t : I → K

def dot (f : I → K) := f 0 + f 1 + f 2 + f 3 + f 4 + f 5

def OffDiag (M : Slice K) := dot (fun b => M.u 0 b * M.r 1 b) = 0

def score (M : Slice K) (a b : I) :=
  triple (M.u a b) (M.r a b) (M.v b) (M.s b) (M.w a) (M.t a)

/-- The reverse entries are indexed by the same labels as the forward ones.
There are 12 + 6 + 2 + 12 marked tests. -/
def Hit (M : Slice K) :=
  (∃ a b, a ≤ 1 ∧ pair (M.u a b) (M.r a b) ≠ 0) ∨
  (∃ b, pair (M.v b) (M.s b) ≠ 0) ∨
  (∃ a, a ≤ 1 ∧ pair (M.w a) (M.t a) ≠ 0) ∨
  (∃ a b, a ≤ 1 ∧ score M a b ≠ 0)

theorem nonvanishing (M : Slice K) (h : OffDiag M) : Hit M := by
  apply Classical.byContradiction
  intro no
  have ab (a b : I) (ha : a ≤ 1) : pair (M.u a b) (M.r a b) = 0 :=
    Classical.byContradiction fun e => no (.inl ⟨a,b,ha,e⟩)
  have bc (b : I) : pair (M.v b) (M.s b) = 0 :=
    Classical.byContradiction fun e => no (.inr (.inl ⟨b,e⟩))
  have ca (a : I) (ha : a ≤ 1) : pair (M.w a) (M.t a) = 0 :=
    Classical.byContradiction fun e => no (.inr (.inr (.inl ⟨a,ha,e⟩)))
  have eq (a b : I) (ha : a ≤ 1) : M.u a b * M.v b * M.w a = 1 :=
    rigid _ _ _ _ _ _ (ab a b ha) (bc b) (ca a ha)
      (Classical.byContradiction fun e => no (.inr (.inr (.inr ⟨a,b,ha,e⟩))))
  have constant (b : I) : M.u 0 b * M.r 1 b * M.w 0 = M.w 1 := by
    have p := ab 1 b (by decide)
    unfold pair at p
    have q := eq 1 b (by decide)
    have r := eq 0 b (by decide)
    have rev : M.r 1 b = M.v b * M.w 1 := by
      have e := congrArg (fun x : K => x * M.r 1 b) q
      grind
    calc
      _ = (M.u 0 b * M.v b * M.w 0) * M.w 1 := by rw [rev]; grind
      _ = M.w 1 := by rw [r, Semiring.one_mul]
  unfold OffDiag dot at h
  have zero := congrArg (fun x : K => x * M.w 0) h
  simp only [Semiring.right_distrib, constant, Semiring.zero_mul] at zero
  have z : M.w 1 = 0 := by grind
  have bad := ca 1 (by decide)
  unfold pair at bad
  rw [z, Semiring.zero_mul] at bad
  have one : (1 : K) = 0 := by grind
  exact Field.zero_ne_one one.symm

#print axioms repeated_root
#print axioms rigid
#print axioms nonvanishing

/-- Each mask specifies distinct cells of the placement. -/
inductive Test where
  | ab (a b : I)
  | bc (b : I)
  | ca (a : I)
  | abc (a b : I)

def Test.small : Test → Prop
  | .ab a _ | .ca a | .abc a _ => a ≤ 1
  | .bc _ => True

def Test.accept (P : Board) : Test → Bool
  | .ab a b => P 0 0 == a && P 1 1 == b
  | .bc b => P 1 1 == b && P 2 2 == 0
  | .ca a => P 2 2 == 0 && P 0 0 == a
  | .abc a b => P 0 0 == a && P 1 1 == b && P 2 2 == 0

def Test.value (M : Slice K) : Test → K
  | .ab a b => pair (M.u a b) (M.r a b)
  | .bc b => pair (M.v b) (M.s b)
  | .ca a => pair (M.w a) (M.t a)
  | .abc a b => score M a b

def product (D : Column → K) (P : Board) :=
  D (P 0) * D (P 1) * D (P 2) * D (P 3) * D (P 4) * D (P 5)

/-- Weights absorb the row signs and the inverse product of basis determinants. -/
def marked (D : Column → K) (m : Test) : List (Board × K) → K
  | [] => 0
  | (P,z)::tail => (if m.accept P then z * product D P else 0) + marked D m tail

def Identities (M : Slice K) (D : Column → K) (L : List (Board × K)) :=
  ∀ m : Test, m.small → marked D m L = m.value M

theorem witness (D : Column → K) (m : Test) (L : List (Board × K))
    (v : ∀ e ∈ L, Valid e.1) (ne : marked D m L ≠ 0) :
    ∃ P, Valid P ∧ m.accept P = true ∧ ∀ i, D (P i) ≠ 0 := by
  induction L with
  | nil => exact False.elim (ne rfl)
  | cons e l ih =>
    obtain ⟨P,z⟩ := e
    by_cases tail : marked D m l = 0
    · rw [marked, tail, Semiring.add_zero] at ne
      split at ne
      · rename_i ok
        refine ⟨P, v (P,z) (by simp), ok, ?_⟩
        intro i zero
        apply ne
        have cases6 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
        rcases cases6 with rfl|rfl|rfl|rfl|rfl|rfl <;>
          simp only [product, zero, Semiring.zero_mul, Semiring.mul_zero]
      · exact False.elim (ne rfl)
    · exact ih (fun w hw => v w (List.mem_cons_of_mem _ hw)) tail

/-- One mask works for every completion admitting the normalized mark identities.
The mask is chosen before the determinant function and weighted boards. -/
theorem uniform (M : Slice K) (h : OffDiag M) :
    ∃ m : Test, m.small ∧ m.value M ≠ 0 ∧
      ∀ (D : Column → K) (L : List (Board × K)),
        (∀ e ∈ L, Valid e.1) → Identities M D L →
        ∃ P, Valid P ∧ m.accept P = true ∧ ∀ i, D (P i) ≠ 0 := by
  have ex : ∃ m : Test, m.small ∧ m.value M ≠ 0 := by
    rcases nonvanishing M h with ⟨a,b,le,ne⟩|⟨b,ne⟩|⟨a,le,ne⟩|⟨a,b,le,ne⟩
    · exact ⟨.ab a b,le,ne⟩
    · exact ⟨.bc b,trivial,ne⟩
    · exact ⟨.ca a,le,ne⟩
    · exact ⟨.abc a b,le,ne⟩
  obtain ⟨m,sm,ne⟩ := ex
  refine ⟨m,sm,ne,?_⟩
  intro D L v eq
  apply witness D m L v
  rwa [eq m sm]

#print axioms witness
#print axioms uniform
end Atlas.Rota.Marks
