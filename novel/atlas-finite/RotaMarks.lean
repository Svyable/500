import Rota

/-! Odd characteristic p and dimension p+1, specialized to six for placement. A two-row slice of the marked
contractions suffices. The exterior algebra identities are explicit inputs
to the placement corollary only. See RotaMarks.md. -/
namespace Atlas.Rota.Marks
open Lean.Grind
attribute [local instance] Semiring.natCast
abbrev I := Fin 6
variable {K : Type} [Field K] {J : Type}

def pair (u r : K) := 1 - u*r
def triple (u r v s w t : K) := 3 * (u*r + v*s + w*t) - 5 - 2 * (u*v*w + t*s*r)

theorem repeated_root (odd : (2:K) ≠ 0) (x y : K) (h : x*y = 1) (e : 3*(1+1+1) - 5 - 2*(x+y) = 0) :
    x = 1 := by
  have z : (2:K) * (x+y-2) = 0 := by grind
  have eq := (Field.of_mul_eq_zero z).resolve_left odd
  have sq : (x-1)*(x-1) = 0 := by grind
  have t := Field.of_mul_eq_zero sq
  grind

theorem rigid (odd : (2:K) ≠ 0) (u r v s w t : K) (a : pair u r = 0) (b : pair v s = 0)
    (c : pair w t = 0) (d : triple u r v s w t = 0) : u*v*w = 1 := by
  unfold pair at a b c
  have p : u*r = 1 := by grind
  have q : v*s = 1 := by grind
  have l : w*t = 1 := by grind
  apply repeated_root odd (y := t*s*r)
  · calc
      _ = (u*r)*(v*s)*(w*t) := by grind
      _ = 1 := by rw [p,q,l,Semiring.mul_one,Semiring.mul_one]
  · unfold triple at d
    rwa [p,q,l] at d

/-- U,R stand for A⁻¹B,B⁻¹A. Only column 0 of B⁻¹C and row 0 of C⁻¹A,
and their reverse transitions, are needed. -/
structure Slice (K J : Type) where
  u : J → J → K
  r : J → J → K
  v : J → K
  s : J → K
  w : J → K
  t : J → K

def dot (f : J → K) : List J → K
  | [] => 0
  | b::l => f b + dot f l

theorem constant_sum (l : List J) (f : J → K) (c d : K)
    (h : ∀ b, f b * c = d) : dot f l * c = (l.length : K) * d := by
  induction l with
  | nil => rw [dot, List.length_nil, Semiring.natCast_zero, Semiring.zero_mul, Semiring.zero_mul]
  | cons b l ih =>
    rw [dot, Semiring.right_distrib, h, ih, List.length_cons, Semiring.natCast_succ]
    grind

def OffDiag (M : Slice K J) (x y : J) (l : List J) :=
  dot (fun b => M.u x b * M.r y b) l = 0

def score (M : Slice K J) (a b : J) :=
  triple (M.u a b) (M.r a b) (M.v b) (M.s b) (M.w a) (M.t a)

/-- The reverse entries are indexed by the same labels as the forward ones.
There are at most 5n + 2 marked tests for n labels. -/
def Hit (M : Slice K J) (x y : J) :=
  (∃ a b, (a=x ∨ a=y) ∧ pair (M.u a b) (M.r a b) ≠ 0) ∨
  (∃ b, pair (M.v b) (M.s b) ≠ 0) ∨
  (∃ a, (a=x ∨ a=y) ∧ pair (M.w a) (M.t a) ≠ 0) ∨
  (∃ a b, (a=x ∨ a=y) ∧ score M a b ≠ 0)

/-- The sum can be over any list of length p+1 satisfying the single
off-diagonal equation. For matrices take the list of all column labels. -/
theorem nonvanishing {p : Nat} [IsCharP K p] (hp : 2 < p)
    (M : Slice K J) (x y : J) (l : List J) (len : l.length = p+1)
    (h : OffDiag M x y l) : Hit M x y := by
  have odd : (2:K) ≠ 0 := by
    intro e
    have eq := (IsCharP.ofNat_eq_zero_iff (α := K) p 2).mp e
    rw [Nat.mod_eq_of_lt hp] at eq
    contradiction
  apply Classical.byContradiction
  intro no
  have ab (a b : J) (ha : a=x ∨ a=y) : pair (M.u a b) (M.r a b) = 0 :=
    Classical.byContradiction fun e => no (.inl ⟨a,b,ha,e⟩)
  have bc (b : J) : pair (M.v b) (M.s b) = 0 :=
    Classical.byContradiction fun e => no (.inr (.inl ⟨b,e⟩))
  have ca (a : J) (ha : a=x ∨ a=y) : pair (M.w a) (M.t a) = 0 :=
    Classical.byContradiction fun e => no (.inr (.inr (.inl ⟨a,ha,e⟩)))
  have eq (a b : J) (ha : a=x ∨ a=y) : M.u a b * M.v b * M.w a = 1 :=
    rigid odd _ _ _ _ _ _ (ab a b ha) (bc b) (ca a ha)
      (Classical.byContradiction fun e => no (.inr (.inr (.inr ⟨a,b,ha,e⟩))))
  have constant (b : J) : M.u x b * M.r y b * M.w x = M.w y := by
    have pr := ab y b (.inr rfl)
    unfold pair at pr
    have q := eq y b (.inr rfl)
    have r := eq x b (.inl rfl)
    have rev : M.r y b = M.v b * M.w y := by
      have e := congrArg (fun z : K => z * M.r y b) q
      grind
    calc
      _ = (M.u x b * M.v b * M.w x) * M.w y := by rw [rev]; grind
      _ = M.w y := by rw [r, Semiring.one_mul]
  have pk : (p:K) = 0 := (IsCharP.natCast_eq_zero_iff (α := K) p p).mpr (Nat.mod_self p)
  have zero := constant_sum l (fun b => M.u x b * M.r y b) (M.w x) (M.w y) constant
  unfold OffDiag at h
  rw [h, Semiring.zero_mul, len, Semiring.natCast_succ, pk, show (0:K) + 1 = 1 by grind,
    Semiring.one_mul] at zero
  have bad := ca y (.inr rfl)
  unfold pair at bad
  rw [← zero, Semiring.zero_mul] at bad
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
  | .ab a _ | .ca a | .abc a _ => a=0 ∨ a=1
  | .bc _ => True

def Test.accept (P : Board) : Test → Bool
  | .ab a b => P 0 0 == a && P 1 1 == b
  | .bc b => P 1 1 == b && P 2 2 == 0
  | .ca a => P 2 2 == 0 && P 0 0 == a
  | .abc a b => P 0 0 == a && P 1 1 == b && P 2 2 == 0

def Test.value (M : Slice K I) : Test → K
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

def Identities (M : Slice K I) (D : Column → K) (L : List (Board × K)) :=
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
theorem uniform [IsCharP K 5] (M : Slice K I) (h : OffDiag M 0 1 [0,1,2,3,4,5]) :
    ∃ m : Test, m.small ∧ m.value M ≠ 0 ∧
      ∀ (D : Column → K) (L : List (Board × K)),
        (∀ e ∈ L, Valid e.1) → Identities M D L →
        ∃ P, Valid P ∧ m.accept P = true ∧ ∀ i, D (P i) ≠ 0 := by
  have ex : ∃ m : Test, m.small ∧ m.value M ≠ 0 := by
    rcases nonvanishing (p:=5) (by decide) M 0 1 [0,1,2,3,4,5] rfl h with ⟨a,b,le,ne⟩|⟨b,ne⟩|⟨a,le,ne⟩|⟨a,b,le,ne⟩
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
