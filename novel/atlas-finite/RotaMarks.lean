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

/-- Each test prescribes a subset of the three chosen cells. -/
inductive Test (J : Type) where
  | ab (a b : J)
  | bc (b : J)
  | ca (a : J)
  | abc (a b : J)

def Test.small (x y : J) : Test J → Prop
  | .ab a _ | .ca a | .abc a _ => a=x ∨ a=y
  | .bc _ => True

abbrev Grid (J : Type) := J → J → J
def Permutes (P : Grid J) := ∀ r i j, P i r = P j r → i=j

def Test.accept [DecidableEq J] (cells : Fin 3 → J) (c : J) (P : Grid J) : Test J → Bool
  | .ab a b => decide (P (cells 0) (cells 0) = a ∧ P (cells 1) (cells 1) = b)
  | .bc b => decide (P (cells 1) (cells 1) = b ∧ P (cells 2) (cells 2) = c)
  | .ca a => decide (P (cells 2) (cells 2) = c ∧ P (cells 0) (cells 0) = a)
  | .abc a b => decide (P (cells 0) (cells 0) = a ∧ P (cells 1) (cells 1) = b ∧
      P (cells 2) (cells 2) = c)

def Test.value (M : Slice K J) : Test J → K
  | .ab a b => pair (M.u a b) (M.r a b)
  | .bc b => pair (M.v b) (M.s b)
  | .ca a => pair (M.w a) (M.t a)
  | .abc a b => score M a b

/-- Signed counts with fixed labels, reduced in K. -/
structure Counts (K : Type) where
  d : K
  same : K
  diff : K
  aaa : K
  aab : K
  abc : K

/-- Integer count relations after cancelling p, then mapping to K. -/
def Counts.laws (N : Counts K) (q : K) :=
  N.same = q*N.d ∧ N.diff = (q-1)*N.d ∧ (q-1)*N.aaa = q*N.d ∧
  (q-1)*N.aab = (q-2)*N.d ∧ (q-1)*N.abc = N.diff - 2*N.aab

def Counts.two (N : Counts K) (z : K) := 2*(N.diff + (N.same-N.diff)*z)

def Counts.three (N : Counts K) (P H : K) :=
  2*N.abc + 2*(N.aab-N.abc)*P + (N.aaa-3*N.aab+2*N.abc)*H

/-- Twice the trace expression avoids dividing by two. -/
def Test.trace2 (N : Counts K) (M : Slice K J) : Test J → K
  | .ab a b => N.two (M.u a b * M.r a b)
  | .bc b => N.two (M.v b * M.s b)
  | .ca a => N.two (M.w a * M.t a)
  | .abc a b => N.three (M.u a b*M.r a b + M.v b*M.s b + M.w a*M.t a)
      (M.u a b*M.v b*M.w a + M.t a*M.s b*M.r a b)

theorem normalize {p : Nat} [IsCharP K p] (N : Counts K) (laws : N.laws (p:K))
    (M : Slice K J) (m : Test J) :
    m.trace2 N M = 2 * (-N.d * m.value M) := by
  have pk : (p:K) = 0 := (IsCharP.natCast_eq_zero_iff (α := K) p p).mpr (Nat.mod_self p)
  rw [pk] at laws
  obtain ⟨hs,hd,he,ht,hu⟩ := laws
  have two (z : K) : N.two z = 2 * (-N.d * (1-z)) := by
    unfold Counts.two
    grind
  have three (P H : K) : N.three P H = 2 * (-N.d * (3*P-5-2*H)) := by
    unfold Counts.three
    grind
  cases m with
  | ab a b => exact two _
  | bc b => exact two _
  | ca a => exact two _
  | abc a b => exact three _ _

def product (D : (J → J) → K) (P : Grid J) : List J → K
  | [] => 1
  | i::is => D (P i) * product D P is

theorem product_zero (D : (J → J) → K) (P : Grid J) (l : List J) (i : J)
    (mem : i ∈ l) (zero : D (P i) = 0) : product D P l = 0 := by
  induction l with
  | nil => contradiction
  | cons j l ih =>
    rcases List.mem_cons.mp mem with rfl|h
    · rw [product,zero,Semiring.zero_mul]
    · rw [product,ih h,Semiring.mul_zero]

variable [DecidableEq J]

/-- Weights absorb the row signs and the inverse product of basis determinants. -/
def marked (l : List J) (cells : Fin 3 → J) (c : J)
    (D : (J → J) → K) (m : Test J) : List (Grid J × K) → K
  | [] => 0
  | (P,z)::tail => (if m.accept cells c P then z * product D P l else 0) +
      marked l cells c D m tail

def Identities (M : Slice K J) (N : Counts K) (x y : J) (l : List J)
    (cells : Fin 3 → J) (c : J) (D : (J → J) → K) (L : List (Grid J × K)) :=
  ∀ m : Test J, m.small x y → 2 * marked l cells c D m L = m.trace2 N M

theorem witness (l : List J) (full : ∀ i, i ∈ l) (cells : Fin 3 → J) (c : J)
    (D : (J → J) → K) (m : Test J) (L : List (Grid J × K))
    (v : ∀ e ∈ L, Permutes e.1) (ne : marked l cells c D m L ≠ 0) :
    ∃ P, Permutes P ∧ m.accept cells c P = true ∧ ∀ i, D (P i) ≠ 0 := by
  induction L with
  | nil => exact False.elim (ne rfl)
  | cons e tail ih =>
    obtain ⟨P,z⟩ := e
    by_cases rest : marked l cells c D m tail = 0
    · rw [marked, rest, Semiring.add_zero] at ne
      split at ne
      · rename_i ok
        refine ⟨P, v (P,z) (by simp), ok, ?_⟩
        intro i zero
        apply ne
        rw [product_zero D P l i (full i) zero, Semiring.mul_zero]
      · exact False.elim (ne rfl)
    · exact ih (fun w hw => v w (List.mem_cons_of_mem _ hw)) rest

/-- The successful mask is selected before seeing the column determinant or
the weighted boards. Only the count laws and raw trace identities are inputs. -/
theorem uniform_p {p : Nat} [IsCharP K p] (hp : 2 < p)
    (M : Slice K J) (x y : J) (l : List J) (len : l.length = p+1) (full : ∀ i, i ∈ l)
    (h : OffDiag M x y l) (cells : Fin 3 → J) (c : J) :
    ∃ m : Test J, m.small x y ∧ m.value M ≠ 0 ∧
      ∀ N : Counts K, N.laws (p:K) → N.d ≠ 0 →
      ∀ (D : (J → J) → K) (L : List (Grid J × K)),
        (∀ e ∈ L, Permutes e.1) → Identities M N x y l cells c D L →
        ∃ P, Permutes P ∧ m.accept cells c P = true ∧ ∀ i, D (P i) ≠ 0 := by
  have ex : ∃ m : Test J, m.small x y ∧ m.value M ≠ 0 := by
    rcases nonvanishing hp M x y l len h with ⟨a,b,le,ne⟩|⟨b,ne⟩|⟨a,le,ne⟩|⟨a,b,le,ne⟩
    · exact ⟨.ab a b,le,ne⟩
    · exact ⟨.bc b,trivial,ne⟩
    · exact ⟨.ca a,le,ne⟩
    · exact ⟨.abc a b,le,ne⟩
  obtain ⟨m,sm,ne⟩ := ex
  refine ⟨m,sm,ne,?_⟩
  intro N laws nz D L v eq
  apply witness l full cells c D m L v
  intro zero
  have e := eq m sm
  rw [zero,Semiring.mul_zero, normalize N laws] at e
  have odd : (2:K) ≠ 0 := by
    intro bad
    have ht := (IsCharP.ofNat_eq_zero_iff (α := K) p 2).mp bad
    rw [Nat.mod_eq_of_lt hp] at ht
    contradiction
  have cancel := (Field.of_mul_eq_zero e.symm).resolve_left odd
  have bad := (Field.of_mul_eq_zero cancel).resolve_right ne
  grind

def sixCounts (K : Type) [Field K] : Counts K :=
  ⟨1327104,6635520,5308416,1658880,995328,829440⟩

def firstThree (i : Fin 3) : I := ⟨i.val,by omega⟩

theorem uniform [IsCharP K 5] (M : Slice K I) (h : OffDiag M 0 1 [0,1,2,3,4,5]) :
    ∃ m : Test I, m.small 0 1 ∧ m.value M ≠ 0 ∧
      ∀ (D : Column → K) (L : List (Board × K)),
        (∀ e ∈ L, Valid e.1) →
        Identities M (sixCounts K) 0 1 [0,1,2,3,4,5] firstThree 0 D L →
        ∃ P, Valid P ∧ m.accept firstThree 0 P = true ∧ ∀ i, D (P i) ≠ 0 := by
  have full : ∀ i : I, i ∈ [0,1,2,3,4,5] := by intro i; simp; omega
  obtain ⟨m,sm,ne,go⟩ := uniform_p (p:=5) (by decide) M 0 1 [0,1,2,3,4,5] rfl full h firstThree 0
  have laws : (sixCounts K).laws ((5:Nat):K) := by
    rw [show ((5:Nat):K) = 0 from (IsCharP.natCast_eq_zero_iff (α := K) 5 5).mpr rfl]
    unfold Counts.laws sixCounts
    grind
  have nz : (sixCounts K).d ≠ 0 := by
    change (1327104:K) ≠ 0
    intro bad
    have := (IsCharP.ofNat_eq_zero_iff (α := K) 5 1327104).mp bad
    contradiction
  exact ⟨m,sm,ne,go (sixCounts K) laws nz⟩

#print axioms normalize
#print axioms witness
#print axioms uniform_p
#print axioms uniform
end Atlas.Rota.Marks
