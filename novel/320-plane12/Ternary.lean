import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-! Order 12. An exterior point selects a partial parallel class in
each of three nine-point groups. A regular group has six lines of
its principal colour and three of each other colour. -/
namespace ProofAtlas500.Plane12
open Finset

set_option maxHeartbeats 8000000

/-- A count at one exterior point, measured relative to the most common colour. -/
structure Counts (t z p n : ℤ) : Prop where
  size : z + p + n = t
  zero : 0 ≤ z
  pos : 0 ≤ p ∧ p ≤ 1
  neg : 0 ≤ n ∧ n ≤ 1

private theorem aligned {t a b c u v w x y z : ℤ}
    (ht : 0 ≤ t ∧ t ≤ 3)
    (A : Counts t a u x) (B : Counts t b v y) (C : Counts t c w z)
    (h : (u+v+w-(x+y+z)) % 3 = 0) :
    a+b+c ≤ a*b + a*c + b*c + (u+v+w)*(x+y+z) := by
  obtain ⟨htl, htu⟩ := ht
  obtain ⟨_, _, _, _⟩ := A
  obtain ⟨_, _, _, _⟩ := B
  obtain ⟨_, _, _, _⟩ := C
  generalize hu : u+v+w = p at *
  generalize hx : x+y+z = n at *
  have hp : 0 ≤ p ∧ p ≤ 3 := by omega
  have hn : 0 ≤ n ∧ n ≤ 3 := by omega
  obtain ⟨hpl, hpu⟩ := hp
  by_cases he : p = n
  · subst n
    have hh : a+b+c = 3*t - 2*p := by omega
    have ha : a ≤ t := by omega
    have hb : b ≤ t := by omega
    have hc : c ≤ t := by omega
    have ha' : 0 ≤ a := by omega
    have hb' : 0 ≤ b := by omega
    have hc' : 0 ≤ c := by omega
    interval_cases t <;> interval_cases p <;> try omega
    all_goals interval_cases a <;> interval_cases b <;> interval_cases c <;> omega
  · have ha : a = t-1 := by omega
    have hb : b = t-1 := by omega
    have hc : c = t-1 := by omega
    have e : p*n = 0 := by
      rcases (show p = 0 ∨ n = 0 by omega) with h'|h' <;> simp [h']
    rw [ha, hb, hc, e]
    interval_cases t <;> omega

/-- When the three principal colours sum to one, the compensating
colour in the last group has multiplicity three. -/
private theorem shifted {t a b c u v w x y z : ℤ}
    (ht : 0 ≤ t ∧ t ≤ 3)
    (A : Counts t a u x) (B : Counts t b v y) (C : Counts t c w z)
    (h : (u+v+w-(x+y+z)+t) % 3 = 0) :
    3*z*(t-1) + 2*a*b ≤ 2*(a+b)*(t-1) + (a+b)*z := by
  obtain ⟨htl, htu⟩ := ht
  obtain ⟨_, _, _, _⟩ := A
  obtain ⟨_, _, _, _⟩ := B
  obtain ⟨_, _, _, _⟩ := C
  have ha : a ≤ t := by omega
  have hb : b ≤ t := by omega
  have ha' : 0 ≤ a := by omega
  have hb' : 0 ≤ b := by omega
  have hz : 0 ≤ z ∧ z ≤ 1 := by omega
  obtain ⟨hzl, hzu⟩ := hz
  interval_cases t <;> interval_cases a <;> interval_cases b <;> interval_cases z <;> omega

variable {P L : Type}

structure Measure (P : Type) where
  pts : Finset P
  weight : P → ℤ
  nonneg : ∀ i, 0 ≤ weight i
  scale : ℤ
  positive : 0 < scale

def mass (M : Measure P) (f : P → ℤ) : ℤ :=
  ∑ i ∈ M.pts, M.weight i * f i

def dot (M : Measure P) (f g : P → ℤ) : ℤ :=
  mass M fun i => f i * g i

def load (I : L → P → ℤ) (B : Finset L) (i : P) : ℤ :=
  ∑ l ∈ B, I l i

theorem mass_load {M : Measure P} {I : L → P → ℤ} {B : Finset L}
    (h : ∀ l ∈ B, mass M (I l) = 10*M.scale) :
    mass M (load I B) = B.card * (10*M.scale) := by
  unfold mass load
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact (Finset.sum_congr rfl h).trans (by simp)

theorem dot_load {M : Measure P} {I : L → P → ℤ} {A B : Finset L}
    (h : ∀ l ∈ A, ∀ k ∈ B, dot M (I l) (I k) = M.scale) :
    dot M (load I A) (load I B) = (A.card : ℤ) * (B.card : ℤ) * M.scale := by
  unfold dot mass load
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _l ∈ A, ∑ _k ∈ B, M.scale := by
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (h l hl)
    _ = _ := by simp [mul_assoc]


theorem dot_load_sum {M : Measure P} {I : L → P → ℤ} {A B : Finset L} :
    dot M (load I A) (load I B) =
      ∑ l ∈ A, ∑ k ∈ B, dot M (I l) (I k) := by
  unfold dot mass load
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Three colour fibres of the twelve internal secants of a single group.
The origin of the colours is shifted to put the largest fibre first. -/
structure Packet (L : Type) where
  Z : Finset L
  U : Finset L
  V : Finset L
  cz : Z.card = 6
  cu : U.card = 3
  cv : V.card = 3

def Member (A : Packet L) (S : Finset L) : Prop := S = A.Z ∨ S = A.U ∨ S = A.V

def Cross (M : Measure P) (I : L → P → ℤ) (A B : Packet L) : Prop :=
  ∀ S T, Member A S → Member B T → ∀ l ∈ S, ∀ k ∈ T, dot M (I l) (I k) = M.scale

structure Regular (M : Measure P) (I : L → P → ℤ) (t : P → ℤ) (A : Packet L) : Prop where
  shape : ∀ i ∈ M.pts, Counts (t i) (load I A.Z i) (load I A.U i) (load I A.V i)
  partners : dot M (load I A.U) (load I A.V) ≤ 3*M.scale

variable {M : Measure P} {I : L → P → ℤ} {t : P → ℤ} {A B C : Packet L}

private theorem cross_value (h : Cross M I A B) {S T} (a : Member A S) (b : Member B T) :
    dot M (load I S) (load I T) = (S.card : ℤ) * (T.card : ℤ) * M.scale :=
  dot_load (h S T a b)

def residue (I : L → P → ℤ) (A B C : Packet L) (i : P) : ℤ :=
  load I A.U i + load I B.U i + load I C.U i -
  (load I A.V i + load I B.V i + load I C.V i)

/-- In the aligned case, counting distinguished lines requires 180 units,
while cross-group pairs and opposite-colour pairs supply at most 171. -/
theorem no_aligned
    (hm : ∀ l, mass M (I l) = 10*M.scale) (ht : ∀ i ∈ M.pts, 0 ≤ t i ∧ t i ≤ 3)
    (rA : Regular M I t A) (rB : Regular M I t B) (rC : Regular M I t C)
    (ab : Cross M I A B) (ac : Cross M I A C) (bc : Cross M I B C)
    (h : ∀ i ∈ M.pts, residue I A B C i % 3 = 0) : False := by
  have key :
      mass M (load I A.Z) + mass M (load I B.Z) + mass M (load I C.Z) ≤
      dot M (load I A.Z) (load I B.Z) + dot M (load I A.Z) (load I C.Z) +
      dot M (load I B.Z) (load I C.Z) +
      dot M (load I A.U) (load I A.V) + dot M (load I B.U) (load I B.V) +
      dot M (load I C.U) (load I C.V) +
      dot M (load I A.U) (load I B.V) + dot M (load I A.V) (load I B.U) +
      dot M (load I A.U) (load I C.V) + dot M (load I A.V) (load I C.U) +
      dot M (load I B.U) (load I C.V) + dot M (load I B.V) (load I C.U) := by
    unfold dot mass
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' := aligned (ht i hi) (rA.shape i hi) (rB.shape i hi) (rC.shape i hi) (h i hi)
    linarith only [mul_le_mul_of_nonneg_left hi' (M.nonneg i)]
  have m (S : Finset L) := mass_load (M := M) (I := I) (B := S) (fun l _ => hm l)
  have zz {D E : Packet L} (g : Cross M I D E) :
      dot M (load I D.Z) (load I E.Z) = 36*M.scale := by
    rw [cross_value g (S := D.Z) (T := E.Z) (Or.inl rfl) (Or.inl rfl), D.cz, E.cz]
    norm_num
  have uv {D E : Packet L} (g : Cross M I D E) :
      dot M (load I D.U) (load I E.V) = 9*M.scale := by
    rw [cross_value g (S := D.U) (T := E.V) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)),
      D.cu, E.cv]
    norm_num
  have vu {D E : Packet L} (g : Cross M I D E) :
      dot M (load I D.V) (load I E.U) = 9*M.scale := by
    rw [cross_value g (S := D.V) (T := E.U) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)),
      D.cv, E.cu]
    norm_num
  rw [m, m, m, A.cz, B.cz, C.cz, zz ab, zz ac, zz bc, uv ab, vu ab, uv ac, vu ac,
      uv bc, vu bc] at key
  norm_num at key
  linarith only [key, rA.partners, rB.partners, rC.partners, M.positive]

private theorem total_dot (h : Cross M I A B) (r : Regular M I t B)
    {S : Finset L} (hs : Member A S) :
    dot M (load I S) t = (S.card : ℤ)*12*M.scale := by
  have eq : dot M (load I S) t = dot M (load I S) (load I B.Z) +
      dot M (load I S) (load I B.U) + dot M (load I S) (load I B.V) := by
    unfold dot mass
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    dsimp only
    rw [← (r.shape i hi).size]
    ring
  rw [eq, cross_value h hs (T := B.Z) (Or.inl rfl),
      cross_value h hs (T := B.U) (Or.inr (Or.inl rfl)),
      cross_value h hs (T := B.V) (Or.inr (Or.inr rfl)), B.cz, B.cu, B.cv]
  push_cast
  ring

private theorem flip_cross (h : Cross M I A B) : Cross M I B A := by
  intro S T hs ht l hl k hk
  rw [← h T S ht hs k hk l hl]
  unfold dot
  simp only [mul_comm]

theorem no_shifted
    (hm : ∀ l, mass M (I l) = 10*M.scale) (ht : ∀ i ∈ M.pts, 0 ≤ t i ∧ t i ≤ 3)
    (rA : Regular M I t A) (rB : Regular M I t B) (rC : Regular M I t C)
    (ab : Cross M I A B) (ac : Cross M I A C) (bc : Cross M I B C)
    (h : ∀ i ∈ M.pts, (residue I A B C i + t i) % 3 = 0) : False := by
  have key : 3 * dot M (load I C.V) t + 2 * dot M (load I A.Z) (load I B.Z) +
      2 * mass M (load I A.Z) + 2 * mass M (load I B.Z) ≤
      2 * dot M (load I A.Z) t + 2 * dot M (load I B.Z) t + 3 * mass M (load I C.V) +
      dot M (load I A.Z) (load I C.V) + dot M (load I B.Z) (load I C.V) := by
    unfold dot mass
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    have g := shifted (ht i hi) (rA.shape i hi) (rB.shape i hi) (rC.shape i hi) (h i hi)
    linarith only [mul_le_mul_of_nonneg_left g (M.nonneg i)]
  have m (S : Finset L) := mass_load (M := M) (I := I) (B := S) (fun l _ => hm l)
  have a : Member A A.Z := Or.inl rfl
  have b : Member B B.Z := Or.inl rfl
  have c : Member C C.V := Or.inr (Or.inr rfl)
  rw [total_dot (flip_cross ac) rA c, total_dot ac rC a, total_dot bc rC b,
    cross_value ab a b, cross_value ac a c, cross_value bc b c, m, m, m, A.cz, B.cz, C.cv] at key
  norm_num at key
  linarith only [key, M.positive]

def Packet.rev (D : Packet L) : Packet L :=
  ⟨D.Z, D.V, D.U, D.cz, D.cv, D.cu⟩

private theorem rev_cross (h : Cross M I A B) : Cross M I A.rev B.rev := by
  intro S T hs ht
  apply h S T
  · unfold Member at *
    exact hs.imp_right Or.symm
  · unfold Member at *
    exact ht.imp_right Or.symm

/-- The partner condition is symmetric after summing. -/
private theorem rev_shape (h : Regular M I t A) (i : P) (hi : i ∈ M.pts) :
    Counts (t i) (load I A.rev.Z i) (load I A.rev.U i) (load I A.rev.V i) := by
  obtain ⟨e, a, b, c⟩ := h.shape i hi
  exact ⟨by change load I A.Z i + load I A.V i + load I A.U i = t i; omega, a, c, b⟩

private theorem rev_regular (h : Regular M I t A) : Regular M I t A.rev := by
  refine ⟨rev_shape h, ?_⟩
  change dot M (load I A.V) (load I A.U) ≤ 3*M.scale
  have hh := h.partners
  unfold dot at *
  simpa only [mul_comm] using hh

/-- Any constant sum of principal colours is impossible. Integer weights
and a common positive scale include rational fractional class covers. -/
theorem no_regular_cover
    (hm : ∀ l, mass M (I l) = 10*M.scale) (ht : ∀ i ∈ M.pts, 0 ≤ t i ∧ t i ≤ 3)
    (rA : Regular M I t A) (rB : Regular M I t B) (rC : Regular M I t C)
    (ab : Cross M I A B) (ac : Cross M I A C) (bc : Cross M I B C)
    (d : ℤ) (h : ∀ i ∈ M.pts, (residue I A B C i + d*t i) % 3 = 0) : False := by
  have step (i) (hi : i ∈ M.pts) :
      (residue I A B C i + (d%3)*t i) % 3 = 0 := by
    rw [Int.add_emod, Int.mul_emod, Int.emod_emod]
    have q := h i hi
    rw [Int.add_emod, Int.mul_emod] at q
    exact q
  rcases (show d%3 = 0 ∨ d%3 = 1 ∨ d%3 = 2 by omega) with hd|hd|hd
  · apply no_aligned hm ht rA rB rC ab ac bc
    intro i hi
    simpa [hd] using step i hi
  · apply no_shifted hm ht rA rB rC ab ac bc
    intro i hi
    simpa [hd] using step i hi
  · apply no_shifted hm ht (rev_regular rA) (rev_regular rB) (rev_regular rC)
      (rev_cross ab) (rev_cross ac) (rev_cross bc)
    intro i hi
    have q := step i hi
    rw [hd] at q
    change (load I A.V i + load I B.V i + load I C.V i -
      (load I A.U i + load I B.U i + load I C.U i) + t i) % 3 = 0
    unfold residue at q
    omega

#print axioms no_regular_cover

#print axioms no_aligned
#print axioms no_shifted

/-! Incidence application. Only secants are needed. The remaining lines of
a projective plane are irrelevant. The structure records the three incidence
identities used below, so the result even applies to partial planes. -/
structure Arc (P L : Type) where
  marked : Finset P
  outside : Finset P
  sec : Finset L
  I : L → P → ℤ
  size : marked.card = 27
  exterior : outside.card = 130
  count : sec.card = 117
  apart : Disjoint marked outside
  binary : ∀ l x, I l x = 0 ∨ I l x = 1
  three : ∀ l, ∑ x ∈ marked, I l x = 3
  length : ∀ l, (∑ x ∈ marked, I l x) + (∑ x ∈ outside, I l x) = 13
  join : ∀ i ∈ outside, ∀ x ∈ marked, ∑ l ∈ sec, I l i * I l x = 1
  meet : ∀ l k, l ≠ k →
    (∑ x ∈ marked, I l x * I k x) + (∑ i ∈ outside, I l i * I k i) = 1

namespace Arc
variable (D : Arc P L)

def exteriorMeasure : Measure P := ⟨D.outside, fun _ => 1, by intros; decide, 1, by decide⟩

def overlap (l k : L) : ℤ := ∑ x ∈ D.marked, D.I l x * D.I k x

theorem outside_size (l : L) :
    mass D.exteriorMeasure (D.I l) = 10 * D.exteriorMeasure.scale := by
  have h := D.length l
  rw [D.three] at h
  simp only [mass, exteriorMeasure, one_mul, mul_one]
  omega

private theorem split_meet (l k : L) (h : l ≠ k) :
    dot D.exteriorMeasure (D.I l) (D.I k) = 1 - D.overlap l k := by
  simp only [dot, mass, exteriorMeasure, one_mul, overlap]
  have q := D.meet l k h
  omega

def Separate (F G : Packet L) : Prop :=
  ∀ S T, Member F S → Member G T → ∀ l ∈ S, ∀ k ∈ T, l ≠ k ∧ D.overlap l k = 0

theorem outside_cross {F G : Packet L} (h : D.Separate F G) :
    Cross D.exteriorMeasure D.I F G := by
  intro S T u v l hl k hk
  obtain ⟨hn, ho⟩ := h S T u v l hl k hk
  rw [D.split_meet l k hn, ho, sub_zero]
  rfl

def PairwiseMeeting (S : Finset L) : Prop :=
  ∀ l ∈ S, ∀ k ∈ S, l ≠ k → D.overlap l k = 1

private theorem load_nonneg (S : Finset L) (i : P) : 0 ≤ load D.I S i := by
  apply Finset.sum_nonneg
  intro l _
  have h := D.binary l i
  omega

private theorem minority_bound (S : Finset L) (h : D.PairwiseMeeting S)
    (i : P) (hi : i ∈ D.outside) : 0 ≤ load D.I S i ∧ load D.I S i ≤ 1 := by
  classical
  refine ⟨D.load_nonneg _ _, ?_⟩
  by_cases he : ∃ l ∈ S, D.I l i = 1
  · obtain ⟨l, hl, hli⟩ := he
    unfold load
    rw [Finset.sum_eq_single_of_mem l hl, hli]
    intro k hk hkl
    have hd := D.split_meet k l hkl
    rw [h k hk l hl hkl, sub_self] at hd
    simp only [dot, mass, exteriorMeasure, one_mul] at hd
    have hn (b : L) (j : P) : 0 ≤ D.I b j := by have := D.binary b j; omega
    have hle : D.I k i * D.I l i ≤ ∑ j ∈ D.outside, D.I k j * D.I l j :=
      Finset.single_le_sum (f := fun j => D.I k j * D.I l j)
        (fun j _ => mul_nonneg (hn _ _) (hn _ _)) hi
    rw [hd, hli, mul_one] at hle
    exact le_antisymm hle (hn k i)
  · have hz : load D.I S i = 0 := by
      apply Finset.sum_eq_zero
      intro l hl
      exact (D.binary l i).resolve_right fun g => he ⟨l, hl, g⟩
    omega

/-- Sum weights over the three marked points of a secant. -/
def traceOn (f : P → ℤ) (l : L) : ℤ := ∑ x ∈ D.marked, D.I l x * f x

def through (i : P) (f : L → ℤ) : ℤ := ∑ l ∈ D.sec, D.I l i * f l

theorem transfer (f : P → ℤ) (i : P) (hi : i ∈ D.outside) :
    D.through i (D.traceOn f) = ∑ x ∈ D.marked, f x := by
  unfold through traceOn
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [← Finset.sum_mul, D.join i hi x hx, one_mul]

variable [DecidableEq L]

def flag (S : Finset L) (l : L) : ℤ := if l ∈ S then 1 else 0

def inside (F : Packet L) (l : L) : ℤ := flag F.Z l + flag F.U l + flag F.V l

def signed (F : Packet L) (l : L) : ℤ := flag F.U l - flag F.V l

def number (F : Packet L) (i : P) : ℤ :=
  load D.I F.Z i + load D.I F.U i + load D.I F.V i

/-- The minority lines are each pairwise intersecting on the arc.
Every positive line intersects at least two negative ones there. -/
structure Layer (F : Packet L) (tr : L → ℤ) : Prop where
  sub : ∀ S, Member F S → S ⊆ D.sec
  up : D.PairwiseMeeting F.U
  dn : D.PairwiseMeeting F.V
  distinct : ∀ l ∈ F.U, ∀ k ∈ F.V, l ≠ k
  meetTwo : ∀ l ∈ F.U, 2 ≤ ∑ k ∈ F.V, D.overlap l k
  nine : ∃ f : P → ℤ, (∑ x ∈ D.marked, f x) = 9 ∧
    ∀ l ∈ D.sec, D.traceOn f l = 3 * inside F l + tr l

private theorem flag_count (i : P) {S : Finset L} (h : S ⊆ D.sec) :
    D.through i (flag S) = load D.I S i := by
  unfold through
  rw [← Finset.sum_subset h (f := fun l => D.I l i * flag S l)
    (by intro l _ hn; simp [flag, hn])]
  exact Finset.sum_congr rfl fun l hl => by simp [flag, hl]

variable {tr : L → ℤ} {F : Packet L}

private theorem inside_count (h : D.Layer F tr) (i : P) :
    D.through i (inside F) = D.number F i := by
  unfold number
  rw [← D.flag_count i (h.sub F.Z (Or.inl rfl)),
    ← D.flag_count i (h.sub F.U (Or.inr (Or.inl rfl))),
    ← D.flag_count i (h.sub F.V (Or.inr (Or.inr rfl)))]
  simp only [through, inside, mul_add, Finset.sum_add_distrib]

private theorem signed_count (h : D.Layer F tr) (i : P) :
    D.through i (signed F) = load D.I F.U i - load D.I F.V i := by
  rw [← D.flag_count i (h.sub F.U (Or.inr (Or.inl rfl))),
    ← D.flag_count i (h.sub F.V (Or.inr (Or.inr rfl)))]
  simp only [through, signed, mul_sub, Finset.sum_sub_distrib]

theorem nine_count (h : D.Layer F tr) (i : P) (hi : i ∈ D.outside) :
    3 * D.number F i + D.through i tr = 9 := by
  obtain ⟨f, hf, he⟩ := h.nine
  rw [← D.inside_count h i, ← hf, ← D.transfer f i hi]
  unfold through
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l hl => by rw [he l hl]; ring

private theorem to_regular (h : D.Layer F tr)
    (ht : ∀ i ∈ D.outside, D.number F i = t i) :
    Regular D.exteriorMeasure D.I t F := by
  constructor
  · intro i hi
    exact ⟨ht i hi, D.load_nonneg _ _, D.minority_bound _ h.up i hi, D.minority_bound _ h.dn i hi⟩
  · rw [dot_load_sum]
    have u (l) (hl : l ∈ F.U) : (∑ k ∈ F.V, dot D.exteriorMeasure (D.I l) (D.I k)) ≤ 1 := by
      calc
        _ = ∑ k ∈ F.V, (1 - D.overlap l k) :=
          Finset.sum_congr rfl fun k hk => D.split_meet l k (h.distinct l hl k hk)
        _ ≤ 1 := by
          rw [Finset.sum_sub_distrib]
          simp only [Finset.sum_const, F.cv, nsmul_eq_mul]
          have := h.meetTwo l hl
          norm_num
          omega
    exact (Finset.sum_le_sum u).trans (by simp [F.cu, exteriorMeasure])

/-- A ternary colouring of the marked points whose cross triples sum to
zero and whose three internal colour histograms are (6,3,3) up to rotation.
The q term records arbitrary multiples of three on individual secants. -/
def Ternary (A B C : Packet L) : Prop :=
  ∃ (f : P → ℤ) (q : L → ℤ) (a b c : ℤ),
    (∑ x ∈ D.marked, f x) % 3 = 0 ∧
    ∀ l ∈ D.sec, D.traceOn f l = signed A l + signed B l + signed C l +
      a*inside A l + b*inside B l + c*inside C l + 3*q l

/-- Obstruction to embedding a whole incidence class. The hypotheses beyond
the arc identities only constrain the traces on the 27 marked points. -/
theorem no_ternary_arc (htr : ∀ l ∈ D.sec, 0 ≤ tr l)
    (ha : D.Layer A tr) (hb : D.Layer B tr) (hc : D.Layer C tr)
    (ab : D.Separate A B) (ac : D.Separate A C) (bc : D.Separate B C)
    (colour : D.Ternary A B C) : False := by
  obtain ⟨f,q,a,b,c,hf,he⟩ := colour
  have eq {G : Packet L} (g : D.Layer G tr) (i : P) (hi : i ∈ D.outside) :
      D.number G i = D.number A i := by
    have h := D.nine_count g i hi
    have h' := D.nine_count ha i hi
    omega
  have bound (i : P) (hi : i ∈ D.outside) : 0 ≤ D.number A i ∧ D.number A i ≤ 3 := by
    have hn : 0 ≤ D.through i tr := by
      apply Finset.sum_nonneg
      intro l hl
      have h := D.binary l i
      exact mul_nonneg (by omega) (htr l hl)
    have h := D.nine_count ha i hi
    exact ⟨add_nonneg (add_nonneg (D.load_nonneg _ _) (D.load_nonneg _ _))
      (D.load_nonneg _ _), by omega⟩
  apply no_regular_cover D.outside_size bound
    (D.to_regular ha (eq ha)) (D.to_regular hb (eq hb)) (D.to_regular hc (eq hc))
    (D.outside_cross ab) (D.outside_cross ac) (D.outside_cross bc) (a+b+c)
  intro i hi
  have hsum : (∑ x ∈ D.marked, f x) =
      D.through i (signed A) + D.through i (signed B) + D.through i (signed C) +
      a*D.through i (inside A) + b*D.through i (inside B) + c*D.through i (inside C) +
      3*D.through i q := by
    rw [← D.transfer f i hi]
    unfold through
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [he l hl]
    ring
  rw [D.signed_count ha, D.signed_count hb, D.signed_count hc,
    D.inside_count ha, D.inside_count hb, D.inside_count hc, eq hb i hi, eq hc i hi] at hsum
  have hu : residue D.I A B C i + (a+b+c)*D.number A i =
      (∑ x ∈ D.marked, f x) - 3*D.through i q := by
    rw [hsum]
    unfold residue
    ring
  rw [hu]
  omega

#print axioms no_ternary_arc
end Arc


/-- If two subfamilies never occur together over the given line at
multiplicity one, they have at most sixteen members in total. -/
theorem singleton_bound
    (l : L) (S T : Finset L)
    (hm : mass M (I l) = 10 * M.scale)
    (hs : ∀ k ∈ S, dot M (I l) (I k) = M.scale)
    (ht : ∀ k ∈ T, dot M (I l) (I k) = M.scale)
    (hmom : dot M (I l) t = 12 * M.scale)
    (h : ∀ i ∈ M.pts, I l i ≠ 0 →
      0 ≤ I l i ∧ 1 ≤ t i ∧ load I S i ≤ t i ∧ load I T i ≤ t i ∧
        (t i = 1 → load I S i + load I T i ≤ 1)) :
    S.card + T.card ≤ 16 := by
  have aux (B : Finset L) (hb : ∀ k ∈ B, dot M (I l) (I k) = M.scale) :
      dot M (I l) (load I B) = (B.card : ℤ) * M.scale := by
    unfold dot mass load
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact (Finset.sum_congr rfl hb).trans (by simp)
  have key : dot M (I l) (load I S) + dot M (I l) (load I T) +
      2 * mass M (I l) ≤ 3 * dot M (I l) t := by
    unfold dot mass
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    by_cases he : I l i = 0
    · simp [he]
    obtain ⟨hp, h₁, h₂, h₃, h₄⟩ := h i hi he
    have h₅ : load I S i + load I T i + 2 ≤ 3 * t i := by omega
    linarith only [mul_le_mul_of_nonneg_left h₅ (mul_nonneg (M.nonneg i) hp)]
  rw [aux S hs, aux T ht, hm, hmom] at key
  by_contra hh
  have z : (16 : ℤ) < S.card + T.card := by omega
  linarith only [key, mul_lt_mul_of_pos_right z M.positive]

#print axioms singleton_bound


/-! Six possible histograms for a balanced colouring of an affine
nine-point group. The following test is separate from the regular proof.
The table at 0 is flat. Codes 1,2,3 are rotations of (6,3,3).
Codes 4 and 5 have a colour of multiplicity nine. -/
def freq (r : Fin 6) (j : Fin 3) : ℕ :=
  match r.val with
  | 0 => if j.val = 0 then 12 else 0
  | 1 => if j.val = 0 then 6 else 3
  | 2 => if j.val = 1 then 6 else 3
  | 3 => if j.val = 2 then 6 else 3
  | 4 => if j.val = 0 then 3 else if j.val = 1 then 9 else 0
  | _ => if j.val = 0 then 3 else if j.val = 2 then 9 else 0

def needed (i j : Fin 3) : Fin 3 := ⟨(6-i.val-j.val)%3, by omega⟩

def test (a b c : Fin 6) : Bool :=
  decide (∀ i j : Fin 3, freq a i > 0 →
    freq b j ≤ freq c (needed i j) + 4)

def mid (x : Fin 6) : Prop := 1 ≤ x.val ∧ x.val ≤ 3

instance (x : Fin 6) : Decidable (mid x) := by unfold mid; infer_instance

theorem profile_cases : ∀ a b c : Fin 6,
    (test a b c && test b c a && test c a b &&
    test a c b && test b a c && test c b a) = true →
    (a = 0 ∧ b = 0 ∧ c = 0) ∨ (mid a ∧ mid b ∧ mid c) := by
  decide +kernel

#print axioms profile_cases

/-- A projection of the weighted class incidence matrix onto one group.
Each split is into one colour and its complement. A middle histogram
also carries the minority-intersection data of the nine-point group. -/
structure Palette (M : Measure P) (I : L → P → ℤ) (t : P → ℤ) where
  code : Fin 6
  cell : Fin 3 → Finset L
  rest : Fin 3 → Finset L
  charge : P → ℤ
  size : ∀ j, (cell j).card = freq code j
  complement : ∀ j, (cell j).card + (rest j).card = 12
  split : ∀ i ∈ M.pts, ∀ j, load I (cell j) i + load I (rest j) i = t i
  single : ∀ i ∈ M.pts, t i = 1 → ∀ j, load I (cell j) i = 1 → charge i % 3 = j.val
  attained : ∀ i ∈ M.pts, t i = 1 → ∃ j, load I (cell j) i = 1
  rotate : mid code → ∃ (F : Packet L) (d : ℤ),
    Regular M I t F ∧ (∀ S, Member F S → ∃ j, S = cell j) ∧
    ∀ i ∈ M.pts, (charge i - (load I F.U i - load I F.V i + d*t i)) % 3 = 0

namespace Palette
variable {R S T : Palette M I t}

def Piece (R : Palette M I t) (s : Finset L) : Prop :=
  ∃ j, s = R.cell j ∨ s = R.rest j

def Across (R S : Palette M I t) : Prop :=
  ∀ U V, R.Piece U → S.Piece V → ∀ l ∈ U, ∀ k ∈ V, dot M (I l) (I k) = M.scale

theorem Across.flip (h : R.Across S) : S.Across R := by
  intro U V u v l hl k hk
  rw [← h V U v u k hk l hl]
  unfold dot
  simp only [mul_comm]

private theorem tag (a b c : Fin 3)
    (h : ((a.val : ℤ) + b.val + c.val) % 3 = 0) : needed a b = c := by
  apply Fin.ext
  change (6 - a.val - b.val) % 3 = c.val
  omega

def Balanced (R S T : Palette M I t) : Prop :=
  ∀ i ∈ M.pts, (R.charge i + S.charge i + T.charge i) % 3 = 0

theorem test_of (nn : ∀ l i, 0 ≤ I l i)
    (hm : ∀ l, mass M (I l) = 10*M.scale)
    (rs : R.Across S) (rt : R.Across T) (h : R.Balanced S T) :
    test R.code S.code T.code = true := by
  unfold test
  apply decide_eq_true
  intro a b ha
  let c := needed a b
  obtain ⟨l, hl⟩ := Finset.card_pos.mp (show 0 < (R.cell a).card by rw [R.size]; exact ha)
  have u := rs (R.cell a) (S.cell b) ⟨a, Or.inl rfl⟩ ⟨b, Or.inl rfl⟩ l hl
  have v := rt (R.cell a) (T.rest c) ⟨a, Or.inl rfl⟩ ⟨c, Or.inr rfl⟩ l hl
  have v' := rt (R.cell a) (T.cell c) ⟨a, Or.inl rfl⟩ ⟨c, Or.inl rfl⟩ l hl
  have moment : dot M (I l) t = 12 * M.scale := by
    have decomp : dot M (I l) t = dot M (I l) (load I (T.cell c)) +
        dot M (I l) (load I (T.rest c)) := by
      unfold dot mass
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      dsimp only
      rw [← T.split i hi c]
      ring
    have aux (B : Finset L) (hb : ∀ k ∈ B, dot M (I l) (I k) = M.scale) :
        dot M (I l) (load I B) = (B.card : ℤ) * M.scale := by
      unfold dot mass load
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact (Finset.sum_congr rfl hb).trans (by simp)
    rw [decomp, aux _ v', aux _ v, ← add_mul, ← Nat.cast_add, T.complement]
    norm_num
  have hb : (S.cell b).card + (T.rest c).card ≤ 16 := by
    apply singleton_bound l _ _ (hm l) u v moment
    intro i hi nz
    have pos (B : Finset L) : 0 ≤ load I B i := Finset.sum_nonneg fun k _ => nn k i
    have hu := Finset.single_le_sum (f := fun k => I k i) (fun k _ => nn k i) hl
    change I l i ≤ load I (R.cell a) i at hu
    have hn := nn l i
    have er := R.split i hi a
    have es := S.split i hi b
    have et := T.split i hi c
    have ar := pos (R.rest a)
    have bs := pos (S.rest b)
    have ct := pos (T.cell c)
    refine ⟨hn, by omega, by omega, by omega, ?_⟩
    intro ht
    by_cases hx : load I (S.cell b) i = 1
    · have hr := R.single i hi ht a (by omega)
      have hs := S.single i hi ht b hx
      obtain ⟨k, hk⟩ := T.attained i hi ht
      have hv := T.single i hi ht k hk
      have g := h i hi
      have eq : c = k := tag a b k (by omega)
      rw [← eq] at hk
      omega
    · omega
  have hs := S.size b
  have htc := T.complement c
  have hts := T.size c
  change freq S.code b ≤ freq T.code c + 4
  omega

private theorem packets {D E : Packet L} (h : R.Across S)
    (hd : ∀ U, Member D U → ∃ j, U = R.cell j)
    (he : ∀ V, Member E V → ∃ j, V = S.cell j) : Cross M I D E := by
  intro U V hu hv
  obtain ⟨i, hi⟩ := hd U hu
  obtain ⟨j, hj⟩ := he V hv
  exact h U V ⟨i, Or.inl hi⟩ ⟨j, Or.inl hj⟩

/-- For the six histogram types, every class cover forces all internal
lines to have colour sum zero, just like the transverse lines. -/
theorem flat (nn : ∀ l i, 0 ≤ I l i)
    (hm : ∀ l, mass M (I l) = 10*M.scale) (ht : ∀ i ∈ M.pts, 0 ≤ t i ∧ t i ≤ 3)
    (rs : R.Across S) (rt : R.Across T) (st : S.Across T) (h : R.Balanced S T) :
    R.code = 0 ∧ S.code = 0 ∧ T.code = 0 := by
  have cases := profile_cases R.code S.code T.code (by
    simp only [Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨test_of nn hm rs rt h,
      test_of nn hm st rs.flip (by intro i hi; have := h i hi; omega)⟩,
      test_of nn hm rt.flip st.flip (by intro i hi; have := h i hi; omega)⟩,
      test_of nn hm rt rs (by intro i hi; have := h i hi; omega)⟩,
      test_of nn hm rs.flip st (by intro i hi; have := h i hi; omega)⟩,
      test_of nn hm st.flip rt.flip (by intro i hi; have := h i hi; omega)⟩)
  rcases cases with g | ⟨r,s,u⟩
  · exact g
  obtain ⟨A,a,ha,eA,qA⟩ := R.rotate r
  obtain ⟨B,b,hb,eB,qB⟩ := S.rotate s
  obtain ⟨C,c,hc,eC,qC⟩ := T.rotate u
  exfalso
  apply no_regular_cover hm ht ha hb hc (packets rs eA eB) (packets rt eA eC)
    (packets st eB eC) (a+b+c)
  intro i hi
  have f := h i hi
  have g := qA i hi
  have j := qB i hi
  have k := qC i hi
  rw [add_mul, add_mul]
  unfold residue
  omega

#print axioms flat
end Palette


/-! Local check on AG(2,3). Pick two distinct points of colour zero
and use them as (0,0),(0,1) in an affine coordinate system. -/
namespace Nine

def s (a b c : ℕ) : ℕ := (a+b+c)%3

def directions (c d e f g h i : ℕ) : List (List ℕ) :=
  [[s 0 0 c, s d e f, s g h i],
   [s 0 d g, s 0 e h, s c f i],
   [s 0 e i, s 0 f g, s c d h],
   [s 0 f h, s 0 d i, s c e g]]

def good (ls : List (List ℕ)) (r : Fin 6) : Bool :=
  (ls.flatten.count 0 == freq r 0) &&
  (ls.flatten.count 1 == freq r 1) &&
  (ls.flatten.count 2 == freq r 2) &&
  (if mid r then
    ls.all fun row => (row.count 0 == 1 && row.count 1 == 1 && row.count 2 == 1) ||
      (row.count (r.val-1) == 3)
   else true)

set_option maxRecDepth 8192 in
theorem normalized : ∀ c d e f g h i : Fin 3,
    let tail := [c.val,d.val,e.val,f.val,g.val,h.val,i.val]
    tail.count 0 = 1 → tail.count 1 = 3 → tail.count 2 = 3 →
    ∃ r : Fin 6, good (directions c.val d.val e.val f.val g.val h.val i.val) r = true := by
  decide +kernel

#print axioms normalized
end Nine

end ProofAtlas500.Plane12
