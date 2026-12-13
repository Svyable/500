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
end ProofAtlas500.Plane12
