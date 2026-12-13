import State
namespace ThreeMarks.DP
open Equiv Finset

def twist (s c : Perm D) : Perm (Perm D) := (Equiv.mulRight c).trans (Equiv.mulLeft s)
def twistQ (s c : Perm D) (t : Board D) : Perm (Board D) :=
  (Equiv.arrowCongr c.symm (Equiv.refl (Perm D))).trans
    (piCongrRight fun j => twist s (t j))

lemma twist_sg (s c p : Perm D) :
    sg1 (twist s c p) = (sg1 s * sg1 c) * sg1 p := by
  change sg1 (s * (p * c)) = _
  simp only [sg1, Perm.sign_mul, Units.val_mul]
  ring

lemma twistQ_sg (s c : Perm D) (t q : Board D) :
    sg ℤ (twistQ s c t q) = sg ℤ t * sg ℤ q := by
  change (∏ j, sg1 (twist s (t j) (q (c j)))) = (∏ j, sg1 (t j)) * ∏ j, sg1 (q j)
  simp only [twist_sg, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    Equiv.prod_comp c (fun j => sg1 (q j))]
  rcases Int.units_eq_one_or (Perm.sign s) with h | h <;> simp [sg1,h]

structure Rel (k : ℕ) (A B : Grid) (u v w z : Row) (s c : Perm D) (t : Board D) : Prop where
  fix : ∀ i : D, k ≤ i.val → ∀ j, t j i = i
  pre : ∀ i : D, i.val < k → ∀ j, A i j = s (B (t j i) (c j))
  pending : ∀ i : D, k ≤ i.val → i < 3 → c i = i ∧ u i = s (w i) ∧ v i = s (z i)

variable {k : ℕ} {A B : Grid} {u v w z : Row} {s c : Perm D} {t : Board D}

lemma Rel.future (h : Rel k A B u v w z s c t) (q : Board D) (i : D) (hi : k ≤ i.val) :
    (∑ p, term u v (twistQ s c t q) i p) = (sg1 s * sg1 c) * ∑ p, term w z q i p := by
  rw [mul_sum]
  symm
  refine Fintype.sum_equiv (twist s c) _ _ fun p => ?_
  have e (j : D) : twistQ s c t q j i = s (q (c j) i) := by
    change s (q (c j) (t j i)) = _
    rw [h.fix i hi]
  have g : gate i u (twist s c p) = gate i w p := by
    change gate i u (fun j => s (p (c j))) = _
    by_cases a : i < 3
    · obtain ⟨e1,e2,_⟩ := h.pending i hi a
      simp [gate, a, e1, e2, bit]
    · simp [gate,a]
  have a : agrees (twistQ s c t q) i (put i v (twist s c p)) = agrees q i (put i z p) := by
    refine Fintype.prod_equiv c _ _ fun j => ?_
    rw [e]
    change bit (put i v (fun j => s (p (c j))) j) _ = _
    by_cases b : i < 3
    · obtain ⟨e1,_,e2⟩ := h.pending i hi b
      have iff : i = c j ↔ i = j := by simpa only [e1] using (c.injective.eq_iff (a := i) (b := j))
      by_cases ij : i = j
      · subst j; simp [bit, put, hole, b, e1, e2]
      · simp [bit, put, hole, b, iff, ij]
    · simp [bit, put, hole, b]
  rw [term, term, twist_sg, g, a]
  ring

lemma Rel.past (h : Rel k A B u v w z s c t) (q : Board D) :
    (∏ i : D, if i.val < k then agrees (twistQ s c t q) i (A i) else 1) =
    (∏ i : D, if i.val < k then agrees q i (B i) else 1) := by
  simp only [agrees, ite_prod_one]
  rw [prod_comm, prod_comm (s := (univ : Finset D)) (t := univ) (f := fun i j =>
    if i.val < k then bit (B i j) (q j i) else 1)]
  refine Fintype.prod_equiv c _ _ fun j => Fintype.prod_equiv (t j) _ _ fun i => ?_
  by_cases a : i.val < k
  · have b : (t j i).val < k := by
      by_contra! bn
      have eq := (t j).injective (h.fix _ bn j)
      exact bn.not_gt (eq.symm ▸ a)
    rw [ite_eq_left a, ite_eq_left b, h.pre i a]
    change bit (s _) (s (q (c j) (t j i))) = _
    simp [bit]
  · rw [h.fix i (le_of_not_gt a)]
    simp [a]

def factorSign (k : ℕ) (s c : Perm D) (t : Board D) : ℤ :=
  sg ℤ t * ∏ i : D, if i.val < k then 1 else sg1 s * sg1 c

theorem symmetry (h : Rel k A B u v w z s c t) :
    F k A u v = factorSign k s c t * F k B w z := by
  unfold F
  rw [mul_sum]
  symm
  refine Fintype.sum_equiv (twistQ s c t) _ _ fun q => ?_
  have sep (L : Grid) (x y : Row) (r : Board D) :
      (∏ i, valAt k L x y r i) =
      (∏ i : D, if i.val < k then agrees r i (L i) else 1) *
      (∏ i : D, if i.val < k then 1 else ∑ p, term x y r i p) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    by_cases a : i.val < k <;> simp [a, valAt]
  have fut (i : D) :
      (if i.val < k then 1 else ∑ p, term u v (twistQ s c t q) i p) =
      (if i.val < k then 1 else sg1 s * sg1 c) *
      (if i.val < k then 1 else ∑ p, term w z q i p) := by
    split
    · simp
    · next a => exact h.future q i (le_of_not_gt a)
  rw [sep, sep, h.past, twistQ_sg, factorSign]
  simp only [fut, prod_mul_distrib]
  ring
end ThreeMarks.DP
