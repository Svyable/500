import Tensor

/-! Reduce the punctured Latin-square identity to sixteen signed integers. -/
namespace ThreeMarks
open Matrix Equiv Finset

def target (u v : Triple) : ℤ :=
  let (x,y,z) := u
  829440 * delta (x,y,z) v + 165888 *
    (delta (y,x,z) v + delta (x,z,y) v + delta (z,y,x) v +
     delta (y,z,x) v + delta (z,x,y) v)

def paint (s : Perm D) (u : Triple) : Triple := (s u.1, s u.2.1, s u.2.2)
def recolor (s : Perm D) : Perm (Board D) := piCongrRight fun _ => Equiv.mulLeft s

lemma paint_inj (s : Perm D) : Function.Injective (paint s) := by
  intro u v e
  simpa [paint] using congrArg (paint s.symm) e

lemma signed (s : Perm D) (p : Board D) : sg ℤ (recolor s p) = sg ℤ p := by
  change (∏ i, ((Perm.sign (s * p i) : ℤ) : ℤ)) = _
  simp only [sg, Perm.sign_mul, Units.val_mul, Int.cast_id, prod_mul_distrib, prod_const,
    card_univ, Fintype.card_fin]
  rcases Int.units_eq_one_or (Perm.sign s) with h | h <;> simp [h]

lemma weight_invariant (s : Perm D) (p q : Board D) :
    weight (recolor s p) (recolor s q) = weight p q := by
  rw [weight, weight, signed, signed]
  congr 1
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  change (if hole i j then 1 else (1 : M ℤ) (s (p i j)) (s (q j i))) = _
  simp [Matrix.one_apply]

theorem invariant (s : Perm D) (u v : Triple) :
    coeff u v = coeff (paint s u) (paint s v) := by
  unfold coeff
  refine Fintype.sum_equiv (recolor s) _ _ fun p => ?_
  refine Fintype.sum_equiv (recolor s) _ _ fun q => ?_
  have k (r : Board D) : key (recolor s r) = paint s (key r) := rfl
  simp only [weight_invariant, k, (paint_inj s).eq_iff]

lemma target_invariant (s : Perm D) (u v : Triple) :
    target (paint s u) (paint s v) = target u v := by
  rcases u with ⟨x,y,z⟩
  rcases v with ⟨a,b,c⟩
  simp [target, paint, delta]

def code (u : Triple) : ℕ := 4^u.1.val + 4^u.2.1.val + 4^u.2.2.val

lemma balance (p q : Board D) (h : weight p q ≠ 0) : code (key p) = code (key q) := by
  have outside (i j : D) (hn : ¬ hole i j) : p i j = q j i := by
    by_contra he
    apply h
    unfold weight
    suffices z : (∏ i, ∏ j, if hole i j then 1 else (1 : M ℤ) (p i j) (q j i)) = 0 by
      rw [z, mul_zero]
    apply prod_eq_zero (mem_univ i)
    apply prod_eq_zero (mem_univ j)
    simp [hn, he]
  let f : D → ℕ := fun x => 4^x.val
  have totals (r : Board D) : ∑ i, ∑ j, f (r i j) = ∑ _ : D, ∑ t, f t :=
    sum_congr rfl fun i _ => Equiv.sum_comp (r i) f
  have e : ∑ i, ∑ j, f (p i j) = ∑ i, ∑ j, f (q j i) := by
    rw [totals, sum_comm (f := fun i j => f (q j i)), totals]
  let g := fun i j => if hole i j then 0 else f (p i j)
  have ep (i j : D) : f (p i j) =
      (if j = i then (if i < 3 then f (p i i) else 0) else 0) + g i j := by
    by_cases e : j = i
    · subst j
      by_cases a : i < 3 <;> simp [g, hole, a]
    · simp [g, hole, e, Ne.symm e]
  have eq (i j : D) : f (q j i) =
      (if j = i then (if i < 3 then f (q i i) else 0) else 0) + g i j := by
    by_cases b : hole i j
    · obtain ⟨rfl,a⟩ := b
      simp [g, hole, a]
    · rw [← outside i j b]
      by_cases e : j = i
      · subst j
        simp [hole] at b
        simp [g, hole, not_lt.mpr b]
      · simp [g,b,e]
  conv_lhs at e => arg 2; ext i; arg 2; ext j; rw [ep]
  conv_rhs at e => arg 2; ext i; arg 2; ext j; rw [eq]
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true, add_left_inj] at e
  simpa [Fin.sum_univ_succ, key, code, f, add_assoc] using e

lemma zero_unbalanced (u v : Triple) (h : code u ≠ code v) : coeff u v = 0 := by
  unfold coeff
  refine sum_eq_zero fun p _ => sum_eq_zero fun q _ => ?_
  split
  · next e =>
      obtain ⟨rfl,rfl⟩ := e
      exact of_not_not (fun hn => h (balance p q hn))
  · rfl

def canonical : List Triple := [(0,0,0),(0,0,1),(0,1,0),(0,1,1),(0,1,2)]

lemma normalize (u : Triple) : ∃ s : Perm D, paint s u ∈ canonical := by
  rcases u with ⟨x,y,z⟩
  let r := swap x 0
  have rx : r x = 0 := swap_apply_left _ _
  by_cases hy : r y = 0
  · by_cases hz : r z = 0
    · exact ⟨r, by simp [paint, rx, hy, hz, canonical]⟩
    · have e : swap (r z) 1 0 = 0 := swap_apply_of_ne_of_ne (Ne.symm hz) (by decide)
      exact ⟨r.trans (swap (r z) 1), by simp [paint, rx, hy, e, canonical]⟩
  · let t := r.trans (swap (r y) 1)
    have tx : t x = 0 := by
      change swap (r y) 1 (r x) = 0
      rw [rx, swap_apply_of_ne_of_ne (Ne.symm hy) (by decide)]
    have ty : t y = 1 := swap_apply_left _ _
    by_cases h0 : t z = 0
    · exact ⟨t, by simp [paint, tx, ty, h0, canonical]⟩
    by_cases h1 : t z = 1
    · exact ⟨t, by simp [paint, tx, ty, h1, canonical]⟩
    have e0 : swap (t z) 2 0 = 0 := swap_apply_of_ne_of_ne (Ne.symm h0) (by decide)
    have e1 : swap (t z) 2 1 = 1 := swap_apply_of_ne_of_ne (Ne.symm h1) (by decide)
    exact ⟨t.trans (swap (t z) 2), by simp [paint, tx, ty, e0, e1, canonical]⟩

def samples : List (Triple × Triple) := [
  ((0, 0, 0),(0, 0, 0)),
  ((0, 0, 1),(0, 0, 1)),
  ((0, 0, 1),(0, 1, 0)),
  ((0, 0, 1),(1, 0, 0)),
  ((0, 1, 0),(0, 0, 1)),
  ((0, 1, 0),(0, 1, 0)),
  ((0, 1, 0),(1, 0, 0)),
  ((0, 1, 1),(0, 1, 1)),
  ((0, 1, 1),(1, 0, 1)),
  ((0, 1, 1),(1, 1, 0)),
  ((0, 1, 2),(0, 1, 2)),
  ((0, 1, 2),(0, 2, 1)),
  ((0, 1, 2),(1, 0, 2)),
  ((0, 1, 2),(1, 2, 0)),
  ((0, 1, 2),(2, 0, 1)),
  ((0, 1, 2),(2, 1, 0))]

def Sixteen : Prop := ∀ t ∈ samples, coeff t.1 t.2 = target t.1 t.2

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
lemma covered : ∀ u ∈ canonical, ∀ a b c : D, code u = code (a,b,c) →
    (u,(a,b,c)) ∈ samples := by decide +kernel

lemma target_zero (u v : Triple) (h : code u ≠ code v) : target u v = 0 := by
  rcases u with ⟨x,y,z⟩
  have e (w : Triple) (hw : code (x,y,z) = code w) : delta w v = 0 := by
    have : v ≠ w := fun eq => h (eq.symm ▸ hw)
    simp [delta, this]
  unfold target
  dsimp only
  rw [e _ rfl, e (y,x,z) (by unfold code; dsimp; omega),
    e (x,z,y) (by unfold code; dsimp; omega), e (z,y,x) (by unfold code; dsimp; omega),
    e (y,z,x) (by unfold code; dsimp; omega), e (z,x,y) (by unfold code; dsimp; omega)]
  ring

theorem to_count (h : Sixteen) : Count := by
  intro x y z v
  change coeff (x,y,z) v = target (x,y,z) v
  obtain ⟨s,hs⟩ := normalize (x,y,z)
  rw [invariant s, ← target_invariant s]
  generalize paint s (x,y,z) = u at *
  generalize paint s v = w
  rcases w with ⟨a,b,c⟩
  by_cases he : code u = code (a,b,c)
  · exact h (u,(a,b,c)) (covered u hs a b c he)
  · rw [zero_unbalanced _ _ he, target_zero _ _ he]

end ThreeMarks
#print axioms ThreeMarks.to_count
