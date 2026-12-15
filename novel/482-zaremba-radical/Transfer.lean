module

public import Zaremba
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-!
# Descent from a multiple of the prescribed denominator

The two adjacent Euclidean remainders p,r have coefficient magnitudes u,v
and opposite signs. The determinant identity Q = p v + r u controls both
cross-products in the best-approximation argument.
-/
namespace ProofAtlas500.Transfer
open ProofAtlas500.Zaremba

private structure Frame (Q A p r u v : ℕ) (X : ZMod Q) : Prop where
  total : Q = p*v + r*u
  pos : 0 < v
  mono : u ≤ v
  sorted : r < p
  sign : X = A ∨ X = -↑A
  left : X * ↑u = -↑p
  right : X * ↑v = ↑r

variable {Q A p r u v k y e : ℕ} {X : ZMod Q}

private theorem first (h : A < Q) : Frame Q A Q A 0 1 (↑A) :=
  ⟨by simp, by decide, by decide, h, .inl rfl, by simp, by simp⟩

private theorem Frame.next (f : Frame Q A p r u v X) (hr : 0 < r) :
    Frame Q A r (p%r) v (u + p/r*v) (-X) := by
  have eq := Nat.div_add_mod p r
  have h := Nat.div_pos f.sorted.le hr
  refine ⟨?_,by have := Nat.mul_pos h f.pos; omega,?_,Nat.mod_lt _ hr,?_,?_,?_⟩
  · calc
      Q = (r*(p/r)+p%r)*v + r*u := by rw [eq,f.total]
      _ = _ := by ring
  · exact (Nat.le_mul_of_pos_left _ h).trans (Nat.le_add_left _ _)
  · rcases f.sign with h|h
    · exact .inr (congrArg Neg.neg h)
    · left; rw [h,neg_neg]
  · rw [neg_mul,f.right]
  · have ec := congrArg (fun t : ℕ => (t : ZMod Q)) eq
    simp only [Nat.cast_add,Nat.cast_mul] at ec
    rw [Nat.cast_add,Nat.cast_mul,neg_mul,mul_add,mul_left_comm X,f.left,f.right]
    rw [← ec]
    ring

/-- A signed residue realized with a smaller coefficient than the next convergent
cannot improve on the current remainder. -/
private theorem best {w s : ℕ} (g : Frame Q A r s v w (-X))
    (hl : X * ↑v = ↑r) (hy : 0 < y) (hyv : v ≤ y) (hyw : y < w)
    (he : X * ↑y = ↑e ∨ X * ↑y = -↑e) : r ≤ e := by
  by_contra! er
  have hr : 0 < r := by omega
  have ly : r*y < Q := by
    rw [g.total]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hyw hr) (Nat.le_add_right _ _)
  have ew : e*w < Q := by
    rw [g.total]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right er g.pos) (Nat.le_add_right _ _)
  rcases he with h|h
  · have ce : ((r*y : ℕ) : ZMod Q) = ↑(e*v) := by
      rw [Nat.cast_mul,Nat.cast_mul,← hl,← h]
      ring
    have ev : e*v < Q := (Nat.mul_le_mul_left _ g.mono).trans_lt ew
    have eq := ((ZMod.natCast_eq_natCast_iff _ _ Q).mp ce).eq_of_lt_of_lt ly ev
    exact (ne_of_gt ((Nat.mul_le_mul_left _ hyv).trans_lt
      (Nat.mul_lt_mul_of_pos_right er hy))) eq
  · have ce : ((s*y : ℕ) : ZMod Q) = ↑(e*w) := by
      rw [Nat.cast_mul,Nat.cast_mul,← g.right,neg_mul,← neg_neg (↑e : ZMod Q),← h]
      ring
    have sy : s*y < Q := (Nat.mul_le_mul_right _ g.sorted.le).trans_lt ly
    have eq := ((ZMod.natCast_eq_natCast_iff _ _ Q).mp ce).eq_of_lt_of_lt sy ew
    have zero : ((r*y+e*v : ℕ) : ZMod Q) = 0 := by
      rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,← hl,← neg_neg (↑e : ZMod Q),← h]
      ring
    have lo := Nat.le_of_dvd (by have := Nat.mul_pos hr hy; omega : 0 < r*y+e*v)
      ((ZMod.natCast_eq_zero_iff _ _).mp zero)
    have high : (r*y+e*v)*w = Q*y := by
      calc
        _ = r*w*y + (e*w)*v := by ring
        _ = Q*y := by rw [← eq,g.total]; ring
    exact (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_left hyw (by omega : 0 < Q)))
      (high ▸ Nat.mul_le_mul_right w lo)

/-- Strict lower bound for a signed residue at a smaller positive coefficient. -/
def Gap (Q A B : ℕ) : Prop :=
  ∀ y e : ℕ, 0 < y → y < Q → (A*y ≡ e [MOD Q] ∨ A*y+e ≡ 0 [MOD Q]) →
    Q < B*e*y

private theorem lower_aux (f : Frame Q A p r u v X)
    (cop : r.Coprime p) (hr : 0 < r) (hy : v ≤ y) (hQ : y < Q)
    (he : (A : ZMod Q) * ↑y = ↑e ∨ (A : ZMod Q) * ↑y = -↑e)
    (digits : ∀ d ∈ quotients p r, d ≤ k) : Q < (k+2)*e*y := by
  induction r using Nat.strong_induction_on generalizing p u v X with
  | ind r ih =>
    rw [quotients, ite_eq_right hr.ne'] at digits
    have g := f.next hr
    by_cases cut : y < u + p/r*v
    · have he' : X * ↑y = ↑e ∨ X * ↑y = -↑e := by
        rcases f.sign with h|h
        · rwa [h]
        · rw [h,neg_mul]
          rcases he with h|h
          · right; rw [h]
          · left; rw [h,neg_neg]
      have le := best g f.right (f.pos.trans_le hy) hy cut he'
      have ep := Nat.lt_mul_of_div_lt (Nat.lt_succ_of_le (digits _ List.mem_cons_self)) hr
      calc
        Q = p*v + r*u := f.total
        _ < ((k+1)*r)*v + r*v := Nat.add_lt_add_of_lt_of_le
          (Nat.mul_lt_mul_of_pos_right ep f.pos) (Nat.mul_le_mul_left r f.mono)
        _ = (k+2)*r*v := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ le) hy
    · have co : (p%r).Coprime r := by
        unfold Nat.Coprime at cop ⊢
        rwa [← Nat.gcd_rec]
      have hn : 0 < p%r := by
        by_contra! ht
        have H := g.total
        rw [show p%r=0 by omega,Nat.coprime_zero_left] at co
        rw [show p%r=0 by omega,zero_mul,add_zero,co,one_mul] at H
        rw [co] at cut
        omega
      exact ih _ g.sorted g co hn (by omega) (fun d hd => digits d (List.mem_cons_of_mem _ hd))

theorem lower (ha : 0 < A) (lt : A < Q) (cop : A.Coprime Q)
    (digits : ∀ d ∈ quotients Q A, d ≤ k) : Gap Q A (k+2) := by
  intro y e hy hyQ h
  apply lower_aux (first lt) cop ha hy hyQ _ digits
  rcases h with h|h
  · left
    rw [← Nat.cast_mul]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  · right
    apply eq_neg_of_add_eq_zero_left
    rw [← Nat.cast_mul,← Nat.cast_add]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.modEq_zero_iff_dvd.mp h)

private theorem upper {B : ℕ} (gap : Gap Q A B) (f : Frame Q A p r u v X) :
    ∀ d ∈ quotients p r, d ≤ B-1 := by
  induction r using Nat.strong_induction_on generalizing p u v X with
  | ind r ih =>
    by_cases hr : r = 0
    · rw [quotients,ite_eq_left hr]
      simp
    rw [quotients,ite_eq_right hr]
    intro d hd
    rcases List.mem_cons.mp hd with rfl|hd
    · have vQ : v < Q := calc
        v = 1*v := by simp
        _ < p*v := Nat.mul_lt_mul_of_pos_right (by have := f.sorted; omega) f.pos
        _ ≤ Q := by rw [f.total]; exact Nat.le_add_right _ _
      have h := f.right
      have g : Q < B*r*v := by
        apply gap v r f.pos vQ
        rcases f.sign with eq|eq
        · left
          rw [eq,← Nat.cast_mul] at h
          exact (ZMod.natCast_eq_natCast_iff _ _ _).mp h
        · right
          rw [eq,neg_mul] at h
          apply Nat.modEq_zero_iff_dvd.mpr
          apply (ZMod.natCast_eq_zero_iff _ _).mp
          rw [Nat.cast_add,Nat.cast_mul,← h,add_neg_cancel]
      have lo : p/r*r*v ≤ Q := by
        rw [f.total]
        exact (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)).trans (Nat.le_add_right _ _)
      have : p/r < B := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_mul_lt_mul_right (lo.trans_lt g))
      omega
    · exact ih _ (Nat.mod_lt p (Nat.pos_of_ne_zero hr)) (f.next (Nat.pos_of_ne_zero hr)) _ hd

private theorem divide_gap {q t B : ℕ} (ht : 0 < t) (gap : Gap (t*q) A B) :
    Gap q (A%q) (t*B) := by
  intro y e hy hyq he
  have c := (Nat.mod_modEq A q).mul_right y
  have h : t*q < B*(t*e)*(t*y) := by
    apply gap (t*y) (t*e) (Nat.mul_pos ht hy) (Nat.mul_lt_mul_of_pos_left hyq ht)
    rw [mul_left_comm A]
    rcases he with h|h
    · exact .inl ((c.symm.trans h).mul_left' t)
    · right
      rw [← Nat.left_distrib]
      simpa only [Nat.mul_zero] using (((c.symm.add_right e).trans h).mul_left' t)
  apply Nat.lt_of_mul_lt_mul_left (a := t)
  convert h using 1
  ring

/-- A bounded-digit numerator at a multiple gives one at the original denominator.
The new numerator is just its residue. -/
theorem descend {q t : ℕ} (hq : 2 ≤ q) (ht : 0 < t) (h : Bound (t*q) k) :
    Bound q (t*(k+2)-1) := by
  obtain ⟨A,ha,lt,cop,digits⟩ := h
  have cop' := cop.of_dvd_right (Nat.dvd_mul_left q t)
  have co : (A%q).Coprime q := by
    unfold Nat.Coprime
    rw [← Nat.gcd_rec]
    exact cop'.symm
  have pos : 1 ≤ A%q := by
    by_contra! hn
    rw [show A%q=0 by omega,Nat.coprime_zero_left] at co
    omega
  have hl := Nat.mod_lt A (by omega : q > 0)
  exact ⟨_,pos,hl,co,upper (divide_gap ht (lower ha lt cop digits)) (first hl)⟩

end ProofAtlas500.Transfer
