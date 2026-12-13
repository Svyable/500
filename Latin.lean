module

public import Transfer
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

namespace PrimeRota
open ThreeMarks Equiv Finset
open scoped Classical

@[ext] structure Latin (I : Type) where
  row : Board I
  col : Board I
  agree : ∀ i j, row i j = col j i

namespace Latin
variable {I : Type} [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
theorem byRow {L M : Latin I} (h : ∀ i j, L.row i j = M.row i j) : L = M := by
  apply Latin.ext
  · exact funext fun i => Equiv.ext (h i)
  · exact funext fun j => Equiv.ext fun i => by rw [← L.agree, ← M.agree, h]

noncomputable instance : Fintype (Latin I) :=
  Fintype.ofInjective Latin.row (fun _ _ e => by apply byRow; intro i j; rw [e])

def score (L : Latin I) : ℤ := sg ℤ L.row * sg ℤ L.col

def move (L : Latin I) (r c s : Perm I) : Latin I where
  row i := s * L.row (r i) * c
  col j := s * L.col (c j) * r
  agree i j := by simp [Perm.mul_apply, L.agree]

def action (r c s : Perm I) : Perm (Latin I) where
  toFun L := L.move r c s
  invFun L := L.move r⁻¹ c⁻¹ s⁻¹
  left_inv L := by apply byRow; intro i j; simp [move]
  right_inv L := by apply byRow; intro i j; simp [move]

lemma even_sign (he : Even (Fintype.card I)) (r : Perm I) :
    ((Perm.sign r : ℤ) ^ Fintype.card I) = 1 := by
  have e : (Perm.sign r : ℤ) * (Perm.sign r : ℤ) = 1 := by
    change ((Perm.sign r * Perm.sign r : ℤˣ) : ℤ) = 1
    exact congrArg Units.val (show Perm.sign r * Perm.sign r = 1 by
      calc
        _ = Perm.sign r⁻¹ * Perm.sign r := by rw [Perm.sign_inv]
        _ = 1 := by rw [← map_mul, inv_mul_cancel, map_one])
  obtain ⟨m,hm⟩ := he
  rw [hm, pow_add, ← mul_pow, e, one_pow]

lemma score_move (he : Even (Fintype.card I)) (L : Latin I) (r c s : Perm I) :
    (L.move r c s).score = L.score := by
  have fact (a : Board I) (t u : Perm I) :
      sg ℤ (fun i => s * a (t i) * u) = sg ℤ a := by
    simp only [sg, Int.cast_id, map_mul, Units.val_mul, prod_mul_distrib,
      prod_const, card_univ, even_sign he, one_mul, mul_one]
    exact Equiv.prod_comp t (fun i => (Perm.sign (a i) : ℤ))
  unfold score
  exact congrArg₂ (· * ·) (fact L.row r c) (fact L.col c r)

noncomputable def mass (P : Latin I → Prop) : ℤ :=
  ∑ L : Latin I, if P L then L.score else 0

lemma mass_equiv (he : Even (Fintype.card I)) {P Q : Latin I → Prop} (r c s : Perm I)
    (h : ∀ L, P L ↔ Q (L.move r c s)) : mass P = mass Q := by
  unfold mass
  refine Fintype.sum_equiv (action r c s) _ _ fun L => ?_
  change (if P L then L.score else 0) = if Q (L.move r c s) then (L.move r c s).score else 0
  simp only [score_move he, h]

lemma marginal {J : Type} [Fintype J] (P : Latin I → Prop) (f : Latin I → J) :
    mass P = ∑ x : J, mass (fun L => P L ∧ f L = x) := by
  unfold mass
  rw [sum_comm]
  refine sum_congr rfl fun L _ => ?_
  by_cases h : P L <;> simp [h]

end Latin

variable {p : ℕ} [hp : Fact p.Prime]

/-- Sum a constant-on-orbits weight by keeping just fixed points. -/
theorem cyclic_sum {X : Type} [Fintype X] (u : ZMod p → X → X)
    (id : ∀ x, u 0 x = x) (comp : ∀ a b x, u (a+b) x = u a (u b x))
    (w : X → ZMod p) (inv : ∀ a x, w (u a x) = w x) :
    ∑ x, w x = ∑ x, if ∀ a, u a x = x then w x else 0 := by
  classical
  let fixed (x : X) := ∀ a, u a x = x
  suffices h : ∀ s : Finset X, (∀ x ∈ s, ∀ a, u a x ∈ s) →
      ∑ x ∈ s, w x = ∑ x ∈ s, if fixed x then w x else 0 from h univ (by simp)
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro closed
    by_cases hall : ∀ x ∈ s, fixed x
    · exact sum_congr rfl fun x hx => (ite_eq_left (hall x hx)).symm
    obtain ⟨x,k⟩ := not_forall.mp hall
    obtain ⟨hx,nf⟩ := not_imp.mp k
    have inj : Function.Injective (fun a => u a x) := by
      intro a b e
      by_contra n
      have f : u (a-b) x = x := by
        rw [sub_eq_neg_add, comp, show u a x = u b x from e, ← comp, neg_add_cancel, id]
      apply nf
      intro t
      obtain ⟨m,hm⟩ := ZMod.natCast_zmod_surjective (t / (a-b))
      have k : ∀ j : ℕ, u (j * (a-b)) x = x := by
        intro j
        induction j with
        | zero => simp [id]
        | succ j hj => rw [Nat.cast_succ, add_mul, one_mul, comp, f, hj]
      simpa only [hm, div_mul_cancel₀ _ (sub_ne_zero.mpr n)] using k m
    let o := univ.image (fun a => u a x)
    have sub : o ⊆ s := by
      intro y hy
      obtain ⟨a,_,rfl⟩ := mem_image.mp hy
      exact closed _ hx a
    have mem : x ∈ o := mem_image.mpr ⟨0,mem_univ _,id x⟩
    have ss : s \ o ⊂ s := ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hx)).2 mem⟩
    have cl : ∀ y ∈ s \ o, ∀ a, u a y ∈ s \ o := by
      intro y hy a
      obtain ⟨ys,yo⟩ := mem_sdiff.mp hy
      refine mem_sdiff.mpr ⟨closed y ys a, fun bad => yo ?_⟩
      obtain ⟨b,_,hb⟩ := mem_image.mp bad
      exact mem_image.mpr ⟨-a+b,mem_univ _,by rw [comp,hb,← comp,neg_add_cancel,id]⟩
    have zero : ∑ y ∈ o, w y = 0 := by
      unfold o
      rw [sum_image inj.injOn]
      simp [inv,ZMod.card]
    have zero' : ∑ y ∈ o, (if fixed y then w y else 0) = 0 := by
      refine sum_eq_zero fun y hy => ite_eq_right ?_
      obtain ⟨a,_,rfl⟩ := mem_image.mp hy
      intro bad
      exact one_ne_zero (add_right_cancel (show 1+a = 0+a from inj (by change u (1+a) x = u (0+a) x; rw [comp,bad 1,zero_add])))
    rw [← sum_sdiff sub (f := w), ← sum_sdiff sub (f := fun y => if fixed y then w y else 0),
      zero, zero', ih _ ss cl]

end PrimeRota
