import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.End
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Basic

/-!
# Coprime dilation for tilings of the integers

The commuting shifts adapt the approach of `novel/426-prime-power/PrimePower.lean`.
Here the auxiliary prime does **not** divide the tile size. Frobenius then gives
a nonzero count modulo that prime. A second convolution makes all counts exactly one.
We need neither periodicity nor a density argument.
-/

namespace Atlas426.Newman

/-- Every integer has a unique tile point, which also determines its complement point. -/
def Tiles (A : Finset ℤ) (C : Set ℤ) : Prop :=
  ∀ t : ℤ, ∃! a : ℤ, a ∈ A ∧ t - a ∈ C

namespace Dilation

abbrev E (q : ℕ) := Module.End (ZMod q) (ℤ → ZMod q)

def shift (q : ℕ) (a : ℤ) : E q where
  toFun f := fun t => f (t - a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem shift_mul (q : ℕ) (a b : ℤ) :
    shift q a * shift q b = shift q (a + b) := by
  ext f t
  change f (t - a - b) = f (t - (a + b))
  rw [sub_sub]

theorem shift_commute (q : ℕ) (a b : ℤ) : Commute (shift q a) (shift q b) := by
  show shift q a * shift q b = shift q b * shift q a
  rw [shift_mul, shift_mul, add_comm a b]

theorem shift_pow (q : ℕ) (a : ℤ) (n : ℕ) :
    shift q a ^ n = shift q ((n : ℤ) * a) := by
  induction n with
  | zero =>
    ext f t
    change f t = f (t - (0 : ℤ) * a)
    simp
  | succ n ih =>
    rw [pow_succ, ih, shift_mul, Int.natCast_succ, Int.add_mul, Int.one_mul]

local instance endCharP (q : ℕ) : CharP (E q) q where
  cast_eq_zero_iff n := by
    constructor
    · intro h
      have hh := congrArg (fun (L : E q) => L (fun _ => 1) 0) h
      have hz : (n : ZMod q) = 0 := by simpa using hh
      exact (ZMod.natCast_eq_zero_iff n q).mp hz
    · intro h
      have hz : (n : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff n q).mpr h
      ext f t
      simp [hz]

theorem frobenius (q : ℕ) [Fact q.Prime] (A : Finset ℤ) (v : ℤ → ℤ) :
    (∑ a ∈ A, shift q (v a)) ^ q = ∑ a ∈ A, shift q ((q : ℤ) * v a) := by
  induction A using Finset.induction_on with
  | empty => simp [zero_pow (Fact.out : q.Prime).ne_zero]
  | @insert a A ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hc : Commute (shift q (v a)) (∑ b ∈ A, shift q (v b)) :=
      Commute.sum_right A (fun b => shift q (v b)) _ (fun b _ => shift_commute q (v a) (v b))
    rw [add_pow_char_of_commute q hc, shift_pow, ih]

/-- The single-prime step for any natural-number-valued complement. -/
theorem prime_step {q : ℕ} (hq : q.Prime) {A : Finset ℤ} (hc : ¬ q ∣ A.card)
    {v : ℤ → ℤ} {c : ℤ → ℕ} (ht : ∀ t, (∑ a ∈ A, c (t - v a)) = 1) :
    ∀ t, (∑ a ∈ A, c (t - (q : ℤ) * v a)) = 1 := by
  let : Fact q.Prime := ⟨hq⟩
  let T : E q := ∑ a ∈ A, shift q (v a)
  let f : ℤ → ZMod q := fun t => (c t : ZMod q)
  have hTf : T f = fun _ => 1 := by
    funext t
    have h := congrArg (fun n : ℕ => (n : ZMod q)) (ht t)
    simp only [Nat.cast_sum, Nat.cast_one] at h
    simpa [T, f, LinearMap.sum_apply, shift] using h
  have hpow (n : ℕ) : (T ^ (n + 1)) f = fun _ => (A.card : ZMod q) ^ n := by
    induction n with
    | zero => simpa only [Nat.zero_add, pow_one, pow_zero] using hTf
    | succ n ih =>
      rw [pow_succ' T (n + 1), mul_apply_eq_comp, ih]
      funext t
      simp [T, LinearMap.sum_apply, shift, pow_succ']
  let count (t : ℤ) := ∑ a ∈ A, c (t - (q : ℤ) * v a)
  have hpos (t : ℤ) : 1 ≤ count t := by
    have h := hpow (q - 1)
    rw [Nat.sub_add_cancel hq.pos, show T ^ q = _ from frobenius q A v] at h
    have hh : (count t : ZMod q) = (A.card : ZMod q) ^ (q - 1) := by
      simpa [count, f, LinearMap.sum_apply, shift] using congrFun h t
    have hcard : (A.card : ZMod q) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp hc
    have hne : count t ≠ 0 := by
      intro he
      rw [he, Nat.cast_zero] at hh
      exact pow_ne_zero _ hcard hh.symm
    exact Nat.pos_of_ne_zero hne
  have hsum (s : ℤ) : (∑ _ ∈ A, (1 : ℕ)) = ∑ b ∈ A, count (s - v b) := by
    unfold count
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp_rw [sub_right_comm s _ ((q : ℤ) * v a)]
    exact (ht _).symm
  obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr (show A ≠ ∅ by
    intro he
    simpa only [he, Finset.sum_empty, Nat.zero_ne_one] using ht 0)
  intro t
  have he := (Finset.sum_eq_sum_iff_of_le (s := A) (f := fun _ => (1 : ℕ))
    (g := fun a => count (t + v b - v a)) (fun a _ => hpos _)).mp (hsum (t + v b)) b hb
  rw [add_sub_cancel_right] at he
  exact he.symm

theorem coprime_step {A : Finset ℤ} {c : ℤ → ℕ}
    (ht : ∀ t, (∑ a ∈ A, c (t - a)) = 1)
    (m : ℕ) (hm : 0 < m) (hc : m.Coprime A.card) :
    ∀ t, (∑ a ∈ A, c (t - (m : ℤ) * a)) = 1 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h1 : m = 1
    · simpa [h1] using ht
    obtain ⟨q, hq, d, rfl⟩ := Nat.exists_prime_and_dvd h1
    have hd : 0 < d := Nat.pos_of_ne_zero (fun h => by simp [h] at hm)
    have hlt : d < q * d := by simpa using Nat.mul_lt_mul_of_pos_right hq.one_lt hd
    have hq' := hq.coprime_iff_not_dvd.mp (hc.coprime_dvd_left (dvd_mul_right q d))
    have hi := ih d hlt hd (hc.coprime_dvd_left (dvd_mul_left d q))
    simpa only [Nat.cast_mul, mul_assoc] using
      prime_step (v := fun a => (d : ℤ) * a) hq hq' hi

end Dilation

/-- Multiplying every tile point by a positive integer coprime to the tile
cardinality preserves the original complement, with tile points still labelled by A. -/
theorem tiles_dilate {A : Finset ℤ} {C : Set ℤ} (ht : Tiles A C)
    (m : ℕ) (hm : 0 < m) (hc : m.Coprime A.card) :
    ∀ t : ℤ, ∃! a : ℤ, a ∈ A ∧ t - (m : ℤ) * a ∈ C := by
  classical
  let c (t : ℤ) : ℕ := if t ∈ C then 1 else 0
  have h : ∀ t, (∑ a ∈ A, c (t - a)) = 1 := by
    simpa only [Tiles, c, Finset.sum_boole, Nat.cast_id,
      Finset.card_eq_one_iff_existsUnique, Finset.mem_filter] using ht
  simpa only [c, Finset.sum_boole, Nat.cast_id,
    Finset.card_eq_one_iff_existsUnique, Finset.mem_filter] using Dilation.coprime_step h m hm hc

/-- On prime-power tiles the complement avoids every p-primitive multiple of
every nonzero tile difference. The multiplier may have either sign. -/
theorem disjoint_mul {p k : ℕ} (hp : p.Prime) {A : Finset ℤ} (hc : A.card = p ^ k)
    {C : Set ℤ} (ht : Tiles A C) {a b : ℤ} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b)
    {x y m : ℤ} (hx : x ∈ C) (hy : y ∈ C) (hm : ¬ (p : ℤ) ∣ m) :
    x - y ≠ m * (a - b) := by
  have hpos := Int.natAbs_pos.mpr (show m ≠ 0 from fun h => hm (h ▸ dvd_zero _))
  have hcop : m.natAbs.Coprime A.card := by
    rw [hc]
    exact Nat.Coprime.pow_right k (hp.coprime_iff_not_dvd.mpr (mt Int.ofNat_dvd_left.mpr hm)).symm
  have avoid (u v : ℤ) (hu : u ∈ C) (hv : v ∈ C) : u - v ≠ (m.natAbs : ℤ) * (a - b) := by
    intro he
    rw [mul_sub] at he
    have hh := tiles_dilate ht _ hpos hcop (u + (m.natAbs : ℤ) * b)
    apply hab
    exact hh.unique (y₁ := a) (y₂ := b) ⟨ha, by rwa [show u + (m.natAbs : ℤ) * b -
      (m.natAbs : ℤ) * a = v by omega]⟩ ⟨hb, by rwa [add_sub_cancel_right]⟩
  rcases Int.natAbs_eq m with he | he
  · rw [he]
    exact avoid x y hx hy
  · intro h
    rw [he, neg_mul] at h
    exact avoid y x hy hx (by omega)

/-- A full-size packing against a complement already tiles. This is true on
every residue class separately, with no requirement that the complement
be periodic or that the dilation be coprime to the cardinality. -/
theorem tiles_decimate {A B : Finset ℤ} {C : Set ℤ} (ht : Tiles A C)
    (hc : B.card = A.card) (M r : ℤ)
    (h : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → ∀ x ∈ C, ∀ y ∈ C, x - y ≠ M * (a - b)) :
    Tiles B {z | M * z + r ∈ C} := by
  intro t
  obtain ⟨a₀, ⟨ha₀, _⟩, _⟩ := ht 0
  let s (b : ℤ) := M * (t - b) + r + a₀
  choose f hf using fun b : ℤ => (ht (s b)).exists
  have into : Set.MapsTo f B A := fun b _ => (hf b).1
  have inj : Set.InjOn f B := by
    intro a ha b hb he
    by_contra hne
    apply h a ha b hb hne _ (hf b).2 _ (hf a).2
    simp only [s, mul_sub, he]
    omega
  obtain ⟨b, hb, he⟩ :=
    Finset.surjOn_of_injOn_of_card_le (s := B) (t := A) f into inj hc.ge ha₀
  refine ⟨b, ⟨hb, ?_⟩, ?_⟩
  · change M * (t - b) + r ∈ C
    simpa only [s, he, add_sub_cancel_right] using (hf b).2
  · rintro a ⟨ha, hca⟩
    have hfa : f a = a₀ := by
      apply (ht (s a)).unique (hf a)
      exact ⟨ha₀, by unfold s; rw [add_sub_cancel_right]; exact hca⟩
    exact inj ha hb (hfa.trans he.symm)

end Atlas426.Newman

#print axioms Atlas426.Newman.Dilation.prime_step
#print axioms Atlas426.Newman.tiles_dilate
#print axioms Atlas426.Newman.disjoint_mul

#print axioms Atlas426.Newman.tiles_decimate
