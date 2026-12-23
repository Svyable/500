import Reflection
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Algebra.Field.ZMod

namespace Bridge
open Finset
variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I]
  {d : I → G} {n v : ℕ} [Fact v.Prime] {f : I → ZMod v}

/-- Scalar preserves the point set. -/
def Keeps (f : I → ZMod v) (a : ZMod v) := ∀ i, ∃ j, f j = a * f i

omit [Fintype I] in
/-- The simultaneous internal differences of all multiplier orbits.
For each nonidentity scalar take the whole punctured point set, scaled
by a−1. These copies are disjoint, including across distinct orbits. -/
theorem disjointCopies (P : Perfect f) {a b : ZMod v} (A : Keeps f a) (B : Keeps f b)
    (ha : a ≠ 1) {i j : I} (hi : f i ≠ 0)
    (e : (a-1)*f i = (b-1)*f j) : i = j ∧ a = b := by
  obtain ⟨r,hr⟩ := A i
  obtain ⟨s,hs⟩ := B j
  have ne := mul_ne_zero (sub_ne_zero.mpr ha) hi
  have w : (r,i) = (s,j) := (P.diff _ ne).unique
    (by change f r - f i = _; rw [hr,sub_mul,one_mul])
    (by change f s - f j = _; rw [hs,e,sub_mul,one_mul])
  cases w
  exact ⟨rfl,mul_right_cancel₀ hi (hr.symm.trans hs)⟩

omit [Fintype I] in
theorem Keeps.pow {a : ZMod v} (A : Keeps f a) (k : ℕ) : Keeps f (a^k) := by
  induction k with
  | zero => exact fun i => ⟨i,by simp⟩
  | succ k ih =>
    intro i
    obtain ⟨j,e⟩ := A i
    obtain ⟨l,h⟩ := ih j
    exact ⟨l,by rw [h,e,pow_succ,mul_assoc]⟩

theorem noNegation (P : Perfect f) (large : 2 < Fintype.card I) : ¬ Keeps f (-1) := by
  intro A
  obtain ⟨i,j,k,ij,ik,jk⟩ := Fintype.two_lt_card_iff.mp large
  obtain ⟨r,hr⟩ := A i
  have swap (t : I) (ne : i ≠ t) : r = t := by
    obtain ⟨s,hs⟩ := A t
    have h : (r,s) = (t,i) := (P.diff (f t-f i)
      (sub_ne_zero.mpr (fun e => ne (P.inj e.symm)))).unique
      (by change f r - f s = _; rw [hr,hs,neg_one_mul,neg_one_mul]; abel) rfl
    exact congrArg Prod.fst h
  exact jk ((swap j ij).symm.trans (swap k ik))

/-- The punctured orbit product detects an exponent common to all scalars. -/
theorem orbitProduct (P : Perfect f) (size : Fintype.card I = n+1) :
    ∃ t : ℕ, (t = n ∨ t = n+1) ∧ ∀ a : ZMod v, a ≠ 0 → Keeps f a → a^t = 1 := by
  classical
  let D := univ.image f
  let S := D.erase 0
  have c : D.card = n+1 := by rw [show D = univ.image f from rfl,
    card_image_of_injective _ P.inj,card_univ,size]
  refine ⟨S.card,?_,?_⟩
  · by_cases e : 0 ∈ D
    · left; simp [S,card_erase_of_mem e,c]
    · right; simp [S,erase_eq_of_notMem e,c]
  intro a ha A
  have inj : Function.Injective (fun x : ZMod v => a*x) := fun _ _ => mul_left_cancel₀ ha
  have eq : S.image (fun x => a*x) = S := by
    apply eq_of_subset_of_card_le _ (card_image_of_injective _ inj).ge
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨ne,hy'⟩ := mem_erase.mp hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy'
    obtain ⟨j,h⟩ := A i
    exact mem_erase.mpr ⟨mul_ne_zero ha ne,mem_image.mpr ⟨j,mem_univ _,h⟩⟩
  have nz : ∏ x ∈ S, x ≠ 0 := prod_ne_zero_iff.mpr (fun _ h => (mem_erase.mp h).1)
  have h := congrArg (fun s : Finset (ZMod v) => ∏ x ∈ s, x) eq
  rw [prod_image inj.injOn,prod_mul_distrib,prod_const] at h
  exact mul_right_cancel₀ nz (h.trans (one_mul _).symm)

/-- A single coordinate system, including the common centering translation. -/
theorem coordinates (P : Perfect d) (size : Fintype.card I = n+1)
    (order : Fintype.card G = v) (formula : v = n*n+n+1) (pos : 0 < n) :
    ∃ f : I → ZMod v, Perfect f ∧
      ∀ a, Generated n a → (a : ZMod v) ≠ 0 ∧ Keeps f a := by
  obtain ⟨u,Q,A⟩ := commonCenter P size (order.trans formula) pos
  let e : G ≃+ ZMod v := addEquivOfPrimeCardEq (p := v)
    (by rw [Nat.card_eq_fintype_card,order]) (by rw [Nat.card_eq_fintype_card,ZMod.card])
  refine ⟨fun i => e (d i+u),⟨e.injective.comp Q.inj,?_⟩,?_⟩
  · intro z nz
    obtain ⟨t,h,un⟩ := Q.diff (e.symm z) (by simpa using nz)
    refine ⟨t,?_,fun s hs => un s ?_⟩
    · dsimp only; rw [← map_sub,h,e.apply_symm_apply]
    · apply e.injective
      rw [map_sub,e.apply_symm_apply]
      exact hs
  intro a g
  have B := A a g
  constructor
  · intro bad
    have zero (x : G) : a • x = 0 := by
      apply e.injective
      rw [map_nsmul,nsmul_eq_mul,bad,zero_mul,map_zero]
    have one : (1 : ZMod v) = 0 := by
      rw [← e.apply_symm_apply 1,← e.map_zero]
      exact congrArg e (B.inj ((zero _).trans (zero _).symm))
    exact one_ne_zero one
  · intro i
    obtain ⟨j,h⟩ := B.maps (x := d i+u) ⟨i,rfl⟩
    exact ⟨j,by dsimp only at h ⊢; rw [h,map_nsmul,nsmul_eq_mul]⟩
end Bridge

namespace Bridge
variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I]
  {d : I → G} {n v : ℕ} [Fact v.Prime] {f : I → ZMod v}

theorem removeTwos (P : Perfect f) (large : 2 < Fintype.card I)
    {a : ZMod v} (A : Keeps f a) (m e : ℕ) (eq : a^(m*2^e) = 1) :
    a^m = 1 := by
  induction e with
  | zero => simpa using eq
  | succ e ih =>
    rw [pow_succ,← mul_assoc,pow_mul] at eq
    apply ih
    exact (sq_eq_one_iff.mp eq).resolve_right fun h =>
      noNegation P large (h ▸ A.pow (m*2^e))

theorem cubic (formula : v = n*n+n+1) :
    (n : ZMod v)^2 + n + 1 = 0 := by
  rw [pow_two,← Nat.cast_mul,← Nat.cast_add,← Nat.cast_one (R := ZMod v),← Nat.cast_add]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr (formula ▸ dvd_refl _)

theorem periodThree (formula : v = n*n+n+1) :
    (n : ZMod v)^3 = 1 := by
  have e := cubic formula
  have t : (n : ZMod v)^3 - 1 = ((n : ZMod v)^2+n+1)*(n-1) := by ring
  rw [e,zero_mul] at t
  exact sub_eq_zero.mp t

theorem cubeRoots (formula : v = n*n+n+1) {x : ZMod v} (e : x^3 = 1) :
    x = 1 ∨ x = n ∨ x = (n : ZMod v)^2 := by
  have t : (x-1)*(x-(n : ZMod v))*(x-(n : ZMod v)^2) = 0 := by
    have eq : (x-1)*(x-(n : ZMod v))*(x-(n : ZMod v)^2) =
        x^3-1 + (x-x^2)*((n : ZMod v)^2+n+1) +
        (x-1)*((n : ZMod v)^3-1) := by ring
    rw [eq,e,cubic formula,periodThree formula]
    simp
  simpa only [mul_eq_zero,sub_eq_zero,or_assoc] using t

/-- At every prime group order, the same punctured size works for all
generated scalars. The order-three multiplier decides which size it is. -/
theorem commonExponent (P : Perfect d) (size : Fintype.card I = n+1)
    (order : Fintype.card G = v) (formula : v = n*n+n+1) (hn : 2 ≤ n) :
    ∃ t : ℕ, (t = n ∨ t = n+1) ∧ 3 ∣ t ∧
      ∀ a, Generated n a → ∀ m e : ℕ, t ∣ m*2^e → (a : ZMod v)^m = 1 := by
  obtain ⟨g,Q,H⟩ := coordinates P size order formula (by omega)
  obtain ⟨t,ht,F⟩ := orbitProduct Q size
  have N := H n (by simpa using Generated.power (dvd_refl n) 1)
  have nt := F _ N.1 N.2
  have ne : (n : ZMod v) ≠ 1 := by
    rw [← Nat.cast_one (R := ZMod v),Ne,ZMod.natCast_eq_natCast_iff]
    exact fun h => absurd (h.eq_of_lt_of_lt (by omega) (by omega)) (by omega)
  refine ⟨t,ht,?_,?_⟩
  · have rem : (n : ZMod v)^(t%3) = 1 := by
      conv at nt => lhs; rhs; rw [← Nat.mod_add_div t 3]
      rw [pow_add,pow_mul,periodThree formula,one_pow,mul_one] at nt
      exact nt
    apply Nat.dvd_of_mod_eq_zero
    by_contra h
    rcases (show t%3 = 1 ∨ t%3 = 2 by omega) with u|u
    · rw [u,pow_one] at rem; exact ne rem
    · rw [u] at rem
      have h3 := periodThree formula
      rw [show 3 = 2+1 by rfl,pow_succ,rem,one_mul] at h3
      exact ne h3
  · intro a ha m e dv
    apply removeTwos Q (by omega) (H a ha).2 m e
    obtain ⟨k,hk⟩ := dv
    rw [hk,pow_mul,F _ (H a ha).1 (H a ha).2,one_pow]

#print axioms disjointCopies
#print axioms orbitProduct
#print axioms commonExponent
end Bridge
