import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.End

open scoped BigOperators

namespace Atlas426.Power

abbrev E (p : ℕ) := Module.End (ZMod p) (ℤ → ZMod p)

def shift (p : ℕ) (a : ℤ) : E p where
  toFun f := fun t => f (t-a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem shift_mul (p : ℕ) (a b : ℤ) :
    shift p a * shift p b = shift p (a+b) := by
  ext f t
  change f (t-a-b) = f (t-(a+b))
  congr 1
  omega

theorem shift_commute (p : ℕ) (a b : ℤ) : Commute (shift p a) (shift p b) := by
  show shift p a * shift p b = shift p b * shift p a
  rw [shift_mul,shift_mul,add_comm a b]

theorem shift_pow (p : ℕ) (a : ℤ) (n : ℕ) :
    shift p a ^ n = shift p ((n:ℤ)*a) := by
  induction n with
  | zero =>
    ext f t
    change f t = f (t-(0:ℤ)*a)
    simp
  | succ n ih =>
    rw [pow_succ,ih,shift_mul,Int.natCast_succ,Int.add_mul,Int.one_mul]

instance endCharP (p : ℕ) : CharP (E p) p where
  cast_eq_zero_iff n := by
    constructor
    · intro h
      have hh := congrArg (fun (L : E p) => L (fun _ => 1) 0) h
      have hz : (n:ZMod p)=0 := by simpa using hh
      exact (ZMod.natCast_eq_zero_iff n p).mp hz
    · intro h
      have hz : (n:ZMod p)=0 := (ZMod.natCast_eq_zero_iff n p).mpr h
      ext f t
      simp [hz]

theorem shift_sum_frobenius (p : ℕ) [Fact p.Prime] (A : Finset ℤ) :
    (∑ a ∈ A, shift p a)^p = ∑ a ∈ A, shift p ((p:ℤ)*a) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    simp [zero_pow (Fact.out : p.Prime).ne_zero]
  | @insert a A ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    have hc : Commute (shift p a) (∑ b ∈ A, shift p b) :=
      Commute.sum_right A (shift p) _ (fun b _ => shift_commute p a b)
    rw [add_pow_char_of_commute p hc,shift_pow,ih]

def Binary (c : ℤ → ℤ) : Prop := ∀ t, c t=0 ∨ c t=1

def Cover (A : Finset ℤ) (c : ℤ → ℤ) : Prop :=
  ∀ t : ℤ, (∑ a ∈ A, c (t-a))=1


/-- Iterated Frobenius for commuting shifts, with no bound on tile size. -/
theorem shift_sum_frobenius_iterate (p : ℕ) [Fact p.Prime] (A : Finset ℤ) (n : ℕ) :
    (∑ a ∈ A, shift p a)^(p^n) = ∑ a ∈ A, shift p (((p^n:ℕ):ℤ)*a) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    simp [zero_pow (pow_ne_zero n (Fact.out : p.Prime).ne_zero)]
  | @insert a A ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    have hc : Commute (shift p a) (∑ b ∈ A, shift p b) :=
      Commute.sum_right A (shift p) _ (fun b _ => shift_commute p a b)
    rw [add_pow_char_pow_of_commute p n hc,shift_pow,ih]

/-- If p divides the cardinality, every p-power dilation of the covering
equation is zero modulo p, even when the cardinality is a higher power. -/
theorem power_dilated_sum (p : ℕ) [Fact p.Prime] (A : Finset ℤ)
    (hcard : p ∣ A.card) (c : ℤ → ℤ) (ht : Cover A c) (n : ℕ) (hn : 0<n) :
    ∀ t : ℤ, (∑ a ∈ A, (c (t-((p^n:ℕ):ℤ)*a):ZMod p))=0 := by
  let T : E p := ∑ a ∈ A, shift p a
  let f : ℤ → ZMod p := fun t => (c t : ZMod p)
  have hTf : T f = 1 := by
    funext t
    have h := congrArg (fun x : ℤ => (x : ZMod p)) (ht t)
    simp only [Int.cast_sum,Int.cast_one] at h
    simpa [T,f,LinearMap.sum_apply,shift] using h
  have hcast : (A.card:ZMod p)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hcard
  have hT1 : T (1 : ℤ → ZMod p) = 0 := by
    funext t
    simp [T,LinearMap.sum_apply,shift,hcast]
  have hpow : ∀ m : ℕ, (T^(m+2)) f = 0 := by
    intro m
    induction m with
    | zero =>
      change (T^2) f=0
      rw [pow_two,Module.End.mul_apply,hTf,hT1]
    | succ m ih =>
      rw [show m.succ+2=m+2+1 by omega,pow_succ',Module.End.mul_apply,ih,map_zero]
  have h2 : 2≤p^n := by
    have hbase := (Fact.out : p.Prime).two_le
    have he : p^1 ≤ p^n := Nat.pow_le_pow_right (by omega) hn
    simpa using hbase.trans (by simpa using he)
  have hh := hpow (p^n-2)
  rw [show p^n-2+2=p^n by omega] at hh
  intro t
  have h := congrFun hh t
  change (T^(p^n)) f t=0 at h
  rw [show T^(p^n)=∑ a ∈ A,shift p (((p^n:ℕ):ℤ)*a) from shift_sum_frobenius_iterate p A n] at h
  simpa [LinearMap.sum_apply,shift,f] using h

def fourMask (t : ℤ) : ℤ := if t%8=0 ∨ t%8=2 then 1 else 0

theorem fourMask_binary : Binary fourMask := by
  intro t
  unfold fourMask
  split <;> simp

/-- The naive prime-power period p^k*gcd(A) fails already at size four. -/
theorem four_point_cover : Cover ({0,1,4,5}:Finset ℤ) fourMask := by
  intro t
  have h0 : (0:ℤ) ∉ ({1,4,5}:Finset ℤ) := by decide
  have h1 : (1:ℤ) ∉ ({4,5}:Finset ℤ) := by decide
  have h4 : (4:ℤ) ∉ ({5}:Finset ℤ) := by decide
  change (∑ a ∈ ({0,1,4,5}:Finset ℤ),fourMask (t-a))=1
  rw [Finset.sum_insert h0,Finset.sum_insert h1,Finset.sum_insert h4,Finset.sum_singleton]
  unfold fourMask
  split <;> split <;> split <;> split <;> omega

theorem four_point_not_period_four : ¬ ∀ t : ℤ, fourMask (t-4)=fourMask t := by
  intro h
  have hh := h 0
  change fourMask (-4)=fourMask 0 at hh
  exact (by decide : fourMask (-4)≠fourMask 0) hh

end Atlas426.Power

#print axioms Atlas426.Power.shift_sum_frobenius_iterate
#print axioms Atlas426.Power.power_dilated_sum
#print axioms Atlas426.Power.four_point_cover
#print axioms Atlas426.Power.four_point_not_period_four

namespace Atlas426.Power

/-- Literal unique representation; b is forced to be t-a. -/
def SetCover (A C : Set ℤ) : Prop := ∀ t : ℤ, ∃! a : ℤ, a∈A ∧ t-a∈C

def Fiber (p r : ℤ) (A : Set ℤ) : Set ℤ := {x | p*x+r∈A}

/-- Occupied digit: all residues occur and each quotient fiber uses the
same lower complement. The complement takes only the zero digit. -/
def BranchComplement (p : ℤ) (C : Set ℤ) : Set ℤ :=
  {b | b%p=0 ∧ b/p∈C}

/-- Missing digit: the tile takes one residue, so the complement takes
every residue and tests only the quotient. -/
def SkipComplement (p : ℤ) (C : Set ℤ) : Set ℤ := {b | b/p∈C}

theorem branch_lift (p : ℤ) (hp : 0<p) (A C : Set ℤ)
    (h : ∀ r : ℤ, 0≤r → r<p → SetCover (Fiber p r A) C) :
    SetCover A (BranchComplement p C) := by
  intro t
  let q := t/p
  let r := t%p
  have hdecomp : p*q+r=t := Int.mul_ediv_add_emod t p
  obtain ⟨x,hx,hu⟩ := h r (Int.emod_nonneg t (ne_of_gt hp)) (Int.emod_lt_of_pos t hp) q
  rcases hx with ⟨hx,hC⟩
  have hmem : p*x+r∈A := hx
  have harg : t-(p*x+r)=p*(q-x) := by rw [Int.mul_sub]; omega
  refine ⟨p*x+r,⟨hmem,?_⟩,?_⟩
  · change (t-(p*x+r))%p=0 ∧ (t-(p*x+r))/p∈C
    rw [harg,Int.mul_emod_right,Int.mul_ediv_cancel_left _ (ne_of_gt hp)]
    exact ⟨rfl,hC⟩
  · intro a ha
    rcases ha with ⟨ha,hb⟩
    change (t-a)%p=0 ∧ (t-a)/p∈C at hb
    let b := (t-a)/p
    have hb' : p*b=t-a := by
      have h := Int.mul_ediv_add_emod (t-a) p
      rw [hb.1,add_zero] at h
      exact h
    have ha' : p*(q-b)+r=a := by rw [Int.mul_sub]; omega
    have hfa : q-b∈Fiber p r A := by change p*(q-b)+r∈A; rwa [ha']
    have hC' : q-(q-b)∈C := by
      have he : q-(q-b)=b := by omega
      rw [he]
      exact hb.2
    have he := hu (q-b) ⟨hfa,hC'⟩
    rw [← he,ha']

theorem skip_lift (p r : ℤ) (hp : 0<p) (_hr0 : 0≤r) (_hrp : r<p)
    (A C : Set ℤ) (hres : ∀ a∈A,a%p=r)
    (h : SetCover (Fiber p r A) C) :
    SetCover A (SkipComplement p C) := by
  intro t
  let q := (t-r)/p
  obtain ⟨x,hx,hu⟩ := h q
  have hxA : p*x+r∈A := hx.1
  have hdiv (y : ℤ) : (t-(p*y+r))/p=q-y := by
    have he : t-(p*y+r)=t-r-p*y := by omega
    rw [he,Int.sub_mul_ediv_left _ _ (ne_of_gt hp)]
  refine ⟨p*x+r,⟨hxA,?_⟩,?_⟩
  · change (t-(p*x+r))/p∈C
    rw [hdiv]
    exact hx.2
  · intro a ha
    let y := a/p
    have ha' : p*y+r=a := by
      have he := Int.mul_ediv_add_emod a p
      rwa [hres a ha.1] at he
    have hy : y∈Fiber p r A := by
      change p*y+r∈A
      rw [ha']
      exact ha.1
    have hyC : q-y∈C := by
      rw [← hdiv y,ha']
      exact ha.2
    have he := hu y ⟨hy,hyC⟩
    rw [← he,ha']

/-- A digit tree is indexed by its occupied/missing level word, least
significant digit first. At every occupied level all p fibers have the
same remaining shape; at a missing level exactly one residue is used.
At the leaves there is one point (possibly any integer). -/
def DigitShape (p : ℤ) : List Bool → Set ℤ → Prop
  | [], A => ∃ a : ℤ, A={a}
  | true::ds, A => ∀ r : ℤ, 0≤r → r<p → DigitShape p ds (Fiber p r A)
  | false::ds, A => ∃ r : ℤ, 0≤r ∧ r<p ∧
      (∀ a∈A,a%p=r) ∧ DigitShape p ds (Fiber p r A)

def digitComplement (p : ℤ) : List Bool → Set ℤ
  | [] => Set.univ
  | true::ds => BranchComplement p (digitComplement p ds)
  | false::ds => SkipComplement p (digitComplement p ds)

/-- A single explicit complement works for EVERY digit tree with the
given level word. No primality or finite-family assumption is used. -/
theorem digit_shape_cover (p : ℤ) (hp : 0<p) (ds : List Bool) (A : Set ℤ)
    (h : DigitShape p ds A) :
    SetCover A (digitComplement p ds) := by
  induction ds generalizing A with
  | nil =>
    obtain ⟨a,ha⟩ := h
    subst A
    intro t
    refine ⟨a,⟨by simp,by simp [digitComplement]⟩,?_⟩
    intro b hb
    simpa using hb.1
  | cons bit ds ih =>
    cases bit with
    | false =>
      obtain ⟨r,hr0,hrp,hr,hF⟩ := h
      exact skip_lift p r hp hr0 hrp A _ hr (ih _ hF)
    | true =>
      apply branch_lift p hp A _
      intro r hr0 hrp
      exact ih _ (h r hr0 hrp)

theorem digit_family_common (p : ℤ) (hp : 0<p) (ds : List Bool) (D : Set (Set ℤ))
    (h : ∀ A∈D,DigitShape p ds A) :
    ∃ C : Set ℤ,∀ A∈D,SetCover A C :=
  ⟨digitComplement p ds,fun A hA => digit_shape_cover p hp ds A (h A hA)⟩

end Atlas426.Power

#print axioms Atlas426.Power.branch_lift
#print axioms Atlas426.Power.skip_lift
#print axioms Atlas426.Power.digit_shape_cover
#print axioms Atlas426.Power.digit_family_common

#print axioms Atlas426.Power.shift_sum_frobenius
#print axioms Atlas426.Power.fourMask_binary
