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

namespace Atlas426.Power

def IntervalCover (p : ℤ) (S : Set ℤ) : Prop :=
  ∀ t : ℤ, ∃! s : ℤ, s∈S ∧ s≤t ∧ t<s+p

theorem interval_separated (p : ℤ) (hp : 0<p) (S : Set ℤ)
    (h : IntervalCover p S) (s u : ℤ) (hs : s∈S) (hu : u∈S)
    (hlt : s<u) : s+p≤u := by
  by_contra hn
  obtain ⟨v,hv,uniq⟩ := h u
  have h1 := uniq s ⟨hs,by omega,by omega⟩
  have h2 := uniq u ⟨hu,by omega,by omega⟩
  omega

theorem interval_step (p : ℤ) (hp : 0<p) (S : Set ℤ)
    (h : IntervalCover p S) (s : ℤ) (hs : s∈S) :
    s+p∈S ∧ s-p∈S := by
  constructor
  · obtain ⟨u,hu,_⟩ := h (s+p)
    have hlt : s<u := by omega
    have hsep := interval_separated p hp S h s u hs hu.1 hlt
    have he : u=s+p := by omega
    exact he ▸ hu.1
  · obtain ⟨u,hu,_⟩ := h (s-1)
    have hlt : u<s := by omega
    have hsep := interval_separated p hp S h u s hu.1 hs hlt
    have he : u=s-p := by omega
    exact he ▸ hu.1

theorem interval_multiples (p : ℤ) (hp : 0<p) (S : Set ℤ)
    (h : IntervalCover p S) (s : ℤ) (hs : s∈S) (n : ℤ) :
    s+p*n∈S := by
  have hpos (m : ℕ) : s+p*(m:ℤ)∈S := by
    induction m with
    | zero => simpa using hs
    | succ m ih =>
      rw [Int.natCast_succ,Int.mul_add,Int.mul_one,← add_assoc]
      exact (interval_step p hp S h _ ih).1
  have hneg (m : ℕ) : s-p*(m:ℤ)∈S := by
    induction m with
    | zero => simpa using hs
    | succ m ih =>
      rw [Int.natCast_succ,Int.mul_add,Int.mul_one]
      have he : s-(p*(m:ℤ)+p)=s-p*(m:ℤ)-p := by omega
      rw [he]
      exact (interval_step p hp S h _ ih).2
  cases n with
  | ofNat n => exact hpos n
  | negSucc n =>
    rw [Int.negSucc_eq,Int.mul_neg,← sub_eq_add_neg]
    simpa using hneg (n+1)

theorem interval_residue (p : ℤ) (hp : 0<p) (S : Set ℤ)
    (h : IntervalCover p S) (s u : ℤ) (hs : s∈S) (hu : u∈S) :
    u%p=s%p := by
  let n := (u-s)/p
  let v := s+p*n
  have hv : v∈S := interval_multiples p hp S h s hs n
  have hq : p*n+(u-s)%p=u-s := Int.mul_ediv_add_emod (u-s) p
  have hr0 := Int.emod_nonneg (u-s) (ne_of_gt hp)
  have hrp := Int.emod_lt_of_pos (u-s) hp
  have hle : v≤u := by dsimp [v]; omega
  have hlt : u<v+p := by dsimp [v]; omega
  have he : v=u := by
    by_contra hn
    have hsep := interval_separated p hp S h v u hv hu (by omega)
    omega
  rw [← he]
  exact Int.add_mul_emod_self_left s p n

def Starts (p : ℤ) (A C : Set ℤ) : Set ℤ :=
  {s | ∃ a∈A, ∃ b∈C, s=a+p*b}

/-- A missing digit turns each translated complement into consecutive
blocks. The resulting starts tile by intervals of length p. -/
theorem skip_to_intervals (p : ℤ) (hp : 0<p) (A C : Set ℤ)
    (h : SetCover A (SkipComplement p C)) : IntervalCover p (Starts p A C) := by
  intro t
  obtain ⟨a,ha,uniq⟩ := h t
  let b := (t-a)/p
  let s := a+p*b
  have hb : b∈C := ha.2
  have hq : p*b+(t-a)%p=t-a := Int.mul_ediv_add_emod (t-a) p
  have hr0 := Int.emod_nonneg (t-a) (ne_of_gt hp)
  have hrp := Int.emod_lt_of_pos (t-a) hp
  refine ⟨s,⟨⟨a,ha.1,b,hb,rfl⟩,?_,?_⟩,?_⟩
  · dsimp [s]; omega
  · dsimp [s]; omega
  · intro v hv
    rcases hv with ⟨⟨a',ha',b',hb',he⟩,hv0,hvp⟩
    have hquot : (t-a')/p=b' := by
      have hh : t-a'=t-v+p*b' := by omega
      rw [hh,Int.add_mul_ediv_left _ _ (ne_of_gt hp)]
      have hzero : (t-v)/p=0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
      omega
    have haC : t-a'∈SkipComplement p C := by
      change (t-a')/p∈C
      rwa [hquot]
    have hae := uniq a' ⟨ha',haC⟩
    have hbe : b'=b := by rw [← hquot,hae]
    rw [he,hae,hbe]

/-- Necessity at a missing digit: all tile elements must have the same
residue, with no finiteness or primality assumption. -/
theorem skip_residue_necessary (p : ℤ) (hp : 0<p) (A C : Set ℤ)
    (h : SetCover A (SkipComplement p C)) :
    ∃ r : ℤ, 0≤r ∧ r<p ∧ ∀ a∈A,a%p=r := by
  obtain ⟨a,ha,_⟩ := h 0
  let b := (0-a)/p
  have hb : b∈C := ha.2
  let s := a+p*b
  have hs : s∈Starts p A C := ⟨a,ha.1,b,hb,rfl⟩
  refine ⟨a%p,Int.emod_nonneg _ (ne_of_gt hp),Int.emod_lt_of_pos _ hp,?_⟩
  intro x hx
  have hu : x+p*b∈Starts p A C := ⟨x,hx,b,hb,rfl⟩
  have he := interval_residue p hp _ (skip_to_intervals p hp A C h) s (x+p*b) hs hu
  simpa only [s,Int.add_mul_emod_self_left] using he

/-- The converse to the branch reconstruction. -/
theorem branch_descend (p : ℤ) (hp : 0<p) (A C : Set ℤ)
    (h : SetCover A (BranchComplement p C)) :
    ∀ r : ℤ, 0≤r → r<p → SetCover (Fiber p r A) C := by
  intro r hr0 hrp t
  obtain ⟨a,ha,uniq⟩ := h (p*t+r)
  rcases ha with ⟨ha,hC⟩
  change (p*t+r-a)%p=0 ∧ (p*t+r-a)/p∈C at hC
  let b := (p*t+r-a)/p
  have hb : p*b=p*t+r-a := by
    have he := Int.mul_ediv_add_emod (p*t+r-a) p
    rw [hC.1,add_zero] at he
    exact he
  have hae : p*(t-b)+r=a := by rw [Int.mul_sub]; omega
  refine ⟨t-b,⟨?_,?_⟩,?_⟩
  · change p*(t-b)+r∈A
    rwa [hae]
  · have he : t-(t-b)=b := by omega
    rw [he]
    exact hC.2
  · intro x hx
    have he : p*t+r-(p*x+r)=p*(t-x) := by rw [Int.mul_sub]; omega
    have hxC : p*t+r-(p*x+r)∈BranchComplement p C := by
      change (p*t+r-(p*x+r))%p=0 ∧ (p*t+r-(p*x+r))/p∈C
      rw [he,Int.mul_emod_right,Int.mul_ediv_cancel_left _ (ne_of_gt hp)]
      exact ⟨rfl,hx.2⟩
    have heq := uniq (p*x+r) ⟨hx.1,hxC⟩
    have hm : p*x=p*(t-b) := by omega
    exact (mul_left_cancel₀ (ne_of_gt hp)) hm

theorem skip_descend (p r : ℤ) (hp : 0<p)
    (_hr0 : 0≤r) (_hrp : r<p) (A C : Set ℤ)
    (hres : ∀ a∈A,a%p=r) (h : SetCover A (SkipComplement p C)) :
    SetCover (Fiber p r A) C := by
  intro t
  obtain ⟨a,ha,uniq⟩ := h (p*t+r)
  let x := a/p
  have hae : p*x+r=a := by
    have he := Int.mul_ediv_add_emod a p
    rwa [hres a ha.1] at he
  have hq : (p*t+r-a)/p=t-x := by
    have he : p*t+r-a=p*(t-x) := by rw [Int.mul_sub]; omega
    rw [he,Int.mul_ediv_cancel_left _ (ne_of_gt hp)]
  refine ⟨x,⟨?_,?_⟩,?_⟩
  · change p*x+r∈A
    rw [hae]
    exact ha.1
  · have hC : (p*t+r-a)/p∈C := ha.2
    rwa [hq] at hC
  · intro y hy
    have he : p*t+r-(p*y+r)=p*(t-y) := by rw [Int.mul_sub]; omega
    have hyC : p*t+r-(p*y+r)∈SkipComplement p C := by
      change (p*t+r-(p*y+r))/p∈C
      rw [he,Int.mul_ediv_cancel_left _ (ne_of_gt hp)]
      exact hy.2
    have heq := uniq (p*y+r) ⟨hy.1,hyC⟩
    have hm : p*y=p*x := by omega
    exact (mul_left_cancel₀ (ne_of_gt hp)) hm

/-- Exact recognition theorem for a prescribed canonical digit complement.
The converse requires a missing-digit rigidity lemma, not merely
construction of a complement. -/
theorem digit_shape_iff (p : ℤ) (hp : 0<p) (ds : List Bool) (A : Set ℤ) :
    SetCover A (digitComplement p ds) ↔ DigitShape p ds A := by
  constructor
  · intro h
    induction ds generalizing A with
    | nil =>
      obtain ⟨a,ha,uniq⟩ := h 0
      refine ⟨a,?_⟩
      ext b
      constructor
      · intro hb
        have he := uniq b ⟨hb,by simp [digitComplement]⟩
        simpa using he
      · intro hb
        have he : b=a := by simpa using hb
        rw [he]
        exact ha.1
    | cons bit ds ih =>
      cases bit with
      | false =>
        change SetCover A (SkipComplement p (digitComplement p ds)) at h
        obtain ⟨r,hr0,hrp,hres⟩ := skip_residue_necessary p hp _ _ h
        exact ⟨r,hr0,hrp,hres,ih _ (skip_descend p r hp hr0 hrp _ _ hres h)⟩
      | true =>
        change SetCover A (BranchComplement p (digitComplement p ds)) at h
        intro r hr0 hrp
        exact ih _ (branch_descend p hp _ _ h r hr0 hrp)
  · exact digit_shape_cover p hp ds A

theorem digit_family_recognition (p : ℤ) (hp : 0<p) (ds : List Bool)
    (D : Set (Set ℤ)) :
    (∀ A∈D,SetCover A (digitComplement p ds)) ↔ ∀ A∈D,DigitShape p ds A := by
  constructor
  · intro h A hA
    exact (digit_shape_iff p hp ds A).mp (h A hA)
  · intro h A hA
    exact (digit_shape_iff p hp ds A).mpr (h A hA)

end Atlas426.Power

#print axioms Atlas426.Power.interval_separated
#print axioms Atlas426.Power.interval_step
#print axioms Atlas426.Power.interval_multiples
#print axioms Atlas426.Power.interval_residue
#print axioms Atlas426.Power.skip_to_intervals
#print axioms Atlas426.Power.skip_residue_necessary
#print axioms Atlas426.Power.branch_descend
#print axioms Atlas426.Power.skip_descend
#print axioms Atlas426.Power.digit_shape_iff
#print axioms Atlas426.Power.digit_family_recognition
