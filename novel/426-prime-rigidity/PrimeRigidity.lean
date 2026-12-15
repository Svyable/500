import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.End

open scoped BigOperators

namespace Atlas426.Prime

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

/-- Characteristic-p dilation: for a prime-sized tile the p-dilated
convolution is zero modulo p, for every signed integer t. -/
theorem prime_dilated_sum (p : ℕ) [Fact p.Prime] (A : Finset ℤ)
    (hcard : A.card=p) (c : ℤ → ℤ) (ht : Cover A c) :
    ∀ t : ℤ, ((∑ a ∈ A, c (t-(p:ℤ)*a)) : ZMod p)=0 := by
  let T : E p := ∑ a ∈ A, shift p a
  let f : ℤ → ZMod p := fun t => (c t : ZMod p)
  have hTf : T f = 1 := by
    funext t
    have h := congrArg (fun x : ℤ => (x : ZMod p)) (ht t)
    simp only [Int.cast_sum,Int.cast_one] at h
    simpa [T,f,LinearMap.sum_apply,shift] using h
  have hT1 : T (1 : ℤ → ZMod p) = 0 := by
    funext t
    simp [T,LinearMap.sum_apply,shift,hcard]
  have hpow : ∀ n : ℕ, (T^(n+2)) f = 0 := by
    intro n
    induction n with
    | zero =>
      change (T^2) f = 0
      rw [pow_two,Module.End.mul_apply,hTf,hT1]
    | succ n ih =>
      rw [show n.succ+2 = n+2+1 by omega,pow_succ',Module.End.mul_apply,ih,map_zero]
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hTp : (T^p) f = 0 := by
    have h := hpow (p-2)
    rwa [show p-2+2=p by omega] at h
  intro t
  have h := congrFun hTp t
  change (T^p) f t=0 at h
  rw [show T^p = ∑ a ∈ A, shift p ((p:ℤ)*a) from shift_sum_frobenius p A] at h
  simpa [LinearMap.sum_apply,shift,f,Int.cast_sum] using h

end Atlas426.Prime

#print axioms Atlas426.Prime.shift_sum_frobenius
#print axioms Atlas426.Prime.prime_dilated_sum

namespace Atlas426.Prime

theorem binary_bounds (c : ℤ → ℤ) (hc : Binary c) (t : ℤ) :
    0 ≤ c t ∧ c t ≤ 1 := by
  have h := hc t
  omega

theorem sum_binary_bounds (A : Finset ℤ) (f : ℤ → ℤ)
    (hf : ∀ a ∈ A, f a=0 ∨ f a=1) :
    0 ≤ ∑ a ∈ A, f a ∧ (∑ a ∈ A, f a) ≤ (A.card:ℤ) := by
  constructor
  · exact Finset.sum_nonneg (fun a ha => by have h := hf a ha; omega)
  · calc
      _ ≤ ∑ _a ∈ A, (1:ℤ) := Finset.sum_le_sum (fun a ha => by have h := hf a ha; omega)
      _ = _ := by simp

theorem sum_binary_extreme (A : Finset ℤ) (f : ℤ → ℤ)
    (hf : ∀ a ∈ A, f a=0 ∨ f a=1)
    (hs : (∑ a ∈ A, f a)=0 ∨ (∑ a ∈ A, f a)=(A.card:ℤ)) :
    ∀ a ∈ A, ∀ b ∈ A, f a=f b := by
  classical
  have hzero (F : ℤ → ℤ) (hF : ∀ a ∈ A, 0≤F a)
      (hS : (∑ a ∈ A,F a)=0) (a : ℤ) (ha : a∈A) : F a=0 := by
    have hle := Finset.single_le_sum (fun i hi => hF i hi) ha
    rw [hS] at hle
    have hn := hF a ha
    omega
  rcases hs with h | h
  · intro a ha b hb
    have hn (x : ℤ) (hx : x ∈ A) : 0≤f x := by
      have hh := hf x hx
      omega
    rw [hzero f hn h a ha,hzero f hn h b hb]
  · have hn (x : ℤ) (hx : x ∈ A) : 0≤1-f x := by
      have hh := hf x hx
      omega
    have he : (∑ x ∈ A, ((1:ℤ)-f x))=0 := by
      rw [Finset.sum_sub_distrib,h]
      simp
    intro a ha b hb
    have ha' := hzero (fun x => 1-f x) hn he a ha
    have hb' := hzero (fun x => 1-f x) hn he b hb
    change 1-f a=0 at ha'
    change 1-f b=0 at hb'
    omega

/-- The mod-p identity is an actual equality of all dilated translates,
because a sum of p Boolean terms divisible by p is either zero or p. -/
theorem prime_dilated_equal (p : ℕ) [Fact p.Prime] (A : Finset ℤ)
    (hcard : A.card=p) (c : ℤ → ℤ) (hc : Binary c) (ht : Cover A c) :
    ∀ t : ℤ, ∀ a ∈ A, ∀ b ∈ A, c (t-(p:ℤ)*a)=c (t-(p:ℤ)*b) := by
  intro t
  let f : ℤ → ℤ := fun a => c (t-(p:ℤ)*a)
  let s := ∑ a ∈ A, f a
  have hs0 : 0≤s := (sum_binary_bounds A f (fun a _ => hc _)).1
  have hsp : s≤(p:ℤ) := by
    simpa only [hcard] using (sum_binary_bounds A f (fun a _ => hc _)).2
  have hz : (s:ZMod p)=0 := by
    simpa [s,f,Int.cast_sum] using prime_dilated_sum p A hcard c ht t
  have hd : (p:ℤ)∣s := (ZMod.intCast_zmod_eq_zero_iff_dvd s p).mp hz
  have hp : 0<(p:ℤ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have he : s=0 ∨ s=(p:ℤ) := by
    by_cases hz : s=0
    · exact Or.inl hz
    · by_cases h : s=(p:ℤ)
      · exact Or.inr h
      · have hlt : s<(p:ℤ) := by omega
        have hm : s%(p:ℤ)=0 := Int.emod_eq_zero_of_dvd hd
        rw [Int.emod_eq_of_lt hs0 hlt] at hm
        exact (hz hm).elim
  apply sum_binary_extreme A f (fun a _ => hc _)
  simpa only [hcard] using he

/-- No periodicity hypothesis: every p times a tile difference is a
period of every Boolean complement to a prime-cardinality tile. -/
theorem prime_difference_period (p : ℕ) [Fact p.Prime] (A : Finset ℤ)
    (hcard : A.card=p) (c : ℤ → ℤ) (hc : Binary c) (ht : Cover A c)
    (a b : ℤ) (ha : a∈A) (hb : b∈A) :
    ∀ t : ℤ, c (t-(p:ℤ)*(a-b))=c t := by
  intro t
  have h := prime_dilated_equal p A hcard c hc ht (t+(p:ℤ)*b) a ha b hb
  have h1 : t+(p:ℤ)*b-(p:ℤ)*a=t-(p:ℤ)*(a-b) := by rw [Int.mul_sub]; omega
  have h2 : t+(p:ℤ)*b-(p:ℤ)*b=t := by omega
  rw [h1,h2] at h
  exact h

end Atlas426.Prime

#print axioms Atlas426.Prime.sum_binary_extreme
#print axioms Atlas426.Prime.prime_dilated_equal
#print axioms Atlas426.Prime.prime_difference_period

namespace Atlas426.Prime

def Period (c : ℤ → ℤ) (p : ℤ) : Prop := ∀ t, c (t-p) = c t

theorem period_zero (c : ℤ → ℤ) : Period c 0 := by
  intro t
  simp

theorem period_add (c : ℤ → ℤ) (p q : ℤ) (hp : Period c p) (hq : Period c q) :
    Period c (p+q) := by
  intro t
  have he : t-(p+q)=t-p-q := by omega
  rw [he,hq (t-p),hp t]

theorem period_neg (c : ℤ → ℤ) (p : ℤ) (hp : Period c p) : Period c (-p) := by
  intro t
  have h := hp (t+p)
  have he : t+p-p=t := by omega
  rw [he] at h
  have he' : t-(-p)=t+p := by omega
  rw [he']
  exact h.symm

theorem period_nat_mul (c : ℤ → ℤ) (p : ℤ) (hp : Period c p) (n : ℕ) :
    Period c (p*(n:ℤ)) := by
  induction n with
  | zero => simpa using period_zero c
  | succ n ih =>
    rw [Int.natCast_succ,Int.mul_add,Int.mul_one]
    exact period_add c _ _ ih hp

theorem period_int_mul (c : ℤ → ℤ) (p : ℤ) (hp : Period c p) (n : ℤ) :
    Period c (p*n) := by
  cases n with
  | ofNat n => exact period_nat_mul c p hp n
  | negSucc n =>
    have h := period_neg c (p*((n+1:ℕ):ℤ)) (period_nat_mul c p hp (n+1))
    have he : p * Int.negSucc n = -(p*((n+1:ℕ):ℤ)) := by simp [Int.negSucc_eq, Int.mul_add, Int.add_comm]
    rwa [he]

/-- Euclidean descent in the period group. -/
theorem period_gcd_scaled (c : ℤ → ℤ) (s : ℤ) (a b : ℕ)
    (ha : Period c (s*(a:ℤ))) (hb : Period c (s*(b:ℤ))) :
    Period c (s*((a.gcd b:ℕ):ℤ)) := by
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    by_cases hb0 : b=0
    · subst b
      simpa using ha
    · have hbp : 0<b := by omega
      have hmod : Period c (s*((a%b:ℕ):ℤ)) := by
        have h := period_nat_mul c (s*(b:ℤ)) hb (a/b)
        have hneg := period_neg c _ h
        have hdiff := period_add c _ _ ha hneg
        have he : s*(a:ℤ)+ -(s*(b:ℤ)*( (a/b:ℕ):ℤ)) = s*((a%b:ℕ):ℤ) := by
          have hnat := Nat.mod_add_div a b
          have hc : ((a%b:ℕ):ℤ)+(b:ℤ)*((a/b:ℕ):ℤ)=(a:ℤ) := by exact_mod_cast hnat
          rw [← hc,Int.mul_add,Int.mul_assoc]
          omega
        rwa [he] at hdiff
      have h := ih (a%b) (Nat.mod_lt a hbp) b hb hmod
      rw [Nat.gcd_comm a b, Nat.gcd_rec, Nat.gcd_comm (a%b) b]
      exact h

end Atlas426.Prime

namespace Atlas426.Prime

def NatCover (A : Finset ℕ) (c : ℤ → ℤ) : Prop :=
  ∀ t : ℤ, (∑ a ∈ A, c (t-(a:ℤ)))=1

def stride (A : Finset ℕ) : ℕ := A.gcd id

theorem stride_dvd (A : Finset ℕ) (a : ℕ) (ha : a∈A) : stride A ∣ a :=
  Finset.gcd_dvd (f := id) ha

theorem stride_pos (p : ℕ) [Fact p.Prime] (A : Finset ℕ) (hcard : A.card=p) :
    0<stride A := by
  by_contra h
  have hz : stride A=0 := by omega
  have hall : ∀ a ∈ A, a=0 := Finset.gcd_eq_zero_iff.mp hz
  have hsub : A ⊆ {0} := by
    intro a ha
    simp [hall a ha]
  have hle := Finset.card_le_card hsub
  rw [hcard,Finset.card_singleton] at hle
  have hp := (Fact.out : p.Prime).two_le
  omega

theorem period_finset_gcd (c : ℤ → ℤ) (s : ℤ) (A : Finset ℕ)
    (h : ∀ a ∈ A, Period c (s*(a:ℤ))) :
    Period c (s*((stride A):ℤ)) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    unfold stride
    rw [Finset.gcd_empty]
    simpa using period_zero c
  | @insert a A ha ih =>
    have h1 := h a (Finset.mem_insert_self _ _)
    have h2 := ih (fun b hb => h b (Finset.mem_insert_of_mem hb))
    unfold stride
    rw [Finset.gcd_insert]
    change Period c (s*((a.gcd (stride A)):ℤ))
    exact period_gcd_scaled c s a (stride A) h1 h2

/-- Every complement of a normalized prime-sized tile has period p*gcd(A). -/
theorem prime_stride_period (p : ℕ) [Fact p.Prime] (A : Finset ℕ)
    (hcard : A.card=p) (hzero : 0∈A) (c : ℤ → ℤ) (hc : Binary c)
    (ht : NatCover A c) :
    Period c ((p:ℤ)*(stride A:ℤ)) := by
  let e : ℕ ↪ ℤ := ⟨Int.ofNat,fun _ _ h => Int.natCast_inj.mp h⟩
  let B := A.map e
  have hBcard : B.card=p := by simpa [B] using hcard
  have hBcover : Cover B c := by
    intro t
    change (∑ a ∈ A.map e, c (t-a))=1
    rw [Finset.sum_map]
    exact ht t
  apply period_finset_gcd c (p:ℤ) A
  intro a ha
  have ha' : (a:ℤ) ∈ B := Finset.mem_map.mpr ⟨a,ha,rfl⟩
  have hz' : (0:ℤ) ∈ B := Finset.mem_map.mpr ⟨0,hzero,rfl⟩
  intro t
  simpa using prime_difference_period p B hBcard c hc hBcover (a:ℤ) 0 ha' hz' t

/-- If two normalized tile gaps have the same stride residue, periodicity
makes their translate functions identical. -/
theorem prime_shift_reduce (p g n : ℕ) (c : ℤ → ℤ)
    (hp : Period c ((p:ℤ)*(g:ℤ))) (t : ℤ) :
    c (t-(g:ℤ)*(n:ℤ)) = c (t-(g:ℤ)*((n%p:ℕ):ℤ)) := by
  have hn := Nat.mod_add_div n p
  have hcast : ((n%p:ℕ):ℤ)+(p:ℤ)*((n/p:ℕ):ℤ)=(n:ℤ) := by exact_mod_cast hn
  have he : t-(g:ℤ)*(n:ℤ) =
      (t-(g:ℤ)*((n%p:ℕ):ℤ))-((p:ℤ)*(g:ℤ))*((n/p:ℕ):ℤ) := by
    rw [← hcast,Int.mul_add]
    have he' : (g:ℤ)*((p:ℤ)*((n/p:ℕ):ℤ)) = ((p:ℤ)*(g:ℤ))*((n/p:ℕ):ℤ) := by ac_rfl
    rw [he']
    omega
  rw [he]
  exact period_nat_mul c _ hp (n/p) _

/-- An exact Boolean covering cannot have two identical translates of the
complement at distinct tile elements. -/
theorem cover_distinct_translates (A : Finset ℕ) (c : ℤ → ℤ)
    (hc : Binary c) (ht : NatCover A c) (a b : ℕ)
    (ha : a∈A) (hb : b∈A) (hab : a≠b) :
    ¬ ∀ t, c (t-(a:ℤ))=c (t-(b:ℤ)) := by
  classical
  intro he
  have hz (z : ℤ) : c z=0 := by
    let t := z+(a:ℤ)
    let f : ℕ → ℤ := fun x => c (t-(x:ℤ))
    have h1 : (∑ x ∈ A.erase a,f x)+f a=1 :=
      (Finset.sum_erase_add A f ha).trans (ht t)
    have hb' : b∈A.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab,hb⟩
    have h2 := Finset.sum_erase_add (A.erase a) f hb'
    have hn : 0≤∑ x ∈ (A.erase a).erase b,f x :=
      Finset.sum_nonneg (fun x _ => (binary_bounds c hc _).1)
    have hf : f a=f b := he t
    have hfa : f a=0 ∨ f a=1 := hc _
    have hfaz : f a=0 := by omega
    have heq : t-(a:ℤ)=z := by dsimp [t]; omega
    change c (t-(a:ℤ))=0 at hfaz
    rwa [heq] at hfaz
  have h := ht 0
  simp [hz] at h

def ResidueComplete (p : ℕ) (A : Finset ℕ) : Prop :=
  Set.InjOn (fun a : ℕ => (a / stride A)%p) (A : Set ℕ)

theorem prime_residue_necessary (p : ℕ) [Fact p.Prime] (A : Finset ℕ)
    (hcard : A.card=p) (hzero : 0∈A) (c : ℤ → ℤ) (hc : Binary c) (ht : NatCover A c) :
    ResidueComplete p A := by
  have hp := prime_stride_period p A hcard hzero c hc ht
  intro a ha b hb he
  change a ∈ A at ha
  change b ∈ A at hb
  change (a/stride A)%p=(b/stride A)%p at he
  by_contra hn
  apply cover_distinct_translates A c hc ht a b ha hb hn
  intro t
  have hA : (stride A:ℤ)*((a/stride A:ℕ):ℤ)=(a:ℤ) := by
    exact_mod_cast Nat.mul_div_cancel' (stride_dvd A a ha)
  have hB : (stride A:ℤ)*((b/stride A:ℕ):ℤ)=(b:ℤ) := by
    exact_mod_cast Nat.mul_div_cancel' (stride_dvd A b hb)
  calc
    c (t-(a:ℤ)) = c (t-(stride A:ℤ)*((a/stride A:ℕ):ℤ)) := by rw [hA]
    _ = c (t-(stride A:ℤ)*((((a/stride A)%p):ℕ):ℤ)) := prime_shift_reduce p _ _ c hp _
    _ = c (t-(stride A:ℤ)*((((b/stride A)%p):ℕ):ℤ)) := by rw [he]
    _ = c (t-(stride A:ℤ)*((b/stride A:ℕ):ℤ)) := (prime_shift_reduce p _ _ c hp _).symm
    _ = c (t-(b:ℤ)) := by rw [hB]

end Atlas426.Prime

#print axioms Atlas426.Prime.prime_stride_period
#print axioms Atlas426.Prime.prime_residue_necessary

namespace Atlas426.Prime

noncomputable def blockMask (p g : ℕ) (t : ℤ) : ℤ :=
  if (t/(g:ℤ))%(p:ℤ)=0 then 1 else 0

theorem blockMask_binary (p g : ℕ) : Binary (blockMask p g) := by
  intro t
  unfold blockMask
  split <;> simp

/-- The constructive direction only uses a complete residue system, not
primality. It also gives a reusable stride certificate. -/
theorem block_cover_of_residues (p g : ℕ) (A : Finset ℕ)
    (hp : 0<p) (hg : 0<g) (hcard : A.card=p)
    (hdiv : ∀ a ∈ A, g∣a)
    (hinj : Set.InjOn (fun a : ℕ => (a/g)%p) (A : Set ℕ)) :
    NatCover A (blockMask p g) := by
  classical
  let res : ℕ → ℕ := fun a => (a/g)%p
  have hrange : A.image res=Finset.range p := by
    apply Finset.eq_of_subset_of_card_le
    · intro r hr
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hr
      exact Finset.mem_range.mpr (Nat.mod_lt _ hp)
    · rw [Finset.card_image_of_injOn hinj,Finset.card_range,hcard]
  intro t
  let q := t/(g:ℤ)
  let f : ℕ → ℤ := fun r => if (q-(r:ℤ))%(p:ℤ)=0 then 1 else 0
  have hterm (a : ℕ) (ha : a∈A) : blockMask p g (t-(a:ℤ))=f (res a) := by
    have he : (g:ℤ)*((a/g:ℕ):ℤ)=(a:ℤ) := by
      exact_mod_cast Nat.mul_div_cancel' (hdiv a ha)
    unfold blockMask
    change (if (t-(a:ℤ))/(g:ℤ)%(p:ℤ)=0 then (1:ℤ) else 0) = (if (t/(g:ℤ)-(((a/g)%p:ℕ):ℤ))%(p:ℤ)=0 then 1 else 0)
    have hdivEq : (t-(a:ℤ))/(g:ℤ)=t/(g:ℤ)-((a/g:ℕ):ℤ) := by
      calc
        _ = (t-(g:ℤ)*((a/g:ℕ):ℤ))/(g:ℤ) := congrArg (fun x : ℤ => (t-x)/(g:ℤ)) he.symm
        _ = _ := Int.sub_mul_ediv_left _ _ (by omega)
    simp only [hdivEq]
    have hm : (t/(g:ℤ)-((a/g:ℕ):ℤ))%(p:ℤ) =
        (t/(g:ℤ)-((((a/g)%p):ℕ):ℤ))%(p:ℤ) := by
      rw [Int.natCast_mod]
      rw [Int.sub_emod (t/(g:ℤ)) ((a/g:ℕ):ℤ) (p:ℤ)]
      rw [Int.sub_emod (t/(g:ℤ)) (((a/g:ℕ):ℤ)%(p:ℤ)) (p:ℤ)]
      rw [Int.emod_emod]
    simp only [hm]
  have hsum : (∑ a ∈ A,blockMask p g (t-(a:ℤ))) = ∑ r ∈ Finset.range p,f r := by
    calc
      _ = ∑ a ∈ A,f (res a) := Finset.sum_congr rfl hterm
      _ = ∑ r ∈ A.image res,f r := (Finset.sum_image hinj).symm
      _ = _ := by rw [hrange]
  let r0 := (q%(p:ℤ)).toNat
  have hr0 : 0≤q%(p:ℤ) := Int.emod_nonneg _ (by omega)
  have hrlt : q%(p:ℤ)<(p:ℤ) := Int.emod_lt_of_pos _ (by omega)
  have hrc : (r0:ℤ)=q%(p:ℤ) := Int.toNat_of_nonneg hr0
  have hrmem : r0∈Finset.range p := Finset.mem_range.mpr (by omega)
  have hsingle : f r0=1 := by
    dsimp [f]
    have he : (q-(r0:ℤ))%(p:ℤ)=0 := by
      apply (Int.emod_eq_emod_iff_emod_sub_eq_zero).mp
      rw [hrc,Int.emod_emod]
    simp [he]
  change (∑ a ∈ A,blockMask p g (t-(a:ℤ)))=1
  rw [hsum,Finset.sum_eq_single r0,hsingle]
  · intro r hr hne
    have hlt : r<p := Finset.mem_range.mp hr
    have hrmod : (r:ℤ)%(p:ℤ)=(r:ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
    have hne' : (q-(r:ℤ))%(p:ℤ)≠0 := by
      intro hz
      have h := (Int.emod_eq_emod_iff_emod_sub_eq_zero).mpr hz
      rw [hrmod,← hrc] at h
      exact hne (Int.natCast_inj.mp h.symm)
    simp [f,hne']
  · intro hn
    exact (hn hrmem).elim

theorem prime_residue_sufficient (p : ℕ) [Fact p.Prime] (A : Finset ℕ)
    (hcard : A.card=p) (hres : ResidueComplete p A) :
    NatCover A (blockMask p (stride A)) :=
  block_cover_of_residues p (stride A) A (Fact.out : p.Prime).pos
    (stride_pos p A hcard) hcard (stride_dvd A) hres

/-- Full normalized prime-cardinality tiling criterion, with a canonical
constructive complement. -/
theorem prime_tile_iff (p : ℕ) [Fact p.Prime] (A : Finset ℕ)
    (hcard : A.card=p) (hzero : 0∈A) :
    (∃ c : ℤ → ℤ, Binary c ∧ NatCover A c) ↔ ResidueComplete p A := by
  constructor
  · rintro ⟨c,hc,ht⟩
    exact prime_residue_necessary p A hcard hzero c hc ht
  · intro h
    exact ⟨_,blockMask_binary p _,prime_residue_sufficient p A hcard h⟩

end Atlas426.Prime

#print axioms Atlas426.Prime.block_cover_of_residues
#print axioms Atlas426.Prime.prime_tile_iff

namespace Atlas426.Prime

def Level (p : ℕ) (A : Finset ℕ) (k : ℕ) : Prop :=
  ∃ w : ℕ, ¬ p∣w ∧ stride A=p^k*w ∧ ResidueComplete p A

theorem prime_tile_level (p : ℕ) [Fact p.Prime] (A : Finset ℕ)
    (hcard : A.card=p) (hzero : 0∈A) (c : ℤ → ℤ) (hc : Binary c)
    (ht : NatCover A c) : ∃ k, Level p A k := by
  obtain ⟨k,w,hw,hg⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (stride_pos p A hcard).ne' p (Fact.out : p.Prime).ne_one
  exact ⟨k,w,hw,hg,prime_residue_necessary p A hcard hzero c hc ht⟩

theorem nonperiod_stride (p : ℕ) [Fact p.Prime] (A : Finset ℕ)
    (hcard : A.card=p) (c : ℤ → ℤ) (hc : Binary c) (ht : NatCover A c) :
    ¬ Period c (stride A:ℤ) := by
  intro h
  have hterm (a : ℕ) (ha : a∈A) : c (0-(a:ℤ))=c 0 := by
    obtain ⟨n,hn⟩ := stride_dvd A a ha
    have he : (stride A:ℤ)*(n:ℤ)=(a:ℤ) := by exact_mod_cast hn.symm
    rw [← he]
    exact period_nat_mul c _ h n 0
  have h := ht 0
  have he : (∑ a ∈ A,c (0-(a:ℤ))) = ∑ _a ∈ A,c 0 := Finset.sum_congr rfl hterm
  rw [he] at h
  rcases hc 0 with hz|ho
  · simp [hz] at h
  · simp [ho,hcard] at h
    have hp := (Fact.out : p.Prime).two_le
    omega

theorem period_collapse_prime (p g h : ℕ) (c : ℤ → ℤ)
    (hp : Period c ((p:ℤ)*(g:ℤ))) (hq : Period c ((p:ℤ)*(h:ℤ)))
    (hm : p∣h/g.gcd h) : Period c (h:ℤ) := by
  let d := g.gcd h
  let n := h/d
  have he : d*n=h := Nat.mul_div_cancel' (Nat.gcd_dvd_right g h)
  have hn : p*(n/p)=n := Nat.mul_div_cancel' hm
  have hper := period_gcd_scaled c (p:ℤ) g h hp hq
  have hnew := period_nat_mul c _ hper (n/p)
  have heq : ((p:ℤ)*(d:ℤ))*((n/p:ℕ):ℤ)=(h:ℤ) := by
    have hn' : (p:ℤ)*((n/p:ℕ):ℤ)=(n:ℤ) := by exact_mod_cast hn
    calc
      _=(d:ℤ)*((p:ℤ)*((n/p:ℕ):ℤ)) := by ac_rfl
      _=(d:ℤ)*(n:ℤ) := by rw [hn']
      _=_ := by exact_mod_cast he
  exact heq ▸ hnew

theorem larger_prime_power_quotient (p g h k l u v : ℕ)
    (hp : p.Prime) (hu : ¬ p∣u) (hk : k<l)
    (hg : g=p^k*u) (hh : h=p^l*v) :
    p∣h/g.gcd h := by
  let r := l-k
  let w := p^r*v
  have hl : l=k+r := by omega
  have hwr : h=p^k*w := by
    rw [hh,hl,pow_add]
    dsimp [w]
    ac_rfl
  have hw : p∣w := by
    obtain ⟨s,hs⟩ : ∃ s : ℕ, r=s+1 := ⟨r-1,by omega⟩
    dsimp [w]
    rw [hs,pow_succ]
    exact ⟨p^s*v,by ac_rfl⟩
  let d := u.gcd w
  have hd : d∣u := Nat.gcd_dvd_left u w
  have hdw : d∣w := Nat.gcd_dvd_right u w
  have hdn : ¬ p∣d := fun h => hu (Nat.dvd_trans h hd)
  have hmul : d*(w/d)=w := Nat.mul_div_cancel' hdw
  have hdiv : p∣d*(w/d) := by rwa [hmul]
  have hq : p∣w/d := (hp.dvd_mul.mp hdiv).resolve_left hdn
  have hdpos : 0<d := by
    by_contra hn
    have hz : d=0 := by omega
    exact hdn (by simp [hz])
  have hgcd : g.gcd h=p^k*d := by rw [hg,hwr,Nat.gcd_mul_left]
  have hqeq : h/(g.gcd h)=w/d := by
    rw [hgcd,hwr]
    have heq : p^k*w=(p^k*d)*(w/d) := by rw [Nat.mul_assoc,hmul]
    rw [heq,Nat.mul_div_cancel_left _ (Nat.mul_pos (Nat.pow_pos hp.pos) hdpos)]
  rwa [hqeq]

/-- Equal p-adic levels are forced by any shared Boolean complement. -/
theorem common_prime_level_eq (p : ℕ) [Fact p.Prime] (A B : Finset ℕ)
    (hA : A.card=p) (hB : B.card=p) (hzA : 0∈A) (hzB : 0∈B)
    (c : ℤ → ℤ) (hc : Binary c) (htA : NatCover A c) (htB : NatCover B c)
    (k l : ℕ) (hk : Level p A k) (hl : Level p B l) : k=l := by
  obtain ⟨u,hu,hg,_⟩ := hk
  obtain ⟨v,hv,hh,_⟩ := hl
  have hp := prime_stride_period p A hA hzA c hc htA
  have hq := prime_stride_period p B hB hzB c hc htB
  have hkl : ¬ k<l := by
    intro hlt
    have hm := larger_prime_power_quotient p (stride A) (stride B) k l u v
      (Fact.out : p.Prime) hu hlt hg hh
    exact nonperiod_stride p B hB c hc htB (period_collapse_prime p _ _ c hp hq hm)
  have hlk : ¬ l<k := by
    intro hlt
    have hm := larger_prime_power_quotient p (stride B) (stride A) l k v u
      (Fact.out : p.Prime) hv hlt hh hg
    exact nonperiod_stride p A hA c hc htA (period_collapse_prime p _ _ c hq hp hm)
  omega

theorem level_block_cover (p : ℕ) [Fact p.Prime] (A : Finset ℕ)
    (hcard : A.card=p) (k : ℕ) (hl : Level p A k) :
    NatCover A (blockMask p (p^k)) := by
  obtain ⟨w,hw,hg,hres⟩ := hl
  have hp := (Fact.out : p.Prime).pos
  have hpk : 0<p^k := Nat.pow_pos hp
  have hd : ∀ a∈A, p^k∣a := by
    intro a ha
    apply Nat.dvd_trans _ (stride_dvd A a ha)
    exact ⟨w,hg⟩
  have hquot (a : ℕ) (ha : a∈A) : a/(p^k)=w*(a/stride A) := by
    have he : stride A*(a/stride A)=a := Nat.mul_div_cancel' (stride_dvd A a ha)
    have he' : p^k*(w*(a/stride A))=a := by rw [← Nat.mul_assoc,← hg,he]
    calc
      _ = (p^k*(w*(a/stride A)))/(p^k) := congrArg (fun n : ℕ => n/(p^k)) he'.symm
      _ = _ := Nat.mul_div_cancel_left _ hpk
  apply block_cover_of_residues p (p^k) A hp hpk hcard hd
  intro a ha b hb he
  change a∈A at ha
  change b∈A at hb
  change (a/(p^k))%p=(b/(p^k))%p at he
  rw [hquot a ha,hquot b hb] at he
  have hcast : ((w*(a/stride A):ℕ):ZMod p)=((w*(b/stride A):ℕ):ZMod p) := by
    apply (ZMod.natCast_zmod_val _).symm.trans
    rw [ZMod.val_natCast,he,← ZMod.val_natCast]
    exact ZMod.natCast_zmod_val _
  push_cast at hcast
  have hw' : (w:ZMod p)≠0 := fun hz => hw ((ZMod.natCast_eq_zero_iff w p).mp hz)
  have hq : ((a/stride A:ℕ):ZMod p)=((b/stride A:ℕ):ZMod p) :=
    mul_left_cancel₀ hw' hcast
  have hh := congrArg ZMod.val hq
  rw [ZMod.val_natCast,ZMod.val_natCast] at hh
  exact hres ha hb hh

/-- Complete common-complement criterion for any nonempty family of
normalized prime-cardinality tiles, even infinite families. -/
theorem common_prime_family_iff (p : ℕ) [Fact p.Prime] (D : Set (Finset ℕ))
    (hD : D.Nonempty) (hcard : ∀ A∈D,A.card=p) (hzero : ∀ A∈D,0∈A) :
    (∃ c : ℤ → ℤ, Binary c ∧ ∀ A∈D,NatCover A c) ↔
      ∃ k : ℕ, ∀ A∈D,Level p A k := by
  constructor
  · rintro ⟨c,hc,ht⟩
    obtain ⟨A,hA⟩ := hD
    obtain ⟨k,hk⟩ := prime_tile_level p A (hcard A hA) (hzero A hA) c hc (ht A hA)
    refine ⟨k,?_⟩
    intro B hB
    obtain ⟨l,hl⟩ := prime_tile_level p B (hcard B hB) (hzero B hB) c hc (ht B hB)
    have he := common_prime_level_eq p A B (hcard A hA) (hcard B hB)
      (hzero A hA) (hzero B hB) c hc (ht A hA) (ht B hB) k l hk hl
    rwa [he]
  · rintro ⟨k,hk⟩
    exact ⟨blockMask p (p^k),blockMask_binary _ _,fun A hA => level_block_cover p A (hcard A hA) k (hk A hA)⟩

theorem pairwise_prime_family_iff (p : ℕ) [Fact p.Prime] (D : Set (Finset ℕ))
    (hD : D.Nonempty) (hcard : ∀ A∈D,A.card=p) (hzero : ∀ A∈D,0∈A) :
    (∀ A∈D,∀ B∈D,∃ c : ℤ → ℤ, Binary c ∧ NatCover A c ∧ NatCover B c) ↔
      ∃ c : ℤ → ℤ, Binary c ∧ ∀ A∈D,NatCover A c := by
  constructor
  · intro h
    obtain ⟨A,hA⟩ := hD
    obtain ⟨c,hc,ht,_⟩ := h A hA A hA
    obtain ⟨k,hk⟩ := prime_tile_level p A (hcard A hA) (hzero A hA) c hc ht
    apply (common_prime_family_iff p D ⟨A,hA⟩ hcard hzero).mpr
    refine ⟨k,?_⟩
    intro B hB
    obtain ⟨c',hc',htA,htB⟩ := h A hA B hB
    obtain ⟨l,hl⟩ := prime_tile_level p B (hcard B hB) (hzero B hB) c' hc' htB
    have he := common_prime_level_eq p A B (hcard A hA) (hcard B hB)
      (hzero A hA) (hzero B hB) c' hc' htA htB k l hk hl
    rwa [he]
  · rintro ⟨c,hc,ht⟩ A hA B hB
    exact ⟨c,hc,ht A hA,ht B hB⟩

end Atlas426.Prime

#print axioms Atlas426.Prime.prime_tile_level
#print axioms Atlas426.Prime.nonperiod_stride
#print axioms Atlas426.Prime.period_collapse_prime
#print axioms Atlas426.Prime.larger_prime_power_quotient
#print axioms Atlas426.Prime.common_prime_level_eq
#print axioms Atlas426.Prime.level_block_cover
#print axioms Atlas426.Prime.common_prime_family_iff
#print axioms Atlas426.Prime.pairwise_prime_family_iff

namespace Atlas426.Prime

/-- One offset a is unique; the complementary signed integer is forced to
be t-a. Thus this is literal unique-representation tiling for normalized A. -/
def UniqueCover (A : Finset ℕ) (C : Set ℤ) : Prop :=
  ∀ t : ℤ, ∃! a : ℕ, a∈A ∧ t-(a:ℤ)∈C

theorem uniqueCover_indicator (A : Finset ℕ) (C : Set ℤ)
    (h : UniqueCover A C) :
    ∃ c : ℤ → ℤ, Binary c ∧ NatCover A c := by
  classical
  let c : ℤ → ℤ := fun t => if t∈C then 1 else 0
  refine ⟨c,?_,?_⟩
  · intro t
    by_cases ht : t∈C <;> simp [c,ht]
  · intro t
    obtain ⟨a,ha,hu⟩ := h t
    rw [Finset.sum_eq_single a]
    · simp [c,ha.2]
    · intro b hb hba
      have hn : t-(b:ℤ)∉C := fun hC => hba (hu b ⟨hb,hC⟩)
      simp [c,hn]
    · intro hn
      exact (hn ha.1).elim

theorem binaryCover_unique (A : Finset ℕ) (c : ℤ → ℤ)
    (hc : Binary c) (ht : NatCover A c) : UniqueCover A {t | c t=1} := by
  classical
  intro t
  let f : ℕ → ℤ := fun a => c (t-(a:ℤ))
  have hsum : (∑ a∈A,f a)=1 := ht t
  have hex : ∃ a∈A, f a=1 := by
    by_contra! h
    have hz : ∀ a∈A,f a=0 := by
      intro a ha
      exact (hc (t-(a:ℤ))).resolve_right (h a ha)
    have hzero : (∑ a∈A,f a)=0 := Finset.sum_eq_zero hz
    omega
  obtain ⟨a,ha,hfa⟩ := hex
  refine ⟨a,⟨ha,hfa⟩,?_⟩
  intro b hb
  have hfb : f b=1 := hb.2
  by_contra hn
  have hb' : b∈A.erase a := Finset.mem_erase.mpr ⟨hn,hb.1⟩
  have h1 : (∑ x∈A.erase a,f x)+f a=1 :=
    (Finset.sum_erase_add A f ha).trans hsum
  have h2 := Finset.sum_erase_add (A.erase a) f hb'
  have hnonneg : 0≤∑ x∈(A.erase a).erase b,f x :=
    Finset.sum_nonneg (fun x _ => (binary_bounds c hc _).1)
  omega

theorem prime_set_tile_iff (p : ℕ) [Fact p.Prime] (A : Finset ℕ)
    (hcard : A.card=p) (hzero : 0∈A) :
    (∃ C : Set ℤ, UniqueCover A C) ↔ ResidueComplete p A := by
  rw [← prime_tile_iff p A hcard hzero]
  constructor
  · rintro ⟨C,hC⟩
    exact uniqueCover_indicator A C hC
  · rintro ⟨c,hc,ht⟩
    exact ⟨_,binaryCover_unique A c hc ht⟩

/-- One common literal subset complement iff the shared prime level
criterion holds. The indicator is chosen once, not separately by tile. -/
theorem common_prime_set_family_iff (p : ℕ) [Fact p.Prime] (D : Set (Finset ℕ))
    (hD : D.Nonempty) (hcard : ∀ A∈D,A.card=p) (hzero : ∀ A∈D,0∈A) :
    (∃ C : Set ℤ, ∀ A∈D,UniqueCover A C) ↔
      ∃ k : ℕ, ∀ A∈D,Level p A k := by
  rw [← common_prime_family_iff p D hD hcard hzero]
  constructor
  · rintro ⟨C,hC⟩
    classical
    let c : ℤ → ℤ := fun t => if t∈C then 1 else 0
    refine ⟨c,?_,?_⟩
    · intro t
      by_cases ht : t∈C <;> simp [c,ht]
    · intro A hA t
      obtain ⟨a,ha,hu⟩ := hC A hA t
      rw [Finset.sum_eq_single a]
      · simp [c,ha.2]
      · intro b hb hba
        have hn : t-(b:ℤ)∉C := fun h => hba (hu b ⟨hb,h⟩)
        simp [c,hn]
      · intro hn
        exact (hn ha.1).elim
  · rintro ⟨c,hc,ht⟩
    exact ⟨_,fun A hA => binaryCover_unique A c hc (ht A hA)⟩

end Atlas426.Prime

#print axioms Atlas426.Prime.uniqueCover_indicator
#print axioms Atlas426.Prime.binaryCover_unique
#print axioms Atlas426.Prime.prime_set_tile_iff
#print axioms Atlas426.Prime.common_prime_set_family_iff
