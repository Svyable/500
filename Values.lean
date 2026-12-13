module

public import Derivative
public import Mass

@[expose] public section

namespace PrimeRota
variable {p : ℕ} [hp : Fact p.Prime]
local notation "I" => Option (ZMod p)
variable (K : Type*) [Field K] [CharP K p]

omit hp in
theorem odd_ne (h : 2 < p) : (2:K) ≠ 0 := by
  have e : ((2:ℕ) : K) ≠ 0 := fun e => Nat.not_dvd_of_pos_of_lt (by decide) h
    ((CharP.cast_eq_zero_iff K p 2).mp e)
  simpa using e

theorem scalar_ne (h : 2 < p) : (d p : K) ≠ 0 := by
  have n : (d p : ZMod p) ≠ 0 := by
    rw [d,Int.cast_mul,Int.cast_pow,Int.cast_natCast]
    refine mul_ne_zero (pow_ne_zero _ ?_) (red_ne h)
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun q => (Nat.not_le_of_lt (show p - 1 < p by omega)) ((hp.out.dvd_factorial).mp q)
  let f := ZMod.castHom (dvd_refl p) K
  rw [← map_intCast f]
  exact (map_ne_zero_iff f f.injective).mpr n

namespace Site
variable (s : Site (Option (ZMod p)))
noncomputable def tau (x y z : I × I) : K := (s.T x y z : K)

omit [CharP K p] in
theorem ab_swap (h : 2 < p) (x y z : I × I) :
    s.tau K x y z = s.tau K y x z :=
  congrArg (fun a : ℤ => (a:K)) (s.swap12 (even_size h) _ _ _)

omit [CharP K p] in
theorem bc_swap (h : 2 < p) (x y z : I × I) :
    s.tau K x y z = s.tau K x z y :=
  congrArg (fun a : ℤ => (a:K)) (s.swap23 (even_size h) _ _ _)

omit [CharP K p] in
theorem rot (h : 2 < p) (x y z : I × I) :
    s.tau K x y z = s.tau K y z x :=
  (s.ab_swap K h x y z).trans (s.bc_swap K h _ _ _)

theorem triple (h : 2 < p) (x : I) : s.tau K (x,x) (x,x) (x,x) = 0 := by
  rw [tau,diagonal]
  have e := congrArg (fun a : ℤ => (a:K)) (three_same h _ _ _ x s.ab s.ac s.bc)
  simpa [CharP.cast_eq_zero K p] using e

theorem double (h : 2 < p) (x y : I) (xy : x ≠ y) :
    s.tau K (x,x) (x,x) (y,y) = 2 * d p := by
  rw [tau,diagonal]
  have e := congrArg (fun a : ℤ => (a:K)) (three_twice h _ _ _ _ _ s.ab s.ac s.bc xy)
  simpa [CharP.cast_eq_zero K p] using e

theorem distinct (h : 2 < p) (x y z : I) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    s.tau K (x,x) (y,y) (z,z) = 5 * d p := by
  rw [tau,diagonal]
  have e := congrArg (fun a : ℤ => (a:K)) (three_diff h _ _ _ _ _ _ s.ab s.ac s.bc xy xz yz)
  simp only [Int.cast_mul,Int.cast_sub,Int.cast_pow,Int.cast_one,Int.cast_ofNat,Int.cast_natCast,
    CharP.cast_eq_zero K p,zero_sub,neg_one_sq,one_mul] at e
  rw [e]
  ring

omit [CharP K p] in
lemma cast_inf (i j a b c d e f : I) :
    bracket i j a b (fun X => s.tau K X (c,d) (e,f)) +
    bracket i j c d (fun Y => s.tau K (a,b) Y (e,f)) +
    bracket i j e f (fun Z => s.tau K (a,b) (c,d) Z) = 0 := by
  simpa only [bracket,tau,Int.cast_add,Int.cast_sub,Int.cast_ite,Int.cast_zero] using
    congrArg (fun z : ℤ => (z:K)) (s.inf i j a b c d e f)

lemma short (h : 2 < p) (i j : I) (ij : i ≠ j) :
    s.tau K (j,i) (i,j) (i,i) = -(d p : K) := by
  have q := s.cast_inf K i j j i i i i i
  simp only [bracket,ij.symm,↓reduceIte,s.triple K h] at q
  rw [s.bc_swap K h (j,i) (i,i) (i,j),s.rot K h (j,j),s.double K h _ _ ij] at q
  apply mul_left_cancel₀ (odd_ne K h)
  grind

lemma long (h : 2 < p) (i j k : I) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    s.tau K (j,i) (i,j) (k,k) = -3 * d p := by
  have q := s.cast_inf K i j j i i i k k
  simp only [bracket,ij.symm,ik.symm,jk,↓reduceIte] at q
  rw [s.double K h _ _ ik,s.distinct K h _ _ _ ij.symm jk ik] at q
  grind

lemma cycle (h : 2 < p) (i j k : I) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    s.tau K (j,k) (k,i) (i,j) = 2 * d p := by
  have q := s.cast_inf K i j j k k i i i
  simp only [bracket,ij.symm,ik.symm,jk,↓reduceIte] at q
  rw [s.ab_swap K h (i,k),s.short K h i k ik,s.long K h k j i jk.symm ik.symm ij.symm] at q
  grind

end Site
end PrimeRota
