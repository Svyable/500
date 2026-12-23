module
public import Insert
@[expose] public section
namespace Piles

/-- A fixed total below the affine part of the square formula suffices to
rule out every threshold that includes this total. -/
theorem threshold_test {k : ℕ} (hk : 0 < k) {b N S : ℤ} (h : Uniform k b)
    (hN : (k:ℤ)*k*b ≤ N) (hc : S ∈ budgets k N) :
    N+(k:ℤ)*tri k ≤ k*S := by
  let d : ℤ := (k:ℤ)*k
  have hd : 0 < d := by unfold d; positivity
  let B := N/d
  let r := (N%d).toNat
  have hm := Int.emod_nonneg N hd.ne'
  have ht := Int.emod_lt_of_pos N hd
  have hr : r < k*k := by
    have : (r:ℤ) < (k:ℤ)*k := by dsimp [r]; rw [Int.toNat_of_nonneg hm]; exact ht
    exact_mod_cast this
  have eq : (k:ℤ)*k*B+r = N := by
    dsimp [B,r]
    rw [Int.toNat_of_nonneg hm]
    rw [add_comm]
    exact Int.emod_add_mul_ediv N d
  have hb : b ≤ B := by
    apply le_of_mul_le_mul_left _ hd
    by_contra! bad
    have hlt : B < b := lt_of_mul_lt_mul_left bad hd.le
    have hh : d*(B+1) ≤ d*b := mul_le_mul_of_nonneg_left (by omega) hd.le
    change d*b ≤ N at hN
    change d*B+r = N at eq
    have rr : (r:ℤ) < d := by unfold r; rw [Int.toNat_of_nonneg hm]; exact ht
    linarith
  have hs : rootCeil r ≤ k := by
    unfold rootCeil; split
    · omega
    · exact Nat.sqrt_lt.mpr (by omega)
  have hsq : r ≤ rootCeil r * rootCeil r := by
    unfold rootCeil; split
    · omega
    · have := Nat.lt_succ_sqrt (r-1); simp only [Nat.succ_eq_add_one] at this; omega
  have hroot : (r:ℤ) ≤ (k:ℤ)*rootCeil r := by
    exact_mod_cast hsq.trans (Nat.mul_le_mul_right _ hs)
  have hl := (h B hb r hr).2 (show S ∈ budgets k ((k:ℤ)*k*B+r) by rwa [eq])
  change (k:ℤ)*B+tri k+rootCeil r ≤ S at hl
  linarith only [eq,hroot,mul_le_mul_of_nonneg_left hl (Int.natCast_nonneg k)]

/-- Insert a t by t game into a j by j game with room for trailing zeroes. -/
theorem growth_parameters (j t m h : ℕ) (hj : 64 ≤ j) (hm : 8 ≤ m)
    (ht : 0 < t) (hspace : t*t ≤ 2*j) (hfill : 3*j ≤ 2*(t*t))
    (hsize : 8*(t*m) ≤ j) (hmid : 8*h ≤ j) (hwide : j ≤ 10*h)
    {b : ℤ} (uniform : Uniform (j+1) b) : (j:ℤ)*m < b := by
  let D : ℤ := 3*j*m
  let E : ℤ := 2*j*m
  have jt : t ≤ j := by nlinarith
  have j0 : (64:ℤ) ≤ j := by omega
  have hD : 24*(j:ℤ) ≤ D := by
    dsimp [D]
    linarith only [mul_le_mul_of_nonneg_left (show (8:ℤ) ≤ m by omega) (Int.natCast_nonneg j)]
  have hE : 16*(j:ℤ) ≤ E := by
    dsimp [E]
    linarith only [mul_le_mul_of_nonneg_left (show (8:ℤ) ≤ m by omega) (Int.natCast_nonneg j)]
  have htj : (t:ℤ)*t ≤ 2*j := by exact_mod_cast hspace
  have hfill' : 3*(j:ℤ) ≤ 2*(t*t : ℤ) := by exact_mod_cast hfill
  have hsize' : 8*((t:ℤ)*m) ≤ j := by exact_mod_cast hsize
  have cost : 4*((t:ℤ)*E+tri t) ≤ (j:ℤ)*j+4*j := by
    dsimp [E]
    linarith only [twice ht,htj,Int.natCast_nonneg t,
      mul_le_mul_of_nonneg_right hsize' (Int.natCast_nonneg j)]
  have hj2 : 64*(j:ℤ) ≤ (j:ℤ)*j :=
    mul_le_mul_of_nonneg_right j0 (Int.natCast_nonneg j)
  have triJ := twice (show 0 < j by omega)
  have cap := inserted (k := j+1) (j := j) (t := t) (h := h) (by nlinarith)
    (by omega) D E (by omega) (by omega) (by
      have : 2*D = 3*E := by dsimp [D,E]; ring
      omega) (by
      have big := mul_le_mul_of_nonneg_left hD (Int.natCast_nonneg h)
      have wide := mul_le_mul_of_nonneg_right (show (j:ℤ) ≤ 10*h by omega) (Int.natCast_nonneg j)
      linarith only [cost,hj2,triJ,big,wide,mul_nonneg (Int.natCast_nonneg h) (Int.natCast_nonneg j)]) (by
      have small := mul_le_mul_of_nonneg_right (show 8*(h:ℤ) ≤ j by omega) (Int.natCast_nonneg j)
      linarith only [cost,hj2,triJ,small])
  by_contra! bad
  have mass : ((j:ℤ)+1)*j*D ≤ (j:ℤ)*j*D+(t:ℤ)*t*E := by
    dsimp [D,E]
    linarith only [mul_le_mul_of_nonneg_right hfill' (show 0 ≤ (j:ℤ)*m by positivity)]
  have need : ((j:ℤ)+1)*(j+1)*b ≤ ((j:ℤ)+1)*j*D := by
    have g : ((j:ℤ)+1)*b ≤ j*D := by
      dsimp [D]
      have hh := mul_le_mul_of_nonneg_left bad (show 0 ≤ (j:ℤ)+1 by positivity)
      have hjj := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ 2*j by omega)
        (show 0 ≤ (j:ℤ)*m by positivity)
      linarith only [hh,hjj]
    linarith only [mul_le_mul_of_nonneg_left g (show 0 ≤ (j:ℤ)+1 by positivity)]
  have hl := threshold_test (N := (j:ℤ)*j*D+(t:ℤ)*t*E) (Nat.succ_pos j) uniform (by push_cast; exact need.trans mass) cap
  have triK : tri (j+1) = tri j + j := by rw [tri,tri,Fin.sum_univ_castSucc]; simp
  rw [triK] at hl
  push_cast at hl
  linarith only [hl,mass,hj2,j0]

theorem growth (j : ℕ) (hj : 16384 ≤ j) {b : ℤ} (h : Uniform (j+1) b) :
    (j:ℤ)*(↑(Nat.sqrt j / 16) : ℤ) < b := by
  let t := Nat.sqrt (2*j)
  let m := Nat.sqrt j
  have tl : t*t ≤ 2*j := by
    by_contra! bad
    exact (lt_irrefl _) (Nat.sqrt_lt.mpr bad)
  have ml : m*m ≤ j := by
    by_contra! bad
    exact (lt_irrefl _) (Nat.sqrt_lt.mpr bad)
  have tu : 2*j < (t+1)*(t+1) := Nat.lt_succ_sqrt _
  have mu : j < (m+1)*(m+1) := Nat.lt_succ_sqrt _
  have hm : 128 ≤ m := by
    by_contra! bad
    have := Nat.mul_self_le_mul_self (show m+1 ≤ 128 by omega)
    omega
  have tm : t ≤ 2*m := by nlinarith
  have tsmall : 8*t+8 ≤ j := by nlinarith
  apply growth_parameters j t (m/16) (j/8) (by omega) (by omega)
    (by nlinarith) tl (by nlinarith) _ (by omega) (by omega) h
  have hmul := Nat.mul_le_mul tm (show 16*(m/16) ≤ m by omega)
  nlinarith

#print axioms growth
end Piles
