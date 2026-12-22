import Support

/-! Odd Walsh levels under a one-unit excess in the support bound. -/
namespace FourBias
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {f : Finset ι → Bool} {w : Finset ι → ℤ}

def gap (w : Finset ι → ℤ) (x s : Finset ι) :=
  w s * chi s x - (w s * eps s) * chi s x

def allowance (w : Finset ι → ℤ) (s : Finset ι) :=
  4 * oddTerm w s - w s + w s * eps s + slack w s

def single (w : Finset ι → ℤ) (s : Finset ι) := if s.card = 1 then w s else 0

omit [Fintype ι] in
theorem signChi (s x : Finset ι) : chi s x = 1 ∨ chi s x = -1 := by
  have sq : chi s x * chi s x = 1 := by
    unfold chi
    rw [← prod_mul_distrib]
    exact prod_eq_one fun _ _ => by unfold sign; split <;> norm_num
  have z : (chi s x - 1) * (chi s x + 1) = 0 := by linarith
  rcases mul_eq_zero.mp z with a|a <;> omega

theorem gapSum (e : ∀ x, g f x = ∑ t, w t * chi t x) (x : Finset ι) :
    ∑ s, gap w x s = g f x - g f (univ \ x) := by
  have eq (s : Finset ι) : chi s (univ \ x) = eps s * chi s x := by
    have a : chi s (univ \ x) * chi s x = eps s := by
      rw [← last,chi,chi,← prod_union sdiff_disjoint,sdiff_union_of_subset (subset_univ _)]
      rfl
    rw [← a,mul_assoc]
    rcases signChi s x with t|t <;> rw [t] <;> ring
  simp only [gap,sum_sub_distrib,e,eq,mul_assoc]

theorem gapMod (e : ∀ x, g f x = ∑ t, w t * chi t x) (x : Finset ι) :
    (16:ℤ) ∣ ∑ s, gap w x s := by
  rw [gapSum e]
  unfold g
  split <;> split <;> norm_num

set_option maxHeartbeats 1200000

theorem gapBound (d : ∀ s, 4 < s.card → w s = 0) (n : Fintype.card ι = 9)
    (x s : Finset ι) : -gap w x s ≤ allowance w s := by
  have hn := (zeroShape d n s).1
  by_cases k : 4 < s.card
  · simpa [gap,allowance,oddTerm,d s k] using hn
  have vv (u : ℤ) : u ≤ u^2 ∧ -u ≤ u^2 := by
    by_cases z : u = 0
    · simp [z]
    rcases lt_or_gt_of_ne z with a|a
    · have : u ≤ -1 := by omega
      constructor <;> nlinarith
    · have : u ≥ 1 := by omega
      constructor <;> nlinarith
  have levels : s.card = 0 ∨ s.card = 2 ∨ s.card = 4 ∨ (s.card = 1 ∨ s.card = 3) := by omega
  rcases levels with k|k|k|k
  · simpa [gap,allowance,eps,k,oddTerm] using hn
  · simpa [gap,allowance,eps,k,oddTerm] using hn
  · simpa [gap,allowance,eps,k,oddTerm] using hn
  have ne : s ≠ ∅ := by intro r; simp [r] at k
  rcases signChi s x with v|v <;> rcases k with a|a <;>
    norm_num [gap,allowance,oddTerm,slack,ne,a,eps,K,v,n] <;>
    linarith only [(vv (w s)).1,(vv (w s)).2]

omit [Fintype ι] [DecidableEq ι] in
theorem oddSplit (d : ∀ s, 4 < s.card → w s = 0) (s : Finset ι) :
    w s - w s * eps s = 2*single w s + 2*oddTerm w s := by
  by_cases k : 4 < s.card
  · simp [d s k,single,oddTerm]
  have levels : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 ∨ s.card = 3 ∨ s.card = 4 := by omega
  rcases levels with z|z|z|z|z <;> norm_num [eps,z,single,oddTerm] <;> ring

theorem noSaturation (e : ∀ x, g f x = ∑ t, w t * chi t x)
    (d : ∀ s, 4 < s.card → w s = 0) (n : Fintype.card ι = 9)
    (zero : ∀ s, slack w s = 0) (mass1 : ∑ s, single w s = -4)
    (i : ι) (sat : ∀ s, -gap w {i} s = allowance w s) : False := by
  have test (j : ι) (s : Finset ι) :
      gap w {j} s + gap w (two i j) s = 4 * (single w s * chi s {j}) := by
    have val : chi s (two i j) = chi s {i} * chi s {j} := by
      by_cases t : i = j
      · subst j
        simp only [two,ite_true,chi,prod_empty,prod_singleton,sign]
        split <;> norm_num
      simp only [two,ite_eq_right t,chi,prod_insert (show i ∉ ({j} : Finset ι) by simpa),
        prod_singleton]
    have v := sat s
    unfold allowance gap at v
    rw [zero] at v
    unfold gap
    rw [val]
    rcases signChi s {j} with q|q <;> rw [q] <;> linarith only [v,oddSplit d s]
  have all (j : ι) : w {j} = 0 := by
    have r := sum_congr (s₁:=univ) rfl (fun s _ => test j s)
    rw [sum_add_distrib,← mul_sum] at r
    have eq (s : Finset ι) : single w s * chi s {j} =
        single w s - 2*(if s = {j} then w {j} else 0) := by
      by_cases a : s = {j}
      · subst s; simp [single,chi,sign]; ring
      rw [ite_eq_right a]
      by_cases b : s.card = 1
      · have l : j ∉ s := by
          intro k
          exact a (eq_of_subset_of_card_le (singleton_subset_iff.mpr k) (by simp [b])).symm
        simp only [chi,prod_singleton,sign,ite_eq_right l,mul_one,mul_zero,sub_zero]
      simp [single,b]
    simp only [eq,sum_sub_distrib,← mul_sum,sum_ite_eq',mem_univ,ite_true,mass1] at r
    have a := gapMod e {j}
    have b := gapMod e (two i j)
    have c := ((zeroShape d n {j}).2 (zero _)).1 (.inl (card_singleton _))
    omega
  have r : ∑ s, single w s = 0 := by
    apply sum_eq_zero
    intro s _
    unfold single
    split
    · obtain ⟨j,rfl⟩ := card_eq_one.mp (by assumption : s.card = 1)
      exact all j
    · rfl
  omega

/-- At most nineteen quartics force antipodal symmetry. -/
theorem nineteenSpectrum (h : Full f) (e : ∀ x, g f x = ∑ t, w t * chi t x)
    (d : ∀ s, 4 < s.card → w s = 0) (n : Fintype.card ι = 9)
    (b : f univ = false) (cnt : count f = 19) :
    pairs f = 0 ∧ w ∅ = -1 ∧ (∑ s, slack w s) = 4 ∧
      ∀ s, s.card = 1 ∨ s.card = 3 → w s = 0 := by
  let Z : ℤ := ∑ i, if f (univ.erase i) = false then 1 else 0
  have id := identity h e d
  dsimp only at id
  rw [n,b,show defects f = pairs f + 2*Z from rfl] at id
  norm_num only [Nat.cast_ofNat,Bool.false_eq_true,ite_false] at id
  have sl := ledger h e d n b
  rw [cnt,mul_assoc 2 (w ∅) (w ∅ + 1)] at sl
  have pn : 0 ≤ pairs f := sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> decide
  have zn : 0 ≤ Z := sum_nonneg fun _ _ => by split <;> decide
  have nn := fun s (_ : s ∈ (univ : Finset (Finset ι))) => (zeroShape d n s).1
  have tot := sum_nonneg nn
  have non : 0 ≤ w ∅ * (w ∅+1) := by
    rcases le_or_gt 0 (w ∅) with a|a
    · exact mul_nonneg a (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have pf : pairs f = 0 := by omega
  have up : w ∅ ≤ 1 := by
    by_contra! r
    have : 2 ≤ w ∅ := by omega
    nlinarith
  have od : ∑ s, oddTerm w s = 2*Z := odds h e d n b
  have bound : ∑ s, allowance w s = 8*Z + ∑ s, slack w s := by
    simp only [allowance,sum_add_distrib,sum_sub_distrib,← mul_sum,od,atZero h e,atTop e,b,
      Bool.false_eq_true,ite_false]
    ring
  have test (x : Finset ι) := sum_le_sum (s:=univ) (fun s _ => gapBound d n x s)
  have z0 : Z = 0 := by
    by_contra nz
    obtain ⟨i,m⟩ : ∃ i, f (univ.erase i) = false := by
      by_contra! no
      exact nz (sum_eq_zero fun i _ => ite_eq_right (no i))
    have r := test {i}
    have eq : ∑ s, -gap w {i} s = 16 := by
      rw [sum_neg_distrib,gapSum e,sdiff_singleton_eq_erase]
      norm_num [g,m,h.2]
    rw [eq,bound] at r
    have one : w ∅ = 1 := by omega
    rw [one] at sl
    have zero := (sum_eq_zero_iff_of_nonneg nn).mp (by omega)
    have sat := (sum_eq_sum_iff_of_le (s:=univ) (fun s _ => gapBound d n {i} s)).mp (by omega)
    have o := sum_congr (s₁:=univ) rfl (fun s _ => oddSplit d s)
    simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,atZero h e,atTop e,od,b,
      Bool.false_eq_true,ite_false] at o
    exact noSaturation e d n (fun s => zero s (mem_univ _)) (by omega) i
      (fun s => sat s (mem_univ _))
  have z : w ∅ = -1 := by omega
  rw [z] at sl
  have down (x : Finset ι) : g f (univ \ x) ≤ g f x := by
    have r := test x
    have v := gapMod e x
    rw [sum_neg_distrib,gapSum e,bound] at r
    rw [gapSum e] at v
    omega
  have vanish (x : Finset ι) : ∑ s, gap w x s = 0 := by
    have v := down (univ \ x)
    rw [show univ \ (univ \ x) = x by ext; simp] at v
    rw [gapSum e,le_antisymm v (down x),sub_self]
  refine ⟨pf,z,by omega,?_⟩
  intro s k
  have a : ∑ x, (∑ t, gap w x t) * chi s x = 0 := by simp [vanish]
  simp only [sum_mul] at a
  rw [sum_comm] at a
  simp only [gap,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum,orth,mul_ite,mul_zero,
    sum_ite_eq',mem_univ,ite_true] at a
  rcases k with l|l <;> norm_num [eps,n,l] at a <;> omega
#print axioms nineteenSpectrum
end FourBias
