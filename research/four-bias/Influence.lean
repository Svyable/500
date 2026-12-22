import Blocks

/-! The minimum influence of a specified direction under full sensitivity. -/
namespace FourBias
open Finset
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Directed edges, so each changing edge is counted from both endpoints. -/
def swings (f : Finset ι → Bool) (i : ι) : ℤ :=
  ∑ x, if f x = f (symmDiff x {i}) then 0 else 1

def misses (f : Finset ι → Bool) (i : ι) : ℤ :=
  (∑ j, if i ≠ j ∧ f {i,j} = false then 1 else 0) +
  if f (univ.erase i) = false then 1 else 0

variable {f : Finset ι → Bool} {w : Finset ι → ℤ}

set_option maxHeartbeats 1200000

private theorem edgeEnergy (e : ∀ x, g f x = ∑ s, w s * chi s x)
    (n : Fintype.card ι = 9) (i : ι) :
    2 * swings f i = 8 * ∑ s, w s ^ 2 * (1 - chi s {i}) := by
  have flip (s x : Finset ι) : chi s (symmDiff x {i}) = chi s x * chi s {i} := by
    by_cases a : i ∈ x
    · rw [show symmDiff x {i} = x.erase i by ext; simp [mem_symmDiff]; grind]
      unfold chi
      rw [prod_singleton,← prod_erase_mul _ _ a,mul_assoc]
      have t : sign s i * sign s i = 1 := by unfold sign; split <;> norm_num
      rw [t,mul_one]
    · rw [show symmDiff x {i} = insert i x by ext; simp [mem_symmDiff]; grind]
      simp [chi,prod_insert a,mul_comm]
  have row (x : Finset ι) :
      128 * (if f x = f (symmDiff x {i}) then (0:ℤ) else 1) =
        ∑ s, w s * (1 - chi s {i}) * (g f x * chi s x) := by
    calc
      _ = g f x * (g f x - g f (symmDiff x {i})) := by
        cases a : f x <;> cases b : f (symmDiff x {i}) <;> norm_num [g,a,b]
      _ = _ := by
        conv => lhs; rhs; rw [e,e]
        rw [← sum_sub_distrib,mul_sum]
        apply sum_congr rfl
        intro s _
        rw [flip]
        ring
  have a := sum_congr (s₁ := univ) rfl (fun x _ => row x)
  rw [← mul_sum, sum_comm (f := fun x s => w s * (1 - chi s {i}) * (g f x * chi s x))] at a
  simp only [← mul_sum,coeff e,n] at a
  have fac (s) : w s * (1 - chi s {i}) * (w s * 2^9) =
      512 * (w s ^ 2 * (1 - chi s {i})) := by ring
  simp only [fac,← mul_sum] at a
  unfold swings
  linarith only [a]

private theorem star (h : Full f) (e : ∀ x, g f x = ∑ s, w s * chi s x)
    (n : Fintype.card ι = 9) (i : ι) :
    ∑ s, w s * (chi s {i} * K s) = -56 +
      16 * ∑ j, if i ≠ j ∧ f {i,j} = false then (1:ℤ) else 0 := by
  have eq (s : Finset ι) (i j : ι) : chi s (two i j) = chi s {i} * chi s {j} := by
    by_cases t : i = j
    · subst j
      simp only [two,ite_true,chi,prod_empty,prod_singleton,sign]
      split <;> norm_num
    · simp only [two,ite_eq_right t,chi,prod_insert (show i ∉ ({j} : Finset ι) by simpa),prod_singleton]
  have a (i j : ι) : g f (two i j) = (if i = j then 16 else 0) - 8 +
      16 * (if i ≠ j ∧ f {i,j} = false then (1:ℤ) else 0) := by
    by_cases t : i = j
    · subst j; norm_num [g,two,h.1]
    · cases v : f {i,j} <;> norm_num [g,two,t,v]
  have v := sum_congr (s₁ := univ) rfl (fun j _ => a i j)
  simp only [e,eq,sum_add_distrib,sum_sub_distrib,sum_ite_eq,mem_univ,ite_true,
    sum_const,card_univ,nsmul_eq_mul,n] at v
  rw [sum_comm] at v
  simp only [← mul_sum,oneSum] at v
  norm_num at v
  simpa only [sum_boole, ne_eq] using v

/-- Each local miss adds 32 directed edges to the minimum of 128. -/
theorem influence (h : Full f) (p : Degree 4 f) (n : Fintype.card ι = 9) (i : ι) :
    128 + 32 * misses f i ≤ swings f i := by
  obtain ⟨w,d,e⟩ := spectrum p
  have q (v : ℤ) : v ≤ v^2 ∧ -v ≤ v^2 := by
    rcases le_or_gt 0 v with l|l
    · by_cases a : v = 0
      · simp [a]
      have : 1 ≤ v := by omega
      constructor <;> nlinarith
    · have : v ≤ -1 := by omega
      constructor <;> nlinarith
  have point (s : Finset ι) :
      4*w s - w s * K s - w s * eps s - 4*(w s * chi s {i}) +
        w s * (chi s {i} * K s) + w s * chi s (univ.erase i) ≤
        2 * (w s ^ 2 * (1 - chi s {i})) := by
    rw [penult]
    by_cases u : i ∈ s
    · have pos := card_pos.mpr (show s.Nonempty from ⟨i,u⟩)
      by_cases t : 4 < s.card
      · simp [d s t]
      have cases : s.card = 1 ∨ s.card = 2 ∨ s.card = 3 ∨ s.card = 4 := by omega
      rcases cases with z|z|z|z <;> norm_num [chi,sign,u,K,eps,n,z] <;>
        linarith only [(q (w s)).1,(q (w s)).2]
    · simp [chi,sign,u]
      exact le_of_eq (by ring)
  have v := sum_le_sum (s := univ) (fun s _ => point s)
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,atZero h e,firstMoment h e,
    atTop e,star h e n i,← e,n,(nine h p n).1] at v
  have t := edgeEnergy e n i
  unfold misses
  cases a : f (univ.erase i) <;> norm_num [g,h.2,a] at v ⊢ <;> linarith only [v,t]

theorem blockInfluence {F : Finset ι → Bool} {B : κ → Finset ι} {x : Finset ι}
    (p : Degree 4 F) (h : Separate B) (u : ∀ i, F (symmDiff x (B i)) ≠ F x)
    (n : Fintype.card κ = 9) (i : κ) :
    128 + 32 * misses (changes F x B) i ≤ swings (changes F x B) i :=
  influence (blockFull u) (blockDegree p x h) n i

/-- Directed boundary versus weight. Each failed pair is charged at both ends. -/
theorem boundary (h : Full f) (p : Degree 4 f) (n : Fintype.card ι = 9) :
    1440 + 16 * pairs f ≤ mass f + ∑ i, swings f i := by
  have a := sum_le_sum (s := univ) (fun i _ => influence h p n i)
  have b := (nine h p n).2.1
  simp only [misses,sum_add_distrib,← mul_sum,sum_const,card_univ,n,nsmul_eq_mul] at a
  unfold defects at b
  unfold pairs
  simp only [Nat.cast_ofNat] at a
  linarith only [a,b]

#print axioms boundary
#print axioms influence
#print axioms blockInfluence
end FourBias
