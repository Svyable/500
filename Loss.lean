module
public import Ledger
public import Count
@[expose] public section
open Finset
namespace Piles.Slice
variable {k : ℕ} {w X Y : Idx k → ℤ} {S B T m : ℤ}

def price (S B T : ℤ) (Y w : Idx k → ℤ) (y : ℤ) :=
  T*gap S Y w y + 4*(k:ℤ)*∑ i ∈ line Y w y, (w i-B)^2

theorem bad_price (hk : 0 < k) (L : Sweep X Y w S) (hs : 0 ≤ S)
    (sz : ∀ i, B ≤ 2*w i ∧ w i ≤ 2*B)
    (hS : k*B ≤ S ∧ S ≤ k*B+T) (ht : 6*T < B) (ht0 : 0 < T)
    (y) (bad : ¬Good Y w S B T y) :
    T^2 ≤ price S B T Y w y := by
  have gn := gap_nonneg L hs y
  have bp : 0 < B := by omega
  have card : ((line Y w y).card:ℤ) ≤ 4*k := by
    have h := sum_le_sum (s := line Y w y) (fun i _ => (sz i).1)
    rw [sum_const,nsmul_eq_mul,← mul_sum] at h
    apply le_of_mul_le_mul_right _ bp
    unfold gap at gn
    have kp : (1:ℤ) ≤ k := by omega
    linarith only [h,gn,hS.2,ht,ht0,mul_le_mul_of_nonneg_right kp bp.le]
  unfold price
  by_cases hg : gap S Y w y ≤ T
  · have h : T < ∑ i ∈ line Y w y, |w i-B| := lt_of_not_ge fun h => bad ⟨hg,h⟩
    have ha := sq_sum_le_card_mul_sum_sq (s := line Y w y) (f := fun i => |w i-B|)
    simp only [sq_abs] at ha
    exact ((pow_le_pow_left₀ ht0.le h.le 2).trans ha).trans
      ((mul_le_mul_of_nonneg_right card (sum_nonneg fun _ _ => sq_nonneg _)).trans
        (le_add_of_nonneg_left (mul_nonneg ht0.le gn)))
  · have hh : 0 ≤ 4*(k:ℤ)*∑ i ∈ line Y w y, (w i-B)^2 := by positivity
    rw [sq]
    exact (mul_le_mul_of_nonneg_left (le_of_not_ge hg) ht0.le).trans (le_add_of_nonneg_right hh)

theorem budget (hk : 0 < k) (L : Sweep X Y w S) (hs : 0 ≤ S)
    (sz : ∀ i, B ≤ 2*w i ∧ w i ≤ 2*B)
    (hS : k*B ≤ S ∧ S ≤ k*B+T) (ht : 6*T < B) (ht0 : 0 < T)
    (hm : B ≤ 2*m*T) (u : Finset ℤ) (hu : u ⊆ board S)
    (bad : ∀ y ∈ u, ¬Good Y w S B T y) :
    (u.card:ℤ)*T ≤ holes w S + 16*k*m*energy w B := by
  have h := sum_le_sum fun y hy => bad_price hk L hs sz hS ht ht0 y (bad y hy)
  rw [sum_const,nsmul_eq_mul] at h
  have h1 := h.trans (sum_le_sum_of_subset_of_nonneg hu (by
    intro y _ _
    have := gap_nonneg L hs y
    unfold price
    positivity))
  unfold price at h1
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_gap L hs,sum_lines L] at h1
  have h2 : ∑ i, w i*(w i-B)^2 ≤ 4*m*T*energy w B := by
    unfold energy
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right (by linarith only [(sz i).2,hm]) (sq_nonneg _)
  apply le_of_mul_le_mul_right _ ht0
  linarith only [h1,mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4*(k:ℤ) by positivity)]

def tax (k : ℕ) (B T : ℤ) (n : ℤ) := (k:ℤ)^2*n - (B+T)*k*(tri k+k)

theorem rows (hk : 0 < k) (L : Sweep X Y w S) (M : Sweep Y X w S) (hs : 0 ≤ S)
    (sz : ∀ i, B ≤ 2*w i ∧ w i ≤ 2*B)
    (hS : k*B ≤ S ∧ S ≤ k*B+T) (ht : 6*T < B) (ht0 : 0 < T)
    (hm : B ≤ 2*m*T) :
    ∃ u ⊆ core k B T, (∀ y ∈ u, Good Y w S B T y) ∧
      (k*(B-4*T)-(u.card:ℤ))*T ≤ holes w S + 16*k*m*energy w B ∧
      tax k B T u.card ≤ ∑ y ∈ u, gap S Y w y := by
  classical
  let u := (core k B T).filter (Good Y w S B T)
  have sub : u ⊆ core k B T := filter_subset _ _
  have good : ∀ y ∈ u, Good Y w S B T y := fun _ h => (mem_filter.mp h).2
  obtain ⟨hc,he⟩ := core_size hS ht ht0.le
  refine ⟨u,sub,good,?_,?_⟩
  · have h := budget hk L hs sz hS ht ht0 hm (core k B T \ u)
      (sdiff_subset.trans hc) (by
        intro y hy hg
        exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨(mem_sdiff.mp hy).1,hg⟩))
    rw [card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub),he] at h
    exact h
  · exact bin_count hk _ u (gap_nonneg L hs) (by omega : 0 < B+T)
      (fun _ hy _ hz => gap_step hk L M hs hS ht ht0.le (good _ hy) (good _ hz))

/-- The two families of empty intervals are disjoint. The error is
proportional to the energy, so it can be absorbed at the target scale. -/
theorem two_axis (hk : 0 < k) (L : Sweep X Y w S) (M : Sweep Y X w S) (hs : 0 ≤ S)
    (sz : ∀ i, B ≤ 2*w i ∧ w i ≤ 2*B)
    (hS : k*B ≤ S ∧ S ≤ k*B+T) (ht : 6*T < B) (ht0 : 0 < T)
    (hm : B ≤ 2*m*T) :
    B*k*k*((k:ℤ)-1)*T ≤ (T+2*(k:ℤ)^2)*holes w S +
      32*(k:ℤ)^3*m*energy w B + 10*(k:ℤ)^3*T^2 := by
  obtain ⟨u,hu,_,bu,gu⟩ := rows hk L M hs sz hS ht ht0 hm
  obtain ⟨v,hv,gv,bv,gg⟩ := rows hk M L hs sz hS ht ht0 hm
  have both := (add_le_add gu gg).trans (joint L M hs hS ht ht0.le u v hu
    (hv.trans (core_size hS ht ht0.le).1) gv)
  unfold tax at both
  have eq := congrArg (fun a : ℤ => a*((B+T)*k*T)) (twice hk)
  have hpos := mul_nonneg (show 0 ≤ (k:ℤ)-1 by omega)
    (show 0 ≤ (k:ℤ)^2*T^2 by positivity)
  linarith only [mul_le_mul_of_nonneg_right both ht0.le,
    mul_le_mul_of_nonneg_left (add_le_add bu bv) (sq_nonneg (k:ℤ)),eq,hpos]

#print axioms two_axis
end Piles.Slice
