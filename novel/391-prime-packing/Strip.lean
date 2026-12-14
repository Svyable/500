import Transfer

namespace PrimePatterns.Selection
open Finset

def skew (d : ℕ) : Finset ℕ := {0,d,3*d}
def rail (d n : ℕ) := (range n).image (fun i => i*d)

/-- If every row at offsets 0,1,3 pays at least one unit, discard
two sites costing at least one, or five costing at least two. -/
theorem strip_bound (n : ℕ) (f : ℕ → ℕ)
    (row : ∀ i, f i + f (i+1) + f (i+3) ≥ 1) :
    2*n ≤ 5*(∑ i ∈ range n, f i) + 6 := by
  induction n using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    by_cases small : n ≤ 3
    · omega
    have h0 : f 0 + f 1 + f 3 ≥ 1 := row 0
    by_cases four : n = 4
    · subst n
      simp only [sum_range_succ,sum_range_zero]
      omega
    by_cases front : 1 ≤ f 0 + f 1
    · have h := ih (n-2) (by omega) (fun i => f (2+i)) (fun i => by
        simpa only [Nat.add_assoc] using row (2+i))
      have he := sum_range_add f 2 (n-2)
      rw [show 2+(n-2) = n by omega] at he
      rw [he]
      have hs : (∑ i ∈ range 2, f i) = f 0 + f 1 := by simp [sum_range_succ]
      omega
    have h1 : f 1 + f 2 + f 4 ≥ 1 := row 1
    have h := ih (n-5) (by omega) (fun i => f (5+i)) (fun i => by
      simpa only [Nat.add_assoc] using row (5+i))
    have he := sum_range_add f 5 (n-5)
    rw [show 5+(n-5) = n by omega] at he
    rw [he]
    have hs : (∑ i ∈ range 5, f i) = f 0 + f 1 + f 2 + f 3 + f 4 := by
      simp [sum_range_succ]
    omega

theorem rail_size {d : ℕ} (hd : 0 < d) (n : ℕ) : (rail d n).card = n := by
  unfold rail
  rw [card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_right hd h),card_range]

theorem rail_cost {B : Finset ℕ} {d : ℕ} (hd : 0 < d) (n : ℕ)
    (hn : ¬ Contains B (skew d)) : 2*n ≤ 5*(rail d n \ B).card + 6 := by
  let f := fun i : ℕ => if i*d ∉ B then 1 else 0
  have row (i : ℕ) : f i + f (i+1) + f (i+3) ≥ 1 := by
    by_contra! h
    have hzero (a : ℕ) (ha : f a = 0) : a*d ∈ B := by
      by_contra hno
      simp [f,hno] at ha
    have h0 := hzero i (by omega)
    have h1 := hzero (i+1) (by omega)
    have h3 := hzero (i+3) (by omega)
    rw [Nat.succ_mul] at h1
    rw [Nat.add_mul] at h3
    exact hn ⟨i*d,by simp [skew,h0,h1,h3]⟩
  have he : rail d n \ B = (rail d n).filter (fun a => a ∉ B) := by ext a; simp
  rw [he,rail,filter_image,card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_right hd h),
    card_filter]
  exact strip_bound n f row

theorem rail_ok {d n : ℕ} (hd : 0 < d) (hdiv : ∀ p ≤ n, Nat.Prime p → p ∣ d) :
    Admissible (rail d n) := by
  intro p hp
  by_cases h : n < p
  · exact large_prime (by rwa [rail_size hd])
  refine ⟨1,hp.one_lt,?_⟩
  intro a ha
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  rw [Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (hdiv p (by omega) hp) i)]
  decide

theorem skew_lower {p q : ℕ} (hq : 0 < q) (hlt : 5*p < 2*q)
    (e : ℕ → ℕ) (growth : ∀ b, ∃ L, ∀ k ≥ L, b ≤ e k) :
    ∃ d : ℕ, 0 < d ∧ Achievable (skew d) p q e := by
  let n := 6*q+1
  let d := n.factorial
  have hd : 0 < d := Nat.factorial_pos _
  refine ⟨d,hd,amplify_witness hq ?_ e growth⟩
  refine ⟨rail d n,rail_ok hd (fun _ h hp => Nat.dvd_factorial hp.pos h),?_⟩
  intro B _ hn
  rw [rail_size hd]
  have h1 := Nat.mul_le_mul_right n (show 5*p+1 ≤ 2*q from hlt)
  rw [Nat.succ_mul,Nat.mul_assoc,Nat.mul_assoc 2] at h1
  have h2 := Nat.mul_le_mul_left q (rail_cost hd n hn)
  rw [Nat.mul_left_comm q 2,Nat.mul_add q (5*(rail d n \ B).card) 6,Nat.mul_left_comm q 5,Nat.mul_comm q 6] at h2
  have : n = 6*q+1 := rfl
  omega

end PrimePatterns.Selection
