import Strip

namespace PrimePatterns.Selection.Skew
open Finset

/-- Use the extra site just beyond the gap. Its charge stays unchanged
when the start of the strip advances by two or five sites. -/
theorem hooked_bound (n : ℕ) (f : ℕ → ℕ)
    (row : ∀ i, 1 ≤ f i + f (i+1) + f (i+3)) :
    2*n ≤ 5*((∑ i ∈ range n, f i) + f (n+1)) + 3 := by
  induction n using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    by_cases small : n ≤ 1
    · omega
    have h0 : 1 ≤ f 0 + f 1 + f 3 := row 0
    by_cases two : n = 2
    · subst n
      simp only [sum_range_succ,sum_range_zero,Nat.reduceAdd]
      omega
    have h1 : 1 ≤ f 1 + f 2 + f 4 := row 1
    by_cases front : 1 ≤ f 0 + f 1
    · have h := ih (n-2) (by omega) (fun i => f (2+i)) (fun i => by
        simpa only [Nat.add_assoc] using row (2+i))
      rw [show 2+(n-2+1) = n+1 by omega] at h
      have he := sum_range_add f 2 (n-2)
      rw [show 2+(n-2) = n by omega] at he
      rw [he]
      have hs : (∑ i ∈ range 2, f i) = f 0 + f 1 := by simp [sum_range_succ]
      omega
    by_cases three : n = 3
    · subst n
      simp only [sum_range_succ,sum_range_zero,Nat.reduceAdd]
      omega
    by_cases four : n = 4
    · subst n
      simp only [sum_range_succ,sum_range_zero,Nat.reduceAdd]
      omega
    have h := ih (n-5) (by omega) (fun i => f (5+i)) (fun i => by
      simpa only [Nat.add_assoc] using row (5+i))
    rw [show 5+(n-5+1) = n+1 by omega] at h
    have he := sum_range_add f 5 (n-5)
    rw [show 5+(n-5) = n by omega] at he
    rw [he]
    have hs : (∑ i ∈ range 5, f i) = f 0 + f 1 + f 2 + f 3 + f 4 := by
      simp [sum_range_succ]
    omega

def hook (d n : ℕ) := insert ((n+1)*d) (rail d n)

theorem tip_fresh {d : ℕ} (hd : 0 < d) (n : ℕ) : (n+1)*d ∉ rail d n := by
  intro h
  obtain ⟨i,hi,eq⟩ := mem_image.mp h
  have := Nat.eq_of_mul_eq_mul_right hd eq
  have := mem_range.mp hi
  omega

theorem hook_card {d : ℕ} (hd : 0 < d) (n : ℕ) : (hook d n).card = n+1 := by
  rw [hook,card_insert_of_notMem (tip_fresh hd n),rail_size hd]

theorem hook_admissible {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (div : ∀ l ≤ n, Nat.Prime l → l ∣ d) : Admissible (hook d n) := by
  intro l hl
  by_cases big : n+1 < l
  · exact large_prime (by rwa [hook_card hd])
  obtain ⟨r,hr,miss⟩ := rail_ok hd div l hl
  refine ⟨r,hr,?_⟩
  intro a ha
  rcases mem_insert.mp ha with rfl|h
  · have dv : l ∣ (n+1)*d := by
      by_cases le : l ≤ n
      · exact dvd_mul_of_dvd_right (div l le hl) _
      rw [show n+1 = l by omega]
      exact dvd_mul_right _ _
    have z : 0 ∈ rail d n := mem_image.mpr ⟨0,mem_range.mpr hn,Nat.zero_mul d⟩
    rw [Nat.mod_eq_zero_of_dvd dv]
    simpa using miss 0 z
  exact miss _ h

theorem hook_cost {B : Finset ℕ} {d : ℕ} (hd : 0 < d) (k : ℕ)
    (hn : ¬ Contains B (skew d)) : 2*k+1 ≤ (hook d (5*k+2) \ B).card := by
  let f := fun i : ℕ => if i*d ∉ B then 1 else 0
  have row (i : ℕ) : 1 ≤ f i + f (i+1) + f (i+3) := by
    by_contra! h
    have zero (a : ℕ) (ha : f a = 0) : a*d ∈ B := by
      by_contra hno
      simp [f,hno] at ha
    have h0 := zero i (by omega)
    have h1 := zero (i+1) (by omega)
    have h3 := zero (i+3) (by omega)
    rw [Nat.succ_mul] at h1
    rw [Nat.add_mul] at h3
    exact hn ⟨i*d,by simp [skew,h0,h1,h3]⟩
  let n := 5*k+2
  have he : hook d n \ B = (hook d n).filter (fun a => a ∉ B) := by ext; simp
  change 2*k+1 ≤ (hook d n \ B).card
  rw [he,card_filter,hook,sum_insert (tip_fresh hd n),rail,
    sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right hd h)]
  change 2*k+1 ≤ f (n+1) + ∑ i ∈ range n, f i
  have := hooked_bound n f row
  unfold n at *
  omega

theorem lower {d k p q : ℕ} (hd : 0 < d) (hq : 0 < q)
    (div : ∀ l ≤ 5*k+2, Nat.Prime l → l ∣ d)
    (lt : (5*k+3)*p < (2*k+1)*q)
    (e : ℕ → ℕ) (growth : ∀ b, ∃ L, ∀ j ≥ L, b ≤ e j) :
    Achievable (skew d) p q e := by
  refine amplify_witness hq ⟨_,hook_admissible hd (by omega) div,?_⟩ e growth
  intro B _ hn
  rw [hook_card hd,Nat.mul_comm p]
  rw [Nat.mul_comm _ q] at lt
  exact lt.trans_le (Nat.mul_le_mul_left _ (hook_cost hd k hn))

end PrimePatterns.Selection.Skew
