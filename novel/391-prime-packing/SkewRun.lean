import Strip

namespace PrimePatterns.Selection.Skew
open Finset

/-- Two consecutive residues in each block of five. -/
def stripe (s n : ℕ) := (range n).filter fun i => s ≤ i%5 ∧ i%5 < s+2

theorem stripe_card (s : ℕ) (hs : s ≤ 3) (n : ℕ) :
    (stripe s n).card = 2*(n/5) + min 2 (n%5-s) := by
  have cases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
  have five : (stripe s 5).card = 2 := by
    rcases cases with rfl|rfl|rfl|rfl <;> decide
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n < 5
    · have small : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
      rcases small with rfl|rfl|rfl|rfl|rfl <;>
        rcases cases with rfl|rfl|rfl|rfl <;> decide
    have step (m : ℕ) : (stripe s (5+m)).card = (stripe s 5).card + (stripe s m).card := by
      unfold stripe
      simp only [card_filter,sum_range_add,Nat.add_mod_left]
    have he := step (n-5)
    rw [show 5+(n-5) = n by omega,five,ih (n-5) (by omega)] at he
    have : (n-5)%5 = n%5 := by omega
    rw [this] at he
    omega

def marks (r : ℕ) :=
  if r%5 = 0 then (stripe 0 r).erase 0
  else if r%5 = 3 then stripe 2 r else stripe 3 r

theorem marks_sub (r : ℕ) : marks r ⊆ range r := by
  unfold marks
  split
  · exact (erase_subset _ _).trans (filter_subset _ _)
  split <;> exact filter_subset _ _

theorem marks_cost {r : ℕ} (hr : 0 < r) :
    5*(marks r).card+1 ≤ 2*r ∧
      (r%5 = 0 ∨ r%5 = 2 → 5*(marks r).card+4 ≤ 2*r) := by
  unfold marks
  split
  · have hz : 0 ∈ stripe 0 r := mem_filter.mpr ⟨mem_range.mpr hr,by decide⟩
    have := card_erase_add_one hz
    rw [stripe_card 0 (by decide)] at this
    omega
  split
  · rw [stripe_card 2 (by decide)]
    omega
  rw [stripe_card 3 (by decide)]
  omega

theorem cover {r i : ℕ} (hi : i < r) (h1 : i+1 ≠ r) (h3 : i+3 ≠ r)
    (cross : i+2 = r → r%5 ≠ 0 ∧ r%5 ≠ 2) :
    i ∈ marks r ∨ i+1 ∈ marks r ∨ i+3 ∈ marks r := by
  unfold marks
  split
  · simp only [mem_erase,stripe,mem_filter,mem_range]
    omega
  split <;> simp only [stripe,mem_filter,mem_range] <;> omega

theorem price {n m k : ℕ} (sz : n ≤ 5*k+6) (loss : 5*m+1 ≤ 2*n) :
    (5*k+3)*m ≤ (2*k+1)*n := by
  have pay (v : ℕ) (small : n ≤ (5*k+3)*v) (deficit : 5*m+v ≤ 2*n) :
      (5*k+3)*m ≤ (2*k+1)*n := by
    have h := Nat.mul_le_mul_left (5*k+3) deficit
    rw [Nat.mul_add,Nat.mul_left_comm _ 5,Nat.mul_left_comm _ 2] at h
    have eq : 2*((5*k+3)*n) = 5*((2*k+1)*n)+n := by
      rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc 2,Nat.one_mul]
      omega
    omega
  by_cases h : n ≤ 5*k+3
  · exact pay 1 (by omega) loss
  exact pay 2 (by omega) (by omega)

/-- Peel a full run of r points. Only the copy starting at r-2 can
cross the missing site r. When necessary, pay also for site r+1. -/
theorem run_plan {r k : ℕ} (hr : 0 < r) (sz : r ≤ 5*k+6)
    (live : ℕ → Prop) (full : ∀ i < r, live i) (gap : ¬ live r) :
    ∃ A C : Finset ℕ, 0 ∈ A ∧ (∀ i ∈ A, live i) ∧ C ⊆ A ∧
      (∀ i ∈ A, i ∉ C → i < r) ∧ (5*k+3)*C.card ≤ (2*k+1)*A.card ∧
      ∀ i < r, live (i+1) → live (i+3) → i ∈ C ∨ i+1 ∈ C ∨ i+3 ∈ C := by
  obtain ⟨cost,save⟩ := marks_cost hr
  have zero := mem_range.mpr hr
  have run : ∀ i ∈ range r, live i := fun i h => full i (mem_range.mp h)
  by_cases extra : (r%5 = 0 ∨ r%5 = 2) ∧ live (r+1)
  · refine ⟨insert (r+1) (range r),insert (r+1) (marks r),mem_insert_of_mem zero,
      ?_,insert_subset_insert _ (marks_sub _),?_,?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl|h
      · exact extra.2
      exact run i h
    · intro i hi hn
      rcases mem_insert.mp hi with rfl|h
      · exact (hn (mem_insert_self _ _)).elim
      exact mem_range.mp h
    · have fresh : r+1 ∉ range r := fun h => (by have := mem_range.mp h; omega)
      rw [card_insert_of_notMem fresh,card_range,
        card_insert_of_notMem (fun h => fresh (marks_sub r h))]
      have := save extra.1
      have := extra.1
      exact price (by omega) (by omega)
    intro i hi h1 h3
    by_cases h : i+2 = r
    · exact .inr (.inr (mem_insert.mpr (.inl (by omega))))
    have hu := cover hi (fun e => gap (e ▸ h1)) (fun e => gap (e ▸ h3))
      (fun e => (h e).elim)
    rcases hu with h|h|h
    · exact .inl (mem_insert_of_mem h)
    · exact .inr (.inl (mem_insert_of_mem h))
    exact .inr (.inr (mem_insert_of_mem h))
  refine ⟨range r,marks r,zero,run,marks_sub r,fun _ h _ => mem_range.mp h,
    by rw [card_range]; exact price sz cost,?_⟩
  intro i hi h1 h3
  apply cover hi (fun e => gap (e ▸ h1)) (fun e => gap (e ▸ h3))
  intro he
  have h : live (r+1) := by rwa [show r+1 = i+3 by omega]
  exact ⟨fun e => extra ⟨.inl e,h⟩,fun e => extra ⟨.inr e,h⟩⟩

/-- Two more run lengths are allowed if the point after the gap
is absent. The same two residues cover all internal triples. -/
theorem extended_plan {r k : ℕ} (hr : 0 < r) (sz : r ≤ 5*k+8)
    (live : ℕ → Prop) (full : ∀ i < r, live i) (gap : ¬ live r)
    (stop : 5*k+7 ≤ r → ¬ live (r+1)) :
    ∃ A C : Finset ℕ, 0 ∈ A ∧ (∀ i ∈ A, live i) ∧ C ⊆ A ∧
      (∀ i ∈ A, i ∉ C → i < r) ∧ (5*k+3)*C.card ≤ (2*k+1)*A.card ∧
      ∀ i < r, live (i+1) → live (i+3) → i ∈ C ∨ i+1 ∈ C ∨ i+3 ∈ C := by
  by_cases short : r ≤ 5*k+6
  · exact run_plan hr short live full gap
  have last := stop (by omega)
  refine ⟨range r,stripe 3 r,mem_range.mpr hr,fun i h => full i (mem_range.mp h),
    filter_subset _ _,fun _ h _ => mem_range.mp h,?_,?_⟩
  · have cnt : (stripe 3 r).card = 2*k+2 := by
      rw [stripe_card 3 (by decide)]
      omega
    rw [cnt,card_range]
    apply le_trans _ (Nat.mul_le_mul_left (2*k+1) (show 5*k+7 ≤ r by omega))
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_one,Nat.one_mul]
    rw [Nat.mul_left_comm k 2,Nat.mul_left_comm k 5]
    omega
  intro i hi h1 h3
  have hlt : i+3 < r := by
    have hn1 : i+1 ≠ r := fun e => gap (e ▸ h1)
    have hn3 : i+3 ≠ r := fun e => gap (e ▸ h3)
    have hn2 : i+3 ≠ r+1 := fun e => last (e ▸ h3)
    omega
  simp only [stripe,mem_filter,mem_range]
  omega

end PrimePatterns.Selection.Skew
