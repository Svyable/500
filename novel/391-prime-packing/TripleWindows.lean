import Square

/-!
Finite blocking estimates following Frankl, Kupavskii and Sagdeev,
arXiv:2203.03873, §2, Propositions 3–4. Use natural-valued charges
and telescope the positive deficit, keeping the end correction.
-/
namespace PrimePatterns.Triples
open Finset

def win (f : ℕ → ℕ) (s n : ℕ) := ∑ i ∈ range n, f (s+i)

theorem split_win (f : ℕ → ℕ) (s n k : ℕ) :
    win f s (n+k) = win f s n + win f (s+n) k := by
  unfold win
  rw [sum_range_add]
  simp only [Nat.add_assoc]

private theorem le_win {f g : ℕ → ℕ} {x y : ℕ}
    (h : ∀ i, f (x+i) ≤ g (y+i)) (n : ℕ) :
    win f x n ≤ win g y n := sum_le_sum fun i _ => h i

/-- Every translate {i,i+a,i+L} carries at least one mark. -/
def Covers (f : ℕ → ℕ) (a L : ℕ) := ∀ i, 1 ≤ f i + f (a+i) + f (L+i)

theorem local_bound {f : ℕ → ℕ} {a L : ℕ} (ha : a ≤ L) (h : Covers f a L) (binary : ∀ i, f i ≤ 1) :
    L+a ≤ 2*win f 0 (L+a) + win f L (L+a) := by
  let m := L+a
  let g := fun i => if f i = 0 then f (a+i) else 0
  let r := fun i => if f i = 0 then f (L+i) else 0
  have pay (i : ℕ) (_ : i ∈ range m) : 1 ≤ f i + g i + r i := by
    have := h i
    unfold g r
    split <;> omega
  have total : m ≤ win f 0 m + win g 0 m + win r 0 m := by
    simpa only [win,Nat.zero_add,sum_add_distrib,sum_const,card_range,
      Nat.nsmul_eq_mul,Nat.mul_one] using sum_le_sum pay
  have mid : win g 0 L ≤ win f a L := by
    apply le_win
    intro i
    rw [Nat.zero_add]
    unfold g
    split <;> omega
  have tail (s n : ℕ) : win r s n ≤ win f (L+s) n := by
    apply le_win
    intro i
    unfold r
    rw [Nat.add_assoc]
    split <;> omega
  have both (i : ℕ) (_ : i ∈ range a) :
      g (L+i) + r (a+i) ≤ f (m+i) + f (0+i) := by
    have := h i
    unfold g r
    rw [show a+(L+i) = m+i by unfold m; omega,
      show L+(a+i) = m+i by unfold m; omega,Nat.zero_add]
    have small := binary (m+i)
    split <;> split <;> omega
  have pair : win g L a + win r a a ≤ win f m a + win f 0 a := by
    simpa only [win,sum_add_distrib] using sum_le_sum both
  have t1 := tail 0 a
  rw [Nat.add_zero] at t1
  have t2 := tail (a+a) (L-a)
  rw [show L+(a+a) = m+a by unfold m; omega] at t2
  have eg : win g 0 m = win g 0 L + win g L a := by
    rw [show m = L+a from rfl,split_win,Nat.zero_add]
  have er : win r 0 m = win r 0 a + win r a a + win r (a+a) (L-a) := by
    rw [show m = (a+a)+(L-a) by unfold m; omega,split_win,Nat.zero_add,
      split_win r 0 a a,Nat.zero_add]
  have e1 : win f 0 m = win f 0 a + win f a L := by
    rw [show m = a+L by unfold m; omega,split_win,Nat.zero_add]
  have e2 : win f L m = win f L a + win f m a + win f (m+a) (L-a) := by
    calc
      win f L m = win f L a + win f m L := by
        rw [show win f L m = win f L (a+L) by congr 1; unfold m; omega,split_win]
      _ = _ := by
        have ee := split_win f m a (L-a)
        rw [Nat.add_sub_of_le ha] at ee
        rw [ee,← Nat.add_assoc]
  change m ≤ 2*win f 0 m + win f L m
  omega

theorem shifted {f : ℕ → ℕ} {a L : ℕ} (ha : a ≤ L) (h : Covers f a L) (binary : ∀ i, f i ≤ 1) (t : ℕ) :
    L+a ≤ 2*win f t (L+a) + win f (t+L) (L+a) := by
  have hh : Covers (fun i => f (t+i)) a L := by
    intro i
    change 1 ≤ f (t+i) + f (t+(a+i)) + f (t+(L+i))
    rw [Nat.add_left_comm t a,Nat.add_left_comm t L]
    exact h _
  simpa only [win,Nat.zero_add,Nat.add_assoc] using local_bound ha hh (fun i => binary (t+i))

/-- If 3c ≤ m+1, the running deficit in a length m window is
recovered one span later. Sum the inequality and drop the far boundary. -/
theorem amortize {X : ℕ → ℕ} {m c L : ℕ} (hc : 3*c ≤ m+1)
    (h : ∀ t, m ≤ 2*X t + X (t+L)) (n : ℕ) :
    n*c ≤ (∑ i ∈ range n, X i) + L*c := by
  let D := fun t => min c (X t - c)
  have pay (i : ℕ) (_ : i ∈ range n) : c + D i ≤ X i + D (L+i) := by
    have := h i
    rw [Nat.add_comm i L] at this
    unfold D
    omega
  have hsum := sum_le_sum pay
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,Nat.nsmul_eq_mul] at hsum
  have de : (∑ i ∈ range n, D (L+i)) ≤ (∑ i ∈ range n, D i) + L*c := by
    have he := sum_range_add D L n
    rw [Nat.add_comm L n,sum_range_add D n L] at he
    have hh := sum_le_sum (s := range L) (f := fun i => D (n+i)) (g := fun _ => c)
      (fun _ _ => min_le_left _ _)
    rw [sum_const,card_range,Nat.nsmul_eq_mul] at hh
    omega
  omega

theorem block_count {f : ℕ → ℕ} {a L c : ℕ} (ha : a ≤ L) (h : Covers f a L) (binary : ∀ i, f i ≤ 1)
    (hc : 3*c ≤ L+a+1) (n : ℕ) :
    n*c ≤ (L+a)*(∑ i ∈ range (n+(L+a)), f i) + L*c := by
  have hh := amortize (X := fun t => win f t (L+a)) hc (shifted ha h binary) n
  apply le_trans hh
  apply Nat.add_le_add_right
  unfold win
  rw [sum_comm]
  have per (i : ℕ) (hi : i ∈ range (L+a)) :
      (∑ t ∈ range n, f (t+i)) ≤ ∑ j ∈ range (n+(L+a)), f j := by
    have sub : (range n).image (· + i) ⊆ range (n+(L+a)) := by
      intro x hx
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (Nat.add_lt_add_of_lt_of_le (mem_range.mp ht) (mem_range.mp hi).le)
    have hle := sum_le_sum_of_subset_of_nonneg (f := f) sub (fun _ _ _ => Nat.zero_le _)
    rwa [sum_image (fun _ _ _ _ he => Nat.add_right_cancel he)] at hle
  simpa only [sum_const,card_range,Nat.nsmul_eq_mul] using sum_le_sum per

end PrimePatterns.Triples
