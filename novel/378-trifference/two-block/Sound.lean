import Matrix
import Global
namespace Trifference.ThreeBlock.Matrix
open Finset
open scoped Classical
set_option autoImplicit false
variable {d : ℕ}

theorem tot_eq (f : ℕ → ℕ) (n : ℕ) : tot f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [tot]
  | succ n ih => rw [tot, ih, sum_range_succ]

theorem get {f : ℕ → Bool} {n i : ℕ} (h : every f n = true) (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [every,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|l
    · exact h.1
    exact ih h.2 l

theorem pop_eq (d x : ℕ) :
    pop d x = ∑ i ∈ range d, if x.testBit i then 1 else 0 := by
  unfold pop
  rw [tot_eq]
  apply sum_congr rfl
  intro i _
  have h : (x >>> i) % 2 = 1 ↔ x.testBit i = true := by
    rw [Nat.mod_two_eq_one_iff_testBit_zero,Nat.testBit_shiftRight,Nat.add_zero]
  split
  · exact h.mpr (by assumption)
  · rename_i hn
    exact (Nat.mod_two_eq_zero_or_one (x >>> i)).resolve_right (mt h.mp hn)

theorem pop_le (d x : ℕ) : pop d x ≤ d := by
  rw [pop_eq,sum_boole]
  simpa using card_le_card (filter_subset (fun i => x.testBit i = true) (range d))

theorem mass_le (d : ℕ) (L : List ℕ) : mass d L ≤ L.length*d := by
  induction L with
  | nil => simp [mass]
  | cons x xs ih =>
    simp only [mass,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at *
    have := pop_le d x
    omega

theorem walk_ok {cert : ℕ → ℕ} (xs : List ℕ) (hi k : ℕ) (L : List ℕ)
    (go : walk d cert xs.length hi k L = true)
    (sort : xs.Pairwise (· ≥ ·)) (bd : ∀ x ∈ xs, x < hi) (enough : k ≤ mass d xs) :
    ∃ z, check d z (xs.reverse ++ L) = true := by
  induction xs generalizing hi k L with
  | nil =>
    simp [mass] at enough
    subst k
    exact ⟨_,go⟩
  | cons x xs ih =>
    have MX := mass_le d (x::xs)
    rw [List.length_cons] at MX go
    rw [walk,ite_eq_right (by omega)] at go
    have hx := get go (bd x (by simp))
    rw [List.pairwise_cons] at sort
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    apply ih _ _ _ hx sort.2 (fun y hy => Nat.lt_succ_of_le (sort.1 y hy))
    simp only [mass,List.map_cons,List.sum_cons] at enough ⊢
    omega

theorem sorted_check (L : List ℕ) (cov : ∃ cert, covers d cert = true)
    (len : L.length = 10-d) (bd : ∀ x ∈ L, x < 2^d)
    (big : (if d ≤ 3 then d+13 else d+12) ≤ mass d L) :
    ∃ R z, R.Perm L ∧ check d z R = true := by
  obtain ⟨cert,h⟩ := cov
  let le := fun x y : ℕ => decide (x ≥ y)
  let xs := L.mergeSort le
  have P : xs.Perm L := List.mergeSort_perm L le
  have S : xs.Pairwise (· ≥ ·) := by
    simpa only [le,decide_eq_true_eq] using List.pairwise_mergeSort (le := le)
      (by simp only [le,decide_eq_true_eq]; intros; omega)
      (by simp only [le,Bool.or_eq_true,decide_eq_true_eq]; intros; omega) L
  unfold covers at h
  rw [← len,← P.length_eq] at h
  obtain ⟨z,hz⟩ := walk_ok xs _ _ _ h S (fun x hx => bd x (P.mem_iff.mp hx))
    (by unfold mass; rw [(P.map _).sum_eq]; exact big)
  exact ⟨_,z,by simpa using (List.reverse_perm xs).trans P,hz⟩

end Trifference.ThreeBlock.Matrix
