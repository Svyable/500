import Tower

namespace PrimePatterns.Selection
open Finset
open scoped Classical

/-- At each accuracy, find arbitrarily large individual sizes passing it.
The shift may be zero. No test against any other set of that size. -/
def AlongRate (U : ℕ → Finset ℕ) (P : ℕ → Prop) (a b : ℕ) : Prop :=
  ∀ d L : ℕ, ∃ k ≥ L, ∃ x : ℕ, d*(b*toll (U k) (fun i => ¬ P (x+i))) ≤ d*(a*k)+k

private def Extract (U J : Finset ℕ) (k n : ℕ) : Prop :=
  ∀ (f : ℕ → ℕ) (c : ℕ), c ≤ n → (∑ i ∈ U, f i) ≤ c*k →
    ∃ z ≥ n, (∑ t ∈ J, f (z+t)) ≤ c*J.card

private theorem short_stage (e : ℕ → ℕ) (growth : ∀ b, ∃ L, ∀ k ≥ L, b ≤ e k)
    (n : ℕ) (J : Finset ℕ) (hj : Positive J) (hn : 0 < J.card) :
    ∃ K, ∀ k ≥ K, ∃ A, Fits e k A ∧ Extract A J k n := by
  let w := J.sup id
  have hi : ∀ t ∈ J, 1 ≤ t ∧ t ≤ w := fun t h => ⟨hj.2 t h,le_sup (f := id) h⟩
  obtain ⟨L,hL⟩ := growth (2*J.card+1)
  refine ⟨max (max L 2) (max (cutoff J n w) ((n*J.card+1)*J.card)),?_⟩
  intro k hk
  have hk0 : cutoff J n w ≤ k := by omega
  have hk2 : 2 ≤ k := by omega
  have hp : 0 < k.log2 :=
    (Nat.le_log2 (by omega : k ≠ 0)).mpr (by simpa using hk2 : 2^1 ≤ k)
  obtain ⟨A,T,hk',ha,ht,hb,hs,_⟩ := pack hj.1 hn hi k n
  refine ⟨A,⟨hk',ha,?_⟩,?_⟩
  · intro t hh
    obtain ⟨hl,hu⟩ := hb t hh
    refine ⟨by omega,hu.trans (le_min (fits_square hj.1 n w hk0) ?_)⟩
    exact (fits_log hj.1 n w hk0).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (hL k (by omega))))
  intro f c hc hf
  by_contra! bad
  have low (i : ℕ) (_ : i ∈ T) :
      c*J.card+1 ≤ ∑ t ∈ J, f (startAt n w i+t) := bad _ (by unfold startAt; omega)
  have hh := (sum_le_sum low)
  have hu := (sum_le_sum_of_subset_of_nonneg (f := f) hs (fun i _ _ => Nat.zero_le _)).trans hf
  rw [packed,sum_image (inj n T hi),sum_product] at hu
  rw [sum_const,Nat.nsmul_eq_mul,ht] at hh
  have hsum := hh.trans hu
  have hbig : n*J.card+1 ≤ k/J.card := (Nat.le_div_iff_mul_le hn).mpr (by omega)
  have hsm := Nat.mul_le_mul_left c (Nat.lt_mul_div_succ k hn).le
  rw [Nat.mul_succ, Nat.mul_add,← Nat.mul_assoc c] at hsm
  rw [Nat.mul_succ,Nat.mul_comm (k/J.card) (c*J.card)] at hsum
  have := Nat.mul_le_mul_right J.card hc
  omega

/-- Diagonalize over the levels without choosing a target or a cost function. -/
private theorem short_sequence (e : ℕ → ℕ) (growth : ∀ b, ∃ L, ∀ k ≥ L, b ≤ e k)
    (J : ℕ → Finset ℕ) (hj : ∀ n, Positive (J n) ∧ 0 < (J n).card) :
    ∃ U : ℕ → Finset ℕ, ∀ i, ∃ K, ∀ k ≥ K,
      Fits e k (U k) ∧ ∃ n ≥ i, Extract (U k) (J n) k n := by
  choose cut hcut using fun n => short_stage e growth n (J n) (hj n).1 (hj n).2
  have build (k : ℕ) : ∃ A, ∀ i ≤ k, cut i ≤ k →
      Fits e k A ∧ ∃ n ≥ i, Extract A (J n) k n := by
    let S := (range (k+1)).filter fun i => cut i ≤ k
    by_cases hs : S.Nonempty
    · have h := (mem_filter.mp (S.max'_mem hs)).2
      obtain ⟨A,ha,hr⟩ := hcut _ k h
      refine ⟨A,fun i hi hci => ⟨ha,S.max' hs,?_,hr⟩⟩
      exact le_max' S i (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hi),hci⟩)
    · refine ⟨∅,fun i hi hci => False.elim (hs ⟨i,?_⟩)⟩
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hi),hci⟩
  choose U hu using build
  exact ⟨U,fun i => ⟨max i (cut i), fun k hk =>
    hu k i ((le_max_left _ _).trans hk) ((le_max_right _ _).trans hk)⟩⟩

private theorem recover_rate {U J : ℕ → Finset ℕ} {e : ℕ → ℕ}
    (hu : ∀ i, ∃ K, ∀ k ≥ K, Fits e k (U k) ∧ ∃ n ≥ i, Extract (U k) (J n) k n)
    {A : Finset ℕ} (hp : 0 < A.card) {m : ℕ} (hdown : ∀ n ≥ m, Transfers (J n) A)
    {P : ℕ → Prop} {a b : ℕ} (halong : AlongRate U P a b) (N : ℕ) :
    ∃ z ≥ N, Good P a b A z := by
  let d := 2*A.card
  let c := d*a+1
  obtain ⟨K,hK⟩ := hu (max (max N m) c)
  obtain ⟨k,hk,x,hx⟩ := halong d K
  obtain ⟨_,n,hn,he⟩ := hK k hk
  let f := fun t => if ¬ P (x+t) then d*b else 0
  have toll_eq (B : Finset ℕ) (y : ℕ) :
      (∑ i ∈ B, f (y+i)) = d * (b*toll B (fun t => ¬ P (x+y+t))) := by
    rw [toll,card_filter,Finset.mul_sum,Finset.mul_sum]
    apply sum_congr rfl
    intro t _
    unfold f
    rw [Nat.add_assoc]
    by_cases h : ¬ P (x+(y+t))
    · rw [ite_eq_left h,ite_eq_left h,Nat.mul_one]
    · rw [ite_eq_right h,ite_eq_right h,Nat.mul_zero,Nat.mul_zero]
  have hf : (∑ i ∈ U k, f i) ≤ c*k := by
    have h := toll_eq (U k) 0
    simp only [Nat.zero_add,Nat.add_zero] at h
    rw [h,show c*k = d*(a*k)+k by unfold c; rw [Nat.succ_mul,Nat.mul_assoc]]
    exact hx
  obtain ⟨v,hv,hcost⟩ := he f c (by omega) hf
  obtain ⟨w,hw⟩ := hdown n (by omega) (fun t => f (v+t)) c hcost
  simp only [← Nat.add_assoc v] at hw
  rw [toll_eq] at hw
  refine ⟨x+(v+w),by omega,?_⟩
  unfold Good
  by_contra! h
  have bound := (Nat.mul_le_mul_left d (Nat.succ_le_of_lt h)).trans hw
  unfold c at bound
  rw [Nat.mul_succ, Nat.succ_mul, Nat.mul_assoc d a] at bound
  unfold d at bound
  omega


def CubeHits (P : ℕ → Prop) (a b : ℕ) (H : Finset ℕ) : Prop :=
  ∀ d L : ℕ, ∃ q ≥ L, ∃ S, Cube d S ∧ S.card = 2^d ∧
    ∀ N : ℕ, ∃ z ≥ N, ∀ i ∈ S, Good P a b H (z+i*q)

/-- A single sequence for each seed and growth schedule. The target, rational
rate, dimension and minimum spacing can all be chosen afterwards. -/
theorem single_rate {H : Finset ℕ} (ph : Positive H) (hn : 0 < H.card)
    (e : ℕ → ℕ) (growth : ∀ b, ∃ L, ∀ k ≥ L, b ≤ e k) :
    ∃ U : ℕ → Finset ℕ, (∃ K, ∀ k ≥ K, Fits e k (U k)) ∧
      ∀ P a b, AlongRate U P a b → CubeHits P a b H := by
  obtain ⟨J,hj,grid⟩ := tower_exists ph hn
  obtain ⟨U,hu⟩ := short_sequence e growth J hj
  obtain ⟨K,hK⟩ := hu 0
  refine ⟨U,⟨K,fun k hk => (hK k hk).1⟩,?_⟩
  intro P a b hit d L
  obtain ⟨q,hq,T,⟨ht,hgrid⟩,m,hdown⟩ := grid d (a*H.card+2) L (by omega)
  let A := packed 0 q T H
  have hi : ∀ t ∈ H, 1 ≤ t ∧ t ≤ q := fun t h =>
    ⟨ph.2 t h,(le_sup (f := id) h).trans ((le_max_right _ _).trans hq)⟩
  have hc : A.card = T.card*H.card := packed_size 0 T hi
  have hp : 0 < A.card := by rw [hc]; exact Nat.mul_pos ht hn
  let R := fun (S : Finset ℕ) (z : ℕ) => Cube d S ∧ ∀ i ∈ S, Good P a b H (z+i*q)
  have ex (N : ℕ) : ∃ z ≥ N, ∃ S ⊆ T, R S z := by
    obtain ⟨z,hz,hcost⟩ := recover_rate hu hp hdown hit N
    let bad := fun t => ¬ P (z+t)
    let f := fun i => b * toll H (fun t => bad (startAt 0 q i+t))
    have sum : (∑ i ∈ T, f i) ≤ T.card*(a*H.card) := by
      rw [Good,hc, Nat.mul_left_comm a] at hcost
      unfold f
      rw [← Finset.mul_sum]
      exact (Nat.mul_le_mul_left _ (packed_toll hi 0 T (show packed 0 q T H ⊆ A from Subset.rfl) bad)).trans hcost
    have he : toll T (fun i => f i ≤ a*H.card) =
        (T.filter (fun i => f i ≤ a*H.card)).card :=
      congrArg Finset.card (Finset.ext fun i => by simp)
    obtain ⟨S,hs,hcube,hgood⟩ := hgrid (fun i => f i ≤ a*H.card)
      (by rw [he]; exact grid_dense ht f _ sum)
    refine ⟨z,hz,S,hs,hcube,?_⟩
    intro i hi'
    simpa only [Good,f,bad,startAt,Nat.zero_add,Nat.add_assoc] using hgood i hi'
  obtain ⟨S,_,hS⟩ := grid_recur T R ex
  obtain ⟨_,_,hC,_⟩ := hS 0
  refine ⟨q,(le_max_left _ _).trans hq,S,hC,hC.size,?_⟩
  intro N
  obtain ⟨z,hz,_,hh⟩ := hS N
  exact ⟨z,hz,hh⟩

end PrimePatterns.Selection
