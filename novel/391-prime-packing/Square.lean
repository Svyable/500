import Blocks
import Growth

namespace PrimePatterns.Selection
open Finset

/-- A uniform bound on fixed binomial coefficients near the edge
of Pascal's triangle, with the cut given explicitly. -/
theorem absorb {C d t : ℕ} (ht : d + C*(d+1) ≤ t) :
    C * t.choose d ≤ 2^t := by
  have hchoose : t.choose (d+1) ≤ 2^t := by
    rw [← Nat.sum_range_choose]
    by_cases h : d+1 ≤ t
    · exact single_le_sum (f := t.choose) (fun i _ => Nat.zero_le _)
        (mem_range.mpr (Nat.lt_succ_of_le h))
    · rw [Nat.choose_eq_zero_of_lt (by omega)]
      exact Nat.zero_le _
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos d)
  calc
    C * t.choose d * (d+1) = t.choose d * (C*(d+1)) := by ac_rfl
    _ ≤ t.choose d * (t-d) := Nat.mul_le_mul_left _ (by omega)
    _ = t.choose (d+1) * (d+1) := (Nat.choose_succ_right_eq _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ hchoose

def cutoff (H : Finset ℕ) (N w : ℕ) :=
  2^(2*H.card + (w * base H + (N+w)) * (2*H.card+1))

theorem fits_binomial {H : Finset ℕ} (ha : Admissible H) (N w : ℕ)
    {k : ℕ} (hk : cutoff H N w ≤ k) :
    N + lengthBound H k w ≤
      k * ((w*base H + (N+w)) * (k.log2).choose (2*H.card)) := by
  let d := 2*H.card
  let C := w*base H + (N+w)
  let t := k.log2
  have hk0 : 0 < k := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hk
  have ht : d+C*(d+1) ≤ t := (Nat.le_log2 hk0.ne').mpr hk
  have hd : d ≤ t := (Nat.le_add_right _ _).trans ht
  have hpos := Nat.mul_pos hk0 (Nat.choose_pos hd)
  have hsmall : N+w ≤ k * ((N+w)*t.choose d) := by
    rw [Nat.mul_left_comm]
    exact Nat.le_mul_of_pos_right _ hpos
  have hs := slots_bound ha hd (show k ≤ 2^(t+1) from Nat.lt_log2_self.le) (k / H.card+1)
  rw [Nat.add_sub_cancel] at hs
  have hh := hs.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (Nat.div_le_self k H.card)) 1)
  unfold lengthBound
  calc
    N + slots H k (k/H.card+1)*w ≤ N + (k*(base H * t.choose d)+1)*w :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ hh) _
    _ = k * (w * base H * t.choose d) + (N+w) := by rw [Nat.succ_mul]; ac_rfl
    _ ≤ k * (w * base H * t.choose d) + k * ((N+w)*t.choose d) := Nat.add_le_add_left hsmall _
    _ = k * (C * t.choose d) := by rw [← Nat.mul_add, ← Nat.add_mul]

theorem fits_square {H : Finset ℕ} (ha : Admissible H) (N w : ℕ)
    {k : ℕ} (hk : cutoff H N w ≤ k) :
    N + lengthBound H k w ≤ k*k := by
  have hk0 : 0 < k := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hk
  apply le_trans (fits_binomial ha N w hk)
  apply Nat.mul_le_mul_left
  exact (absorb ((Nat.le_log2 hk0.ne').mpr hk)).trans (Nat.log2_self_le hk0.ne')

private theorem binomial_bound (t d : ℕ) : t.choose d ≤ t^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.pow_succ]
    have h := Nat.le_mul_of_pos_right (t.choose (d+1)) (Nat.succ_pos d)
    rw [Nat.choose_succ_right_eq] at h
    exact h.trans (Nat.mul_le_mul ih (Nat.sub_le _ _))

theorem fits_log {H : Finset ℕ} (ha : Admissible H) (N w : ℕ)
    {k : ℕ} (hk : cutoff H N w ≤ k) :
    N + lengthBound H k w ≤ k * k.log2^(2*H.card+1) := by
  let C := w*base H + (N+w)
  let d := 2*H.card
  have hk0 : 0 < k := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hk
  have ht : d+C*(d+1) ≤ k.log2 := (Nat.le_log2 hk0.ne').mpr hk
  have hc : C ≤ k.log2 := (Nat.le_mul_of_pos_right C (Nat.succ_pos d)).trans
    ((Nat.le_add_left _ d).trans ht)
  apply le_trans (fits_binomial ha N w hk)
  apply Nat.mul_le_mul_left
  change C * (k.log2).choose d ≤ k.log2^(d+1)
  rw [Nat.pow_succ, Nat.mul_comm C]
  exact Nat.mul_le_mul (binomial_bound _ _) hc

/-- After a fixed tuple stops occurring, every sufficiently large k
admits an obstruction entirely inside the first k² positions. -/
theorem small_transfer {H : Finset ℕ} (ha : Admissible H) (hn : 0 < H.card)
    {N : ℕ} (absent : ∀ z ≥ N, ¬ Hits H z) :
    ∃ K, ∀ k ≥ K, ∃ A : Finset ℕ, A.card = k ∧ Admissible A ∧
      (∀ a ∈ A, N < a ∧ a ≤ k*k ∧ a ≤ k * k.log2^(2*H.card+1)) ∧ ∀ x, k/H.card ≤ (misses A x).card := by
  let J := H.image (fun a => a+1)
  let w := H.sup id + 1
  have hsize : J.card = H.card := card_image_of_injective _ (fun _ _ => Nat.add_right_cancel)
  have hj : Admissible J := by
    intro p hp
    obtain ⟨r,hr,he⟩ := ha _ hp
    refine ⟨(r+1)%p, Nat.mod_lt _ hp.pos, ?_⟩
    intro u hu hit
    obtain ⟨a,ham,rfl⟩ := mem_image.mp hu
    have hh : a ≡ r [MOD p] := Nat.ModEq.add_right_cancel' 1 hit
    exact he a ham (Eq.trans hh (Nat.mod_eq_of_lt hr))
  have hi : ∀ a ∈ J, 1 ≤ a ∧ a ≤ w := by
    intro a ham
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ham
    exact ⟨Nat.succ_pos _, Nat.succ_le_succ (le_sup (f := id) hu)⟩
  refine ⟨cutoff J N w, ?_⟩
  intro k hk
  obtain ⟨A,T,hk',hA,hT,hbound,_,hm⟩ := pack hj (by omega) hi k N
  have hlog := fits_log hj N w hk
  rw [hsize] at hlog
  refine ⟨A,hk',hA,fun a ham => ⟨(hbound a ham).1,
    (hbound a ham).2.trans (fits_square hj N w hk),(hbound a ham).2.trans hlog⟩,?_⟩
  intro x
  have bad (i : ℕ) (_ : i ∈ T) : 1 ≤ (misses J (x+startAt N w i)).card := by
    have h := absent (x+startAt N w i+1) (by unfold startAt; omega)
    unfold Hits at h
    push Not at h
    obtain ⟨a,ham,hno⟩ := h
    apply card_pos.mpr
    exact ⟨a+1,mem_filter.mpr ⟨mem_image.mpr ⟨a,ham,rfl⟩,
      by rwa [show x+startAt N w i+(a+1) = x+startAt N w i+1+a by omega]⟩⟩
  have h := (sum_le_sum bad).trans (hm x)
  simpa only [sum_const,Nat.nsmul_eq_mul,Nat.mul_one,hT,hsize] using h

/-- After a fixed tuple stops occurring, every sufficiently large k
admits an obstruction entirely inside the first k² positions. -/
theorem square_transfer {H : Finset ℕ} (ha : Admissible H) (hn : 0 < H.card)
    {N : ℕ} (absent : ∀ z ≥ N, ¬ Hits H z) :
    ∃ K, ∀ k ≥ K, ∃ A : Finset ℕ, A.card = k ∧ Admissible A ∧
      (∀ a ∈ A, N < a ∧ a ≤ k*k) ∧ ∀ x, k/H.card ≤ (misses A x).card := by
  obtain ⟨K,hK⟩ := small_transfer ha hn absent
  refine ⟨K, fun k hk => ?_⟩
  obtain ⟨A,hc,hA,hi,hm⟩ := hK k hk
  exact ⟨A,hc,hA,fun a h => ⟨(hi a h).1,(hi a h).2.1⟩,hm⟩

/-- The tested width can depend on the accuracy and on the size.
There is no lower bound on the shift. -/
def BoxTests (f : ℕ → ℕ → ℕ) : Prop :=
  ∀ d L : ℕ, ∃ k ≥ L, 0 < k ∧ ∀ A : Finset ℕ, A.card = k → Admissible A →
    (∀ a ∈ A, 1 ≤ a ∧ a ≤ f d k) → ∃ x, d * (misses A x).card < k

def SquareTests : Prop := BoxTests (fun _ k => k*k)

theorem box_iff_tuples (f : ℕ → ℕ → ℕ)
    (wide : ∀ h : ℕ, ∃ d ≥ 2*h, ∃ L, ∀ k ≥ L,
      min (k*k) (k * k.log2^(2*h+1)) ≤ f d k) :
    BoxTests f ↔ Tuples := by
  constructor
  · intro h H ha N
    by_cases he : H.card = 0
    · rw [card_eq_zero.mp he]
      exact ⟨N, le_rfl, by simp [Hits]⟩
    by_contra hno
    push Not at hno
    obtain ⟨K,hK⟩ := small_transfer ha (Nat.pos_of_ne_zero he) hno
    obtain ⟨d,hd,L,hL⟩ := wide H.card
    obtain ⟨k,hkl,_,hall⟩ := h d (max (max K H.card) L)
    have hk := (le_max_left _ _).trans hkl
    obtain ⟨A,hc,hA,hi,hm⟩ := hK k ((le_max_left _ _).trans hk)
    obtain ⟨x,hx⟩ := hall A hc hA (fun a ham =>
      ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) (hi a ham).1,
        (le_min (hi a ham).2.1 (hi a ham).2.2).trans (hL k ((le_max_right _ _).trans hkl))⟩)
    have hx' := lt_of_le_of_lt (Nat.mul_le_mul_right _ (show H.card*2 ≤ d by omega)) hx
    have h1 := Nat.lt_mul_div_succ k (Nat.pos_of_ne_zero he)
    have h2 := Nat.lt_of_mul_lt_mul_left (show
        H.card * (2 * (misses A x).card) < H.card * (k/H.card + 1) from
      by rw [← Nat.mul_assoc]; exact lt_trans hx' h1)
    have h3 := hm x
    have h4 : 1 ≤ k/H.card := (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero he)).mpr
      (by simpa using (le_max_right K H.card).trans hk)
    omega
  · intro h d L
    obtain ⟨k,hk,hpos,hall⟩ := nearFull_iff_tuples.mpr h d L
    exact ⟨k,hk,hpos,fun A hc ha _ => hall A hc ha⟩

theorem square_iff_tuples : SquareTests ↔ Tuples :=
  box_iff_tuples _ (fun h => ⟨2*h,le_rfl,0,fun _ _ => min_le_left _ _⟩)

/-- Any unbounded exponent schedule in the accuracy, even nonmonotone. -/
theorem narrow_iff_tuples (e : ℕ → ℕ) (growth : ∀ b, ∃ d ≥ b, b ≤ e d) :
    BoxTests (fun d k => min (k*k) (k * k.log2^e d)) ↔ Tuples := by
  apply box_iff_tuples
  intro h
  obtain ⟨d,hd,he⟩ := growth (2*h+1)
  refine ⟨d,by omega,2,fun k hk => le_min (min_le_left _ _) ?_⟩
  have hp : 0 < k.log2 := (Nat.le_log2 (by omega : k ≠ 0)).mpr (by simpa using hk : 2^1 ≤ k)
  exact (min_le_right _ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp he))

/-- The exponent may instead grow arbitrarily slowly with the size. -/
theorem slow_iff_tuples (e : ℕ → ℕ) (growth : ∀ b, ∃ L, ∀ k ≥ L, b ≤ e k) :
    BoxTests (fun _ k => min (k*k) (k * k.log2^e k)) ↔ Tuples := by
  apply box_iff_tuples
  intro h
  obtain ⟨L,hL⟩ := growth (2*h+1)
  refine ⟨2*h,le_rfl,max 2 L,fun k hk => le_min (min_le_left _ _) ?_⟩
  have hk2 : 2 ≤ k := (le_max_left _ _).trans hk
  have hp : 0 < k.log2 := (Nat.le_log2 (by omega : k ≠ 0)).mpr (by simpa using hk2 : 2^1 ≤ k)
  exact (min_le_right _ _).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (hL k ((le_max_right _ _).trans hk))))

end PrimePatterns.Selection
