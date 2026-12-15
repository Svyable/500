import Square

namespace PrimePatterns.Selection
open Finset hiding pi
open Intervals
open Window (pi)

/-- Prime counting with the actual number of missed offsets charged once. -/
theorem charged {H : Finset ℕ} {w : ℕ} (hi : ∀ a ∈ H, 1 ≤ a ∧ a ≤ w) (z : ℕ) :
    pi z + H.card ≤ pi (z+w) + (misses H z).card := by
  let L := (range (z+1)).filter Nat.Prime
  let R := (primePart H z).image (z + ·)
  have hs : L ∪ R ⊆ ((range (z+w+1)).filter Nat.Prime) := by
    intro a ha
    rcases mem_union.mp ha with h | h
    · obtain ⟨hu,hp⟩ := mem_filter.mp h
      have := mem_range.mp hu
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp h
      obtain ⟨hum,hp⟩ := mem_filter.mp hu
      have := hi u hum
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩
  have hd : Disjoint L R := by
    apply disjoint_left.mpr
    intro u hl hr
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hr
    have := mem_range.mp (mem_filter.mp hl).1
    have := hi a (mem_filter.mp ha).1
    omega
  have he : R.card = (primePart H z).card :=
    card_image_of_injective _ (fun _ _ => Nat.add_left_cancel)
  have h := card_le_card hs
  rw [card_union_of_disjoint hd, he] at h
  change pi z + (primePart H z).card ≤ pi (z+w) at h
  have split : (primePart H z).card + (misses H z).card = H.card :=
    card_filter_add_card_filter_not (fun a => Nat.Prime (z+a))
  omega

/-- Indices of disjoint windows with at least two primes beyond the cap. -/
def rich (N x : ℕ) (T : Finset ℕ) :=
  T.filter fun i =>
    pi (x + startAt N 515619 i) + pi 515619 + 2 ≤ pi (x + startAt N 515619 i + 515619)

def short (k : ℕ) := min (k*k) (k * k.log2^(2*43725+1))

/-- A fixed accuracy test in a restricted box, with only a
cofinal set of sizes required. -/
def Test43 : Prop :=
  ∀ L : ℕ, ∃ k ≥ L, ∀ A : Finset ℕ, A.card = k → Admissible A →
    (∀ a ∈ A, 1 ≤ a ∧ a ≤ short k) → ∃ x, 43 * (misses A x).card ≤ k

def Certificate (H : Finset ℕ) : Prop :=
  Admissible H ∧ H.card = 43725 ∧ (∀ a ∈ H, 1 ≤ a ∧ a ≤ 515619) ∧ pi 515619 ≤ 42707

def Repeated : Prop :=
  ∀ N M : ℕ, ∃ (x : ℕ) (S : Finset ℕ), M ≤ S.card ∧
    ∀ i ∈ S, pi (x + startAt N 515619 i) + pi 515619 + 2 ≤
      pi (x + startAt N 515619 i + 515619)

def Tradeoff : Prop :=
  ∀ N : ℕ, ∃ K, ∀ k ≥ K, ∃ A T : Finset ℕ, A.card = k ∧ Admissible A ∧
    (∀ a ∈ A, N < a ∧ a ≤ short k) ∧ T.card = k/43725 ∧
    (∀ i ∈ T, startAt N 515619 i < short k) ∧
    ∀ x, 1017 * (k/43725) ≤ (misses A x).card + 1017 * (rich N x T).card

theorem tradeoff {H : Finset ℕ} (hc : Certificate H) : Tradeoff := by
  obtain ⟨ha,hsize,hi,hpi⟩ := hc
  intro N
  refine ⟨cutoff H N 515619, ?_⟩
  intro k hk
  obtain ⟨A,T,hk',hA,hT,hb,hs,hm⟩ := pack ha (by omega) hi k N
  rw [hsize] at hT
  have hlog := fits_log ha N 515619 hk
  rw [hsize] at hlog
  have hin : N + lengthBound H k 515619 ≤ short k :=
    le_min (fits_square ha N 515619 hk) hlog
  have bound (a) (h : a ∈ A) : N < a ∧ a ≤ short k :=
    ⟨(hb a h).1,(hb a h).2.trans hin⟩
  refine ⟨A,T,hk',hA,bound,hT,?_,?_⟩
  · intro i hit
    obtain ⟨a,ham⟩ := card_pos.mp (show 0 < H.card by omega)
    have hh : startAt N 515619 i + a ∈ A :=
      hs (mem_image.mpr ⟨(i,a),mem_product.mpr ⟨hit,ham⟩,rfl⟩)
    have := (bound _ hh).2
    have := (hi a ham).1
    omega
  intro x
  let B := T \ rich N x T
  let f := fun i => (misses H (x + startAt N 515619 i)).card
  have low : ∀ i ∈ B, 1017 ≤ f i := by
    intro i h
    obtain ⟨hit,hno⟩ := mem_sdiff.mp h
    let z := x + startAt N 515619 i
    have hlt : ¬ pi z + pi 515619 + 2 ≤ pi (z+515619) :=
      fun he => hno (mem_filter.mpr ⟨hit,he⟩)
    have hh := charged hi z
    change 1017 ≤ (misses H z).card
    omega
  have hu := sum_le_sum_of_subset_of_nonneg (f := f) (show B ⊆ T from sdiff_subset)
    (fun i _ _ => Nat.zero_le _)
  have h := (sum_le_sum low).trans (hu.trans (hm x))
  have hsub : rich N x T ⊆ T := filter_subset _ _
  rw [sum_const, Nat.nsmul_eq_mul, show B.card = T.card - (rich N x T).card from
    card_sdiff_of_subset hsub, hT] at h
  omega

/-- With the 1/43 accuracy assumption one can take a positive fraction
of the grid slots occupied by full copies. The remainder is charged once. -/
theorem frequent (h : Tradeoff) (ht : Test43) (N L : ℕ) :
    ∃ k ≥ L, ∃ (x : ℕ) (S : Finset ℕ),
      6 * (k / 43725) ≤ 43731 * S.card + k % 43725 ∧
      ∀ i ∈ S, startAt N 515619 i < short k ∧
        pi (x + startAt N 515619 i) + pi 515619 + 2 ≤
          pi (x + startAt N 515619 i + 515619) := by
  obtain ⟨K,hK⟩ := h N
  obtain ⟨k,hk,hall⟩ := ht (max K L)
  obtain ⟨A,T,hk',ha,hi,_,hb,hm⟩ := hK k ((le_max_left _ _).trans hk)
  obtain ⟨x,hx⟩ := hall A hk' ha (fun a ham =>
    ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) (hi a ham).1,(hi a ham).2⟩)
  have := hm x
  exact ⟨k,(le_max_right _ _).trans hk,x,rich N x T,by omega,fun i hi' =>
    ⟨hb i (mem_filter.mp hi').1,(mem_filter.mp hi').2⟩⟩

theorem repeated (h : Tradeoff) (ht : Test43) : Repeated := by
  intro N M
  obtain ⟨k,hk,x,S,hs,hh⟩ := frequent h ht N ((43731*M+43725)*43725)
  exact ⟨x,S,by omega,fun i hi => (hh i hi).2⟩

end PrimePatterns.Selection
