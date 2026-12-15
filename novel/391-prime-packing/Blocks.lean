import Selection

namespace PrimePatterns.Selection
open Finset

def startAt (N w i : ℕ) := N + i*w

def put (N w : ℕ) (u : ℕ × ℕ) := startAt N w u.1 + u.2

def packed (N w : ℕ) (T H : Finset ℕ) := (T ×ˢ H).image (put N w)

variable {H : Finset ℕ} {w k : ℕ}

private theorem separate (N : ℕ) (inside : ∀ a ∈ H, 1 ≤ a ∧ a ≤ w)
    {i j a b : ℕ} (ha : a ∈ H) (hb : b ∈ H) (h : i < j) :
    put N w (i,a) < put N w (j,b) := by
  have hs := Nat.mul_le_mul_right w (show i+1 ≤ j from h)
  rw [Nat.succ_mul] at hs
  have := (inside a ha).2
  have := (inside b hb).1
  change N+i*w+a < N+j*w+b
  omega

theorem inj (N : ℕ) (T : Finset ℕ) (inside : ∀ a ∈ H, 1 ≤ a ∧ a ≤ w) :
    Set.InjOn (put N w) ↑(T ×ˢ H) := by
  rintro ⟨i,a⟩ ha ⟨j,b⟩ hb he
  have ham : a ∈ H := (mem_product.mp ha).2
  have hbm : b ∈ H := (mem_product.mp hb).2
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim ((separate N inside ham hbm h).ne he)
  · subst j
    change startAt N w i + a = startAt N w i + b at he
    exact congrArg (fun t => (i,t)) (Nat.add_left_cancel he)
  · exact False.elim ((separate N inside hbm ham h).ne he.symm)

theorem packed_size (N : ℕ) (T : Finset ℕ) (inside : ∀ a ∈ H, 1 ≤ a ∧ a ≤ w) :
    (packed N w T H).card = T.card * H.card := by
  rw [packed, card_image_of_injOn (inj N T inside), card_product]

/-- Partition the actual misses among copies, with one common shift. -/
theorem accounting (N x : ℕ) (T : Finset ℕ) (inside : ∀ a ∈ H, 1 ≤ a ∧ a ≤ w) :
    (misses (packed N w T H) x).card =
      ∑ i ∈ T, (misses H (x + startAt N w i)).card := by
  let pred := fun u => ¬ Nat.Prime (x + put N w u)
  have he : misses (packed N w T H) x = ((T ×ˢ H).filter pred).image (put N w) := by
    ext a
    simp only [misses, packed, pred, mem_filter, mem_image]
    constructor
    · rintro ⟨⟨u,hu,rfl⟩,hb⟩
      exact ⟨u,⟨hu,hb⟩,rfl⟩
    · rintro ⟨u,⟨hu,hb⟩,rfl⟩
      exact ⟨⟨u,hu,rfl⟩,hb⟩
  rw [he, card_image_of_injOn ((inj N T inside).mono (filter_subset pred _)), card_filter,
    sum_product]
  simp only [put, misses, card_filter, Nat.add_assoc]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro a _
  by_cases hp : Nat.Prime (x + (startAt N w i + a)) <;> simp [hp]

def lengthBound (H : Finset ℕ) (k w : ℕ) := slots H k (k/H.card+1) * w

/-- Every k, including an incomplete last block. The admissibility
check is needed only through k, even when one candidate block is trimmed. -/
theorem pack (ha : Admissible H) (hn : 0 < H.card)
    (inside : ∀ a ∈ H, 1 ≤ a ∧ a ≤ w) (k N : ℕ) :
    ∃ (A T : Finset ℕ), A.card = k ∧ Admissible A ∧ T.card = k/H.card ∧
      (∀ a ∈ A, N < a ∧ a ≤ N + lengthBound H k w) ∧
      packed N w T H ⊆ A ∧
      ∀ x, (∑ i ∈ T, (misses H (x + startAt N w i)).card) ≤ (misses A x).card := by
  let m := k/H.card
  obtain ⟨U,hu,hc,hp⟩ := compatible ha k (m+1) (startAt N w)
  obtain ⟨T,ht,hct⟩ := exists_subset_card_eq (show m ≤ U.card by omega)
  have hsub : packed N w T H ⊆ packed N w U H := by
    intro a ha'
    obtain ⟨u,hum,rfl⟩ := mem_image.mp ha'
    obtain ⟨hi,hh⟩ := mem_product.mp hum
    exact mem_image.mpr ⟨u,mem_product.mpr ⟨ht hi,hh⟩,rfl⟩
  have hle : (packed N w T H).card ≤ k := by
    rw [packed_size N T inside, hct, Nat.mul_comm]
    exact Nat.mul_div_le _ _
  have hge : k ≤ (packed N w U H).card := by
    rw [packed_size N U inside, hc, Nat.mul_comm]
    exact (Nat.lt_mul_div_succ k hn).le
  obtain ⟨A,hL,hU,hA⟩ := exists_subsuperset_card_eq hsub hle hge
  refine ⟨A,T,hA,?_,hct,?_,hL,?_⟩
  · intro p hpr
    by_cases h : p ≤ k
    · obtain ⟨r,hr,hr'⟩ := hp p (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h),hpr⟩)
      refine ⟨r,hr,?_⟩
      intro a ham
      obtain ⟨⟨i,u⟩,hm,rfl⟩ := mem_image.mp (hU ham)
      exact hr' i (mem_product.mp hm).1 u (mem_product.mp hm).2
    · exact large_prime (by omega)
  · intro a ham
    obtain ⟨⟨i,u⟩,hm,rfl⟩ := mem_image.mp (hU ham)
    obtain ⟨hi,hh⟩ := mem_product.mp hm
    have hs := Nat.mul_le_mul_right w (show i+1 ≤ slots H k (m+1) from mem_range.mp (hu hi))
    rw [Nat.succ_mul] at hs
    have := inside u hh
    change N < N+i*w+u ∧ N+i*w+u ≤ N + slots H k (m+1)*w
    omega
  · intro x
    rw [← accounting N x T inside]
    exact card_le_card (filter_subset_filter _ hL)

end PrimePatterns.Selection
