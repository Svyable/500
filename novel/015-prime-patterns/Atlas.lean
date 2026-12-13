import Window

namespace PrimePatterns
open Finset

/-- #43. Repeated identical forms do not change either predicate. A
nonpositive value has toNat zero and so fails the primality test. -/
def Dickson : Prop :=
  ∀ F : Finset (ℕ × ℤ), (∀ f ∈ F, 0 < f.1) →
    (∀ p : ℕ, p.Prime → ∃ z : ℤ, ∀ f ∈ F, ¬ (p : ℤ) ∣ (f.1 : ℤ) * z + f.2) →
    ∀ N : ℕ, ∃ n > N, ∀ f ∈ F, Nat.Prime ((f.1 : ℤ) * n + f.2).toNat

/-- #428. -/
def SophieGermain : Prop :=
  ∀ N : ℕ, ∃ p ≥ N, Nat.Prime p ∧ Nat.Prime (2*p+1)

/-- #17 at d=2, #464 at d=4. -/
def PrimePairs (d : ℕ) : Prop :=
  ∀ N : ℕ, ∃ p ≥ N, Nat.Prime p ∧ Nat.Prime (p+d)

/-- #86. Intervening primes are expressly excluded. -/
def Polignac : Prop :=
  ∀ d : ℕ, 0 < d → 2 ∣ d → ∀ N : ℕ, ∃ p ≥ N,
    Nat.Prime p ∧ Nat.Prime (p+d) ∧ ∀ q : ℕ, p < q → q < p+d → ¬ q.Prime

theorem dickson_tuples (hd : Dickson) : Tuples := by
  intro H ha N
  let F := H.image (fun a => (1, (a : ℤ)) : ℕ → ℕ × ℤ)
  have hs : ∀ f ∈ F, 0 < f.1 := by
    intro f hf
    obtain ⟨_, _, rfl⟩ := mem_image.mp hf
    exact Nat.zero_lt_one
  have hv : ∀ p : ℕ, p.Prime → ∃ z : ℤ, ∀ f ∈ F, ¬ (p : ℤ) ∣ (f.1 : ℤ) * z + f.2 := by
    intro p hp
    obtain ⟨b, hb, hne⟩ := ha p hp
    refine ⟨-(b : ℤ), ?_⟩
    intro f hf
    obtain ⟨a, ham, rfl⟩ := mem_image.mp hf
    change ¬ (p : ℤ) ∣ (1 : ℤ) * -(b : ℤ) + a
    rw [one_mul, neg_add_eq_sub]
    intro hdiv
    have he : b % p = a % p := Nat.modEq_iff_dvd.mpr hdiv
    exact hne a ham (he.symm.trans (Nat.mod_eq_of_lt hb))
  obtain ⟨n, hn, hh⟩ := hd F hs hv N
  refine ⟨n, hn.le, ?_⟩
  intro a ham
  have h := hh _ (mem_image.mpr ⟨a, ham, rfl⟩)
  change Nat.Prime ((1 : ℤ) * n + a).toNat at h
  simpa only [one_mul, ← Int.natCast_add, Int.toNat_natCast] using h

theorem dickson_sophie (hd : Dickson) : SophieGermain := by
  let F : Finset (ℕ × ℤ) := {(1,0), (2,1)}
  have hv : ∀ p : ℕ, p.Prime → ∃ z : ℤ, ∀ f ∈ F, ¬ (p : ℤ) ∣ (f.1 : ℤ) * z + f.2 := by
    intro p hp
    by_cases he : p = 3
    · subst p
      exact ⟨2, by simp [F]⟩
    · have h1 : ¬ (p : ℤ) ∣ 1 := by
        exact
          (mt Int.natCast_dvd_natCast.mp hp.not_dvd_one)
      have h3 : ¬ (p : ℤ) ∣ (↑(3 : ℕ) : ℤ) := by
        rw [Int.natCast_dvd_natCast]
        exact fun h => (Nat.prime_three.eq_one_or_self_of_dvd _ h).elim hp.ne_one he
      refine ⟨1, ?_⟩
      intro f hf
      simp only [F, mem_insert, mem_singleton] at hf
      rcases hf with rfl | rfl
      · exact h1
      · exact h3
  intro N
  obtain ⟨n, hn, hh⟩ := hd F (by simp [F]) hv N
  have ha := hh (1,0) (by simp [F])
  have hb := hh (2,1) (by simp [F])
  refine ⟨n, hn.le, by simpa using ha, ?_⟩
  change Nat.Prime (((↑(2 : ℕ) : ℤ) * n + ↑(1 : ℕ))).toNat at hb
  rwa [← Int.natCast_mul, ← Int.natCast_add, Int.toNat_natCast] at hb

theorem pair_admissible {d : ℕ} (hd : 2 ∣ d) : Admissible {0,d} := by
  intro p hp
  rcases hp.eq_two_or_odd with he | ho
  · subst p
    exact ⟨1, by decide, by simp [Nat.mod_eq_zero_of_dvd hd]⟩
  · have h2 := hp.two_le
    apply large_prime
    have h : ({0,d} : Finset ℕ).card ≤ 2 := by
      by_cases he : d = 0
      · simp [he]
      · exact (card_pair (Ne.symm he)).le
    omega

theorem polignac_of_tuples (ht : Tuples) : Polignac := by
  intro d _ hd N
  let T := (range d).erase 0
  have hdis : Disjoint ({0,d} : Finset ℕ) T := by
    simp [T, disjoint_left]
  obtain ⟨p, hN, hit, hn⟩ := exact_iff_tuples.mpr ht _ _ (pair_admissible hd) hdis N
  refine ⟨p, hN, by simpa using hit 0 (by simp), hit d (by simp), ?_⟩
  intro q hl hu
  have h := hn (q-p) (mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩)
  rwa [Nat.add_sub_of_le hl.le] at h

theorem pairs_of_polignac (h : Polignac) {d : ℕ} (hd : 0 < d) (he : 2 ∣ d) :
    PrimePairs d := by
  intro N
  obtain ⟨p, hl, hp, hp', _⟩ := h d hd he N
  exact ⟨p, hl, hp, hp'⟩

namespace Window

/-- #391, all integer inputs at least two. -/
def Subadditive : Prop := ∀ x y : ℕ, 2 ≤ x → 2 ≤ y → pi (x+y) ≤ pi x + pi y

def beats (x y : ℕ) : Prop := pi x + pi y < pi (x+y)

theorem dense_hit {x y : ℕ} {B : Finset ℕ} (hb : ∀ a ∈ B, 1 ≤ a ∧ a ≤ y)
    (hd : pi y < B.card) (hh : Hits B x) : beats x y := by
  let L := (range (x+1)).filter Nat.Prime
  let R := B.image (x + ·)
  have hs : L ∪ R ⊆ ((range (x+y+1)).filter Nat.Prime) := by
    intro u hu
    rcases mem_union.mp hu with h | h
    · obtain ⟨hu', hp⟩ := mem_filter.mp h
      have := mem_range.mp hu'
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp h
      have := hb a ha
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), hh a ha⟩
  have hdis : Disjoint L R := by
    apply disjoint_left.mpr
    intro u hL hR
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hR
    have := mem_range.mp (mem_filter.mp hL).1
    have := hb a ha
    omega
  have he : R.card = B.card := card_image_of_injective _ (fun _ _ => Nat.add_left_cancel)
  have hle := card_le_card hs
  rw [card_union_of_disjoint hdis, he] at hle
  exact lt_of_lt_of_le (Nat.add_lt_add_left hd L.card) hle

/-- A first violation can always be searched on admissible patterns. The
ordering y ≤ x is essential to the small-prime part of this argument. -/
theorem beats_iff {x y : ℕ} (hy : y ≤ x) :
    beats x y ↔ ∃ B : Finset ℕ, Admissible B ∧ (∀ a ∈ B, 1 ≤ a ∧ a ≤ y) ∧
      pi y < B.card ∧ Hits B x := by
  refine ⟨?_, fun ⟨_, _, hb, hd, hh⟩ => dense_hit hb hd hh⟩
  intro h
  let L := (range (x+1)).filter Nat.Prime
  let U := (range (x+y+1)).filter Nat.Prime
  let R := U \ L
  let B := R.image (· - x)
  have shape : ∀ u ∈ R, x < u ∧ u ≤ x+y ∧ Nat.Prime u := by
    intro u hu
    obtain ⟨hu', hn⟩ := mem_sdiff.mp hu
    obtain ⟨hm, hp⟩ := mem_filter.mp hu'
    have hl : ¬ u < x+1 := fun he => hn (mem_filter.mpr ⟨mem_range.mpr he, hp⟩)
    have := mem_range.mp hm
    exact ⟨by omega, by omega, hp⟩
  have sub : L ⊆ U := by
    intro u hu
    obtain ⟨hm, hp⟩ := mem_filter.mp hu
    have := mem_range.mp hm
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩
  have hc : B.card = R.card := by
    apply card_image_iff.mpr
    intro a ha b hb he
    have := shape a ha
    have := shape b hb
    change a-x = b-x at he
    omega
  have hb : ∀ a ∈ B, 1 ≤ a ∧ a ≤ y := by
    intro a ha
    obtain ⟨u, hu, rfl⟩ := mem_image.mp ha
    have := shape u hu
    omega
  have hh : Hits B x := by
    intro a ha
    obtain ⟨u, hu, rfl⟩ := mem_image.mp ha
    rw [Nat.add_sub_of_le (shape u hu).1.le]
    exact (shape u hu).2.2
  have hd : pi y < B.card := by
    have he : R.card + L.card = U.card := card_sdiff_add_card_eq_card sub
    change L.card + pi y < U.card at h
    omega
  refine ⟨B, ?_, hb, hd, hh⟩
  intro p hp
  by_cases hl : p ≤ x
  · obtain ⟨b, hbp, hdv⟩ := neg_residue x p hp.pos
    refine ⟨b, hbp, ?_⟩
    intro a ha he
    have hdiv : p ∣ x+a := by
      rw [Nat.dvd_iff_mod_eq_zero, ← Nat.add_mod_mod, he]
      exact Nat.mod_eq_zero_of_dvd hdv
    have := hb a ha
    exact ((hh a ha).eq_one_or_self_of_dvd _ hdiv).elim hp.ne_one (by omega)
  · have hsub : B ⊆ (range (y+1)).erase 0 := by
      intro a ha
      have := hb a ha
      exact mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩
    have hle := card_le_card hsub
    rw [card_erase_of_mem (mem_range.mpr (Nat.succ_pos _)), card_range] at hle
    exact large_prime (by omega)

theorem hit_beats {x : ℕ} (hh : Hits H x) : beats x 3159 :=
  dense_hit inside (by rw [size]; exact Nat.lt_succ_of_le pi_le) hh

/-- A common step W and a single k-set work for all shifts. Every failed
3159-window is charged to a distinct composite or nonprime offset. -/
theorem many_windows (N k : ℕ) :
    ∃ (A : Finset ℕ) (W : ℕ), A.card = k ∧ Admissible A ∧ N < W ∧
      ∀ x : ℕ, k/447 ≤ (misses A x).card +
        ((range (k/447)).filter fun i =>
          pi (x+(i+1)*W) + pi 3159 < pi (x+(i+1)*W+3159)).card := by
  obtain ⟨A, W, hc, ha, hw, _, ht⟩ := pack_tests admissible N k
  rw [size] at ht
  refine ⟨A, W, hc, ha, hw, ?_⟩
  intro x
  let good := fun i => pi (x+(i+1)*W) + pi 3159 < pi (x+(i+1)*W+3159)
  let S := range (k/447)
  have hh : (S.filter (fun i => ¬ good i)).card ≤ (misses A x).card := by
    apply ht x _ (filter_subset _ _)
    intro i hi hit
    exact (mem_filter.mp hi).2 (hit_beats hit)
  have he := card_filter_add_card_filter_not (s := S) good
  rw [show S.card = k/447 from card_range _] at he
  change k/447 ≤ (misses A x).card + (S.filter good).card
  omega

theorem misses_of_subadditive (hs : Subadditive) (k : ℕ) :
    ∃ A : Finset ℕ, A.card = k ∧ Admissible A ∧ ∀ x, k / 447 ≤ (misses A x).card := by
  have h : ∀ z ≥ 2, ¬ Hits H z :=
    fun z hz hit => Nat.not_lt_of_ge (hs z 3159 hz (by decide)) (hit_beats hit)
  simpa only [size] using transfer admissible h k

theorem fixed_width (ht : Tuples) (N : ℕ) : ∃ x ≥ N, beats x 3159 := by
  obtain ⟨x, hx, hit⟩ := ht H admissible N
  exact ⟨x, hx, hit_beats hit⟩

theorem incompatible (ht : Tuples) : ¬ Subadditive := by
  obtain ⟨x, hx, h⟩ := fixed_width ht 2
  exact fun hs => Nat.not_lt_of_ge (hs x 3159 hx (by decide)) h

end Window

theorem consequences (hn : NearFull) :
    Polignac ∧ PrimePairs 2 ∧ PrimePairs 4 ∧ ¬ Window.Subadditive := by
  have ht := nearFull_iff_tuples.mp hn
  have hp := polignac_of_tuples ht
  exact ⟨hp, pairs_of_polignac hp (by decide) (by decide),
    pairs_of_polignac hp (by decide) (by decide), Window.incompatible ht⟩

theorem dickson_consequences (hd : Dickson) :
    SophieGermain ∧ Polignac ∧ PrimePairs 2 ∧ PrimePairs 4 ∧ ¬ Window.Subadditive :=
  ⟨dickson_sophie hd, consequences (nearFull_iff_tuples.mpr (dickson_tuples hd))⟩

end PrimePatterns
