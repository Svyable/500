import Completion
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Finset.Prod

namespace PrimePatterns
open Finset

def misses (A : Finset ℕ) (x : ℕ) : Finset ℕ :=
  A.filter fun a => ¬ Nat.Prime (x + a)

def Hits (A : Finset ℕ) (x : ℕ) : Prop :=
  ∀ a ∈ A, Nat.Prime (x + a)

/-- The qualitative prime tuple conjecture, with no asymptotic assertion. -/
def Tuples : Prop :=
  ∀ H : Finset ℕ, Admissible H → ∀ N : ℕ, ∃ x ≥ N, Hits H x

/-- Arbitrary finite positive and negative prescriptions. -/
def ExactPatterns : Prop :=
  ∀ H T : Finset ℕ, Admissible H → Disjoint H T → ∀ N : ℕ,
    ∃ x ≥ N, Hits H x ∧ ∀ t ∈ T, ¬ Nat.Prime (x + t)

/-- For each accuracy, only a cofinal subsequence of cardinalities is tested.
The translate can depend on A, with no lower bound on the translate. -/
def NearFull : Prop :=
  ∀ d N : ℕ, ∃ k ≥ N, 0 < k ∧ ∀ A : Finset ℕ, A.card = k → Admissible A →
    ∃ x, d * (misses A x).card < k

variable {A H P T : Finset ℕ} {r : ℕ → ℕ}

theorem neg_residue (x p : ℕ) (hp : 0 < p) :
    ∃ a < p, p ∣ x + a := by
  refine ⟨(p - x % p) % p, Nat.mod_lt _ hp, ?_⟩
  have h : p ∣ x + (p - x % p) := by
    refine ⟨x / p + 1, ?_⟩
    rw [Nat.mul_add, Nat.mul_one]
    have := Nat.div_add_mod x p
    have := Nat.mod_lt x hp
    omega
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod_mod]
  exact Nat.mod_eq_zero_of_dvd h

/-- Even b failed primality tests cannot hide the forbidden residue. -/
theorem force_residue {x b p : ℕ} (hm : Meets A P r (fun _ _ => b+1))
    (hf : (misses A x).card ≤ b) (hp : p ∈ P) (hprime : p.Prime) (hx : p < x) :
    p ∣ x + r p := by
  obtain ⟨a, ha, hdiv⟩ := neg_residue x p hprime.pos
  by_cases he : a = r p
  · exact he ▸ hdiv
  have hs : fiber A p a ⊆ misses A x := by
    intro y hy
    obtain ⟨hyA, hym⟩ := mem_filter.mp hy
    have hd : p ∣ x+y := by
      rw [Nat.dvd_iff_mod_eq_zero, ← Nat.add_mod_mod, hym]
      exact Nat.mod_eq_zero_of_dvd hdiv
    refine mem_filter.mpr ⟨hyA, fun h => ?_⟩
    exact (h.eq_one_or_self_of_dvd _ hd).elim hprime.ne_one (by omega)
  have : b + 1 ≤ (misses A x).card := Nat.le_trans (hm p hp a ha he) (card_le_card hs)
  omega

private theorem assign_primes (ha : Admissible H) (hd : Disjoint H T) :
    ∃ (P : Finset ℕ) (r : ℕ → ℕ), Valid H P r ∧ ∀ t ∈ T, ∃ p ∈ P, r p = t := by
  induction T using Finset.induction_on with
  | empty => exact ⟨∅, fun _ => 0, ⟨ha, by simp⟩, by simp⟩
  | @insert t T _ ih =>
    obtain ⟨P, r, hv, hr⟩ := ih (Disjoint.mono_right (subset_insert _ _) hd)
    obtain ⟨p, hbound, hp⟩ := Nat.exists_infinite_primes (H.sup id + P.sup id + t + 1)
    have fresh : p ∉ P := by
      intro hin
      have hle : p ≤ P.sup id := le_sup (f := id) hin
      omega
    let s := fun z => if z = p then t else r z
    have sold : ∀ z ∈ P, s z = r z := by
      intro z hz
      exact ite_eq_right (fun he : z = p => fresh (he ▸ hz))
    refine ⟨insert p P, s, ⟨ha, ?_⟩, ?_⟩
    · intro z hz
      rcases mem_insert.mp hz with he | h
      · subst z
        have hs : s p = t := ite_eq_left rfl
        rw [hs]
        refine ⟨hp, by omega, ?_⟩
        intro a ham
        have hle : a ≤ H.sup id := le_sup (f := id) ham
        rw [Nat.mod_eq_of_lt (show a < p by omega)]
        exact fun he => disjoint_left.mp hd ham (mem_insert.mpr (.inl he))
      · rw [sold z h]
        exact hv.2 z h
    · intro u hu
      rcases mem_insert.mp hu with he | h
      · exact ⟨p, mem_insert_self _ _, (show s p = t from ite_eq_left rfl).trans he.symm⟩
      obtain ⟨z, hz, hzu⟩ := hr u h
      exact ⟨z, mem_insert_of_mem hz, (sold z hz).trans hzu⟩

/-- Build one finite tuple that forces every requested composite, with
a prescribed number b of failures, at every sufficiently large translate. -/
theorem mask (ha : Admissible H) (hd : Disjoint H T) (b L : ℕ) :
    ∃ (A : Finset ℕ) (M : ℕ), H ⊆ A ∧ Admissible A ∧ (∀ a ∈ A, a ∉ H → L < a) ∧
      ∀ x > M, (misses A x).card ≤ b → ∀ t ∈ T, ¬ Nat.Prime (x + t) := by
  obtain ⟨P, r, hv, hr⟩ := assign_primes ha hd
  let q := fun (_ _ : ℕ) => b+1
  obtain ⟨A, hs, _, hv', hm, ht⟩ :=
    (completion_iff hv q (cost H P r q) L).mpr le_rfl
  refine ⟨A, P.sup id, hs, hv'.1, ht, ?_⟩
  intro x hx hf t htm hpr
  obtain ⟨p, hp, he⟩ := hr t htm
  have hl : p < x := lt_of_le_of_lt (le_sup (f := id) hp) hx
  have hdv := force_residue hm hf hp (hv.2 p hp).1 hl
  rw [he] at hdv
  exact (hpr.eq_one_or_self_of_dvd p hdv).elim (hv.2 p hp).1.ne_one (by omega)

private theorem no_misses {x : ℕ} (h : Hits H x) : (misses H x).card = 0 := by
  apply card_eq_zero.mpr
  exact eq_empty_iff_forall_notMem.mpr fun a ha =>
    (mem_filter.mp ha).2 (h a (mem_filter.mp ha).1)

theorem exact_iff_tuples : ExactPatterns ↔ Tuples := by
  constructor
  · intro h H ha N
    obtain ⟨x, hx, hit, _⟩ := h H ∅ ha (by simp) N
    exact ⟨x, hx, hit⟩
  · intro h H T ha hd N
    obtain ⟨A, M, hs, hva, _, ht⟩ := mask ha hd 0 0
    obtain ⟨x, hx, hit⟩ := h A hva (N+M+1)
    exact ⟨x, by omega, fun a hm => hit a (hs hm), ht x (by omega) (no_misses hit).le⟩

/-- A single admissible set containing a disjoint progression of tests.
For every shift x, each failed block consumes a different failed offset. -/
theorem pack_tests (ha : Admissible H) (N k : ℕ) :
    ∃ (A : Finset ℕ) (W : ℕ), A.card = k ∧ Admissible A ∧ N < W ∧
      (∀ i < k / H.card, ∀ a ∈ H, (i+1)*W + a ∈ A) ∧
      ∀ (x : ℕ) (S : Finset ℕ), S ⊆ range (k / H.card) →
        (∀ i ∈ S, ¬ Hits H (x + (i+1)*W)) → S.card ≤ (misses A x).card := by
  classical
  let m := k / H.card
  let W := (N + H.sup id + 1) * k.factorial
  have hw : N + H.sup id + 1 ≤ W :=
    Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
  let pack := fun y : ℕ × ℕ => y.2 + (y.1+1) * W
  let B := ((range m) ×ˢ H).image pack
  have hb : B.card ≤ k := by
    apply le_trans card_image_le
    rw [card_product, card_range, Nat.mul_comm]
    exact Nat.mul_div_le k H.card
  have had : Admissible B := by
    intro p hp
    by_cases hle : p ≤ k
    · obtain ⟨a, ht, ho⟩ := ha p hp
      refine ⟨a, ht, ?_⟩
      intro y hy
      obtain ⟨⟨i, u⟩, hi, rfl⟩ := mem_image.mp hy
      have hd : p ∣ W := dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos hle) _
      have hm : (i+1) * W ≡ 0 [MOD p] :=
        Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd _)
      have he : pack (i,u) % p = u % p := by
        simpa [pack, Nat.ModEq] using hm.add_left u
      rw [he]
      exact ho u (mem_product.mp hi).2
    · exact large_prime (by omega)
  obtain ⟨A, hs, hc, hA, _⟩ := pad had hb 0
  refine ⟨A, W, hc, hA, by omega, ?_, ?_⟩
  · intro i hi a ha
    rw [Nat.add_comm]
    exact hs (mem_image.mpr ⟨(i,a), mem_product.mpr ⟨mem_range.mpr hi, ha⟩, rfl⟩)
  intro x S hS hbad
  have bad : ∀ i : ℕ, ∃ u, i ∈ S → u ∈ H ∧ ¬ Nat.Prime (x + pack (i,u)) := by
    intro i
    by_cases hi : i ∈ S
    case neg => exact ⟨0, fun h => False.elim (hi h)⟩
    have hh := hbad i hi
    unfold Hits at hh
    push Not at hh
    obtain ⟨a, ham, hnp⟩ := hh
    exact ⟨a, fun _ => ⟨ham, by unfold pack; dsimp only; rwa [Nat.add_comm a, ← Nat.add_assoc]⟩⟩
  choose u hu using bad
  let f := fun i => pack (i, u i)
  have hin : Set.MapsTo f ↑S ↑(misses A x) := by
    intro i hi
    exact mem_filter.mpr ⟨hs (mem_image.mpr ⟨(i, u i), mem_product.mpr ⟨hS hi, (hu i hi).1⟩, rfl⟩),
      (hu i hi).2⟩
  have strict : StrictMonoOn f ↑S := by
    intro i hi j _ hij
    have hle : u i ≤ H.sup id := le_sup (f := id) (hu i hi).1
    have hh := Nat.mul_le_mul_right W (show i+1 ≤ j from hij)
    change u i + (i+1)*W < u j + (j+1)*W
    rw [Nat.succ_mul j]
    omega
  exact card_le_card_of_injOn f hin strict.injOn

/-- If one tuple eventually fails, every cardinality has an obstruction.
The floor is from disjoint translated copies. -/
theorem transfer (ha : Admissible H) {N : ℕ} (absent : ∀ z ≥ N, ¬ Hits H z)
    (k : ℕ) :
    ∃ A : Finset ℕ, A.card = k ∧ Admissible A ∧
      ∀ x, k / H.card ≤ (misses A x).card := by
  obtain ⟨A, W, hc, hA, hw, _, ht⟩ := pack_tests ha N k
  refine ⟨A, hc, hA, fun x => ?_⟩
  have h := ht x _ Subset.rfl (fun i _ => absent _ (by
    have : W ≤ (i+1)*W := Nat.le_mul_of_pos_left W (Nat.succ_pos i)
    omega))
  simpa only [card_range] using h

theorem nearFull_iff_tuples : NearFull ↔ Tuples := by
  constructor
  · intro h H ha N
    by_cases h0 : H.card = 0
    · rw [card_eq_zero.mp h0]
      exact ⟨N, le_rfl, by simp [Hits]⟩
    by_contra hno
    push Not at hno
    obtain ⟨k, hk, _, hall⟩ := h (H.card * 2) H.card
    obtain ⟨A, hc, hA, ho⟩ := transfer ha hno k
    obtain ⟨x, hx⟩ := hall A hc hA
    have h1 := Nat.lt_mul_div_succ k (Nat.pos_of_ne_zero h0)
    have h2 := Nat.lt_of_mul_lt_mul_left (show
        H.card * (2 * (misses A x).card) < H.card * (k/H.card + 1) from
      by rw [← Nat.mul_assoc]; exact lt_trans hx h1)
    have h3 := ho x
    have h4 : 1 ≤ k / H.card := (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero h0)).mpr
      (by simpa using hk)
    omega
  · intro h d N
    refine ⟨N+1, by omega, by omega, ?_⟩
    intro A _ ha
    obtain ⟨x, _, hit⟩ := h A ha 0
    exact ⟨x, by rw [no_misses hit, Nat.mul_zero]; omega⟩

end PrimePatterns
