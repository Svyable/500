module
public import Patterns709
/-! Hall transfer for arbitrary finite slope sets, adapted from
Svyable/500 #213 and #326 (Star Fleet Math block argument). -/
@[expose] public section
namespace Erdos709
open Finset Vertical
/-- FC `Erdos709.window`, restated. -/
def window (start length : ℕ) : Finset ℕ := Finset.Icc (start + 1) (start + length)

/-- FC `Erdos709.HasDistinctMultiples`, restated. -/
def HasDistinctMultiples (A : Finset ℕ) (start length : ℕ) : Prop :=
  ∃ choice : ℕ → ℕ,
    Set.InjOn choice (A : Set ℕ) ∧
    ∀ a ∈ A, choice a ∈ window start length ∧ a ∣ choice a

/-- FC `Erdos709.Works`, restated. -/
def Works (n k : ℕ) : Prop :=
  ∀ (A : Finset ℕ) (M : ℕ),
    A.card = n → M ∈ A → (∀ a ∈ A, a ≤ M) → (∀ a ∈ A, 2 ≤ a) →
    ∀ start : ℕ, HasDistinctMultiples A start (k * M)

/-- Multiples of `S` inside a window. -/
def neighborhood (S : Finset ℕ) (start length : ℕ) : Finset ℕ :=
  (window start length).filter (fun x => ∃ d ∈ S, d ∣ x)


theorem one_block {T : Finset ℤ} {L m q : ℕ} (sd : SD T m q)
    (span : ∀ i ∈ T, 0 ≤ i ∧ i < (L : ℤ))
    (S : Finset ℕ) (M start : ℕ)
    (hS : ∀ d ∈ S, 2 ≤ d ∧ d ≤ M) :
    S.card ^ m ≤ (neighborhood S start (L * M)).card ^ q := by
  classical
  set Γ := neighborhood S start (L * M) with hΓdef
  set p : ℕ → ℕ := fun d => start + (d - start % d) with hpdef
  have hp : ∀ d ∈ S, start < p d ∧ p d ≤ start + d ∧ d ∣ p d := by
    intro d hd
    have hd2 := (hS d hd).1
    have hr : start % d < d := Nat.mod_lt start (by omega)
    have hdiv : d ∣ p d := by
      refine ⟨start / d + 1, ?_⟩
      have h := Nat.mod_add_div start d
      have hmul : d * (start / d + 1) = d * (start / d) + d := by ring
      simp only [hpdef]
      omega
    refine ⟨by simp only [hpdef]; omega, by simp only [hpdef]; omega, hdiv⟩
  have hmem : ∀ d ∈ S, ∀ t : ℕ, t < L → p d + t * d ∈ Γ := by
    intro d hd t ht
    obtain ⟨h1, h2, h3⟩ := hp d hd
    have hdM := (hS d hd).2
    simp only [hΓdef, neighborhood, window, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, ?_⟩, d, hd, dvd_add h3 (Dvd.intro t (mul_comm d t))⟩
    have h4 : (t+1)*d ≤ L*M := Nat.mul_le_mul ht hdM
    rw [Nat.add_mul,one_mul] at h4
    omega
  refine sd S (fun d => p d) (fun d => d) Γ.card
    (by intro x _ y _ hxy; exact Int.ofNat_inj.mp hxy) ?_
  intro i hi
  obtain ⟨lo,up⟩ := span i hi
  refine le_trans ?_ (card_image_le (s := Γ) (f := fun z : ℕ => (z : ℤ)))
  apply card_le_card
  intro x hx
  obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
  exact mem_image.mpr ⟨_, hmem d hd i.toNat (by omega), by simp [atPos,Int.toNat_of_nonneg lo]⟩

theorem transfer {T : Finset ℤ} {L r q n k : ℕ} (sd : SD T (q-r) q)
    (span : ∀ i ∈ T, 0 ≤ i ∧ i < (L : ℤ)) (hr : r ≤ q) (hq : 0 < q)
    (h : n ^ r ≤ k ^ q) : Works n (L * k) := by
  classical
  intro A M hcard hM hbound htwo start
  -- Hall on the subtype of `A`
  set t : {a // a ∈ A} → Finset ℕ :=
    fun a => (window start (L * k * M)).filter (fun x => a.1 ∣ x) with htdef
  obtain ⟨f, hf_inj, hf_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp (by
      intro s
      set S : Finset ℕ := s.image Subtype.val with hSdef
      have hScard : S.card = s.card :=
        Finset.card_image_of_injOn (fun x _ y _ hxy => Subtype.ext hxy)
      have hSA : S ⊆ A := by
        intro d hd
        simp only [hSdef, Finset.mem_image] at hd
        obtain ⟨⟨d, hdA⟩, _, rfl⟩ := hd
        exact hdA
      have hbi : s.biUnion t = neighborhood S start (L * k * M) := by
        ext x
        simp only [htdef, neighborhood, Finset.mem_biUnion, Finset.mem_filter,
          hSdef, Finset.mem_image]
        constructor
        · rintro ⟨⟨d, hdA⟩, hds, hxw, hdx⟩
          exact ⟨hxw, d, ⟨⟨d, hdA⟩, hds, rfl⟩, hdx⟩
        · rintro ⟨hxw, d, ⟨⟨d', hdA⟩, hds, rfl⟩, hdx⟩
          exact ⟨⟨d', hdA⟩, hds, hxw, hdx⟩
      rw [hbi, ← hScard]
      -- block estimates
      set Γj : ℕ → Finset ℕ :=
        fun j => neighborhood S (start + L * j * M) (L * M) with hΓjdef
      have hblock : ∀ j, S.card ^ (q-r) ≤ (Γj j).card ^ q := by
        intro j
        apply one_block sd span
        intro d hd
        exact ⟨htwo d (hSA hd), hbound d (hSA hd)⟩
      have hm3 : S.card ^ r ≤ k ^ q :=
        le_trans (Nat.pow_le_pow_left (by
          rw [← hcard]; exact Finset.card_le_card hSA) r) h
      have hmk : ∀ j, S.card ≤ k * (Γj j).card := by
        intro j
        rcases Nat.eq_zero_or_pos S.card with hm | hm
        · rw [hm]; exact Nat.zero_le _
        · have h7 : S.card ^ q ≤ (k * (Γj j).card) ^ q := by
            calc S.card ^ q = S.card ^ r * S.card ^ (q-r) := by rw [← pow_add,Nat.add_sub_of_le hr]
              _ ≤ k ^ q * (Γj j).card ^ q := Nat.mul_le_mul hm3 (hblock j)
              _ = (k * (Γj j).card) ^ q := by ring
          exact (Nat.pow_le_pow_iff_left hq.ne').mp h7
      rcases Nat.eq_zero_or_pos k with hk | hk
      · -- k = 0 forces n = 0, hence S empty
        have hn : n = 0 := by
          by_contra hn
          have : 0 < n ^ r := Nat.pow_pos (Nat.pos_of_ne_zero hn)
          rw [hk, zero_pow hq.ne'] at h
          omega
        have : S.card = 0 := by
          have hle : S.card ≤ A.card := Finset.card_le_card hSA
          rw [hcard, hn] at hle
          omega
        rw [this]; exact Nat.zero_le _
      · -- sum over blocks
        have hsum_le : S.card ≤ ∑ j ∈ Finset.range k, (Γj j).card := by
          have h1 : k * S.card ≤ k * ∑ j ∈ Finset.range k, (Γj j).card := by
            rw [Finset.mul_sum]
            calc k * S.card = ∑ _j ∈ Finset.range k, S.card := by
                    rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
              _ ≤ ∑ j ∈ Finset.range k, k * (Γj j).card :=
                    Finset.sum_le_sum (fun j _ => hmk j)
          exact Nat.le_of_mul_le_mul_left h1 hk
        have hdisj : (↑(Finset.range k) : Set ℕ).PairwiseDisjoint Γj := by
          intro i _ j _ hij
          simp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro x hxi hxj
          simp only [hΓjdef, neighborhood, window, Finset.mem_filter,
            Finset.mem_Icc] at hxi hxj
          rcases lt_or_gt_of_ne hij with hlt | hlt
          · have hle : L * (i + 1) * M ≤ L * j * M :=
              Nat.mul_le_mul_right M (Nat.mul_le_mul_left L hlt)
            have heq : L * (i + 1) * M = L * i * M + L * M := by ring
            omega
          · have hle : L * (j + 1) * M ≤ L * i * M :=
              Nat.mul_le_mul_right M (Nat.mul_le_mul_left L hlt)
            have heq : L * (j + 1) * M = L * j * M + L * M := by ring
            omega
        have hsub : (Finset.range k).biUnion Γj
            ⊆ neighborhood S start (L * k * M) := by
          intro x hx
          simp only [Finset.mem_biUnion, Finset.mem_range] at hx
          obtain ⟨j, hjk, hxj⟩ := hx
          simp only [hΓjdef, neighborhood, window, Finset.mem_filter,
            Finset.mem_Icc] at hxj ⊢
          obtain ⟨⟨h1, h2⟩, hd⟩ := hxj
          have hle : L * (j + 1) * M ≤ L * k * M :=
            Nat.mul_le_mul_right M (Nat.mul_le_mul_left L hjk)
          have heq : L * (j + 1) * M = L * j * M + L * M := by ring
          exact ⟨⟨by omega, by omega⟩, hd⟩
        calc S.card ≤ ∑ j ∈ Finset.range k, (Γj j).card := hsum_le
          _ = ((Finset.range k).biUnion Γj).card :=
              (Finset.card_biUnion hdisj).symm
          _ ≤ (neighborhood S start (L * k * M)).card :=
              Finset.card_le_card hsub)
  refine ⟨fun a => if h : a ∈ A then f ⟨a, h⟩ else 0, ?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.mem_coe] at hx hy
    simp only [hx, hy, ↓reduceDIte] at hxy
    have := hf_inj hxy
    exact congrArg Subtype.val this
  · intro a ha
    have hmem := hf_mem ⟨a, ha⟩
    simp only [htdef, Finset.mem_filter] at hmem
    refine ⟨?_, ?_⟩ <;> simp only [ha, ↓reduceDIte]
    · have hlen : L * k * M = L * k * M := rfl
      exact hmem.1
    · exact hmem.2
end Erdos709
