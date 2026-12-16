import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Erdős #709: four-projection bound core

Donor/transport label: the four-projection + 7M-block + Hall argument is the
Star Fleet Math bundle argument as reconstructed by erdosproblemaday wave 7h;
this file is an independent formalization of that argument, not new mathematics
and not a donor-code copy.  FC statement matched: `Works` below restates
FormalConjectures `Erdos709.Works` (main e7cc25e) verbatim in shape.
Asymptotic order (log n vs n^(3/7)) remains open; only the upper-bound core
`n^3 ≤ k^7 → Works n (7*k)` is proved.
-/

namespace Erdos709Bound

open Finset

/-- Fiber-pair Cauchy step: `|G|^2 ≤ |f(G)| * #{(x,y) ∈ G² : f x = f y}`. -/
theorem card_sq_le_image_mul_fiberPairs {α β : Type*} [DecidableEq α] [DecidableEq β]
    (G : Finset α) (f : α → β) :
    G.card ^ 2 ≤ (G.image f).card *
      ((G ×ˢ G).filter (fun p => f p.1 = f p.2)).card := by
  classical
  set c : β → ℕ := fun v => (G.filter (fun x => f x = v)).card with hc
  have hsum : ∑ v ∈ G.image f, c v = G.card := by
    simpa [hc] using (Finset.card_eq_sum_card_image f G).symm
  have hV : ((G ×ˢ G).filter (fun p => f p.1 = f p.2)).card
      = ∑ v ∈ G.image f, c v ^ 2 := by
    rw [Finset.card_eq_sum_card_fiberwise (s :=
      (G ×ˢ G).filter (fun p => f p.1 = f p.2)) (t := G.image f)
      (f := fun p => f p.1) ?_]
    · apply Finset.sum_congr rfl
      intro v hv
      have hfib : ((G ×ˢ G).filter (fun p => f p.1 = f p.2)).filter
            (fun p => f p.1 = v)
          = (G.filter (fun x => f x = v)) ×ˢ (G.filter (fun x => f x = v)) := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_product]
        constructor
        · rintro ⟨⟨⟨hx, hy⟩, hxy⟩, hxv⟩
          exact ⟨⟨hx, hxv⟩, ⟨hy, by rw [← hxy, hxv]⟩⟩
        · rintro ⟨⟨hx, hxv⟩, ⟨hy, hyv⟩⟩
          exact ⟨⟨⟨hx, hy⟩, by rw [hxv, hyv]⟩, hxv⟩
      rw [hfib, Finset.card_product]
      show c v * c v = c v ^ 2
      ring
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem f hp.1.1)
  have hCauchy : (∑ v ∈ G.image f, (c v : ℝ)) ^ 2
      ≤ (G.image f).card * ∑ v ∈ G.image f, (c v : ℝ) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hNat : (∑ v ∈ G.image f, c v) ^ 2
      ≤ (G.image f).card * ∑ v ∈ G.image f, c v ^ 2 := by
    exact_mod_cast hCauchy
  rw [hsum, ← hV] at hNat
  exact hNat

/-- Four-projection lemma (donor argument): if `a - b` is injective on `G`
and the four images `a, b, a+b, a+2b` each have at most `R` elements,
then `|G|^4 ≤ R^7`. -/
theorem four_projection {α : Type*} [DecidableEq α] (G : Finset α)
    (a b : α → ℤ) (R : ℕ)
    (hinj : Set.InjOn (fun x => a x - b x) G)
    (ha : (G.image a).card ≤ R) (hb : (G.image b).card ≤ R)
    (hab : (G.image (fun x => a x + b x)).card ≤ R)
    (ha2b : (G.image (fun x => a x + 2 * b x)).card ≤ R) :
    G.card ^ 4 ≤ R ^ 7 := by
  classical
  set V : Finset (α × α) := (G ×ˢ G).filter (fun p => a p.1 = a p.2) with hVdef
  set φ : α × α → ℤ × ℤ := fun p => (a p.1 + 2 * b p.1, b p.2) with hφdef
  set T : Finset ((α × α) × (α × α)) :=
    (V ×ˢ V).filter (fun q => φ q.1 = φ q.2) with hTdef
  have h1 : G.card ^ 2 ≤ R * V.card :=
    le_trans (card_sq_le_image_mul_fiberPairs G a)
      (Nat.mul_le_mul_right _ ha)
  have hφimage : (V.image φ).card ≤ R ^ 2 := by
    have hsub : V.image φ ⊆ (G.image (fun x => a x + 2 * b x)) ×ˢ (G.image b) := by
      intro z hz
      simp only [Finset.mem_image] at hz
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := hz
      simp only [hVdef, Finset.mem_filter, Finset.mem_product] at hxy
      simp only [hφdef, Finset.mem_product, Finset.mem_image]
      exact ⟨⟨x, hxy.1.1, rfl⟩, ⟨y, hxy.1.2, rfl⟩⟩
    calc (V.image φ).card
        ≤ ((G.image (fun x => a x + 2 * b x)) ×ˢ (G.image b)).card :=
          Finset.card_le_card hsub
      _ = (G.image (fun x => a x + 2 * b x)).card * (G.image b).card :=
          Finset.card_product _ _
      _ ≤ R * R := Nat.mul_le_mul ha2b hb
      _ = R ^ 2 := by ring
  have h2 : V.card ^ 2 ≤ R ^ 2 * T.card :=
    le_trans (card_sq_le_image_mul_fiberPairs V φ)
      (Nat.mul_le_mul_right _ hφimage)
  have hT : T.card ≤ R ^ 3 := by
    set ψ : (α × α) × (α × α) → ℤ × ℤ × ℤ :=
      fun q => (a q.1.1 + b q.1.1, a q.1.2 + b q.1.2, b q.2.1) with hψdef
    have hψinj : Set.InjOn ψ T := by
      intro q hq q' hq' hψ
      simp only [hTdef, Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at hq hq'
      obtain ⟨⟨hq1, hq2⟩, hφq⟩ := hq
      obtain ⟨⟨hq1', hq2'⟩, hφq'⟩ := hq'
      simp only [hVdef, Finset.mem_filter, Finset.mem_product] at hq1 hq2 hq1' hq2'
      -- memberships
      have hx0 : q.1.1 ∈ G := hq1.1.1
      have hy0 : q.1.2 ∈ G := hq1.1.2
      have hx1 : q.2.1 ∈ G := hq2.1.1
      have hy1 : q.2.2 ∈ G := hq2.1.2
      have hx0' : q'.1.1 ∈ G := hq1'.1.1
      have hy0' : q'.1.2 ∈ G := hq1'.1.2
      have hx1' : q'.2.1 ∈ G := hq2'.1.1
      have hy1' : q'.2.2 ∈ G := hq2'.1.2
      -- relations
      have ra0 : a q.1.1 = a q.1.2 := hq1.2
      have ra1 : a q.2.1 = a q.2.2 := hq2.2
      have ra0' : a q'.1.1 = a q'.1.2 := hq1'.2
      have ra1' : a q'.2.1 = a q'.2.2 := hq2'.2
      simp only [hφdef, Prod.mk.injEq] at hφq hφq'
      obtain ⟨hφa, hφb⟩ := hφq
      obtain ⟨hφa', hφb'⟩ := hφq'
      simp only [hψdef, Prod.mk.injEq] at hψ
      obtain ⟨hu, hv, hw⟩ := hψ
      have key : ∀ x y : α, x ∈ G → y ∈ G →
          a x - b x = a y - b y → x = y := fun x y hx hy h =>
        hinj (by exact hx) (by exact hy) h
      have hy1eq : q.2.2 = q'.2.2 := key _ _ hy1 hy1' (by linarith)
      have hy0eq : q.1.2 = q'.1.2 := key _ _ hy0 hy0' (by
        have h1 : b q.1.2 = b q.2.2 := hφb
        have h2 : b q'.1.2 = b q'.2.2 := hφb'
        rw [hy1eq] at h1
        linarith)
      have hx0eq : q.1.1 = q'.1.1 := key _ _ hx0 hx0' (by
        rw [hy0eq] at ra0
        linarith)
      have hx1eq : q.2.1 = q'.2.1 := key _ _ hx1 hx1' (by
        rw [hx0eq] at hφa
        linarith)
      exact Prod.ext (Prod.ext hx0eq hy0eq) (Prod.ext hx1eq hy1eq)
    have hψsub : ∀ q ∈ T, ψ q ∈
        (G.image (fun x => a x + b x)) ×ˢ (G.image (fun x => a x + b x)) ×ˢ
          (G.image b) := by
      intro q hq
      simp only [hTdef, Finset.mem_filter, Finset.mem_product] at hq
      simp only [hVdef, Finset.mem_filter, Finset.mem_product] at hq
      simp only [hψdef, Finset.mem_product, Finset.mem_image]
      exact ⟨⟨q.1.1, hq.1.1.1.1, rfl⟩, ⟨q.1.2, hq.1.1.1.2, rfl⟩,
        ⟨q.2.1, hq.1.2.1.1, rfl⟩⟩
    calc T.card ≤ ((G.image (fun x => a x + b x)) ×ˢ
            (G.image (fun x => a x + b x)) ×ˢ (G.image b)).card :=
          Finset.card_le_card_of_injOn ψ hψsub hψinj
      _ = (G.image (fun x => a x + b x)).card *
            (G.image (fun x => a x + b x)).card * (G.image b).card := by
          rw [Finset.card_product, Finset.card_product]; ring
      _ ≤ R * R * R := Nat.mul_le_mul (Nat.mul_le_mul hab hab) hb
      _ = R ^ 3 := by ring
  calc G.card ^ 4 = (G.card ^ 2) ^ 2 := by ring
    _ ≤ (R * V.card) ^ 2 := Nat.pow_le_pow_left h1 2
    _ = R ^ 2 * V.card ^ 2 := by ring
    _ ≤ R ^ 2 * (R ^ 2 * T.card) := Nat.mul_le_mul_left _ h2
    _ = R ^ 4 * T.card := by ring
    _ ≤ R ^ 4 * R ^ 3 := Nat.mul_le_mul_left _ hT
    _ = R ^ 7 := by ring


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

/-- One-block estimate: `|S|^4 ≤ |Γ_{7M}(S)|^7`. -/
theorem one_block (S : Finset ℕ) (M start : ℕ)
    (hS : ∀ d ∈ S, 2 ≤ d ∧ d ≤ M) :
    S.card ^ 4 ≤ (neighborhood S start (7 * M)).card ^ 7 := by
  classical
  set Γ := neighborhood S start (7 * M) with hΓdef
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
  have hmem : ∀ d ∈ S, ∀ t : ℕ, t ≤ 6 → p d + t * d ∈ Γ := by
    intro d hd t ht
    obtain ⟨h1, h2, h3⟩ := hp d hd
    have hdM := (hS d hd).2
    simp only [hΓdef, neighborhood, window, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, ?_⟩, d, hd, dvd_add h3 (Dvd.intro t (mul_comm d t))⟩
    have : p d + t * d ≤ start + 7 * M := by
      have h7 : t * d ≤ 6 * M := Nat.mul_le_mul ht hdM
      omega
    omega
  -- image-card bound helper: `F = h ∘ coe ∘ g` with `g(S) ⊆ Γ`
  have hcard : ∀ (g : ℕ → ℕ), (∀ d ∈ S, g d ∈ Γ) → ∀ F : ℕ → ℤ,
      (∃ h : ℤ → ℤ, F = h ∘ fun d => ((g d : ℕ) : ℤ)) →
      (S.image F).card ≤ Γ.card := by
    intro g hg F ⟨h, hh⟩
    rw [hh]
    calc (S.image (h ∘ fun d => ((g d : ℕ) : ℤ))).card
        ≤ (S.image (fun d => ((g d : ℕ) : ℤ))).card := by
          rw [← Finset.image_image]
          exact Finset.card_image_le
      _ ≤ (S.image g).card := by
          have : (fun d => ((g d : ℕ) : ℤ)) = (fun z : ℕ => (z : ℤ)) ∘ g := rfl
          rw [this, ← Finset.image_image]
          exact Finset.card_image_le
      _ ≤ Γ.card := Finset.card_le_card (by
          intro x hx
          simp only [Finset.mem_image] at hx
          obtain ⟨d, hd, rfl⟩ := hx
          exact hg d hd)
  have ha : (S.image (fun d => ((p d : ℕ) : ℤ))).card ≤ Γ.card :=
    hcard p (fun d hd => by simpa using hmem d hd 0 (by norm_num)) _
      ⟨id, by funext d; simp⟩
  have hb : (S.image (fun d => ((p d + 6 * d : ℕ) : ℤ))).card ≤ Γ.card :=
    hcard (fun d => p d + 6 * d) (fun d hd => hmem d hd 6 le_rfl) _
      ⟨id, by funext d; simp⟩
  have hab : (S.image (fun d => ((p d : ℕ) : ℤ) + ((p d + 6 * d : ℕ) : ℤ))).card
      ≤ Γ.card :=
    hcard (fun d => p d + 3 * d) (fun d hd => hmem d hd 3 (by norm_num)) _
      ⟨fun z => 2 * z, by funext d; simp only [Function.comp_apply]; push_cast; ring⟩
  have ha2b : (S.image (fun d => ((p d : ℕ) : ℤ) +
        2 * ((p d + 6 * d : ℕ) : ℤ))).card ≤ Γ.card :=
    hcard (fun d => p d + 4 * d) (fun d hd => hmem d hd 4 (by norm_num)) _
      ⟨fun z => 3 * z, by funext d; simp only [Function.comp_apply]; push_cast; ring⟩
  have hinj : Set.InjOn
      (fun d => ((p d : ℕ) : ℤ) - ((p d + 6 * d : ℕ) : ℤ)) S := by
    intro x hx y hy h
    simp only [Finset.mem_coe] at hx hy
    have hxy : (x : ℤ) = (y : ℤ) := by
      have h' : ((p x : ℕ) : ℤ) - ((p x + 6 * x : ℕ) : ℤ)
          = ((p y : ℕ) : ℤ) - ((p y + 6 * y : ℕ) : ℤ) := h
      push_cast at h'
      linarith
    exact_mod_cast hxy
  exact four_projection S (fun d => ((p d : ℕ) : ℤ))
    (fun d => ((p d + 6 * d : ℕ) : ℤ)) Γ.card hinj ha hb hab ha2b

/-- Aggregation over `k` disjoint `7M`-blocks plus Hall:
`n^3 ≤ k^7 → Works n (7k)`.  In particular `k = ⌈n^(3/7)⌉` gives the
`f(n) ≤ 7⌈n^(3/7)⌉` shape (rounding corollary not formalized here). -/
theorem works_of_pow_le {n k : ℕ} (h : n ^ 3 ≤ k ^ 7) : Works n (7 * k) := by
  classical
  intro A M hcard hM hbound htwo start
  -- Hall on the subtype of `A`
  set t : {a // a ∈ A} → Finset ℕ :=
    fun a => (window start (7 * k * M)).filter (fun x => a.1 ∣ x) with htdef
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
      have hbi : s.biUnion t = neighborhood S start (7 * k * M) := by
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
        fun j => neighborhood S (start + 7 * j * M) (7 * M) with hΓjdef
      have hblock : ∀ j, S.card ^ 4 ≤ (Γj j).card ^ 7 := by
        intro j
        apply one_block
        intro d hd
        exact ⟨htwo d (hSA hd), hbound d (hSA hd)⟩
      have hm3 : S.card ^ 3 ≤ k ^ 7 :=
        le_trans (Nat.pow_le_pow_left (by
          rw [← hcard]; exact Finset.card_le_card hSA) 3) h
      have hmk : ∀ j, S.card ≤ k * (Γj j).card := by
        intro j
        rcases Nat.eq_zero_or_pos S.card with hm | hm
        · rw [hm]; exact Nat.zero_le _
        · have h7 : S.card ^ 7 ≤ (k * (Γj j).card) ^ 7 := by
            calc S.card ^ 7 = S.card ^ 3 * S.card ^ 4 := by ring
              _ ≤ k ^ 7 * (Γj j).card ^ 7 := Nat.mul_le_mul hm3 (hblock j)
              _ = (k * (Γj j).card) ^ 7 := by ring
          exact (Nat.pow_le_pow_iff_left (by norm_num : 7 ≠ 0)).mp h7
      rcases Nat.eq_zero_or_pos k with hk | hk
      · -- k = 0 forces n = 0, hence S empty
        have hn : n = 0 := by
          by_contra hn
          have : 0 < n ^ 3 := Nat.pow_pos (Nat.pos_of_ne_zero hn)
          rw [hk] at h
          simp at h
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
          · have hle : 7 * (i + 1) * M ≤ 7 * j * M :=
              Nat.mul_le_mul_right M (Nat.mul_le_mul_left 7 hlt)
            have heq : 7 * (i + 1) * M = 7 * i * M + 7 * M := by ring
            omega
          · have hle : 7 * (j + 1) * M ≤ 7 * i * M :=
              Nat.mul_le_mul_right M (Nat.mul_le_mul_left 7 hlt)
            have heq : 7 * (j + 1) * M = 7 * j * M + 7 * M := by ring
            omega
        have hsub : (Finset.range k).biUnion Γj
            ⊆ neighborhood S start (7 * k * M) := by
          intro x hx
          simp only [Finset.mem_biUnion, Finset.mem_range] at hx
          obtain ⟨j, hjk, hxj⟩ := hx
          simp only [hΓjdef, neighborhood, window, Finset.mem_filter,
            Finset.mem_Icc] at hxj ⊢
          obtain ⟨⟨h1, h2⟩, hd⟩ := hxj
          have hle : 7 * (j + 1) * M ≤ 7 * k * M :=
            Nat.mul_le_mul_right M (Nat.mul_le_mul_left 7 hjk)
          have heq : 7 * (j + 1) * M = 7 * j * M + 7 * M := by ring
          exact ⟨⟨by omega, by omega⟩, hd⟩
        calc S.card ≤ ∑ j ∈ Finset.range k, (Γj j).card := hsum_le
          _ = ((Finset.range k).biUnion Γj).card :=
              (Finset.card_biUnion hdisj).symm
          _ ≤ (neighborhood S start (7 * k * M)).card :=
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
    · have hlen : 7 * k * M = 7 * k * M := rfl
      exact hmem.1
    · exact hmem.2

/-- Boundary control: `n = 1, k = 1` satisfies `1^3 ≤ 1^7`. -/
theorem works_one_seven : Works 1 7 := by
  have h := works_of_pow_le (n := 1) (k := 1) (by norm_num)
  simpa using h

/-- Falsifier control: dropping injectivity of `a - b` breaks the
four-projection bound (`G = {0,1}`, `a = b = 0`, `R = 1`: `16 ≰ 1`). -/
theorem four_projection_needs_inj :
    ¬ ((Finset.range 2).card ^ 4 ≤ 1 ^ 7) := by decide

#print axioms four_projection
#print axioms one_block
#print axioms works_of_pow_le

end Erdos709Bound
