import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Five consecutive projections. Fiber counting and Hall adapted from
Svyable/500 #213 (Star Fleet Math argument). See README for attribution. -/
namespace Five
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
  have hCauchy : (∑ v ∈ G.image f, (c v : ℤ)) ^ 2
      ≤ (G.image f).card * ∑ v ∈ G.image f, (c v : ℤ) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hNat : (∑ v ∈ G.image f, c v) ^ 2
      ≤ (G.image f).card * ∑ v ∈ G.image f, c v ^ 2 := by
    exact_mod_cast hCauchy
  rw [hsum, ← hV] at hNat
  exact hNat

/-- Five slices of integer progressions with distinct signed steps. -/
theorem projections {α : Type*} [DecidableEq α] (G : Finset α)
    (a b : α → ℤ) (hinj : Set.InjOn b G) :
    G.card ^ 4 ≤ (G.image a).card ^ 2 * (G.image (fun x => a x + b x)).card ^ 2 *
      ((G.image (fun x => a x + 2 * b x)).card * (G.image (fun x => a x + 3 * b x)).card *
      (G.image (fun x => a x + 4 * b x)).card) := by
  let I := fun (i : ℤ) => G.image (fun x => a x + i * b x)
  let B := G.image (fun x => a x + b x)
  classical
  set V : Finset (α × α) := (G ×ˢ G).filter (fun p => a p.1 = a p.2) with hVdef
  set φ : α × α → ℤ × ℤ := fun p => (a p.1 + b p.1, a p.2 + b p.2) with hφdef
  set T : Finset ((α × α) × (α × α)) :=
    (V ×ˢ V).filter (fun q => φ q.1 = φ q.2) with hTdef

  have h1 := card_sq_le_image_mul_fiberPairs G a
  have hφimage : (V.image φ).card ≤ B.card ^ 2 := by
    have hsub : V.image φ ⊆ B ×ˢ B := by
      rintro z hz
      obtain ⟨⟨x,y⟩, hxy, rfl⟩ := mem_image.mp hz
      have h := mem_product.mp (mem_filter.mp hxy).1
      exact mem_product.mpr ⟨mem_image_of_mem _ h.1, mem_image_of_mem _ h.2⟩
    simpa [sq] using card_le_card hsub
  have h2 : V.card ^ 2 ≤ B.card ^ 2 * T.card :=
    le_trans (card_sq_le_image_mul_fiberPairs V φ) (Nat.mul_le_mul_right _ hφimage)
  have hT : T.card ≤ (I 2).card * (I 3).card * (I 4).card := by
    set ψ : (α × α) × (α × α) → ℤ × ℤ × ℤ :=
      fun q => (a q.1.1 + 2 * b q.1.1, a q.1.2 + 3 * b q.1.2,
        a q.2.1 + 4 * b q.2.1) with hψdef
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
          b x = b y → x = y := fun x y hx hy h =>
        hinj (by exact hx) (by exact hy) h
      have hy1eq : q.2.2 = q'.2.2 := key _ _ hy1 hy1' (by linarith)

      rw [hy1eq] at hφb ra1
      have hy0eq := hinj hy0 hy0' (by linarith)
      rw [hy0eq] at ra0
      have hx0eq := hinj hx0 hx0' (by linarith)
      have hx1eq := hinj hx1 hx1' (by linarith)
      exact Prod.ext (Prod.ext hx0eq hy0eq) (Prod.ext hx1eq hy1eq)
    have hψsub : ∀ q ∈ T, ψ q ∈ I 2 ×ˢ I 3 ×ˢ I 4 := by
      intro q hq
      simp only [hTdef, mem_filter, mem_product, hVdef] at hq
      exact mem_product.mpr ⟨mem_image_of_mem _ hq.1.1.1.1, mem_product.mpr
        ⟨mem_image_of_mem _ hq.1.1.1.2, mem_image_of_mem _ hq.1.2.1.1⟩⟩
    simpa only [card_product, mul_assoc] using card_le_card_of_injOn ψ hψsub hψinj
  calc G.card ^ 4 = (G.card ^ 2) ^ 2 := by ring
    _ ≤ ((G.image a).card * V.card) ^ 2 := Nat.pow_le_pow_left h1 2
    _ = (G.image a).card ^ 2 * V.card ^ 2 := mul_pow _ _ _
    _ ≤ (G.image a).card ^ 2 * (B.card ^ 2 * ((I 2).card * (I 3).card * (I 4).card)) :=
      Nat.mul_le_mul_left _ (h2.trans (Nat.mul_le_mul_left _ hT))
    _ = _ := (mul_assoc _ _ _).symm

theorem kakeya (S U : Finset ℕ) (p : ℕ → ℕ)
    (h : ∀ d ∈ S, ∀ i : ℕ, i ≤ 4 → p d + i * d ∈ U) :
    S.card ^ 4 ≤ U.card ^ 7 := by
  have bound (i : ℕ) (hi : i ≤ 4) :
      (S.image (fun d => (p d : ℤ) + i * (d : ℤ))).card ≤ U.card := by
    apply le_trans _ (card_image_le (s := U) (f := fun z : ℕ => (z : ℤ)))
    apply card_le_card
    intro x hx
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨_, h d hd i hi, by simp⟩
  have b0 := bound 0 (by decide)
  have b1 := bound 1 (by decide)
  have b2 := bound 2 (by decide)
  have b3 := bound 3 (by decide)
  have b4 := bound 4 (by decide)
  norm_num at b0 b1 b2 b3 b4
  refine (projections S (fun d => p d) (fun d => d) (by intro x _ y _ hxy; exact Int.ofNat_inj.mp hxy)).trans ?_
  calc _ ≤ U.card ^ 2 * U.card ^ 2 * (U.card * U.card * U.card) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left b0 2) (Nat.pow_le_pow_left b1 2))
            (Nat.mul_le_mul (Nat.mul_le_mul b2 b3) b4)
       _ = _ := by ring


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

/-- One-block estimate: `|S|^4 ≤ |Γ_{5M}(S)|^7`. -/
theorem one_block (S : Finset ℕ) (M start : ℕ)
    (hS : ∀ d ∈ S, 2 ≤ d ∧ d ≤ M) :
    S.card ^ 4 ≤ (neighborhood S start (5 * M)).card ^ 7 := by
  classical
  set Γ := neighborhood S start (5 * M) with hΓdef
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
  have hmem : ∀ d ∈ S, ∀ t : ℕ, t ≤ 4 → p d + t * d ∈ Γ := by
    intro d hd t ht
    obtain ⟨h1, h2, h3⟩ := hp d hd
    have hdM := (hS d hd).2
    simp only [hΓdef, neighborhood, window, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, ?_⟩, d, hd, dvd_add h3 (Dvd.intro t (mul_comm d t))⟩
    have : p d + t * d ≤ start + 5 * M := by
      have h4 : t * d ≤ 4 * M := Nat.mul_le_mul ht hdM
      omega
    omega

  exact kakeya S Γ p hmem
/-- Aggregation over `k` disjoint `5M`-blocks plus Hall:
`n^3 ≤ k^7 → Works n (5k)`.  In particular `k = ⌈n^(3/7)⌉` gives the
`f(n) ≤ 5⌈n^(3/7)⌉` shape (rounding corollary not formalized here). -/
theorem works_of_pow_le {n k : ℕ} (h : n ^ 3 ≤ k ^ 7) : Works n (5 * k) := by
  classical
  intro A M hcard hM hbound htwo start
  -- Hall on the subtype of `A`
  set t : {a // a ∈ A} → Finset ℕ :=
    fun a => (window start (5 * k * M)).filter (fun x => a.1 ∣ x) with htdef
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
      have hbi : s.biUnion t = neighborhood S start (5 * k * M) := by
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
        fun j => neighborhood S (start + 5 * j * M) (5 * M) with hΓjdef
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
          · have hle : 5 * (i + 1) * M ≤ 5 * j * M :=
              Nat.mul_le_mul_right M (Nat.mul_le_mul_left 5 hlt)
            have heq : 5 * (i + 1) * M = 5 * i * M + 5 * M := by ring
            omega
          · have hle : 5 * (j + 1) * M ≤ 5 * i * M :=
              Nat.mul_le_mul_right M (Nat.mul_le_mul_left 5 hlt)
            have heq : 5 * (j + 1) * M = 5 * j * M + 5 * M := by ring
            omega
        have hsub : (Finset.range k).biUnion Γj
            ⊆ neighborhood S start (5 * k * M) := by
          intro x hx
          simp only [Finset.mem_biUnion, Finset.mem_range] at hx
          obtain ⟨j, hjk, hxj⟩ := hx
          simp only [hΓjdef, neighborhood, window, Finset.mem_filter,
            Finset.mem_Icc] at hxj ⊢
          obtain ⟨⟨h1, h2⟩, hd⟩ := hxj
          have hle : 5 * (j + 1) * M ≤ 5 * k * M :=
            Nat.mul_le_mul_right M (Nat.mul_le_mul_left 5 hjk)
          have heq : 5 * (j + 1) * M = 5 * j * M + 5 * M := by ring
          exact ⟨⟨by omega, by omega⟩, hd⟩
        calc S.card ≤ ∑ j ∈ Finset.range k, (Γj j).card := hsum_le
          _ = ((Finset.range k).biUnion Γj).card :=
              (Finset.card_biUnion hdisj).symm
          _ ≤ (neighborhood S start (5 * k * M)).card :=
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
    · have hlen : 5 * k * M = 5 * k * M := rfl
      exact hmem.1
    · exact hmem.2

/-- Boundary control: `n = 1, k = 1` satisfies `1^3 ≤ 1^7`. -/
theorem works_one_five : Works 1 5 := by
  have h := works_of_pow_le (n := 1) (k := 1) (by norm_num)
  simpa using h

#print axioms projections
#print axioms kakeya
#print axioms one_block
#print axioms works_of_pow_le
end Five
