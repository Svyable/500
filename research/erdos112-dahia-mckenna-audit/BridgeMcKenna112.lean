/-
Independent attributed adapter, not an original proof of the donor results.
Adam McKenna: mysticflounder/erdos-112 at 31dce0cbba797ee93a64d229b9573e3f4f7233cd (MIT code).
Gabriel Dahia: gdahia/MulticolourRamsey at 4b27456a58120aa45fb6597857b763de37601462 (Apache-2.0).
The geometric lemma is due to Balister, Bollobás, Campos, Griffiths, Hurley,
Morris, Sahasrabudhe and Tiba, arXiv:2410.17197v2, Lemma 3.1.
-/
import Erdos112.Main
import MulticolourRamsey.GeometricLemma
import BridgeCommon112

/-!
# Discharging McKenna's explicit geometric-lemma hypothesis

The body is a source-only adapter to the external named theorem.
Erdős #112 asks for the exact function and remains open.
-/

open Finset Filter

namespace Ramsey112Bridge

private theorem C_eq (r : ℕ) (hr : 1 ≤ r) :
    MulticolourRamsey.C r = 4 * (r : ℝ) ^ (3 / 2 : ℝ) := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  unfold MulticolourRamsey.C
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hr',
    Real.rpow_one, ← Real.sqrt_eq_rpow]
  ring

private theorem dot_eq_inner {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    dotProduct (fun t => x t) (fun t => y t) = inner ℝ x y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro t _
  change x t * y t = y t * star (x t)
  simp [mul_comm]

/-- Dahia's actual named result supplies the whole hypothesis in McKenna's
native statement, with r = 1 and d = 0 also permitted. -/
theorem geometric : Erdos112.GeometricLemma := by
  classical
  intro r hr d X inst w hw hw1 σ
  let : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  let coord (i : Fin r) (x : X) (t : Fin d) : ℝ := σ i x t
  obtain ⟨lam, i, hlam, hprob⟩ :=
    MulticolourRamsey.exists_beta_mul_exp_le_sum_dotProduct_ge
      (Finset.univ : Finset X) w (fun x _ => hw x) hw1 coord
  refine ⟨lam, hlam, i, ?_⟩
  simpa only [Fintype.card_fin, MulticolourRamsey.beta, C_eq r hr,
    Finset.univ_product_univ, coord, dot_eq_inner] using hprob

/-- The two definitions of independent set agree, even with loops present. -/
theorem indep_iff {V : Type*} (G : Digraph V) (S : Finset V) :
    (S : Set V).Pairwise (fun u v => ¬ G.Adj u v) ↔
      G.toSimpleGraphInclusive.IsIndepSet (S : Set V) := by
  rw [SimpleGraph.isIndepSet_iff]
  constructor
  · intro h u hu v hv hne
    rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
    rintro ⟨_, hadj | hadj⟩
    · exact h hu hv hne hadj
    · exact h hv hu hne.symm hadj
  · intro h u hu v hv hne hadj
    have hh := h hu hv hne
    rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at hh
    exact hh ⟨hne, Or.inl hadj⟩

/-- Injective ordered embeddings and distinct pairwise-ordered lists agree. -/
theorem tournament_iff {V : Type*} (G : Digraph V) (m : ℕ) :
    Erdos112.HasTransitiveTournament G m ↔
      ∃ l : List V, l.length = m ∧ l.Nodup ∧ l.Pairwise G.Adj := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨List.ofFn f, by simp, ?_, ?_⟩
    · change (List.ofFn f).Pairwise (fun a b => a ≠ b)
      apply List.pairwise_ofFn.mpr
      intro i j hij he
      exact (ne_of_lt hij) (f.injective he)
    · apply List.pairwise_ofFn.mpr
      intro i j hij
      exact hf i j hij
  · rintro ⟨l, hl, hn, hp⟩
    subst m
    exact ⟨⟨l.get, hn.injective_get⟩, fun i j hij =>
      (List.pairwise_iff_get.mp hp) i j hij⟩

/-- Removing loops does not change the quantifier over finite graphs.
Bidirectional edges are never removed. -/
theorem arrows_iff (N n m : ℕ) :
    Erdos112.Arrows N n m ↔ property n m N := by
  constructor
  · intro h G
    let H : Digraph (Fin N) := ⟨fun u v => u ≠ v ∧ G.Adj u v⟩
    have hloops (u : Fin N) : ¬ H.Adj u u := by simp [H]
    rcases h H hloops with ⟨S, hc, hs⟩ | ⟨f, hf⟩
    · refine Or.inl ⟨S, hc, (indep_iff G S).mp ?_⟩
      intro u hu v hv hne hadj
      exact hs hu hv hne ⟨hne, hadj⟩
    · apply Or.inr
      exact (tournament_iff G m).mp ⟨f, fun i j hij => (hf i j hij).2⟩
  · intro h G _
    rcases h G with ⟨S, hc, hs⟩ | ht
    · exact Or.inl ⟨S, hc, (indep_iff G S).mpr hs⟩
    · exact Or.inr ((tournament_iff G m).mpr ht)

/-- McKenna's k is exactly the common FC-style Ramsey number. -/
theorem ramsey_eq (n m : ℕ) : ramsey n m = Erdos112.k n m := by
  unfold ramsey Erdos112.k
  congr 1
  ext N
  exact (arrows_iff N n m).symm

/-- Near-diagonal upper bound with no geometric-lemma hypothesis. -/
theorem near_diagonal (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 2) :
    ∃ s₀ : ℕ, ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → s₀ ≤ a + b →
      θ * (a + b) ≤ min (a : ℝ) b → ramsey (a + 1) (b + 1) ≤
        ⌈Real.exp (-(θ ^ 16 / 2 ^ 110) * (a + b)) *
          (2 ^ b * ((a + b).choose a : ℝ))⌉₊ := by
  simpa only [ramsey_eq] using Erdos112.theorem_1 geometric θ hθ0 hθ1

/-- Diagonal upper-bound improvement, not an exact value of k(n,m). -/
theorem diagonal :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, (ramsey n n : ℝ) ≤ (8 - c) ^ n := by
  simpa only [ramsey_eq] using Erdos112.erdos_112 geometric

end Ramsey112Bridge
