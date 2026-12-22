module
public import FormalConjectures.ErdosProblems.«104»
@[expose] public section

open Finset EuclideanGeometry Filter
open scoped Classical

namespace Erdos104

def rich (P : Finset ℝ²) : Set (Sphere ℝ²) :=
  {s | s.radius = 1 ∧ 3 ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard}

noncomputable def closePairs (P : Finset ℝ²) :=
  P.offDiag.filter fun q ↦ dist q.1 q.2 ≤ 2

theorem packing (P : Finset ℝ²) (S : Finset (Sphere ℝ²)) (hS : ↑S ⊆ rich P) :
    3 * S.card ≤ (closePairs P).card := by
  let R := fun (s : Sphere ℝ²) (q : ℝ² × ℝ²) ↦ q.1 ∈ s ∧ q.2 ∈ s
  have h : S.card * 6 ≤ (closePairs P).card * 2 := by
    apply card_mul_le_card_mul R
    · intro s hs
      obtain ⟨hr, hn⟩ := hS hs
      let A := P.filter (· ∈ s)
      have hA : 3 ≤ A.card := by
        rw [← Set.ncard_coe_finset, show (A : Set ℝ²) = {p ∈ (P : Set ℝ²) | p ∈ s} by
          ext x; simp [A]]
        exact hn
      have sub : A.offDiag ⊆ (closePairs P).bipartiteAbove R s := by
        intro q hq
        obtain ⟨hx, hy, hne⟩ := mem_offDiag.mp hq
        obtain ⟨px, sx⟩ := mem_filter.mp hx
        obtain ⟨py, sy⟩ := mem_filter.mp hy
        refine (mem_bipartiteAbove R).mpr ⟨mem_filter.mpr ⟨mem_offDiag.mpr ⟨px, py, hne⟩, ?_⟩, sx, sy⟩
        calc
          _ ≤ dist q.1 s.center + dist s.center q.2 := dist_triangle _ _ _
          _ = 2 := by rw [mem_sphere.mp sx, mem_sphere'.mp sy, hr]; norm_num
      refine le_trans ?_ (card_le_card sub)
      rw [offDiag_card]
      have := Nat.mul_le_mul hA (show 2 ≤ A.card - 1 by omega)
      rw [Nat.mul_sub, Nat.mul_one] at this
      exact this
    · intro q hq
      have ne := (mem_offDiag.mp (mem_filter.mp hq).1).2.2
      by_contra! h
      obtain ⟨a, ha, b, hb, c, hc, ab, ac, bc⟩ := two_lt_card.mp h
      have H (s : Sphere ℝ²) (hs : s ∈ S.bipartiteBelow R q) :
          dist s.center q.1 = 1 ∧ dist s.center q.2 = 1 := by
        obtain ⟨hs, hx, hy⟩ := (mem_bipartiteBelow R).mp hs
        exact ⟨(mem_sphere'.mp hx).trans (hS hs).1, (mem_sphere'.mp hy).trans (hS hs).1⟩
      have N (s t : Sphere ℝ²) (hs : s ∈ S.bipartiteBelow R q)
          (ht : t ∈ S.bipartiteBelow R q) (hne : s ≠ t) : s.center ≠ t.center :=
        (Sphere.center_ne_iff_ne_of_mem ((mem_bipartiteBelow R).mp hs).2.1
          ((mem_bipartiteBelow R).mp ht).2.1).mpr hne
      exact (eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) ne (N a b ha hb ab)
        (H a ha).1 (H b hb).1 (H c hc).1 (H a ha).2 (H b hb).2 (H c hc).2).elim
          (N a c ha hc ac).symm (N b c hb hc bc).symm
  omega

theorem rich_finite (P : Finset ℝ²) : (rich P).Finite := by
  by_contra h
  obtain ⟨T, sub, fin, eq⟩ := Set.Infinite.exists_subset_ncard_eq h ((closePairs P).card + 1)
  have b := packing P fin.toFinset (by simpa using sub)
  rw [← Set.ncard_eq_toFinset_card T fin, eq] at b
  omega

theorem close_bound (P : Finset ℝ²) : 3 * unitCircleCount P ≤ (closePairs P).card := by
  change 3 * (rich P).ncard ≤ _
  rw [Set.ncard_eq_toFinset_card _ (rich_finite P)]
  exact packing P _ (by simp)

theorem finite_bound (P : Finset ℝ²) :
    3 * unitCircleCount P ≤ P.card * (P.card - 1) := by
  have h := (close_bound P).trans (card_le_card (filter_subset _ P.offDiag))
  rw [offDiag_card] at h
  rwa [Nat.mul_sub, Nat.mul_one]

noncomputable def gpMax (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ P : Finset ℝ², P.card = n ∧ InGeneralPosition (P : Set ℝ²) ∧
    unitCircleCount P = k}

theorem gp_le (n : ℕ) : gpMax n ≤ maxUnitCircleCount n := by
  have hb : BddAbove (possibleUnitCircleCounts n) := by
    refine ⟨n * (n - 1), ?_⟩
    rintro _ ⟨P, rfl, rfl⟩
    have := finite_bound P
    omega
  apply csSup_le'
  rintro _ ⟨P, hP, _, rfl⟩
  exact le_csSup hb ⟨P, hP, rfl⟩

theorem gp_bound (n : ℕ) : 3 * gpMax n ≤ n * (n - 1) := by
  suffices gpMax n ≤ n * (n - 1) / 3 by omega
  apply csSup_le'
  rintro _ ⟨P, rfl, _, rfl⟩
  have := finite_bound P
  omega

end Erdos104
#print axioms Erdos104.gp_bound
#print axioms Erdos104.gp_le

open Finset EuclideanGeometry
open scoped Classical

namespace Erdos104

private noncomputable def p : Fin 4 → ℝ² :=
  ![!₂[1, 0], !₂[0, 1], !₂[-3/5, -4/5], !₂[2/5, 1/5]]

private noncomputable def c : Fin 4 → Sphere ℝ² :=
  fun i ↦ ⟨(![!₂[-3/5, 1/5], !₂[2/5, -4/5], !₂[1, 1], !₂[0, 0]] : Fin 4 → ℝ²) i, 1⟩

private lemma hits (i j : Fin 4) : p i ∈ c j ↔ i ≠ j := by
  rw [mem_sphere, show (c j).radius = 1 from rfl, ← sq_eq_sq₀ dist_nonneg zero_le_one,
    EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> norm_num [p, c, Real.dist_eq, sq_abs]

private lemma pinj : Function.Injective p := by
  intro i j h
  by_contra ne
  have m := (hits i j).mpr ne
  rw [h, hits] at m
  exact m rfl

private lemma cinj : Function.Injective c := by
  intro i j h
  by_contra ne
  have m := (hits i j).mpr ne
  rw [← h, hits] at m
  exact m rfl

private lemma gp : InGeneralPosition (Set.range p) := by
  constructor
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ ij jk ik
    obtain ⟨l, il, jl, kl⟩ : ∃ l : Fin 4, i ≠ l ∧ j ≠ l ∧ k ≠ l :=
      (by decide : ∀ a b d : Fin 4, ∃ l : Fin 4, a ≠ l ∧ b ≠ l ∧ d ≠ l) i j k
    let f : Fin 3 → ℝ² := ![p i, p j, p k]
    have sub : Set.range f ⊆ (c l : Set ℝ²) := by
      rintro _ ⟨a, rfl⟩
      fin_cases a
      · exact (hits i l).mpr il
      · exact (hits j l).mpr jl
      · exact (hits k l).mpr kl
    have inj : Function.Injective f := by
      intro a b
      fin_cases a <;> fin_cases b <;> simp [f, ij, jk, ik, Ne.symm ij, Ne.symm jk, Ne.symm ik]
    have H := affineIndependent_iff_not_collinear.mp ((c l).cospherical.affineIndependent sub inj)
    have e : Set.range f = {p i, p j, p k} := by
      ext x
      simp [f, Matrix.range_cons, or_comm, or_left_comm]
    rwa [e] at H
  · intro T sub hT h
    have eq := Set.eq_of_subset_of_ncard_le sub (by rw [Set.ncard_range_of_injective pinj, hT]; simp)
    subst T
    obtain ⟨s, hs⟩ := cospherical_iff_exists_sphere.mp h
    have hs' (i : Fin 4) : p i ∈ s := hs (Set.mem_range_self i)
    have ne : s ≠ c 3 := by
      intro he
      exact (hits 3 3).mp (he ▸ hs' 3) rfl
    have H := eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two (by simp) ne
      (pinj.ne (by decide : (0 : Fin 4) ≠ 1)) (hs' 0) (hs' 1) (hs' 2)
      ((hits 0 3).mpr (by decide)) ((hits 1 3).mpr (by decide)) ((hits 2 3).mpr (by decide))
    exact H.elim (pinj.ne (by decide)) (pinj.ne (by decide))

theorem four : IsGreatest {k : ℕ | ∃ P : Finset ℝ², P.card = 4 ∧
    InGeneralPosition (P : Set ℝ²) ∧ unitCircleCount P = k} 4 := by
  let P := univ.image p
  have cardP : P.card = 4 := by simp [P, card_image_of_injective _ pinj]
  have coeP : (P : Set ℝ²) = Set.range p := by simp [P]
  have sub : Set.range c ⊆ rich P := by
    rintro _ ⟨i, rfl⟩
    refine ⟨rfl, ?_⟩
    let A := univ.erase i
    have card : (A.image p).card = 3 := by simp [A, card_image_of_injective _ pinj]
    rw [← card, ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard ?_ (P.finite_toSet.subset (Set.sep_subset _ _))
    intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    exact ⟨mem_image.mpr ⟨j, mem_univ _, rfl⟩, (hits j i).mpr (mem_erase.mp hj).1⟩
  have lo : 4 ≤ unitCircleCount P := by
    have h := Set.ncard_le_ncard sub (rich_finite P)
    rw [Set.ncard_range_of_injective cinj] at h
    simpa [Nat.card_eq_fintype_card, unitCircleCount, rich] using h
  constructor
  · refine ⟨P, cardP, coeP.symm ▸ gp, ?_⟩
    have b := finite_bound P
    rw [cardP] at b
    omega
  · rintro _ ⟨Q, hQ, _, rfl⟩
    have b := finite_bound Q
    rw [hQ] at b
    omega

end Erdos104
#print axioms Erdos104.four
