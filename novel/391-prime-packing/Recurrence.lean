import Rate
import Cubes

/-! Amplification of a fixed miss rate to recurrent patterns of translates. -/
namespace PrimePatterns.Selection
open Finset
open scoped Classical

def Good (P : ℕ → Prop) (a b : ℕ) (H : Finset ℕ) (z : ℕ) : Prop :=
  b * toll H (fun t => ¬ P (z+t)) ≤ a * H.card

/-- A finite palette of patterns. Some single pattern must recur cofinally. -/
theorem grid_recur (T : Finset ℕ) (R : Finset ℕ → ℕ → Prop)
    (h : ∀ N : ℕ, ∃ z ≥ N, ∃ S ⊆ T, R S z) :
    ∃ S ⊆ T, ∀ N : ℕ, ∃ z ≥ N, R S z := by
  by_contra! hn
  have aux : ∀ S, ∃ N : ℕ, S ⊆ T → ∀ z ≥ N, ¬ R S z := by
    intro S
    by_cases hs : S ⊆ T
    · obtain ⟨N,hN⟩ := hn S hs
      exact ⟨N,fun _ => hN⟩
    · exact ⟨0,fun h' => (hs h').elim⟩
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice aux
  obtain ⟨z,hz,S,hs,hr⟩ := h (T.powerset.sup f)
  exact hf S hs z ((le_sup (f := f) (mem_powerset.mpr hs)).trans hz) hr

theorem grid_dense {T : Finset ℕ} (ht : 0 < T.card)
    (f : ℕ → ℕ) (c : ℕ) (h : (∑ i ∈ T, f i) ≤ T.card*c) :
    T.card < (c+2) * (T.filter (fun i => f i ≤ c)).card := by
  let U := T.filter (fun i => f i ≤ c)
  have low (i : ℕ) (hi : i ∈ T \ U) : c+1 ≤ f i := by
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hi
    exact Nat.lt_of_not_ge (fun hh => hn (mem_filter.mpr ⟨hm,hh⟩))
  have s := (sum_le_sum low).trans ((sum_le_sum_of_subset_of_nonneg
    (f := f) (show T \ U ⊆ T from sdiff_subset) (fun i _ _ => Nat.zero_le _)).trans h)
  have sub : U ⊆ T := filter_subset _ _
  rw [sum_const,Nat.nsmul_eq_mul,card_sdiff_of_subset sub,Nat.sub_mul,Nat.mul_succ,
      Nat.mul_succ] at s
  have heu : T.card ≤ U.card*c + U.card := by omega
  have hp : 0 < U.card := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0, Nat.zero_mul] at heu
    omega
  change T.card < (c+2)*U.card
  rw [Nat.mul_comm (c+2), Nat.mul_add U.card, Nat.mul_two]
  omega

/-- For any finite set of indices, the same positive fraction of them
succeed at arbitrarily large translates. Any sufficiently divisible stride works. -/
theorem TailRate.stencil {P : ℕ → Prop} {a b : ℕ} (tail : TailRate P a b)
    {H : Finset ℕ} (ha : Admissible H) (pos : ∀ t ∈ H, 1 ≤ t)
    {T : Finset ℕ} (ht : 0 < T.card)
    {q : ℕ} (hq : H.sup id ≤ q) (hd : (T.card*H.card).factorial ∣ q) :
    ∃ S ⊆ T, T.card < (a*H.card+2)*S.card ∧
      ∀ N : ℕ, ∃ z ≥ N, ∀ i ∈ S, Good P a b H (z+i*q) := by
  let A := packed 0 q T H
  have hi : ∀ t ∈ H, 1 ≤ t ∧ t ≤ q :=
    fun t h => ⟨pos t h,(le_sup (f := id) h).trans hq⟩
  have hc : A.card = T.card*H.card := packed_size 0 T hi
  have had : Admissible A := by
    intro p hp
    by_cases hle : p ≤ T.card*H.card
    · have dvd := dvd_trans (Nat.dvd_factorial hp.pos hle) hd
      obtain ⟨r,hr,hr'⟩ := ha p hp
      refine ⟨r,hr,?_⟩
      intro u hu
      obtain ⟨⟨i,t⟩,hit,rfl⟩ := mem_image.mp hu
      have hdiv : p ∣ i*q := dvd_mul_of_dvd_right dvd i
      change (0+i*q+t)%p ≠ r
      rw [Nat.zero_add, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdiv, Nat.zero_add, Nat.mod_mod]
      exact hr' t (mem_product.mp hit).2
    · exact large_prime (by omega)
  let R := fun (S : Finset ℕ) (z : ℕ) =>
    T.card < (a*H.card+2)*S.card ∧ ∀ i ∈ S, Good P a b H (z+i*q)
  have ex (N : ℕ) : ∃ z ≥ N, ∃ S ⊆ T, R S z := by
    obtain ⟨z,hz,hcost⟩ := tail A had N
    let bad := fun t => ¬ P (z+t)
    let f := fun i => b * toll H (fun t => bad (startAt 0 q i+t))
    have sum : (∑ i ∈ T, f i) ≤ T.card*(a*H.card) := by
      rw [hc, Nat.mul_left_comm a] at hcost
      unfold f
      rw [← Finset.mul_sum]
      exact (Nat.mul_le_mul_left _ (packed_toll hi 0 T (show packed 0 q T H ⊆ A from Subset.rfl) bad)).trans hcost
    refine ⟨z,hz,T.filter (fun i => f i ≤ a*H.card),filter_subset _ _,grid_dense ht f _ sum,?_⟩
    intro i hi'
    simpa only [Good, f, bad, startAt, Nat.zero_add, Nat.add_assoc] using (mem_filter.mp hi').2
  obtain ⟨S,hs,hS⟩ := grid_recur T R ex
  obtain ⟨z,_,hsize,_⟩ := hS 0
  refine ⟨S,hs,hsize,?_⟩
  intro N
  obtain ⟨x,hx,_,hh⟩ := hS N
  exact ⟨x,hx,hh⟩

/-- Fix the stride and the cube before taking arbitrarily large lower bounds. -/
theorem TailRate.cubes {P : ℕ → Prop} {a b : ℕ} (tail : TailRate P a b)
    {H : Finset ℕ} (ha : Admissible H) (pos : ∀ t ∈ H, 1 ≤ t) (d L : ℕ) :
    ∃ q ≥ L, ∃ S, Cube d S ∧ S.card = 2^d ∧
      ∀ N : ℕ, ∃ z ≥ N, ∀ i ∈ S, Good P a b H (z+i*q) := by
  obtain ⟨T,ht,_,grid⟩ := cube_grid d (a*H.card+2) (by omega)
  let q := (L + H.sup id) * (T.card*H.card).factorial
  have hq : L + H.sup id ≤ q := Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
  obtain ⟨U,hu,hd,hr⟩ := tail.stencil ha pos ht (show H.sup id ≤ q by omega)
    (dvd_mul_left _ _)
  have he : toll T (fun i => i ∈ U) = U.card := by
    unfold toll
    exact congrArg Finset.card (Finset.ext fun i => by
      simp only [mem_filter]
      exact ⟨fun h => h.2,fun h => ⟨hu h,h⟩⟩)
  obtain ⟨S,_,hc,hsub⟩ := grid (fun i => i ∈ U) (by rwa [he])
  refine ⟨q,by omega,S,hc,hc.size,?_⟩
  intro N
  obtain ⟨z,hz,h⟩ := hr N
  exact ⟨z,hz,fun i hi => h i (hsub i hi)⟩

end PrimePatterns.Selection
