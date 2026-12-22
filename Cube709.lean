module
public import Paths709
public import Mathlib.Data.Nat.GCD.Basic

/-! A cube-root matching criterion for arbitrary finite inputs, and its
uniform specialization to separated least common multiples. -/
@[expose] public section
namespace Erdos709
open Finset
variable {A : Finset ℕ} {M k H s : ℕ}

private theorem hall (len : ℕ) (h : ∀ D ⊆ A, D.card ≤ (neighborhood D s len).card) :
    HasDistinctMultiples A s len := by
  classical
  let start := s
  -- Hall on the subtype of `A`
  set t : {a // a ∈ A} → Finset ℕ :=
    fun a => (window start len).filter (fun x => a.1 ∣ x) with htdef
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
      have hbi : s.biUnion t = neighborhood S start len := by
        ext x
        simp only [htdef, neighborhood, Finset.mem_biUnion, Finset.mem_filter,
          hSdef, Finset.mem_image]
        constructor
        · rintro ⟨⟨d, hdA⟩, hds, hxw, hdx⟩
          exact ⟨hxw, d, ⟨⟨d, hdA⟩, hds, rfl⟩, hdx⟩
        · rintro ⟨hxw, d, ⟨⟨d', hdA⟩, hds, rfl⟩, hdx⟩
          exact ⟨⟨d', hdA⟩, hds, hxw, hdx⟩
      rw [hbi, ← hScard]
      exact h S hSA)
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
    · exact hmem.1
    · exact hmem.2

/-- A sufficient inequality only on potential Hall obstructions. Both the
shift subset and its load bound may depend on the obstruction. -/
theorem matching_of_energy (hd : ∀ d ∈ A, 0 < d ∧ d ≤ M) (hk : 0 < k)
    (estimate : ∀ D ⊆ A, let U := neighborhood D s (3*k*M)
      U.card < D.card → ∃ (P : Finset (ℕ × ℕ)) (B : ℕ),
        P.Nonempty ∧ P ⊆ D ×ˢ Icc 1 k ∧ (∀ z, loadAt P z ≤ B) ∧
        D.card * B * energy D U ≤ P.card^2*k) :
    HasDistinctMultiples A s (3*k*M) := by
  apply hall
  intro D sub
  by_contra! bad
  obtain ⟨P,B,hp,hsub,cap,le⟩ := estimate D sub bad
  let U := neighborhood D s (3*k*M)
  have up : P.card^2*k ≤ U.card * B * energy D U :=
    shift_energy (fun d h => hd d (sub h)) hk hsub cap s
  rw [mul_assoc] at le up
  have pos : 0 < B * energy D U := Nat.pos_of_mul_pos_left
    ((Nat.mul_pos (pow_pos (card_pos.mpr hp) 2) hk).trans_le up)
  exact (Nat.not_le_of_lt bad) (Nat.le_of_mul_le_mul_right (le.trans up) pos)

/-- Cap divisors of a nonzero displacement by H. The bound is independent
of the maximum except for the range of the displacement test. -/
theorem matching_of_cap (hd : ∀ d ∈ A, 0 < d ∧ d ≤ M) (hk : 0 < k) (hh : 0 < H)
    (cap : ∀ z, 0 < z → z ≤ 6*k*M → (A.filter fun d => d ∣ z).card ≤ H)
    (size : H * (1+H) * A.card ≤ k^3) (s : ℕ) :
    HasDistinctMultiples A s (3*k*M) := by
  apply hall
  intro D sub
  have lim : 6*k*M = 2*(3*k*M) := by ring
  refine expansion (P := D ×ˢ Icc 1 k) (H := H) hh (fun d h => hd d (sub h)) hk
    (by exact fun _ h => h) ?_ s ?_ ?_
  · intro z
    let F := (D ×ˢ Icc 1 k).filter fun p => stepSize p = z
    by_cases ne : F.Nonempty
    · obtain ⟨p,hp⟩ := ne
      obtain ⟨h,e⟩ := mem_filter.mp hp
      obtain ⟨a,b⟩ := mem_product.mp h
      have v := hd _ (sub a)
      have w := mem_Icc.mp b
      have pos : 0 < z := e ▸ Nat.mul_pos v.1 w.1
      have bound : z ≤ 6*k*M := by
        rw [← e, stepSize,mul_comm p.1]
        exact (Nat.mul_le_mul w.2 v.2).trans (Nat.mul_le_mul_right _ (by omega))
      refine (card_le_card_of_injOn (s := F) Prod.fst ?_ ?_).trans (cap z pos bound)
      · intro q hq
        obtain ⟨a',e'⟩ := mem_filter.mp hq
        exact mem_filter.mpr ⟨sub (mem_product.mp a').1,⟨q.2,e'.symm⟩⟩
      · intro u hu v hv eq
        have eq' := (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
        unfold stepSize at eq'
        rw [← eq] at eq'
        exact Prod.ext eq (Nat.eq_of_mul_eq_mul_left
          (hd _ (sub (mem_product.mp (mem_filter.mp hu).1).1)).1 eq')
    · change F.card ≤ H
      rw [not_nonempty_iff_eq_empty.mp ne,card_empty]
      exact Nat.zero_le _
  · have aux (x y : ℕ) (hx : x ∈ window s (3*k*M)) (hy : y ∈ window s (3*k*M))
        (lt : x < y) : (D.filter fun d => 2*x ≡ 2*y [MOD d]).card ≤ H := by
      simp only [window,mem_Icc] at hx hy
      refine (card_le_card ?_).trans (cap (2*y-2*x) (by omega) (by omega))
      intro d h
      exact mem_filter.mpr ⟨sub (mem_filter.mp h).1,
        (Nat.modEq_iff_dvd' (by omega : 2*x ≤ 2*y)).mp (mem_filter.mp h).2⟩
    intro x hx y hy ne
    rcases lt_or_gt_of_ne ne with lt | lt
    · exact aux x y (mem_filter.mp hx).1 (mem_filter.mp hy).1 lt
    · refine (card_le_card ?_).trans (aux y x (mem_filter.mp hy).1 (mem_filter.mp hx).1 lt)
      intro d h
      exact mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.symm⟩
  · rw [card_product,Nat.card_Icc,Nat.add_sub_cancel]
    calc
      _ = D.card^2 * (H*(1+H)*D.card) := by ring
      _ ≤ D.card^2 * k^3 := Nat.mul_le_mul_left _
        ((Nat.mul_le_mul_left _ (card_le_card sub)).trans size)
      _ = _ := by ring

theorem separated (hd : ∀ d ∈ A, 0 < d ∧ d ≤ M) (hk : 0 < k)
    (sep : ∀ d ∈ A, ∀ e ∈ A, d ≠ e → 6*k*M < Nat.lcm d e)
    (size : 2*A.card ≤ k^3) (s : ℕ) :
    HasDistinctMultiples A s (3*k*M) := by
  apply matching_of_cap (H := 1) hd hk (by decide) _ size
  intro z pos le
  apply card_le_one.mpr
  intro d hd' e he
  by_contra ne
  exact (Nat.not_le_of_lt (sep d (mem_filter.mp hd').1 e (mem_filter.mp he).1 ne))
    ((Nat.le_of_dvd pos (Nat.lcm_dvd (mem_filter.mp hd').2 (mem_filter.mp he).2)).trans le)

#print axioms shift_energy
#print axioms matching_of_energy
#print axioms matching_of_cap
#print axioms separated
end Erdos709
