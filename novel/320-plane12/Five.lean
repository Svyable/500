import Spread

/-! The two possible point distributions for five flats, and a spread
through the common lines of two pairs of flats. -/
namespace ProofAtlas500.Plane12
open Finset
variable {P : Type} [DecidableEq P]

namespace ArcFamily
variable (D : ArcFamily P)

def freq (i : ℤ) := (D.X.filter fun x => D.r x = i).card

theorem five_spectrum (ht : D.planes.card = 5) :
    D.fours.card ≤ 1 ∧ D.freq 0 = 5 + D.fours.card ∧
    D.freq 1 + 4 * D.fours.card = 15 ∧ D.freq 2 = 10 + 6 * D.fours.card ∧
    D.freq 3 + 4 * D.fours.card = 10 := by
  have small : D.fours.card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    by_contra ne
    obtain ⟨hx,rx⟩ := mem_filter.mp hx
    obtain ⟨hy,ry⟩ := mem_filter.mp hy
    have bound := D.atMostTwo hx hy ne
    have eq : (D.through x).filter (fun A => y ∈ A) = D.through x ∩ D.through y := by
      ext A
      simp [through,and_assoc]
      tauto
    rw [eq] at bound
    have u := card_union_add_card_inter (D.through x) (D.through y)
    have sub : D.through x ∪ D.through y ⊆ D.planes :=
      union_subset (filter_subset _ _) (filter_subset _ _)
    have := card_le_card sub
    unfold r at rx ry
    omega
  have expand (g : ℤ → ℤ) :
      ∑ x ∈ D.X, g (D.r x) =
        g 0 * D.freq 0 + g 1 * D.freq 1 + g 2 * D.freq 2 + g 3 * D.freq 3 +
          g 4 * D.fours.card := by
    have e : ∀ x ∈ D.X, g (D.r x) =
        (if D.r x = 0 then g 0 else 0) + (if D.r x = 1 then g 1 else 0) +
        (if D.r x = 2 then g 2 else 0) + (if D.r x = 3 then g 3 else 0) +
        (if D.r x = 4 then g 4 else 0) := by
      intro x hx
      have lo := (D.range_r hx).1
      have hi := D.four_limit hx
      interval_cases h : D.r x <;> simp
    simp only [sum_congr rfl e,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,
      freq,fours,mul_comm]
  obtain ⟨a,b,c⟩ := D.power_sums 5 (by omega)
  have z := expand (fun _ => 1)
  rw [expand (fun i => i)] at a
  rw [expand (fun i => i^2)] at b
  rw [expand (fun i => i^3)] at c
  norm_num [D.size] at a b c z
  omega

end ArcFamily

namespace Design
variable (K : Design P) {S : Finset (Finset P)}

private theorem trace_sum (h : K.Spread S) {A : Finset P} (sub : A ⊆ K.X) :
    (∑ L ∈ S, (L ∩ A).card) = A.card := by
  calc
    _ = ∑ L ∈ S, ∑ x ∈ A, if x ∈ L then 1 else 0 := by
      simp only [sum_ite_mem _ _ (fun _ => (1 : ℕ)),sum_const,nsmul_eq_mul,
        Nat.cast_id,mul_one,inter_comm]
    _ = ∑ _x ∈ A, 1 := by
      rw [sum_comm]
      refine sum_congr rfl fun x hx => ?_
      obtain ⟨L,⟨hl,xl⟩,uniq⟩ := h.2 x (sub hx)
      rw [sum_eq_single_of_mem L hl,ite_eq_left xl]
      exact fun M hm ne => ite_eq_right fun xm => ne (uniq M ⟨hm,xm⟩)
    _ = _ := by simp

theorem spread_size (h : K.Spread S) : S.card = 10 := by
  have e : ∀ L ∈ S, (L ∩ K.X).card = 4 := by
    intro L hl
    rw [inter_eq_left.mpr (K.inside L (h.1 hl)),K.four L (h.1 hl)]
  have := K.trace_sum h (Subset.refl K.X)
  rw [sum_congr rfl e,sum_const,nsmul_eq_mul,Nat.cast_id,K.size] at this
  omega

theorem spread_flat (h : K.Spread S) {A : Finset P} (ha : K.Flat A) :
    ∃! L, L ∈ S ∧ L ⊆ A := by
  have e : ∀ L ∈ S, (L ∩ A).card = 1 + 3 * (if L ⊆ A then 1 else 0) := by
    intro L hl
    by_cases sub : L ⊆ A
    · simp [sub,K.four L (h.1 hl)]
    · simp [sub,(K.flat_meets ha (h.1 hl)).resolve_right sub]
  have := K.trace_sum h ha.1
  rw [sum_congr rfl e,sum_add_distrib,← mul_sum,sum_boole,sum_const,nsmul_eq_mul,Nat.cast_id,
    K.spread_size h,ha.2.1] at this
  simp only [Nat.cast_id] at this
  have one : (S.filter fun L => L ⊆ A).card = 1 := by omega
  simpa using card_eq_one_iff_existsUnique.mp one

/-- Any two double lines in a spread leave one label. A single line
accounts for it, and the other seven lines belong to no selected flat. -/
theorem seven_free (h : K.Spread S) (T : Finset (Finset P))
    (fl : ∀ A ∈ T, K.Flat A) (ht : T.card = 5)
    {L M : Finset P} (hl : L ∈ S) (hm : M ∈ S) (ne : L ≠ M)
    (l : (T.filter fun A => L ⊆ A).card = 2)
    (m : (T.filter fun A => M ⊆ A).card = 2) :
    ∃ N ∈ S, N ≠ L ∧ N ≠ M ∧
      (T.filter fun A => N ⊆ A) = T \ ((T.filter fun A => L ⊆ A) ∪
        (T.filter fun A => M ⊆ A)) ∧
      ((T.filter fun A => N ⊆ A).card = 1) ∧
      (S \ {L,M,N}).card = 7 ∧
      ∀ U ∈ S \ {L,M,N}, ∀ A ∈ T, ¬ U ⊆ A := by
  let lab (U : Finset P) := T.filter fun A => U ⊆ A
  have same {U V A : Finset P} (hu : U ∈ S) (hv : V ∈ S)
      (au : A ∈ lab U) (av : A ∈ lab V) : U = V := by
    obtain ⟨_,_,uniq⟩ := K.spread_flat h (fl A (mem_filter.mp au).1)
    exact (uniq U ⟨hu,(mem_filter.mp au).2⟩).trans (uniq V ⟨hv,(mem_filter.mp av).2⟩).symm
  have dis : Disjoint (lab L) (lab M) := disjoint_left.mpr fun _ a b => ne (same hl hm a b)
  have sub : lab L ∪ lab M ⊆ T := union_subset (filter_subset _ _) (filter_subset _ _)
  have one : (T \ (lab L ∪ lab M)).card = 1 := by
    rw [card_sdiff_of_subset sub,card_union_of_disjoint dis,ht,l,m]
  obtain ⟨A,ea⟩ := card_eq_one.mp one
  obtain ⟨ha,out⟩ := mem_sdiff.mp (show A ∈ T \ (lab L ∪ lab M) by simp [ea])
  obtain ⟨N,⟨hn,na⟩,_⟩ := K.spread_flat h (fl A ha)
  have an : A ∈ lab N := mem_filter.mpr ⟨ha,na⟩
  have nl : N ≠ L := fun e => out (mem_union_left _ (e ▸ an : A ∈ lab L))
  have nm : N ≠ M := fun e => out (mem_union_right _ (e ▸ an : A ∈ lab M))
  have eq : lab N = T \ (lab L ∪ lab M) := by
    apply Subset.antisymm
    · intro B hb
      exact mem_sdiff.mpr ⟨(mem_filter.mp hb).1,fun h' => (mem_union.mp h').elim
        (fun b => nl (same hn hl hb b)) (fun b => nm (same hn hm hb b))⟩
    · rw [ea]
      exact singleton_subset_iff.mpr an
  refine ⟨N,hn,nl,nm,eq,(congrArg Finset.card eq).trans one,?_,?_⟩
  · have incl : ({L,M,N} : Finset (Finset P)) ⊆ S := by
      intro U hu
      simp only [mem_insert,mem_singleton] at hu
      rcases hu with rfl|rfl|rfl <;> assumption
    rw [card_sdiff_of_subset incl,K.spread_size h]
    simp [ne,nl.symm,nm.symm]
  intro U hu B hb ub
  obtain ⟨us,un⟩ := mem_sdiff.mp hu
  have bu : B ∈ lab U := mem_filter.mpr ⟨hb,ub⟩
  apply un
  simp only [mem_insert,mem_singleton]
  by_cases b : B ∈ lab L ∪ lab M
  · exact (mem_union.mp b).elim (fun a => Or.inl (same us hl bu a))
      (fun a => Or.inr (Or.inl (same us hm bu a)))
  exact Or.inr (Or.inr (same us hn bu (by rw [eq]; exact mem_sdiff.mpr ⟨hb,b⟩)))

def FiveExclusion : Prop :=
  ∀ T : Finset (Finset P), (∀ A, A ∈ T ↔ K.Flat A) → K.BoundedLines T →
    ∀ U ⊆ T, U.card = 5 → ¬ K.PairExtension

theorem four_of_exclusion (H : K.Ambient) (finite_step : K.FiveExclusion)
    (T : Finset (Finset P)) (all : ∀ A, A ∈ T ↔ K.Flat A)
    (cap : K.BoundedLines T) : T.card ≤ 4 := by
  by_contra bad
  obtain ⟨U,sub,five⟩ := exists_subset_card_eq (show 5 ≤ T.card by omega)
  exact finite_step T all cap U sub five (K.ambient_extension H)

#print axioms ArcFamily.five_spectrum
#print axioms spread_size
#print axioms spread_flat
#print axioms seven_free
#print axioms four_of_exclusion
end Design
end ProofAtlas500.Plane12
