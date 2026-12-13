module

public import Solution
public import Mathlib.Combinatorics.Matroid.Sum
public import Mathlib.Algebra.Group.Fin.Basic

/-!
# Many resolutions of a direct sum of rank-three matroids

The only local input is the two-partition theorem. Each summand can choose
either partition and a relative shift of its three columns. The summands
can also be permuted before routing the row groups cyclically.
-/
@[expose] public section

namespace RotaSum

open Function RotaBasisConjecture

variable {m : ℕ} [NeZero m]

/-- Normalize at summand zero to remove global relabellings of the blocks. -/
@[ext] structure Plan (m : ℕ) [NeZero m] where
  order : Equiv.Perm (Fin m)
  side : Fin m → Bool
  shift : Fin m → Fin 3
  fix_order : order 0 = 0
  fix_shift : shift 0 = 0

private theorem cover {α : Type*} {M : Matroid α} (hr : M.eRank = 3)
    {R : Fin 3 → Set α} (d : Pairwise (Disjoint on R))
    {U : Set α} (base : M.IsBase U) (hit : ∀ k, (U ∩ R k).ncard = 1)
    {y : α} (hy : y ∈ U) : ∃ k, y ∈ R k := by
  choose f h using fun k => Set.ncard_eq_one.mp (hit k)
  have mem (k : Fin 3) : f k ∈ U ∩ R k := by rw [h]; rfl
  have inj : Injective f := by
    intro i j eq
    by_contra ne
    exact Set.disjoint_left.mp (d ne) (mem i).2 (eq.symm ▸ (mem j).2)
  have card := base.encard_eq_eRank.trans hr
  have eq : Set.range f = U := by
    apply (Set.finite_of_encard_eq_coe (k := 3) (by simpa using card)).eq_of_subset_of_encard_le'
    · rintro _ ⟨k,rfl⟩
      exact (mem k).1
    · rw [card, inj.encard_range]
      simp
  rw [← eq] at hy
  obtain ⟨k,rfl⟩ := hy
  exact ⟨k,(mem k).2⟩

/-- A choice of two resolutions on each group of three local rows. -/
private theorem localPair {α : Type*} (M : Matroid α) (hr : M.eRank = 3)
    (R : Fin 3 → Set α) (bases : ∀ j, M.IsBase (R j)) (d : Pairwise (Disjoint on R)) :
    ∃ T : Bool → Fin 3 → Set α,
      (∀ b, (∀ j, M.IsBase (T b j)) ∧ Pairwise (Disjoint on T b) ∧
        ∀ j k, (T b j ∩ R k).ncard = 1) ∧
      (∀ b c j k, T b j = T c k → b = c) := by
  obtain ⟨C,D,hC,hD,ne⟩ :=
    rota_basis_conjecture.variants.rank_three_two_partitions M hr R bases d
  refine ⟨fun b => if b then D else C, ?_, ?_⟩
  · rintro (_|_)
    · exact hC
    · exact hD
  · rintro (_|_) (_|_) j k eq
    · rfl
    · exact (ne j k eq).elim
    · exact (ne k j eq.symm).elim
    · rfl

/-- Each plan produces a resolution. Two different plans cannot share even
one basis. This includes the case of a single summand. -/
theorem direct_sum {α : Fin m → Type*} (M : ∀ i, Matroid (α i))
    (hr : ∀ i, (M i).eRank = 3)
    (B : Fin m × Fin 3 → Set (Σ i, α i)) (hB : ∀ p, (Matroid.sigma M).IsBase (B p))
    (d : Pairwise (Disjoint on B)) :
    ∃ C : Plan m → Fin m × Fin 3 → Set (Σ i, α i),
      (∀ w, (∀ p, (Matroid.sigma M).IsBase (C w p)) ∧ Pairwise (Disjoint on C w) ∧
        ∀ p q, (C w p ∩ B q).ncard = 1) ∧
      ∀ w v, w ≠ v → ∀ p q, C w p ≠ C v q := by
  let R (i t : Fin m) (k : Fin 3) := Sigma.mk i ⁻¹' B (t,k)
  have row (i t : Fin m) (k : Fin 3) : (M i).IsBase (R i t k) :=
    (Matroid.sigma_isBase_iff.mp (hB (t,k))) i
  have unique {i t s : Fin m} {k l : Fin 3} {y : α i}
      (u : y ∈ R i t k) (v : y ∈ R i s l) : (t,k) = (s,l) := by
    by_contra ne
    exact Set.disjoint_left.mp (d ne) (show Sigma.mk i y ∈ B (t,k) from u) v
  have dis (i t : Fin m) : Pairwise (Disjoint on R i t) := by
    intro k l ne
    exact Set.disjoint_left.mpr fun _ u v => ne (congrArg Prod.snd (unique u v))
  choose T good sep using fun i t => localPair (M i) (hr i) (R i t) (row i t) (dis i t)
  have group {i t : Fin m} {b : Bool} {j : Fin 3} {y : α i}
      (hy : y ∈ T i t b j) : ∃ k, y ∈ R i t k :=
    cover (hr i) (dis i t) ((good i t b).1 j) ((good i t b).2.2 j) hy
  have identify {i t s : Fin m} {b c : Bool} {j k : Fin 3}
      (eq : T i t b j = T i s c k) : t = s ∧ b = c ∧ j = k := by
    obtain ⟨x,hx⟩ := Set.ncard_eq_one.mp ((good i t b).2.2 j 0)
    have mem : x ∈ T i t b j ∩ R i t 0 := by rw [hx]; rfl
    have mem' : x ∈ T i s c k := eq ▸ mem.1
    obtain ⟨l,hl⟩ := group mem'
    have ts := congrArg Prod.fst (unique mem.2 hl)
    change t = s at ts
    subst s
    have bc := sep i t b c j k eq
    subst c
    refine ⟨rfl,rfl,?_⟩
    by_contra ne
    exact Set.disjoint_left.mp ((good i t b).2.1 ne) mem.1 mem'
  let U (w : Plan m) (p : Fin m × Fin 3) (i : Fin m) :=
    T i (p.1 + w.order i) (w.side i) (p.2 + w.shift i)
  let C (w : Plan m) (p : Fin m × Fin 3) : Set (Σ i, α i) := {z | z.2 ∈ U w p z.1}
  refine ⟨C, ?_, ?_⟩
  · intro w
    refine ⟨fun p => Matroid.sigma_isBase_iff.mpr (fun i =>
      (good i (p.1 + w.order i) (w.side i)).1 (p.2 + w.shift i)), ?_, ?_⟩
    · rintro ⟨r,j⟩ ⟨s,k⟩ ne
      apply Set.disjoint_left.mpr
      rintro ⟨i,y⟩ hy hz
      change y ∈ T i (r + w.order i) (w.side i) (j + w.shift i) at hy
      change y ∈ T i (s + w.order i) (w.side i) (k + w.shift i) at hz
      obtain ⟨a,ha⟩ := group hy
      obtain ⟨b,hb⟩ := group hz
      have e : r + w.order i = s + w.order i := congrArg Prod.fst (unique ha hb)
      have rs := add_right_cancel e
      subst s
      have jk : j + w.shift i ≠ k + w.shift i :=
        fun h => ne (Prod.ext rfl (add_right_cancel h))
      exact Set.disjoint_left.mp ((good i _ _).2.1 jk) hy hz
    · rintro ⟨r,j⟩ ⟨t,l⟩
      let i := w.order.symm (t - r)
      have route : r + w.order i = t := by simp [i]
      obtain ⟨x,hx⟩ := Set.ncard_eq_one.mp ((good i t (w.side i)).2.2 (j + w.shift i) l)
      apply Set.ncard_eq_one.mpr
      refine ⟨⟨i,x⟩, Set.ext ?_⟩
      rintro ⟨a,y⟩
      constructor
      · rintro ⟨hy,hb⟩
        change y ∈ T a (r + w.order a) (w.side a) (j + w.shift a) at hy
        obtain ⟨k,hk⟩ := group hy
        have e : r + w.order a = t :=
          congrArg Prod.fst (unique hk (show y ∈ R a t l from hb))
        have ai : a = i := w.order.injective (add_left_cancel (e.trans route.symm))
        subst a
        rw [route] at hy
        have ey : y ∈ T i t (w.side i) (j + w.shift i) ∩ R i t l := ⟨hy,hb⟩
        rw [hx, Set.mem_singleton_iff] at ey
        subst y
        rfl
      · intro eq
        have h : (⟨a,y⟩ : Σ i, α i) = ⟨i,x⟩ := eq
        rw [h]
        have mem : x ∈ T i t (w.side i) (j + w.shift i) ∩ R i t l := by rw [hx]; rfl
        refine ⟨?_,mem.2⟩
        change x ∈ T i (r + w.order i) (w.side i) (j + w.shift i)
        rw [route]
        exact mem.1
  · rintro w v ne ⟨r,j⟩ ⟨s,k⟩ eq
    have recover (i : Fin m) : r + w.order i = s + v.order i ∧
        w.side i = v.side i ∧ j + w.shift i = k + v.shift i := by
      have e : U w (r,j) i = U v (s,k) i :=
        congrArg (fun S => Sigma.mk i ⁻¹' S) eq
      exact identify e
    obtain ⟨rs,_,jk⟩ := recover 0
    simp only [w.fix_order, v.fix_order, w.fix_shift, v.fix_shift, add_zero] at rs jk
    subst s
    subst k
    apply ne
    apply Plan.ext
    · exact Equiv.ext fun i => add_left_cancel (recover i).1
    · exact funext fun i => (recover i).2.1
    · exact funext fun i => add_left_cancel (recover i).2.2

private def plan6 (k : Fin 12) : Plan 2 where
  order := Equiv.refl _
  side := fun i => if i = 0 then decide (k.val % 2 = 1) else decide (k.val / 6 = 1)
  shift := fun i => if i = 0 then 0 else ⟨k.val / 2 % 3, by omega⟩
  fix_order := rfl
  fix_shift := rfl

private theorem plan6_inj : Injective plan6 := by
  have h : ∀ i j : Fin 12, (plan6 i).side 0 = (plan6 j).side 0 →
      (plan6 i).side 1 = (plan6 j).side 1 → (plan6 i).shift 1 = (plan6 j).shift 1 → i = j := by
    decide
  intro i j e
  exact h i j (e ▸ rfl) (e ▸ rfl) (e ▸ rfl)

/-- Rank six for a direct sum of two arbitrary rank-three matroids.
Every twelve-way witness below uses 72 different transversal bases. -/
theorem twelve {α : Fin 2 → Type*} (M : ∀ i, Matroid (α i))
    (hr : ∀ i, (M i).eRank = 3)
    (B : Fin 6 → Set (Σ i, α i)) (hB : ∀ p, (Matroid.sigma M).IsBase (B p))
    (d : Pairwise (Disjoint on B)) :
    ∃ C : Fin 12 → Fin 6 → Set (Σ i, α i),
      (∀ w, (∀ p, (Matroid.sigma M).IsBase (C w p)) ∧ Pairwise (Disjoint on C w) ∧
        ∀ p q, (C w p ∩ B q).ncard = 1) ∧
      ∀ w v, w ≠ v → ∀ p q, C w p ≠ C v q := by
  let e : Fin 6 ≃ Fin 2 × Fin 3 := Fintype.equivOfCardEq (by simp)
  obtain ⟨C,good,ne⟩ := direct_sum M hr (fun p => B (e.symm p))
    (fun p => hB _) (fun _ _ h => d (e.symm.injective.ne h))
  refine ⟨fun w p => C (plan6 w) (e p), ?_, fun w v h p q => ne _ _ (plan6_inj.ne h) _ _⟩
  intro w
  refine ⟨fun p => (good _).1 _, fun _ _ h => (good _).2.1 (e.injective.ne h), ?_⟩
  intro p q
  simpa using (good (plan6 w)).2.2 (e p) (e q)

end RotaSum
