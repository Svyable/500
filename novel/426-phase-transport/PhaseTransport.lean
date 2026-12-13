import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Ring.Basic

open scoped BigOperators

namespace Atlas426.Phases

/-- A baseline and one-coordinate substitutions suffice to identify
every contribution, in any additive commutative group. -/
theorem singleFlip_eq {ι G : Type*} [DecidableEq ι] [AddCommGroup G]
    (I : Finset ι) (f g : ι → G) (i : ι) (hi : i ∈ I)
    (h : (∑ j ∈ I, if j = i then g j else f j) = ∑ j ∈ I, f j) :
    g i = f i := by
  have h1 := Finset.sum_erase_add I (fun j => if j = i then g j else f j) hi
  have h2 := Finset.sum_erase_add I f hi
  have he : (∑ j ∈ I.erase i, if j = i then g j else f j) =
      ∑ j ∈ I.erase i, f j := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [(Finset.mem_erase.mp hj).1]
  change (∑ j ∈ I.erase i, if j = i then g j else f j) + (if i = i then g i else f i) = (∑ j ∈ I, if j = i then g j else f j) at h1
  rw [if_pos rfl, he, h, ← h2] at h1
  exact add_left_cancel h1

/-- Forward attack: n+1 zero tests imply every coefficient is zero
if every changed phase has a nontrivial scalar. No uniform choice of
scalar and no enumeration of all phase vectors is required. -/
theorem sparse_phase_zero {ι K : Type*} [DecidableEq ι] [CommRing K]
    [NoZeroDivisors K] (I : Finset ι) (w z : ι → K)
    (hw : ∀ i ∈ I, w i ≠ 1)
    (h0 : (∑ i ∈ I, z i) = 0)
    (hflip : ∀ i ∈ I, (∑ j ∈ I, if j = i then w j * z j else z j) = 0) :
    ∀ i ∈ I, z i = 0 := by
  intro i hi
  have he := singleFlip_eq I z (fun j => w j * z j) i hi ((hflip i hi).trans h0.symm)
  have hp : (w i - 1) * z i = 0 := by
    rw [sub_mul, one_mul, he, sub_self]
  exact (mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr (hw i hi))

/-- Reverse attack: once the individual zeros are known every phase
vanishes, with no restriction on the weights. -/
theorem all_phase_zero {ι K : Type*} [CommRing K] (I : Finset ι)
    (z : ι → K) (hz : ∀ i ∈ I, z i = 0) (v : ι → K) :
    (∑ i ∈ I, v i * z i) = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  rw [hz i hi, mul_zero]

theorem sparse_iff_all_phases {ι K : Type*} [DecidableEq ι] [CommRing K]
    [NoZeroDivisors K] (I : Finset ι) (w z : ι → K)
    (hw : ∀ i ∈ I, w i ≠ 1) :
    ((∑ i ∈ I, z i) = 0 ∧
      ∀ i ∈ I, (∑ j ∈ I, if j = i then w j * z j else z j) = 0) ↔
      ∀ v : ι → K, (∑ i ∈ I, v i * z i) = 0 := by
  constructor
  · rintro ⟨h0, hflip⟩ v
    exact all_phase_zero I z (sparse_phase_zero I w z hw h0 hflip) v
  · intro h
    constructor
    · simpa using h (fun _ => 1)
    · intro i hi
      have hh := h (fun j => if j = i then w j else 1)
      convert hh using 1
      apply Finset.sum_congr rfl
      intro j hj
      split <;> simp_all

/-- A signed set tiles by shifts from a single strided complement.
The complement coordinate is unscaled; actual shifts are p*b. -/
def StrideCover (p : ℤ) (A C : Set ℤ) : Prop :=
  ∀ t : ℤ, ∃! u : ℤ × ℤ, u.1 ∈ A ∧ u.2 ∈ C ∧ u.1 + p * u.2 = t

def Fiber (p r : ℤ) (A : Set ℤ) : Set ℤ := {q | p * q + r ∈ A}

/-- Re-associate a local representation to a global representation,
retaining the integer carry exactly. -/
private theorem combine (p r x y q : ℤ) (h : x + y = q) :
    (p * x + r) + p * y = p * q + r := by
  rw [← h, Int.mul_add]
  omega

private theorem split (p r a b q : ℤ) (h : a + p * b = p * q + r) :
    p * (q - b) + r = a := by
  rw [Int.mul_sub]
  omega

/-- Necessity and sufficiency of simultaneous fiber tilings by the SAME
complement. This is for arbitrary signed sets and every positive stride,
not just squarefree periods. -/
theorem strideCover_iff (p : ℤ) (hp : 0 < p) (A C : Set ℤ) :
    StrideCover p A C ↔
      ∀ r : ℤ, 0 ≤ r → r < p → StrideCover 1 (Fiber p r A) C := by
  constructor
  · intro h r hr0 hrp q
    obtain ⟨⟨a,b⟩, hab, hu⟩ := h (p * q + r)
    rcases hab with ⟨ha,hb,he⟩
    have hsplit := split p r a b q he
    refine ⟨(q-b,b), ⟨?_, hb, by simp⟩, ?_⟩
    · change p * (q-b) + r ∈ A
      rw [hsplit]
      exact ha
    · rintro ⟨x,y⟩ ⟨hx,hy,hxy⟩
      change p * x + r ∈ A at hx
      change x + 1 * y = q at hxy
      rw [one_mul] at hxy
      have heq := hu (p*x+r,y) ⟨hx,hy,combine p r x y q hxy⟩
      have hyb : y = b := congrArg Prod.snd heq
      exact Prod.ext (by omega) hyb
  · intro h t
    let q := t / p
    let r := t % p
    have hdecomp : p*q+r = t := Int.mul_ediv_add_emod t p
    obtain ⟨⟨x,y⟩, hxy, hu⟩ := h r (Int.emod_nonneg t (ne_of_gt hp))
      (Int.emod_lt_of_pos t hp) q
    rcases hxy with ⟨hx,hy,he⟩
    change p*x+r ∈ A at hx
    change x + 1 * y = q at he
    rw [one_mul] at he
    refine ⟨(p*x+r,y), ⟨hx,hy,(combine p r x y q he).trans hdecomp⟩, ?_⟩
    rintro ⟨a,b⟩ ⟨ha,hb,hab⟩
    change a+p*b=t at hab
    have hs := split p r a b q (hab.trans hdecomp.symm)
    have hf : q-b ∈ Fiber p r A := by
      change p*(q-b)+r ∈ A
      rw [hs]
      exact ha
    have hh := hu (q-b,b) ⟨hf,hb,by simp⟩
    have hx' : q-b=x := congrArg Prod.fst hh
    have hy' : b=y := congrArg Prod.snd hh
    exact Prod.ext (by rw [← hx', hs]) hy'

end Atlas426.Phases

#print axioms Atlas426.Phases.singleFlip_eq
#print axioms Atlas426.Phases.sparse_phase_zero
#print axioms Atlas426.Phases.all_phase_zero
#print axioms Atlas426.Phases.sparse_iff_all_phases
#print axioms Atlas426.Phases.strideCover_iff

namespace Atlas426.Phases

theorem singleton_cover_forces_all (C : Set ℤ)
    (h : StrideCover 1 ({0} : Set ℤ) C) : ∀ t : ℤ, t ∈ C := by
  intro t
  obtain ⟨⟨a,b⟩, ⟨ha,hb,hs⟩, _⟩ := h t
  have ha' : a = 0 := by simpa using ha
  change a + 1*b = t at hs
  have hb' : b=t := by omega
  rwa [hb'] at hb

theorem singleton_cover_univ : StrideCover 1 ({0} : Set ℤ) Set.univ := by
  intro t
  refine ⟨(0,t), ⟨by simp, by simp, by simp⟩, ?_⟩
  rintro ⟨a,b⟩ ⟨ha,hb,hs⟩
  have ha' : a=0 := by simpa using ha
  change a+1*b=t at hs
  exact Prod.ext ha' (by omega)

theorem pair_cover_even :
    StrideCover 1 ({0,1} : Set ℤ) {b | b % 2 = 0} := by
  intro t
  have hr0 : 0 ≤ t % 2 := Int.emod_nonneg _ (by decide)
  have hr2 : t % 2 < 2 := Int.emod_lt_of_pos _ (by decide)
  refine ⟨(t % 2,t-t%2), ⟨?_, ?_, by simp⟩, ?_⟩
  · simp
    omega
  · change (t - t%2) % 2 = 0
    omega
  · rintro ⟨a,b⟩ ⟨ha,hb,hs⟩
    have ha' : a=0 ∨ a=1 := by simpa using ha
    change b % 2 = 0 at hb
    change a + 1*b = t at hs
    exact Prod.ext (by omega) (by omega)

theorem incompatible_complements (C : Set ℤ) :
    ¬ (StrideCover 1 ({0} : Set ℤ) C ∧ StrideCover 1 ({0,1} : Set ℤ) C) := by
  rintro ⟨h0,h1⟩
  have hall := singleton_cover_forces_all C h0
  obtain ⟨u, hu, huniq⟩ := h1 0
  have he0 := huniq (0,0) ⟨by simp, hall 0, by simp⟩
  have he1 := huniq (1,-1) ⟨by simp, hall (-1), by decide⟩
  have hh := congrArg Prod.fst (he0.trans he1.symm)
  change (0:ℤ)=1 at hh
  omega

/-- Concrete kill test: both residue fibers tile individually, but there is
no common stride-two complement. Dropping the shared-complement quantifier
would make the reconstruction theorem false. -/
theorem fiberwise_not_common :
    (∀ r : ℤ, 0 ≤ r → r < 2 →
      ∃ C : Set ℤ, StrideCover 1 (Fiber 2 r ({0,1,3} : Set ℤ)) C) ∧
    ¬ ∃ C : Set ℤ, StrideCover 2 ({0,1,3} : Set ℤ) C := by
  have hf0 : Fiber 2 0 ({0,1,3} : Set ℤ) = {0} := by
    ext q
    change 2*q+0 ∈ ({0,1,3} : Set ℤ) ↔ q ∈ ({0} : Set ℤ)
    simp
    omega
  have hf1 : Fiber 2 1 ({0,1,3} : Set ℤ) = {0,1} := by
    ext q
    change 2*q+1 ∈ ({0,1,3} : Set ℤ) ↔ q ∈ ({0,1} : Set ℤ)
    simp
    omega
  constructor
  · intro r hr0 hr2
    have hr : r=0 ∨ r=1 := by omega
    rcases hr with rfl | rfl
    · rw [hf0]
      exact ⟨Set.univ, singleton_cover_univ⟩
    · rw [hf1]
      exact ⟨_, pair_cover_even⟩
  · rintro ⟨C,hC⟩
    have h := (strideCover_iff 2 (by decide) _ C).mp hC
    have h0 := h 0 (by decide) (by decide)
    have h1 := h 1 (by decide) (by decide)
    rw [hf0] at h0
    rw [hf1] at h1
    exact incompatible_complements C ⟨h0,h1⟩

end Atlas426.Phases

#print axioms Atlas426.Phases.singleton_cover_forces_all
#print axioms Atlas426.Phases.singleton_cover_univ
#print axioms Atlas426.Phases.pair_cover_even
#print axioms Atlas426.Phases.incompatible_complements
#print axioms Atlas426.Phases.fiberwise_not_common

namespace Atlas426.Phases

/-- A sparse family of tests determines every independent choice, not just
binary phase multipliers. The baseline may have arbitrary total. -/
theorem sparse_choices_iff_all {ι α G : Type*} [DecidableEq ι]
    [AddCommGroup G] (I : Finset ι) (v : ι → α → G) (b : ι → α) (T : G) :
    ((∑ i ∈ I, v i (b i)) = T ∧
      ∀ i ∈ I, ∀ a : α,
        (∑ j ∈ I, if j = i then v j a else v j (b j)) = T) ↔
      ∀ h : ι → α, (∑ i ∈ I, v i (h i)) = T := by
  constructor
  · rintro ⟨h0, hs⟩ h
    have he : ∀ i ∈ I, v i (h i) = v i (b i) := by
      intro i hi
      have hh := (hs i hi (h i)).trans h0.symm
      exact singleFlip_eq I (fun j => v j (b j)) (fun j => v j (h i)) i hi hh
    calc
      (∑ i ∈ I, v i (h i)) = ∑ i ∈ I, v i (b i) :=
        Finset.sum_congr rfl he
      _ = T := h0
  · intro h
    refine ⟨h b, ?_⟩
    intro i hi a
    have hh := h (fun j => if j = i then a else b j)
    convert hh using 1
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hj' : j = i <;> simp [hj']

/-- Linear observable version: if an additive map (e.g. convolution by a
fixed mask) sends the baseline and every one-coordinate change to the same
target, then it sends every combined phase choice to that target. -/
theorem sparse_linear_tests_iff {ι α M G : Type*} [DecidableEq ι]
    [AddCommMonoid M] [AddCommGroup G] (I : Finset ι) (u : ι → α → M)
    (L : M →+ G) (b : ι → α) (T : G) :
    (L (∑ i ∈ I, u i (b i)) = T ∧
      ∀ i ∈ I, ∀ a : α,
        L (∑ j ∈ I, if j = i then u j a else u j (b j)) = T) ↔
      ∀ h : ι → α, L (∑ i ∈ I, u i (h i)) = T := by
  have hm (i : ι) (a : α) :
      L (∑ j ∈ I, if j = i then u j a else u j (b j)) =
        ∑ j ∈ I, if j = i then L (u j a) else L (u j (b j)) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hj' : j = i <;> simp [hj']
  simp only [hm, map_sum]
  exact sparse_choices_iff_all I (fun i a => L (u i a)) b T

/-- A two-point tile forces the indicator of its complement to flip at its
gap. This exposes the actual difference obstruction without densities. -/
theorem pairCover_flip (d : ℤ) (hd : d ≠ 0) (C : Set ℤ)
    (h : StrideCover 1 ({0,d} : Set ℤ) C) :
    ∀ t : ℤ, t ∈ C ↔ t-d ∉ C := by
  intro t
  obtain ⟨⟨a,b⟩, ⟨ha,hb,hs⟩, hu⟩ := h t
  have ha' : a=0 ∨ a=d := by simpa using ha
  change a+1*b=t at hs
  constructor
  · intro ht ht'
    have h0 := hu (0,t) ⟨by simp, ht, by simp⟩
    have h1 := hu (d,t-d) ⟨by simp, ht', by simp⟩
    have he := congrArg Prod.fst (h0.trans h1.symm)
    exact hd he.symm
  · intro hn
    rcases ha' with h0 | h1
    · have he : b=t := by omega
      rwa [he] at hb
    · have he : b=t-d := by omega
      exact (hn (he ▸ hb)).elim

theorem flip_pairCover (d : ℤ) (C : Set ℤ)
    (h : ∀ t : ℤ, t ∈ C ↔ t-d ∉ C) :
    StrideCover 1 ({0,d} : Set ℤ) C := by
  classical
  intro t
  by_cases ht : t ∈ C
  · refine ⟨(0,t), ⟨by simp, ht, by simp⟩, ?_⟩
    rintro ⟨a,b⟩ ⟨ha,hb,hs⟩
    have ha' : a=0 ∨ a=d := by simpa using ha
    change a+1*b=t at hs
    rcases ha' with h0 | h1
    · exact Prod.ext h0 (by omega)
    · have he : b=t-d := by omega
      exact ((h t).mp ht (he ▸ hb)).elim
  · have ht' : t-d ∈ C := by
      by_contra hn
      exact ht ((h t).mpr hn)
    refine ⟨(d,t-d), ⟨by simp, ht', by simp⟩, ?_⟩
    rintro ⟨a,b⟩ ⟨ha,hb,hs⟩
    have ha' : a=0 ∨ a=d := by simpa using ha
    change a+1*b=t at hs
    rcases ha' with h0 | h1
    · have he : b=t := by omega
      exact (ht (he ▸ hb)).elim
    · exact Prod.ext h1 (by omega)

theorem pairCover_iff_flip (d : ℤ) (hd : d ≠ 0) (C : Set ℤ) :
    StrideCover 1 ({0,d} : Set ℤ) C ↔
    ∀ t : ℤ, t ∈ C ↔ t-d ∉ C :=
  ⟨pairCover_flip d hd C, flip_pairCover d C⟩

/-- The doubled gap is a period, not a flip. Hence no two-point tiles
at gaps d and 2d can share a complement. -/
theorem doubled_gap_obstruction (d : ℤ) (hd : d ≠ 0) (C : Set ℤ) :
    ¬ (StrideCover 1 ({0,d} : Set ℤ) C ∧
       StrideCover 1 ({0,2*d} : Set ℤ) C) := by
  classical
  rintro ⟨h1,h2⟩
  have hf := pairCover_flip d hd C h1
  have hd2 : 2*d ≠ 0 := by omega
  have hg := pairCover_flip (2*d) hd2 C h2
  have ha := hf 0
  have hb := hf (0-d)
  have hc := hg 0
  have he : 0-d-d = 0-2*d := by omega
  rw [he] at hb
  by_cases h0 : (0:ℤ) ∈ C
  · exact (ha.mp h0) (hb.mpr (hc.mp h0))
  · have h2' : 0-2*d ∈ C := by
      by_contra hn
      exact h0 (hc.mpr hn)
    have h1' : 0-d ∉ C := fun hx => (hb.mp hx) h2'
    exact h0 (ha.mpr h1')

theorem pair_two_tiles :
    StrideCover 1 ({0,2} : Set ℤ) {b | b % 4 = 0 ∨ b % 4 = 1} := by
  apply flip_pairCover
  intro t
  change (t % 4 = 0 ∨ t % 4 = 1) ↔ ¬ ((t-2) % 4 = 0 ∨ (t-2) % 4 = 1)
  omega

/-- Stronger falsifier than the unequal-size example: two equally sized
residue fibers (both two-point tiles) cannot share a complement. -/
theorem equal_size_fibers_not_common :
    (∀ r : ℤ, 0 ≤ r → r < 2 →
      ∃ C : Set ℤ, StrideCover 1 (Fiber 2 r ({0,1,2,5} : Set ℤ)) C) ∧
    ¬ ∃ C : Set ℤ, StrideCover 2 ({0,1,2,5} : Set ℤ) C := by
  have hf0 : Fiber 2 0 ({0,1,2,5} : Set ℤ) = {0,1} := by
    ext q
    change 2*q+0 ∈ ({0,1,2,5} : Set ℤ) ↔ q ∈ ({0,1} : Set ℤ)
    simp
    omega
  have hf1 : Fiber 2 1 ({0,1,2,5} : Set ℤ) = {0,2} := by
    ext q
    change 2*q+1 ∈ ({0,1,2,5} : Set ℤ) ↔ q ∈ ({0,2} : Set ℤ)
    simp
    omega
  constructor
  · intro r hr0 hr2
    have hr : r=0 ∨ r=1 := by omega
    rcases hr with rfl | rfl
    · rw [hf0]
      exact ⟨_, pair_cover_even⟩
    · rw [hf1]
      exact ⟨_, pair_two_tiles⟩
  · rintro ⟨C,hC⟩
    have h := (strideCover_iff 2 (by decide) _ C).mp hC
    have h0 := h 0 (by decide) (by decide)
    have h1 := h 1 (by decide) (by decide)
    rw [hf0] at h0
    rw [hf1] at h1
    exact doubled_gap_obstruction 1 (by decide) C ⟨h0, by simpa using h1⟩

end Atlas426.Phases

#print axioms Atlas426.Phases.sparse_choices_iff_all
#print axioms Atlas426.Phases.sparse_linear_tests_iff
#print axioms Atlas426.Phases.pairCover_iff_flip
#print axioms Atlas426.Phases.doubled_gap_obstruction
#print axioms Atlas426.Phases.pair_two_tiles
#print axioms Atlas426.Phases.equal_size_fibers_not_common

namespace Atlas426.Phases

/-- Convolution by one fixed integral mask on any finite additive group,
including cyclic groups of non-squarefree order. -/
def convolutionBy {H : Type*} [Fintype H] [AddGroup H] (C : H → ℤ) :
    (H → ℤ) →+ (H → ℤ) where
  toFun A := fun t => ∑ x : H, A x * C (t-x)
  map_zero' := by
    funext t
    simp
  map_add' := by
    intro A B
    funext t
    change (∑ x : H, (A x + B x) * C (t-x)) = (∑ x : H, A x * C (t-x)) + ∑ x : H, B x * C (t-x)
    simp only [Int.add_mul, Finset.sum_add_distrib]

/-- Actual common-mask certificate compression. If the baseline and each
single-coordinate substitution give exact convolution, every phase vector
gives exact convolution. No Booleanity, prime count, or period hypothesis
enters this linear step. -/
theorem sparse_convolution_tests_iff {ι α H : Type*} [DecidableEq ι]
    [Fintype H] [AddGroup H] (I : Finset ι) (u : ι → α → H → ℤ)
    (C : H → ℤ) (b : ι → α) :
    (convolutionBy C (∑ i ∈ I, u i (b i)) = 1 ∧
      ∀ i ∈ I, ∀ a : α,
        convolutionBy C (∑ j ∈ I, if j = i then u j a else u j (b j)) = 1) ↔
      ∀ h : ι → α, convolutionBy C (∑ i ∈ I, u i (h i)) = 1 :=
  sparse_linear_tests_iff I u (convolutionBy C) b 1

end Atlas426.Phases

#print axioms Atlas426.Phases.sparse_convolution_tests_iff

namespace Atlas426.Phases

/-- Exact integral convolution of nonnegative masks forces the first mask
to be Boolean. The nonzero complement witness follows from the equation. -/
theorem nonnegative_convolution_boolean {H : Type*} [Fintype H] [AddCommGroup H]
    (A C : H → ℤ) (hA : ∀ x, 0 ≤ A x) (hC : ∀ y, 0 ≤ C y)
    (ht : convolutionBy C A = 1) : ∀ x, A x = 0 ∨ A x = 1 := by
  classical
  have hCpos : ∃ y, 0 < C y := by
    by_contra! hn
    have hz : ∀ y, C y = 0 := fun y => by have hcy := hC y; have hny := hn y; omega
    have h := congrFun ht 0
    change (∑ x : H, A x * C (0-x)) = 1 at h
    simp [hz] at h
  obtain ⟨y,hy⟩ := hCpos
  intro x
  have h := congrFun ht (x+y)
  change (∑ z : H, A z * C (x+y-z)) = 1 at h
  have hs := Finset.sum_erase_add (s := (Finset.univ : Finset H))
    (f := fun z => A z * C (x+y-z)) (Finset.mem_univ x)
  change (∑ z ∈ (Finset.univ : Finset H).erase x, A z * C (x+y-z)) +
      A x * C (x+y-x) = (∑ z : H, A z * C (x+y-z)) at hs
  have hxy : x+y-x = y := by rw [add_comm x y, add_sub_cancel_right]
  have he : (∑ z ∈ (Finset.univ : Finset H).erase x, A z * C (x+y-z)) + A x * C y = 1 := by
    calc
      _ = (∑ z ∈ (Finset.univ : Finset H).erase x, A z * C (x+y-z)) + A x * C (x+y-x) := by rw [hxy]
      _ = _ := hs.trans h
  have hnn (S : Finset H) : 0 ≤ ∑ z ∈ S, A z * C (x+y-z) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact Int.add_nonneg (Int.mul_nonneg (hA a) (hC _)) ih
  have hn := hnn ((Finset.univ : Finset H).erase x)
  have hax := hA x
  have hmul : A x ≤ A x * C y := by
    calc
      A x = A x * 1 := by simp
      _ ≤ A x * C y := Int.mul_le_mul_of_nonneg_left (by omega) hax
  omega

end Atlas426.Phases

#print axioms Atlas426.Phases.nonnegative_convolution_boolean

namespace Atlas426.Phases

/-- From sparse exact-convolution certificates and nonnegative phase
contributions, derive the entire Boolean tiling family, including collisions
being impossible. This does not require Booleanity as an input. -/
theorem sparse_boolean_phase_family {ι α H : Type*} [DecidableEq ι]
    [Fintype H] [AddCommGroup H] (I : Finset ι) (u : ι → α → H → ℤ)
    (C : H → ℤ) (b : ι → α)
    (hu : ∀ i a x, 0 ≤ u i a x) (hc : ∀ x, 0 ≤ C x)
    (h0 : convolutionBy C (∑ i ∈ I, u i (b i)) = 1)
    (hs : ∀ i ∈ I, ∀ a : α,
        convolutionBy C (∑ j ∈ I, if j = i then u j a else u j (b j)) = 1) :
    ∀ h : ι → α,
      convolutionBy C (∑ i ∈ I, u i (h i)) = 1 ∧
      ∀ x, (∑ i ∈ I, u i (h i)) x = 0 ∨ (∑ i ∈ I, u i (h i)) x = 1 := by
  intro h
  have ht := (sparse_convolution_tests_iff I u C b).mp ⟨h0, hs⟩ h
  have hn (J : Finset ι) (x : H) : 0 ≤ (∑ i ∈ J, u i (h i)) x := by
    induction J using Finset.induction_on with
    | empty => simp
    | @insert a J ha ih =>
      rw [Finset.sum_insert ha]
      change 0 ≤ u a (h a) x + (∑ i ∈ J, u i (h i)) x
      exact Int.add_nonneg (hu a (h a) x) ih
  exact ⟨ht, nonnegative_convolution_boolean _ C (hn I) hc ht⟩

end Atlas426.Phases

#print axioms Atlas426.Phases.sparse_boolean_phase_family

namespace Atlas426.Phases

/-- Repeated application of a gap flip gives a period at even multiples
and a flip at odd multiples, uniformly for all signed coordinates. -/
theorem flip_multiples (d : ℤ) (C : Set ℤ)
    (h : ∀ t : ℤ, t ∈ C ↔ t-d ∉ C) (n : ℕ) :
    ∀ t : ℤ, t ∈ C ↔
      if n % 2 = 0 then t-d*(n:ℤ) ∈ C else t-d*(n:ℤ) ∉ C := by
  classical
  induction n with
  | zero => intro t; simp
  | succ n ih =>
    intro t
    have hstep := ih (t-d)
    have he : t-d-d*(n:ℤ) = t-d*(n.succ:ℤ) := by
      rw [Int.natCast_succ, Int.mul_add, Int.mul_one]
      omega
    rw [he] at hstep
    by_cases hn : n % 2 = 0
    · have hs : n.succ % 2 ≠ 0 := by omega
      simp only [hn, if_true] at hstep
      simp only [hs, if_false]
      exact (h t).trans (not_congr hstep)
    · have hs : n.succ % 2 = 0 := by omega
      simp only [hn, if_false] at hstep
      simp only [hs, if_true]
      exact (h t).trans ((not_congr hstep).trans not_not)

/-- Two positive gaps with a common complement must have the same parity
after dividing by their gcd. Since the quotients are coprime, both are odd. -/
theorem common_gap_odd_quotients (d e : ℕ) (hd : 0 < d) (he : 0 < e)
    (C : Set ℤ) (h1 : StrideCover 1 ({0,(d:ℤ)} : Set ℤ) C)
    (h2 : StrideCover 1 ({0,(e:ℤ)} : Set ℤ) C) :
    (d / d.gcd e) % 2 = 1 ∧ (e / d.gcd e) % 2 = 1 := by
  classical
  let g := d.gcd e
  let a := d/g
  let b := e/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left e hd
  have hda : g*a=d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d e)
  have heb : g*b=e := Nat.mul_div_cancel' (Nat.gcd_dvd_right d e)
  have hcp : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg
  have hab : (d:ℤ)*(b:ℤ) = (e:ℤ)*(a:ℤ) := by
    have hnat : d*b=e*a := by
      rw [← hda, ← heb]
      ac_rfl
    exact_mod_cast hnat
  have hD := flip_multiples (d:ℤ) C (pairCover_flip _ (by omega) C h1) b 0
  have hE := flip_multiples (e:ℤ) C (pairCover_flip _ (by omega) C h2) a 0
  rw [hab] at hD
  have hp : a % 2 = 0 ↔ b % 2 = 0 := by
    constructor
    · intro ha
      by_contra hb
      simp only [ha, if_true] at hE
      simp only [hb, if_false] at hD
      by_cases ht : (0:ℤ) ∈ C
      · exact (hD.mp ht) (hE.mp ht)
      · exact ht (hD.mpr (fun hx => ht (hE.mpr hx)))
    · intro hb
      by_contra ha
      simp only [ha, if_false] at hE
      simp only [hb, if_true] at hD
      by_cases ht : (0:ℤ) ∈ C
      · exact (hE.mp ht) (hD.mp ht)
      · exact ht (hE.mpr (fun hx => ht (hD.mpr hx)))
  have hna : a % 2 ≠ 0 := by
    intro ha
    have hb := hp.mp ha
    have hdiv : 2 ∣ a.gcd b :=
      Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero ha) (Nat.dvd_of_mod_eq_zero hb)
    rw [hcp.gcd_eq_one] at hdiv
    omega
  have hnb : b % 2 ≠ 0 := fun hb => hna (hp.mpr hb)
  change a % 2 = 1 ∧ b % 2 = 1
  omega

/-- An explicit common complement for every odd multiple of a fixed positive
stride. No search or factorization of the tile is needed. -/
theorem odd_multiple_cover (g n : ℕ) (hg : 0 < g) (hn : n % 2 = 1) :
    StrideCover 1 ({0,((g*n:ℕ):ℤ)} : Set ℤ)
      {t : ℤ | (t / (g:ℤ)) % 2 = 0} := by
  apply flip_pairCover
  intro t
  change (t/(g:ℤ))%2 = 0 ↔ ¬ ((t-((g*n:ℕ):ℤ))/(g:ℤ))%2 = 0
  rw [Int.natCast_mul, Int.sub_mul_ediv_left _ _ (by omega)]
  have hn' : (n:ℤ)%2 = 1 := by omega
  omega

/-- Exact classification for two positive gaps. Equivalent to equality
of their 2-adic valuations; expressed without a valuation API. -/
theorem common_two_point_complement_iff (d e : ℕ) (hd : 0 < d) (he : 0 < e) :
    (∃ C : Set ℤ,
      StrideCover 1 ({0,(d:ℤ)} : Set ℤ) C ∧
      StrideCover 1 ({0,(e:ℤ)} : Set ℤ) C) ↔
    (d / d.gcd e) % 2 = 1 ∧ (e / d.gcd e) % 2 = 1 := by
  constructor
  · rintro ⟨C,h1,h2⟩
    exact common_gap_odd_quotients d e hd he C h1 h2
  · rintro ⟨ha,hb⟩
    let g := d.gcd e
    have hg : 0 < g := Nat.gcd_pos_of_pos_left e hd
    have hda : g*(d/g)=d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d e)
    have heb : g*(e/g)=e := Nat.mul_div_cancel' (Nat.gcd_dvd_right d e)
    refine ⟨{t : ℤ | (t/(g:ℤ))%2=0}, ?_, ?_⟩
    · simpa only [hda] using odd_multiple_cover g (d/g) hg ha
    · simpa only [heb] using odd_multiple_cover g (e/g) hg hb

end Atlas426.Phases

#print axioms Atlas426.Phases.flip_multiples
#print axioms Atlas426.Phases.common_gap_odd_quotients
#print axioms Atlas426.Phases.odd_multiple_cover
#print axioms Atlas426.Phases.common_two_point_complement_iff

namespace Atlas426.Phases

/-- Exact parity consistency for any two multiples landing at the same
integer. This is the signed difference-set obstruction. -/
theorem common_gap_multiplier_parity (d e m n : ℕ)
    (hd : 0 < d) (he : 0 < e) (C : Set ℤ)
    (h1 : StrideCover 1 ({0,(d:ℤ)} : Set ℤ) C)
    (h2 : StrideCover 1 ({0,(e:ℤ)} : Set ℤ) C)
    (hmn : d*m=e*n) :
    m%2=n%2 := by
  classical
  have hab : (d:ℤ)*(m:ℤ)=(e:ℤ)*(n:ℤ) := by exact_mod_cast hmn
  have hD := flip_multiples (d:ℤ) C (pairCover_flip _ (by omega) C h1) m 0
  have hE := flip_multiples (e:ℤ) C (pairCover_flip _ (by omega) C h2) n 0
  rw [hab] at hD
  by_cases hm : m%2=0 <;> by_cases hn : n%2=0
  · omega
  · simp only [hm, if_true] at hD
    simp only [hn, if_false] at hE
    by_cases ht : (0:ℤ) ∈ C
    · exact ((hE.mp ht) (hD.mp ht)).elim
    · exact (ht (hE.mpr (fun hx => ht (hD.mpr hx)))).elim
  · simp only [hm, if_false] at hD
    simp only [hn, if_true] at hE
    by_cases ht : (0:ℤ) ∈ C
    · exact ((hD.mp ht) (hE.mp ht)).elim
    · exact (ht (hD.mpr (fun hx => ht (hE.mpr hx)))).elim
  · omega

theorem positive_gap_power_two (d : ℕ) (hd : 0 < d) :
    ∃ k a : ℕ, a%2=1 ∧ d=2^k*a := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hodd : d%2=1
    · exact ⟨0,d,hodd,by simp⟩
    · obtain ⟨k,a,ha,hda⟩ := ih (d/2) (Nat.div_lt_self hd (by decide)) (by omega)
      refine ⟨k+1,a,ha,?_⟩
      calc
        d = (d/2)*2 := by omega
        _ = 2^(k+1)*a := by rw [hda,pow_succ]; ac_rfl

/-- Shared complements force matching powers of two in any odd-part
decomposition, even without a gcd or valuation library. -/
theorem common_gap_power_two_eq (d e k l a b : ℕ)
    (hd : 0 < d) (he : 0 < e)
    (ha : a%2=1) (hb : b%2=1)
    (hda : d=2^k*a) (heb : e=2^l*b)
    (C : Set ℤ)
    (h1 : StrideCover 1 ({0,(d:ℤ)} : Set ℤ) C)
    (h2 : StrideCover 1 ({0,(e:ℤ)} : Set ℤ) C) :
    k=l := by
  have hnot : ∀ D E K L A B : ℕ,
      0<D → 0<E → A%2=1 → B%2=1 →
      D=2^K*A → E=2^L*B →
      StrideCover 1 ({0,(D:ℤ)} : Set ℤ) C →
      StrideCover 1 ({0,(E:ℤ)} : Set ℤ) C → ¬ K<L := by
    intro D E K L A B hD hE hA hB hDA hEB hcD hcE hlt
    let r := L-K
    have hr : 0<r := by omega
    have hL : L=K+r := by omega
    have hmul : D*(2^r*B)=E*A := by
      rw [hDA,hEB,hL,pow_add]
      ac_rfl
    have hp := common_gap_multiplier_parity D E (2^r*B) A hD hE C hcD hcE hmul
    have hpow : (2^r:ℕ)%2=0 := by
      obtain ⟨s,hs⟩ : ∃ s : ℕ, r=s+1 := ⟨r-1,by omega⟩
      rw [hs,pow_succ,Nat.mul_mod]
      simp
    have hz : (2^r*B)%2=0 := by rw [Nat.mul_mod,hpow]; simp
    omega
  have hkl := hnot d e k l a b hd he ha hb hda heb h1 h2
  have hlk := hnot e d l k b a he hd hb ha heb hda h2 h1
  omega

/-- Full classification for ANY nonempty family of positive two-point
gaps, not necessarily finite. A single common complement exists iff there
is one power of two with respect to which every gap has odd quotient. -/
theorem common_gap_family_iff (D : Set ℕ) (hD : D.Nonempty)
    (hpos : ∀ d ∈ D, 0<d) :
    (∃ C : Set ℤ, ∀ d ∈ D, StrideCover 1 ({0,(d:ℤ)} : Set ℤ) C) ↔
      ∃ k : ℕ, ∀ d ∈ D, ∃ a : ℕ, a%2=1 ∧ d=2^k*a := by
  constructor
  · rintro ⟨C,hC⟩
    obtain ⟨d,hd⟩ := hD
    obtain ⟨k,a,ha,hda⟩ := positive_gap_power_two d (hpos d hd)
    refine ⟨k,?_⟩
    intro e he
    obtain ⟨l,b,hb,heb⟩ := positive_gap_power_two e (hpos e he)
    have hkl := common_gap_power_two_eq d e k l a b (hpos d hd) (hpos e he)
      ha hb hda heb C (hC d hd) (hC e he)
    exact ⟨b,hb,by simpa only [hkl] using heb⟩
  · rintro ⟨k,hk⟩
    refine ⟨{t : ℤ | (t/((2^k:ℕ):ℤ))%2=0},?_⟩
    intro d hd
    obtain ⟨a,ha,hda⟩ := hk d hd
    simpa only [← hda] using odd_multiple_cover (2^k) a (Nat.pow_pos (by decide)) ha

/-- Pairwise compatibility is already global for positive two-point
tiles, even for infinitely many gaps. -/
theorem pairwise_gap_family_iff (D : Set ℕ) (hD : D.Nonempty)
    (hpos : ∀ d ∈ D, 0<d) :
    (∀ d ∈ D, ∀ e ∈ D, ∃ C : Set ℤ,
      StrideCover 1 ({0,(d:ℤ)} : Set ℤ) C ∧
      StrideCover 1 ({0,(e:ℤ)} : Set ℤ) C) ↔
    ∃ C : Set ℤ, ∀ d ∈ D, StrideCover 1 ({0,(d:ℤ)} : Set ℤ) C := by
  constructor
  · intro h
    obtain ⟨d,hd⟩ := hD
    obtain ⟨k,a,ha,hda⟩ := positive_gap_power_two d (hpos d hd)
    apply (common_gap_family_iff D ⟨d,hd⟩ hpos).mpr
    refine ⟨k,?_⟩
    intro e he
    obtain ⟨l,b,hb,heb⟩ := positive_gap_power_two e (hpos e he)
    obtain ⟨C,h1,h2⟩ := h d hd e he
    have hkl := common_gap_power_two_eq d e k l a b (hpos d hd) (hpos e he)
      ha hb hda heb C h1 h2
    exact ⟨b,hb,by simpa only [hkl] using heb⟩
  · rintro ⟨C,hC⟩ d hd e he
    exact ⟨C,hC d hd,hC e he⟩

end Atlas426.Phases

#print axioms Atlas426.Phases.common_gap_multiplier_parity
#print axioms Atlas426.Phases.positive_gap_power_two
#print axioms Atlas426.Phases.common_gap_power_two_eq
#print axioms Atlas426.Phases.common_gap_family_iff
#print axioms Atlas426.Phases.pairwise_gap_family_iff
