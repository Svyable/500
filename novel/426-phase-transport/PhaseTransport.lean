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
