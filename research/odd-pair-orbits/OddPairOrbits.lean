module
public import Mathlib

@[expose] public section

/-!
# Odd free actions compress unordered pair checks
Motivated by the cyclic near-resolvable designs of Nelson, Dec 2026.
No claim about existence of those designs is made here.
-/
open scoped Pointwise
namespace OddPairOrbits

abbrev Pair (X : Type*) [DecidableEq X] := {s : Finset X // s.card = 2}

variable {G X : Type*} [Group G] [DecidableEq X] [MulAction G X]

instance pairAction : MulAction G (Pair X) where
  smul g s := ⟨g • s.val, (Finset.card_smul_finset g s.val).trans s.property⟩
  one_smul s := Subtype.ext (one_smul G s.val)
  mul_smul g h s := Subtype.ext (mul_smul g h s.val)

theorem no_involution [Fintype G] (hodd : Odd (Fintype.card G))
    {g : G} (hg : g*g=1) : g=1 := by
  have hd : orderOf g ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr (by simpa only [pow_two] using hg)
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with h | h
  · exact orderOf_eq_one_iff.mp h
  · have hd2 : 2 ∣ Fintype.card G := by
      simpa only [h] using (orderOf_dvd_card (x := g))
    have hz := Nat.mod_eq_zero_of_dvd hd2
    have ho := Nat.odd_iff.mp hodd
    omega

/-- A nonidentity stabilizer of a distinct unordered pair would have to
swap the two points and have square equal to the identity. -/
theorem pair_free
    (hfree : ∀ (g : G) (x : X), g • x = x → g=1)
    (hsq : ∀ g : G, g*g=1 → g=1)
    {g : G} {s : Pair X} (hg : g • s = s) : g=1 := by
  have he : g • s.val = s.val := congrArg Subtype.val hg
  obtain ⟨x,y,_hne,heq⟩ := Finset.card_eq_two.mp s.property
  have hx : x ∈ s.val := by rw [heq]; simp
  have hy : y ∈ s.val := by rw [heq]; simp
  have hx' : g • x ∈ s.val := by
    rw [← he]
    exact (Finset.smul_mem_smul_finset_iff g).mpr hx
  have hy' : g • y ∈ s.val := by
    rw [← he]
    exact (Finset.smul_mem_smul_finset_iff g).mpr hy
  rw [heq] at hx' hy'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx' hy'
  rcases hx' with h | h
  · exact hfree g x h
  · rcases hy' with h' | h'
    · apply hsq
      apply hfree (g*g) x
      rw [mul_smul,h,h']
    · exact hfree g y h'

theorem stabilizer_pair_eq_bot [Fintype G] (hodd : Odd (Fintype.card G))
    (hfree : ∀ (g : G) (x : X), g • x = x → g=1) (s : Pair X) :
    MulAction.stabilizer G s = ⊥ := by
  ext g
  rw [MulAction.mem_stabilizer_iff, Subgroup.mem_bot]
  constructor
  · exact pair_free hfree (fun _ hg => no_involution hodd hg)
  · rintro rfl
    exact one_smul G s

/-- The set of distinct unordered pairs has the expected binomial size. -/
theorem pair_card (X : Type*) [DecidableEq X] [Fintype X] :
    Nat.card (Pair X) = (Fintype.card X).choose 2 := by
  classical
  let e : Pair X ≃ ↥((Finset.univ : Finset X).powersetCard 2) :=
    { toFun := fun s => ⟨s.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,s.property⟩⟩
      invFun := fun s => ⟨s.val,(Finset.mem_powersetCard.mp s.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    Nat.card (Pair X) = Nat.card ↥((Finset.univ : Finset X).powersetCard 2) := Nat.card_congr e
    _ = (Fintype.card X).choose 2 := by
      rw [Nat.card_eq_fintype_card,Fintype.card_coe,Finset.card_powersetCard,Finset.card_univ]

abbrev Orbits (G X : Type*) [Group G] [DecidableEq X] [MulAction G X] :=
  Quotient (MulAction.orbitRel G (Pair X))

/-- All pair orbits have the full group size, giving the exact number of
representatives without listing any pair. -/
theorem orbit_count [Fintype G] [Fintype X] (hodd : Odd (Fintype.card G))
    (hfree : ∀ (g : G) (x : X), g • x = x → g=1) :
    Nat.card (Orbits G X) * Fintype.card G = (Fintype.card X).choose 2 := by
  have he := Nat.card_congr
    (MulAction.selfEquivOrbitsQuotientProd (G := G) (X := Pair X) (stabilizer_pair_eq_bot hodd hfree))
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α := G),pair_card] at he
  exact he.symm

/-- Any equivariant pair property need only be tested at one representative. -/
theorem representative_check (P : Pair X → Prop)
    (hinv : ∀ (g : G) (s : Pair X), P (g • s) ↔ P s) :
    (∀ s, P s) ↔ ∀ q : Orbits G X, P q.out := by
  constructor
  · intro h q
    exact h q.out
  · intro h s
    let q : Orbits G X := Quotient.mk _ s
    have hq : Quotient.mk (MulAction.orbitRel G (Pair X)) q.out =
        Quotient.mk (MulAction.orbitRel G (Pair X)) s := Quotient.out_eq q
    have hr : MulAction.orbitRel G (Pair X) q.out s := Quotient.exact hq
    obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hr)
    exact (hinv g s).mp (by rw [hg]; exact h q)

/-- The q=9 near-resolvable design parameter count (82 points, order 41). -/
theorem eighty_two [Fintype G] [Fintype X]
    (hG : Fintype.card G=41) (hX : Fintype.card X=82)
    (hfree : ∀ (g : G) (x : X), g • x = x → g=1) :
    Nat.card (Orbits G X)=81 := by
  have hodd : Odd (Fintype.card G) := by rw [hG]; decide
  have h := orbit_count hodd hfree
  rw [hG,hX] at h
  norm_num [Nat.choose_two_right] at h
  omega

/-- The q=17 near-resolvable design parameter count (290 points, order 145). -/
theorem two_ninety [Fintype G] [Fintype X]
    (hG : Fintype.card G=145) (hX : Fintype.card X=290)
    (hfree : ∀ (g : G) (x : X), g • x = x → g=1) :
    Nat.card (Orbits G X)=289 := by
  have hodd : Odd (Fintype.card G) := by rw [hG]; decide
  have h := orbit_count hodd hfree
  rw [hG,hX] at h
  norm_num [Nat.choose_two_right] at h
  omega

/-- Even order really permits a fixed unordered pair with both points moved. -/
theorem even_counterexample :
    ∃ g : Equiv.Perm (Fin 2), g 0 ≠ 0 ∧ g 1 ≠ 1 ∧
      ({g 0,g 1} : Finset (Fin 2)) = {0,1} := by
  refine ⟨Equiv.swap 0 1,?_,?_,?_⟩
  · decide
  · decide
  · decide

end OddPairOrbits

#print axioms OddPairOrbits.no_involution
#print axioms OddPairOrbits.pair_free
#print axioms OddPairOrbits.stabilizer_pair_eq_bot
#print axioms OddPairOrbits.pair_card
#print axioms OddPairOrbits.orbit_count
#print axioms OddPairOrbits.representative_check
#print axioms OddPairOrbits.eighty_two
#print axioms OddPairOrbits.two_ninety

#print axioms OddPairOrbits.even_counterexample
