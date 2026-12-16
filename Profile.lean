import Dilation
import Digits
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Ring

/-!
# The difference criterion for prime-power tiles

The necessity proof uses a finite injection against the given complement.
No period, frequency limit or polynomial factorization enters the argument.
-/

namespace Atlas426.Newman

variable {p k : ℕ} {A B : Finset ℤ} {C : Set ℤ} {S : Finset ℕ}

/-- Valuations of the nonzero ordered differences. -/
noncomputable def levels (p : ℕ) (A : Finset ℤ) : Finset ℕ :=
  ((A ×ˢ A).filter fun z => z.1 ≠ z.2).image fun z => padicValInt p (z.1 - z.2)

theorem level_iff (hp : p.Prime) {j : ℕ} {z : ℤ} :
    Level p j z ↔ z ≠ 0 ∧ padicValInt p z = j := by
  simp only [Level, padicValInt_dvd_iff_of_ne_one hp.ne_one]
  omega

theorem mem_levels (hp : p.Prime) {j : ℕ} :
    j ∈ levels p A ↔ ∃ a ∈ A, ∃ b ∈ A, Level p j (a - b) := by
  simp only [levels, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Prod.exists, level_iff hp, sub_ne_zero]
  constructor
  · rintro ⟨a,b,⟨⟨ha,hb⟩,hab⟩,he⟩
    exact ⟨a,ha,b,hb,hab,he⟩
  · rintro ⟨a,ha,b,hb,hab,he⟩
    exact ⟨a,b,⟨⟨ha,hb⟩,hab⟩,he⟩

theorem level_in (hp : p.Prime) (hs : levels p A ⊆ S)
    {a b : ℤ} (ha : a ∈ A) (hb : b ∈ A) (hne : a ≠ b) :
    ∃ j ∈ S, Level p j (a - b) := by
  have h := (level_iff hp).mpr ⟨sub_ne_zero.mpr hne,rfl⟩
  exact ⟨_, hs ((mem_levels hp).mpr ⟨_,ha,_,hb,h⟩), h⟩

theorem factor_level {j : ℕ} {z : ℤ} (h : Level p j z) :
    ∃ u : ℤ, ¬ (p : ℤ) ∣ u ∧ z = (p : ℤ)^j * u := by
  obtain ⟨u,hu⟩ := h.1
  refine ⟨u, ?_, hu⟩
  intro hd
  apply h.2
  rw [hu, pow_succ]
  exact mul_dvd_mul_left _ hd

/-- Read the positions in S in the signed Euclidean expansion of t-a. -/
def readAt (hp : p.Prime) (A : Finset ℤ) (S : Finset ℕ) (t : ℤ)
    (a : A) (j : S) : Fin p :=
  let d := (t - a.val) / (p : ℤ) ^ j.val % (p : ℤ)
  ⟨d.toNat, by
    have h := Int.emod_lt_of_pos ((t - a.val) / (p : ℤ) ^ j.val)
      (show (0:ℤ) < p by exact_mod_cast hp.pos)
    dsimp [d]
    have := hp.pos
    omega⟩

theorem readAt_eq (hp : p.Prime) (t : ℤ) (a : A) (j : S) :
    ((readAt hp A S t a j).val : ℤ) = (t - a.val) / (p : ℤ) ^ j.val % (p : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ofNat_ne_zero.mpr hp.ne_zero))

theorem readAt_injective (hp : p.Prime) (hs : levels p A ⊆ S) (t : ℤ) :
    Function.Injective (readAt hp A S t) := by
  intro a b e
  by_contra hn
  obtain ⟨j,hj,h⟩ := level_in hp hs a.property b.property (mt Subtype.ext hn)
  obtain ⟨u,hu,he⟩ := factor_level h
  have hd := (readAt_eq hp t a (⟨j,hj⟩ : S)).symm.trans
    ((congrArg (fun f : S → Fin p => ((f ⟨j,hj⟩).val : ℤ)) e).trans
    (readAt_eq hp t b ⟨j,hj⟩))
  change (t - a.val) / (p : ℤ)^j % p = (t - b.val) / (p : ℤ)^j % p at hd
  rw [show t - a.val = t - b.val - (p : ℤ)^j * u by omega,
    Int.sub_mul_ediv_left _ _ (pow_ne_zero j (Int.ofNat_ne_zero.mpr hp.ne_zero)),
    Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero] at hd
  apply hu
  simpa only [sub_right_comm _ u, sub_self, zero_sub, dvd_neg] using hd

theorem levels_lower (hp : p.Prime) (hc : A.card = p ^ k) :
    k ≤ (levels p A).card := by
  have h := Fintype.card_le_of_injective _ (readAt_injective hp (Finset.Subset.refl (levels p A)) 0)
  simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hc,
    Nat.pow_le_pow_iff_right hp.one_lt] using h

/-- A single complement for every tile with these occupied positions.
All other digits are free. -/
def zerosAt (p : ℕ) (S : Finset ℕ) : Set ℤ :=
  {z | ∀ j ∈ S, z / (p : ℤ)^j % (p : ℤ) = 0}

theorem readAt_bijective (hp : p.Prime) (hc : A.card = p ^ S.card)
    (hs : levels p A ⊆ S) (t : ℤ) : Function.Bijective (readAt hp A S t) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  exact ⟨readAt_injective hp hs t, by simp only [Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe, hc]⟩

theorem tiles_zerosAt (hp : p.Prime) (hc : A.card = p ^ S.card)
    (hs : levels p A ⊆ S) : Tiles A (zerosAt p S) := by
  intro t
  let zero : S → Fin p := fun _ => ⟨0,hp.pos⟩
  have iff_zero (a : A) : t - a.val ∈ zerosAt p S ↔ readAt hp A S t a = zero := by
    constructor
    · intro h
      funext j
      apply Fin.ext
      apply Int.ofNat_inj.mp
      rw [readAt_eq]
      exact h j.val j.property
    · intro h j hj
      have q := readAt_eq hp t a (⟨j,hj⟩ : S)
      rw [h] at q
      exact q.symm
  have hb := readAt_bijective hp hc hs t
  obtain ⟨a,ha⟩ := hb.2 zero
  refine ⟨a.val, ⟨a.property,(iff_zero a).mpr ha⟩, ?_⟩
  rintro b ⟨h,hb'⟩
  exact congrArg Subtype.val (hb.1 (((iff_zero ⟨b,h⟩).mp hb').trans ha.symm))

end Atlas426.Newman

#print axioms Atlas426.Newman.readAt_bijective
#print axioms Atlas426.Newman.levels_lower
#print axioms Atlas426.Newman.tiles_zerosAt
