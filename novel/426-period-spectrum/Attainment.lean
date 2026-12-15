import Profile
import Reverse

/-!
# Constructing a complement with a prescribed least period

Take a divisor `d` of every difference at the largest occupied level `m`,
with `p` not dividing `d`. Set all lower occupied digits of the complement
to zero. Require the digit at `m` to be zero on multiples of `d` and one
elsewhere. The digit condition gives a tiling and detects exactly the
extra period factor `d`.
-/

namespace Atlas426.Newman

variable {p k : ℕ} {A : Finset ℤ} {S : Finset ℕ} {d : ℤ} {m : ℕ}

private def phase (hp : p.Prime) (m : ℕ) (d x : ℤ) (j : ℕ) : Fin p :=
  if j = m ∧ ¬ d ∣ x then ⟨1, hp.one_lt⟩ else ⟨0, hp.pos⟩

private def phasedSet (hp : p.Prime) (S : Finset ℕ) (m : ℕ) (d : ℤ) : Set ℤ :=
  {x | ∀ j ∈ S, x / (p : ℤ) ^ j % p = ((phase hp m d x j).val : ℤ)}

private theorem phase_agree (hp : p.Prime) {x y : ℤ} {j : ℕ}
    (h : j = m → d ∣ x - y) : phase hp m d x j = phase hp m d y j := by
  by_cases hj : j = m
  · simp only [phase, Int.dvd_iff_dvd_of_dvd_sub (h hj)]
  · simp [phase, hj]

/-- At the first position distinguishing two tile points, the same
permutation is applied to both digits. Hence they stay distinct. -/
private theorem phased_tiles (hp : p.Prime) (hc : A.card = p ^ S.card)
    (hs : levels p A ⊆ S)
    (hg : ∀ a ∈ A, ∀ b ∈ A, Level p m (a - b) → d ∣ a - b) :
    Tiles A (phasedSet hp S m d) := by
  intro t
  let zero : Fin p := ⟨0, hp.pos⟩
  let f (a : A) (j : S) : Fin p :=
    Equiv.swap zero (phase hp m d (t - a.val) j.val) (readAt hp A S t a j)
  have inj : Function.Injective f := by
    intro a b he
    by_contra hn
    obtain ⟨j, hj, hv⟩ := level_in hp hs a.property b.property (mt Subtype.ext hn)
    have hphase : phase hp m d (t - a.val) j = phase hp m d (t - b.val) j := by
      apply phase_agree
      intro h
      subst j
      rw [show t - a.val - (t - b.val) = -(a.val - b.val) by omega, Int.dvd_neg]
      exact hg a.val a.property b.val b.property hv
    let i : S := ⟨j, hj⟩
    have heq := congrFun he i
    change Equiv.swap zero (phase hp m d (t - a.val) j) (readAt hp A S t a i) =
      Equiv.swap zero (phase hp m d (t - b.val) j) (readAt hp A S t b i) at heq
    rw [hphase] at heq
    have hr := (Equiv.swap zero (phase hp m d (t - b.val) j)).injective heq
    have hd := (readAt_eq hp t a i).symm.trans
      ((congrArg (fun z : Fin p => (z.val : ℤ)) hr).trans (readAt_eq hp t b i))
    obtain ⟨u, hu, hu'⟩ := factor_level hv
    change (t - a.val) / (p : ℤ)^j % p = (t - b.val) / (p : ℤ)^j % p at hd
    rw [show t - a.val = t - b.val - (p : ℤ)^j * u by omega,
      Int.sub_mul_ediv_left _ _ (pow_ne_zero j (Int.ofNat_ne_zero.mpr hp.ne_zero)),
      Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero] at hd
    apply hu
    simpa only [sub_right_comm _ u, sub_self, zero_sub, dvd_neg] using hd
  have hf : Function.Bijective f := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    exact ⟨inj, by simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hc]⟩
  have iff_zero (a : A) : t - a.val ∈ phasedSet hp S m d ↔ f a = fun _ => zero := by
    constructor
    · intro h
      funext j
      have eq : readAt hp A S t a j = phase hp m d (t - a.val) j.val := by
        apply Fin.ext
        apply Int.ofNat_inj.mp
        rw [readAt_eq]
        exact h j.val j.property
      exact (congrArg (Equiv.swap zero _) eq).trans (Equiv.swap_apply_right _ _)
    · intro h j hj
      let i : S := ⟨j, hj⟩
      have hr : readAt hp A S t a i = phase hp m d (t - a.val) j :=
        (Equiv.swap zero (phase hp m d (t - a.val) j)).injective
          ((congrFun h i).trans (Equiv.swap_apply_right _ _).symm)
      exact (readAt_eq hp t a i).symm.trans (congrArg (fun z : Fin p => (z.val : ℤ)) hr)
  obtain ⟨a, ha⟩ := hf.2 (fun _ => zero)
  refine ⟨a.val, ⟨a.property, (iff_zero a).mpr ha⟩, ?_⟩
  rintro b ⟨h, hb⟩
  exact congrArg Subtype.val (inj (((iff_zero ⟨b, h⟩).mp hb).trans ha.symm))

private theorem digit_fixed (hp : p.Prime) {j : ℕ} {t : ℤ}
    (ht : (p : ℤ) ^ (j + 1) ∣ t) (x : ℤ) :
    (x + t) / (p : ℤ) ^ j % p = x / (p : ℤ) ^ j % p := by
  obtain ⟨z, hz⟩ := ht
  rw [hz, pow_succ, mul_assoc, Int.add_mul_ediv_left _ _
    (pow_ne_zero j (Int.ofNat_ne_zero.mpr hp.ne_zero)), Int.add_mul_emod_self_left]

/-- A common prime-to-`p` divisor of the top-level differences across any
family with the same occupied levels is realized by one shared complement.
The family may be infinite. -/
theorem attain_family_period (hp : p.Prime) {D : Set (Finset ℤ)} (hD : D.Nonempty)
    {S : Finset ℕ} (hS : S.Nonempty) (hc : ∀ A ∈ D, A.card = p ^ S.card)
    (hs : ∀ A ∈ D, levels p A = S) {d : ℤ} (hd : ¬ (p : ℤ) ∣ d)
    (hg : ∀ A ∈ D, ∀ a ∈ A, ∀ b ∈ A, Level p (S.max' hS) (a - b) → d ∣ a - b) :
    ∃ C, (∀ A ∈ D, Tiles A C) ∧ ∀ t : ℤ, (∀ x : ℤ, x + t ∈ C ↔ x ∈ C) ↔
      d * (p : ℤ) ^ (S.max' hS + 1) ∣ t := by
  let n := S.max' hS
  have hn : n ∈ S := S.max'_mem hS
  let C := phasedSet hp S n d
  have ht : ∀ A ∈ D, Tiles A C := fun A hA =>
    phased_tiles hp (hc A hA) (hs A hA).subset (hg A hA)
  obtain ⟨A, hA⟩ := hD
  refine ⟨C, ht, ?_⟩
  intro t
  constructor
  · intro hper
    have hpow : (p : ℤ) ^ (n + 1) ∣ t := by
      by_cases hz : t = 0
      · exact hz ▸ dvd_zero _
      obtain ⟨u, hu, he⟩ := factor_level ((level_iff hp).mpr ⟨hz, rfl⟩)
      obtain ⟨a, ha, b, hb, hv⟩ := (mem_levels hp).mp (show n ∈ levels p A by rw [hs A hA]; exact hn)
      have hh : ∀ x : ℤ, x + u * (p : ℤ) ^ padicValInt p t ∈ C ↔ x ∈ C := by
        rw [mul_comm u, ← he]
        exact hper
      have hlt := lt_of_period hp (hc A hA) (ht A hA) hu hh ha hb hv
      exact (pow_dvd_pow _ (Nat.succ_le_of_lt hlt)).trans ⟨u, he⟩
    have hzero : 0 ∈ C := by
      intro j _
      simp [phase]
    have htC : t ∈ C := by simpa using (hper 0).mpr hzero
    have hdt : d ∣ t := by
      by_contra hnot
      have htop := htC n hn
      have hfix := digit_fixed hp hpow 0
      simp [phase, hnot] at htop
      simp at hfix
      omega
    apply Int.natAbs_dvd_natAbs.mp
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    have cop := (hp.coprime_iff_not_dvd.mpr (mt Int.ofNat_dvd_left.mpr hd)).symm.pow_right (n + 1)
    apply cop.mul_dvd_of_dvd_of_dvd (Int.natAbs_dvd_natAbs.mpr hdt)
    simpa only [Int.natAbs_pow, Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hpow
  · intro h x
    have hdt := (dvd_mul_right _ _).trans h
    have hpt : (p : ℤ) ^ (n + 1) ∣ t := (dvd_mul_left _ _).trans h
    have agree (j : ℕ) (hj : j ∈ S) :
        (x + t) / (p : ℤ) ^ j % p = x / (p : ℤ) ^ j % p := by
      exact digit_fixed hp ((pow_dvd_pow _ (Nat.succ_le_succ (S.le_max' j hj))).trans hpt) _
    have ph (j : ℕ) : phase hp n d (x + t) j = phase hp n d x j := by
      simp only [phase, Int.dvd_add_left hdt]
    constructor
    · intro hx j hj
      simpa only [agree j hj, ph] using hx j hj
    · intro hx j hj
      rw [agree j hj, ph]
      exact hx j hj

/-- Every prime-to-`p` common divisor of the top-level differences is
realized as the prime-to-`p` part of a least positive period (up to sign). -/
theorem attain_period (hp : p.Prime) (hc : A.card = p ^ k) (hs : (levels p A).card = k)
    (hne : (levels p A).Nonempty) {d : ℤ} (hd : ¬ (p : ℤ) ∣ d)
    (hg : ∀ a ∈ A, ∀ b ∈ A, Level p ((levels p A).max' hne) (a - b) → d ∣ a - b) :
    ∃ C, Tiles A C ∧ ∀ t : ℤ, (∀ x : ℤ, x + t ∈ C ↔ x ∈ C) ↔
      d * (p : ℤ) ^ ((levels p A).max' hne + 1) ∣ t := by
  have hD : ({A} : Set (Finset ℤ)).Nonempty := ⟨A, rfl⟩
  obtain ⟨C, hC, hper⟩ := attain_family_period hp hD hne
    (by rintro B (rfl : B = A); rw [hc, hs])
    (by rintro B (rfl : B = A); rfl) hd (by rintro B (rfl : B = A); exact hg)
  exact ⟨C, hC A rfl, hper⟩

end Atlas426.Newman

#print axioms Atlas426.Newman.attain_family_period
#print axioms Atlas426.Newman.attain_period
