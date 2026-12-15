import Universal
import Attainment
import Generator
import Branches
import Cofactor

/-!
# Fundamental periods of simultaneous integer tilings

This extends the individual period classification of Hu, Wang, Wang and Zhu
to a single complement of a possibly infinite family. Necessity uses
digit branching, coprime dilations and least common multiples.
-/

namespace Atlas426.Newman

variable {p k : ℕ} {A : Finset ℤ} {C : Set ℤ} {S : Finset ℕ} {d : ℤ}

/-- An exact positive generator of the group of periods. -/
def Fundamental (C : Set ℤ) (P : ℤ) : Prop :=
  0 < P ∧ ∀ t : ℤ, (∀ x : ℤ, x + t ∈ C ↔ x ∈ C) ↔ P ∣ t

/-- Choose a stride avoiding any prime power missing from a top difference.
At a lower level, at least one of the branches to a third point still
misses that prime power. -/
theorem avoiding_stride (hp : p.Prime) (hc : A.card = p ^ S.card)
    (hs : levels p A = S) (ht : Tiles A C) (hne : S.Nonempty)
    {a b : ℤ} (ha : a ∈ A) (hb : b ∈ A) (hl : Level p (S.max' hne) (a - b))
    {q e : ℕ} (hq : q.Prime) (he : 0 < e) (hbad : ¬ (q : ℤ)^e ∣ a - b) :
    ∃ M : ℤ, ¬ (p : ℤ) ∣ M ∧ ¬ (q : ℤ)^e ∣ M ∧ Separates p S C M := by
  let W (j : ℕ) (u : ℤ) := ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ x - y = (p : ℤ)^j * u
  have pick {j : ℕ} {x y : ℤ} (hx : x ∈ A) (hy : y ∈ A)
      (h : Level p j (x-y)) (hfail : ¬ (q : ℤ)^e ∣ x-y) :
      ∃ u : ℤ, W j u ∧ ¬ (p : ℤ) ∣ u ∧ ¬ (q : ℤ)^e ∣ u := by
    obtain ⟨u,hu,heq⟩ := factor_level h
    refine ⟨u,⟨x,hx,y,hy,sub_ne_zero.mp ((level_iff hp).mp h).1,heq⟩,hu,?_⟩
    intro hdiv
    apply hfail
    rw [heq]
    exact dvd_mul_of_dvd_right hdiv _
  have hw : ∀ j ∈ S, ∃ u : ℤ, W j u ∧ ¬ (p : ℤ) ∣ u ∧ ¬ (q : ℤ)^e ∣ u := by
    intro j hj
    rcases (S.le_max' j hj).eq_or_lt with heq | hlt
    · rw [show j = S.max' hne from heq]
      exact pick ha hb hl hbad
    obtain ⟨c,hc',hac,hbc⟩ := common_lower hp hc (congrArg Finset.card hs)
      ha hb hl (hs.symm ▸ hj) hlt
    by_cases hd : (q : ℤ)^e ∣ a - c
    · apply pick hb hc' hbc
      intro hd'
      exact hbad (by simpa using dvd_sub hd hd')
    · exact pick ha hc' hac hd
  obtain ⟨M,hm,hq',hw'⟩ := choose_stride hp hq he W hw
  refine ⟨M,hm,hq',separates_of_cofactors (k := S.card) hp hm ?_⟩
  intro j hj
  obtain ⟨u,⟨x,hx,y,hy,hne',heq⟩,hu⟩ := hw' j hj
  exact ⟨A,hc,ht,x,hx,y,hy,hne',u,hu,heq⟩

theorem top_divisor (hp : p.Prime) (hc : A.card = p ^ S.card)
    (hs : levels p A = S) (ht : Tiles A C) (hne : S.Nonempty)
    (hfund : Fundamental C (d * (p : ℤ)^(S.max' hne + 1)))
    {a b : ℤ} (ha : a ∈ A) (hb : b ∈ A) (hl : Level p (S.max' hne) (a-b)) :
    d ∣ a - b := by
  apply Int.natAbs_dvd_natAbs.mp
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro q e hq hd
  by_cases he : e = 0
  · simp [he]
  by_contra hbad
  have hbad' : ¬ (q : ℤ)^e ∣ a - b := by
    rwa [← Int.natCast_pow, Int.ofNat_dvd_left]
  obtain ⟨M,_,hm,hsep⟩ := avoiding_stride hp hc hs ht hne ha hb hl hq
    (Nat.pos_of_ne_zero he) hbad'
  have hdM := (hfund.2 _).mp (period_of_separates hp hc ht hne hsep)
  have hdiv := (Int.mul_dvd_mul_iff_right
    (pow_ne_zero (S.max' hne + 1) (Int.ofNat_ne_zero.mpr hp.ne_zero))).mp hdM
  apply hm
  rw [← Int.natCast_pow, Int.ofNat_dvd_left]
  exact hd.trans (Int.natAbs_dvd_natAbs.mpr hdiv)

/-- Every actual complement has a fundamental period with the exact
p-part. No periodicity premise is required. -/
theorem has_fundamental (hp : p.Prime) (hc : A.card = p ^ S.card)
    (hs : levels p A = S) (ht : Tiles A C) (hne : S.Nonempty) :
    ∃ d : ℤ, 0 < d ∧ ¬ (p : ℤ) ∣ d ∧ Fundamental C (d * (p : ℤ)^(S.max' hne + 1)) := by
  obtain ⟨M,hm,hsep⟩ := common_stride (S := S) (k := S.card) (C := C) hp
    (fun j hj => ⟨A,hc,ht,hs.symm ▸ hj⟩)
  have htM := period_of_separates hp hc ht hne hsep
  let n := S.max' hne
  have hpos : (0:ℤ) < (p:ℤ)^(n+1) := pow_pos (by exact_mod_cast hp.pos) _
  have hM : M ≠ 0 := fun h => hm (h ▸ dvd_zero _)
  obtain ⟨P,hP,hgen⟩ := period_generator (mul_ne_zero hM hpos.ne') htM
  obtain ⟨u,hu,he⟩ := factor_level ((level_iff hp).mpr ⟨hP.ne',rfl⟩)
  have hper := (hgen P).mpr (dvd_refl _)
  have hpow : (p:ℤ)^(n+1) ∣ P := by
    obtain ⟨a,ha,b,hb,hl⟩ := (mem_levels hp (A := A)).mp
      (show n ∈ levels p A by rw [hs]; exact S.max'_mem hne)
    have hper' : ∀ x : ℤ, x + u * (p:ℤ)^padicValInt p P ∈ C ↔ x ∈ C := by
      rw [mul_comm u, ← he]
      exact hper
    have hlt := lt_of_period hp hc ht hu hper' ha hb hl
    exact (pow_dvd_pow _ (Nat.succ_le_of_lt hlt)).trans ⟨u,he⟩
  obtain ⟨d,hd⟩ := hpow
  rw [mul_comm] at hd
  have hdM := (hgen _).mp htM
  rw [hd] at hdM
  have hd' := (Int.mul_dvd_mul_iff_right hpos.ne').mp hdM
  have hdpos : 0 < d := by
    by_contra! h
    exact hP.not_ge (hd ▸ mul_nonpos_of_nonpos_of_nonneg h hpos.le)
  refine ⟨d,hdpos,fun h => hm (h.trans hd'),?_⟩
  change Fundamental C (d * (p:ℤ)^(n+1))
  rw [← hd]
  exact ⟨hP,hgen⟩

/-- Full least-period spectrum of a common complement. The family can be
infinite. Only differences at the last occupied position enter the test. -/
theorem family_spectrum (hp : p.Prime) {D : Set (Finset ℤ)} (hD : D.Nonempty)
    (hne : S.Nonempty) (hc : ∀ A ∈ D, A.card = p ^ S.card)
    (hs : ∀ A ∈ D, levels p A = S) (P : ℤ) :
    (∃ C, (∀ A ∈ D, Tiles A C) ∧ Fundamental C P) ↔
      ∃ d : ℤ, 0 < d ∧ ¬ (p : ℤ) ∣ d ∧ P = d * (p : ℤ)^(S.max' hne + 1) ∧
        ∀ A ∈ D, ∀ a ∈ A, ∀ b ∈ A, Level p (S.max' hne) (a-b) → d ∣ a-b := by
  constructor
  · rintro ⟨C,ht,hP⟩
    obtain ⟨A,hA⟩ := hD
    obtain ⟨d,hd,hnd,hf⟩ := has_fundamental hp (hc A hA) (hs A hA) (ht A hA) hne
    have h₁ := (hf.2 _).mp ((hP.2 _).mpr (dvd_refl _))
    have h₂ := (hP.2 _).mp ((hf.2 _).mpr (dvd_refl _))
    refine ⟨d,hd,hnd,le_antisymm (Int.le_of_dvd hf.1 h₂) (Int.le_of_dvd hP.1 h₁),?_⟩
    intro B hB a ha b hb hl
    exact top_divisor hp (hc B hB) (hs B hB) (ht B hB) hne hf ha hb hl
  · rintro ⟨d,hd,hnd,rfl,hg⟩
    obtain ⟨C,ht,hf⟩ := attain_family_period hp hD hne hc hs hnd hg
    exact ⟨C,ht,mul_pos hd (pow_pos (by exact_mod_cast hp.pos) _),hf⟩

/-- Prescribing the same *least* period for each tile separately
already suffices to share a single complement with that least period. -/
theorem simultaneous_period_iff (hp : p.Prime) {D : Set (Finset ℤ)} (hD : D.Nonempty)
    (hne : S.Nonempty) (hc : ∀ A ∈ D, A.card = p ^ S.card)
    (hs : ∀ A ∈ D, levels p A = S) (P : ℤ) :
    (∃ C, (∀ A ∈ D, Tiles A C) ∧ Fundamental C P) ↔
      ∀ A ∈ D, ∃ C, Tiles A C ∧ Fundamental C P := by
  constructor
  · rintro ⟨C,h,hp'⟩ A hA
    exact ⟨C,h A hA,hp'⟩
  · intro h
    obtain ⟨A,hA⟩ := hD
    obtain ⟨C,ht,hP⟩ := h A hA
    obtain ⟨d,hd,hnd,hf⟩ := has_fundamental hp (hc A hA) (hs A hA) ht hne
    have h₁ := (hf.2 _).mp ((hP.2 _).mpr (dvd_refl _))
    have h₂ := (hP.2 _).mp ((hf.2 _).mpr (dvd_refl _))
    have heq := le_antisymm (Int.le_of_dvd hf.1 h₂) (Int.le_of_dvd hP.1 h₁)
    apply (family_spectrum hp ⟨A,hA⟩ hne hc hs P).mpr
    refine ⟨d,hd,hnd,heq,?_⟩
    intro B hB a ha b hb hl
    obtain ⟨C',ht',hf'⟩ := h B hB
    rw [heq] at hf'
    exact top_divisor hp (hc B hB) (hs B hB) ht' hne hf' ha hb hl

end Atlas426.Newman

#print axioms Atlas426.Newman.avoiding_stride
#print axioms Atlas426.Newman.top_divisor
#print axioms Atlas426.Newman.has_fundamental
#print axioms Atlas426.Newman.family_spectrum
#print axioms Atlas426.Newman.simultaneous_period_iff
