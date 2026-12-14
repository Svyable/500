module

public import ReflectionLedger

@[expose] public section

namespace TrifferenceIntegrated
@[expose] public section

open Finset BigOperators TrifferenceIncidence

abbrev ShortWord := Fin 5 → Fin 3

def kept (C : Finset Word) (i : Fin 6) (z : Fin 3) : Finset Word :=
  C.filter fun a => a i ≠ z

def eraseWord (i : Fin 6) (w : Word) : ShortWord := fun j => w (i.succAbove j)

def projection (C : Finset Word) (i : Fin 6) (z : Fin 3) : Finset ShortWord :=
  (kept C i z).image (eraseWord i)

def ShortTrifferent (C : Finset ShortWord) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, a ≠ b → a ≠ c → b ≠ c →
    ∃ i, a i ≠ b i ∧ a i ≠ c i ∧ b i ≠ c i

private theorem two_symbols :
    ∀ z a b c : Fin 3, a ≠ z → b ≠ z → c ≠ z → ¬ (a ≠ b ∧ a ≠ c ∧ b ≠ c) := by
  decide

theorem projection_trifferent {C : Finset Word} (tr : Trifferent C) (i : Fin 6) (z : Fin 3) :
    ShortTrifferent (projection C i z) := by
  intro a ha b hb c hc hab hac hbc
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨j, hj⟩ := tr u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1
    w (Finset.mem_filter.mp hw).1 (fun e => hab (congrArg _ e))
    (fun e => hac (congrArg _ e)) (fun e => hbc (congrArg _ e))
  have ne : j ≠ i := by
    intro e
    subst j
    exact two_symbols z (u i) (v i) (w i) (Finset.mem_filter.mp hu).2
      (Finset.mem_filter.mp hv).2 (Finset.mem_filter.mp hw).2 hj
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq ne
  exact ⟨k, hj⟩

theorem erase_injOn {C : Finset Word} (tr : Trifferent C) (i : Fin 6) (z : Fin 3)
    (big : 3 ≤ (kept C i z).card) : Set.InjOn (eraseWord i) (kept C i z : Set Word) := by
  intro u hu v hv equiv
  by_contra hne
  change u ∈ kept C i z at hu
  change v ∈ kept C i z at hv
  have p : (((kept C i z).erase u).erase v).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨fun e => hne e.symm, hv⟩),
      Finset.card_erase_of_mem hu]
    omega
  obtain ⟨w, hw⟩ := p
  obtain ⟨wv, hwu⟩ := Finset.mem_erase.mp hw
  obtain ⟨wu, wmem⟩ := Finset.mem_erase.mp hwu
  obtain ⟨j, hj⟩ := tr u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1
    w (Finset.mem_filter.mp wmem).1 hne wu.symm wv.symm
  by_cases e : j = i
  · subst j
    exact two_symbols z (u i) (v i) (w i) (Finset.mem_filter.mp hu).2
      (Finset.mem_filter.mp hv).2 (Finset.mem_filter.mp wmem).2 hj
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq e
    exact hj.1 (congrFun equiv k)

theorem balanced_of_short_bound {C : Finset Word} (hC : C.card = 15)
    (tr : Trifferent C) (upper : ∀ M : Finset ShortWord, ShortTrifferent M → M.card ≤ 10) :
    Balanced C := by
  classical
  have hkeep (i : Fin 6) (z : Fin 3) : (kept C i z).card ≤ 10 := by
    by_cases h : 3 ≤ (kept C i z).card
    · have bound := upper (projection C i z) (projection_trifferent tr i z)
      unfold projection at bound
      rw [Finset.card_image_of_injOn (erase_injOn tr i z h)] at bound
      exact bound
    · omega
  have hmin (i : Fin 6) (z : Fin 3) : 5 ≤ (fiber C i z).card := by
    have h := Finset.card_filter_add_card_filter_not (s := C) (p := fun a => a i = z)
    change (fiber C i z).card + (kept C i z).card = C.card at h
    rw [hC] at h
    have := hkeep i z
    omega
  refine ⟨hC, fun i z => ?_⟩
  have sumFibers : (∑ w : Fin 3, (fiber C i w).card) = 15 := by
    rw [← hC]
    simp only [fiber, Finset.card_filter]
    rw [Finset.sum_comm]
    simp
  have u := hmin i 0
  have v := hmin i 1
  have w := hmin i 2
  rw [Fin.sum_univ_three] at sumFibers
  fin_cases z
  · change (fiber C i 0).card = 5; omega
  · change (fiber C i 1).card = 5; omega
  · change (fiber C i 2).card = 5; omega

end TrifferenceIntegrated

#print axioms TrifferenceIntegrated.projection_trifferent
#print axioms TrifferenceIntegrated.erase_injOn
#print axioms TrifferenceIntegrated.balanced_of_short_bound


namespace TrifferenceIntegrated
open Finset BigOperators TrifferenceIncidence

def shortDist (a b : ShortWord) : ℕ := ∑ j, if a j = b j then 0 else 1

def shortPairs (C : Finset ShortWord) : Finset (ShortWord × ShortWord) :=
  (C ×ˢ C).filter fun p => p.1 ≠ p.2

def shortScore (C : Finset ShortWord) : ℕ :=
  ∑ p ∈ shortPairs C, dualWeight (shortDist p.1 p.2)

private theorem distance_erasure (i : Fin 6) (a b : Word) :
    shortDist (eraseWord i a) (eraseWord i b) =
      TrifferenceIncidence.dist a b - diff a b i := by
  have e : (Finset.univ : Finset (Fin 5)).map i.succAboveEmb = Finset.univ.erase i := by
    ext j
    simp [Fin.exists_succAbove_eq_iff]
  have h := erased_distance a b i
  rw [← e, Finset.sum_map] at h
  exact h

private theorem pair_projection (C : Finset Word) (i : Fin 6) (z : Fin 3)
    (inj : Set.InjOn (eraseWord i) (kept C i z : Set Word)) :
    ((pairs (kept C i z)).image (fun p => (eraseWord i p.1, eraseWord i p.2))) =
      shortPairs (projection C i z) := by
  ext p
  constructor
  · intro hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hpair, hne⟩ := Finset.mem_filter.mp hq
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpair
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_image.mpr ⟨q.1,h1,rfl⟩, Finset.mem_image.mpr ⟨q.2,h2,rfl⟩⟩,
      fun eq => hne (inj h1 h2 eq)⟩
  · intro hp
    obtain ⟨hpair, hne⟩ := Finset.mem_filter.mp hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpair
    obtain ⟨a, ha, e1⟩ := Finset.mem_image.mp h1
    obtain ⟨b, hb, e2⟩ := Finset.mem_image.mp h2
    refine Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨ha, hb⟩, ?_⟩, Prod.ext e1 e2⟩
    exact fun e => hne (e1.symm.trans ((congrArg (eraseWord i) e).trans e2))

theorem projection_score {C : Finset Word} (tr : Trifferent C) (i : Fin 6) (z : Fin 3)
    (big : 3 ≤ (kept C i z).card) :
    projectedSum (pairs C) dualWeight i z = shortScore (projection C i z) := by
  classical
  have inj := erase_injOn tr i z big
  have injPair : Set.InjOn (fun p : Word × Word => (eraseWord i p.1, eraseWord i p.2))
      (pairs (kept C i z) : Set (Word × Word)) := by
    intro u hu v hv eq
    have hu' := Finset.mem_product.mp (Finset.mem_filter.mp hu).1
    have hv' := Finset.mem_product.mp (Finset.mem_filter.mp hv).1
    exact Prod.ext (inj hu'.1 hv'.1 (congrArg Prod.fst eq)) (inj hu'.2 hv'.2 (congrArg Prod.snd eq))
  have keepPair : (pairs C).filter (fun p => z ≠ p.1 i ∧ z ≠ p.2 i) = pairs (kept C i z) := by
    ext p
    simp only [pairs, kept, Finset.mem_filter, Finset.mem_product]
    tauto
  unfold shortScore projectedSum pairPay
  rw [← Finset.sum_filter, keepPair, ← pair_projection C i z inj,
    Finset.sum_image (f := fun p : ShortWord × ShortWord => dualWeight (shortDist p.1 p.2)) injPair]
  apply Finset.sum_congr rfl
  intro p _
  rw [distance_erasure]

def LengthFiveCertificate : Prop :=
  ∀ M : Finset ShortWord, ShortTrifferent M →
    M.card ≤ 10 ∧ (M.card = 10 → (∀ i z, (M.filter fun w => w i = z).card ≤ 5) →
      shortScore M ≤ 3210)

theorem no_fifteen_of_lengthFive (cert : LengthFiveCertificate) {C : Finset Word}
    (size : C.card = 15) (tr : Trifferent C) : False := by
  have bal := balanced_of_short_bound size tr (fun M hm => (cert M hm).1)
  obtain ⟨i, z, overflow⟩ := mirror_overflow bal tr
  have count : (kept C i z).card = 10 := by
    have h := Finset.card_filter_add_card_filter_not (s := C) (p := fun a => a i = z)
    change (fiber C i z).card + (kept C i z).card = C.card at h
    rw [bal.2 i z, size] at h
    omega
  have big : 3 ≤ (kept C i z).card := count.symm ▸ (by decide : 3 ≤ 10)
  have sz : (projection C i z).card = 10 := by
    unfold projection
    rwa [Finset.card_image_of_injOn (erase_injOn tr i z big)]
  have fibers (j : Fin 5) (s : Fin 3) :
      ((projection C i z).filter fun w => w j = s).card ≤ 5 := by
    have inc : ((projection C i z).filter fun w => w j = s) ⊆
        (fiber C (i.succAbove j) s).image (eraseWord i) := by
      intro w hw
      obtain ⟨hproj, heq⟩ := Finset.mem_filter.mp hw
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hproj
      exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1, heq⟩, rfl⟩
    exact (Finset.card_le_card inc).trans (Finset.card_image_le.trans (bal.2 _ _).le)
  rw [projection_score tr i z big] at overflow
  exact (not_lt_of_ge ((cert _ (projection_trifferent tr i z)).2 sz fibers)) overflow

theorem lengthSix_cap_of_lengthFive (cert : LengthFiveCertificate) {C : Finset Word}
    (tr : Trifferent C) : C.card ≤ 14 := by
  by_contra! h
  obtain ⟨S, sub, hs⟩ := Finset.exists_subset_card_eq (s := C) (n := 15) (by omega)
  apply no_fifteen_of_lengthFive cert hs
  intro a ha b hb c hc hab hac hbc
  exact tr a (sub ha) b (sub hb) c (sub hc) hab hac hbc

end TrifferenceIntegrated

#print axioms TrifferenceIntegrated.projection_score
#print axioms TrifferenceIntegrated.no_fifteen_of_lengthFive
#print axioms TrifferenceIntegrated.lengthSix_cap_of_lengthFive
