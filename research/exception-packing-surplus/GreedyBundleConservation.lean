module
public import FirstEntryAntichain
public import ProblemSpec

@[expose] public section
open scoped BigOperators
open Finset Erdos460 FirstEntryAntichain

namespace GreedyBundleConservation

/-- The first positive owner of a rejected mark. The zero anchor has priority
when present; no earlier accepted positive offset shares a prime. -/
def FirstOwner (z : Bool) (n : ℕ) (A : Finset ℕ) (d b : ℕ) : Prop :=
  0 < b ∧ b < d ∧ d < n ∧ n-b ∈ A ∧ ¬ Nat.Coprime (n-d) (n-b) ∧
    (z = true → Nat.Coprime (n-d) n) ∧
    ∀ e, 0 < e → e < b → n-e ∈ A → Nat.Coprime (n-d) (n-e)

private theorem coprime_gap_one {x y : ℕ} (h : y = x + 1) : Nat.Coprime x y := by
  by_contra hc
  obtain ⟨p,hp,hx,hy⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have hdiv := Nat.dvd_sub hy hx
  rw [show y-x=1 by omega] at hdiv
  exact hp.not_dvd_one hdiv

private theorem first_selected {z : Bool} {n : ℕ} {A : Finset ℕ}
    (hG : Greedy z n A) (hn : 1 < n) : n-1 ∈ A := by
  apply (ProblemSpec.offset_selected_iff hG (by omega) hn).2
  refine ⟨fun _ => coprime_gap_one (by omega), ?_⟩
  intro e he hlt _
  omega

private theorem second_selected_free {n : ℕ} {A : Finset ℕ}
    (hG : Greedy false n A) (hn : 2 < n) : n-2 ∈ A := by
  apply (ProblemSpec.offset_selected_iff hG (by omega) hn).2
  refine ⟨by simp, ?_⟩
  intro e he hlt _
  have heq : e=1 := by omega
  subst e
  exact coprime_gap_one (by omega)

private theorem rough_not_two {n b : ℕ} (hb : 2 ≤ b) (hr : Rough (n-b) b) :
    ¬ 2 ∣ n-b := by
  intro h
  rcases hr with h1 | hp
  · rw [h1] at h
    norm_num at h
  · exact (not_lt_of_ge hb) (hp 2 Nat.prime_two h)

/-- With a rough positive first-owner b≥2, the target translate must be odd:
2 was already spent at zero, one, or two in the actual greedy scan. -/
theorem first_owner_odd {z : Bool} {n d b : ℕ} {A : Finset ℕ}
    (hG : Greedy z n A) (hb : 2 ≤ b) (hr : Rough (n-b) b)
    (ho : FirstOwner z n A d b) : ¬ 2 ∣ n-d := by
  rcases ho with ⟨hbp,hbd,hdn,hsel,hcop,hanchor,hearlier⟩
  intro ht
  have hb2 := rough_not_two hb hr
  have hna : 1 < n := by omega
  by_cases hn2 : 2 ∣ n
  · cases z
    · have hb' : 2 < b := by
        by_contra hnot
        have he : b=2 := by omega
        subst b
        exact hb2 (by omega)
      have hc := hearlier 2 (by omega) hb' (second_selected_free hG (by omega))
      exact (Nat.Prime.not_coprime_iff_dvd.mpr
        ⟨2,Nat.prime_two,ht,by omega⟩) hc
    · exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨2,Nat.prime_two,ht,hn2⟩) (hanchor rfl)
  · have hc := hearlier 1 (by omega) (by omega) (first_selected hG hna)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨2,Nat.prime_two,ht,by omega⟩) hc

/-- Every genuine near first-owner gap at most 4b is exactly twice a distinct
prime factor of the rough owner's translate. In particular it exceeds 2b. -/
theorem near_gap_twice_prime {z : Bool} {n d b : ℕ} {A : Finset ℕ}
    (hG : Greedy z n A) (hb : 2 ≤ b) (hr : Rough (n-b) b)
    (ho : FirstOwner z n A d b) (hd : d ≤ 5*b) :
    ∃ p : ℕ, p.Prime ∧ b<p ∧ p≤2*b ∧ p ∣ n-b ∧ d=b+2*p := by
  have htarget := first_owner_odd hG hb hr ho
  have hroot := rough_not_two hb hr
  rcases ho with ⟨hbp,hbd,hdn,hsel,hcop,hanchor,hearlier⟩
  obtain ⟨p,hp,hpd,hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
  have hbp' : b<p := by
    rcases hr with h1 | hpr
    · rw [h1] at hpb
      exact (hp.not_dvd_one hpb).elim
    · exact hpr p hp hpb
  have hpodd : ¬ 2 ∣ p := by
    intro h
    have he := (hp.dvd_iff_eq Nat.prime_two.ne_one).mp h
    omega
  have hgap : p ∣ d-b := by
    have hh := Nat.dvd_sub hpb hpd
    rwa [show (n-b)-(n-d)=d-b by omega] at hh
  obtain ⟨k,hk⟩ := hgap
  have hkpos : 0<k := by
    by_contra hn
    have hz : k=0 := by omega
    simp [hz] at hk
    omega
  have hklt : k<4 := by
    by_contra hn
    have hh : p*4 ≤ p*k := Nat.mul_le_mul_left p (by omega)
    omega
  have hpmod : p%2=1 := by omega
  have hmod : (p*k)%2=0 := by rw [← hk]; omega
  rw [Nat.mul_mod, hpmod, one_mul, Nat.mod_mod] at hmod
  have hk2 : k=2 := by omega
  subst k
  exact ⟨p,hp,hbp',by omega,hpb,by omega⟩

/-- No near first-entry charge survives through 3b. -/
theorem no_first_owner_through_three {z : Bool} {n d b : ℕ} {A : Finset ℕ}
    (hG : Greedy z n A) (hb : 2 ≤ b) (hr : Rough (n-b) b)
    (hd : d ≤ 3*b) : ¬ FirstOwner z n A d b := by
  intro ho
  obtain ⟨p,_,hbp,_,_,he⟩ := near_gap_twice_prime hG hb hr ho (by omega)
  omega

/-- Only near prime factors of the actual rough owner can supply these targets. -/
def nearLabels (n b : ℕ) : Finset ℕ :=
  (n-b).primeFactors.filter fun p => b<p ∧ p≤2*b

theorem nearLabels_card_le_three {n b : ℕ} (hbn : b<n)
    (hheight : n-b < (b+1)^4) : (nearLabels n b).card ≤ 3 := by
  have hp : (∏ p ∈ nearLabels n b, p) ∣ n-b :=
    dvd_trans (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _))
      (Nat.prod_primeFactors_dvd _)
  have hlo : (b+1)^(nearLabels n b).card ≤ ∏ p ∈ nearLabels n b, p := by
    have hprod : (∏ _ ∈ nearLabels n b,(b+1)) ≤ ∏ p ∈ nearLabels n b,p :=
      Finset.prod_le_prod (s := nearLabels n b) (f := fun _ => b+1) (g := fun p => p)
        (fun p hp => Nat.succ_le_of_lt (Finset.mem_filter.mp hp).2.1)
    simpa only [Finset.prod_const] using hprod
  by_contra hn
  have hc : 4 ≤ (nearLabels n b).card := by omega
  have hh := Nat.pow_le_pow_right (by omega : 0<b+1) hc
  exact (not_le_of_gt hheight) (hh.trans (hlo.trans (Nat.le_of_dvd (by omega) hp)))

/-- Disjoint true first-entry targets in (b,5b] with at most three near labels
cannot spend more reciprocal mass than the owner's own reciprocal. -/
theorem near_bundle_le {z : Bool} {n b : ℕ} {A D : Finset ℕ}
    (hG : Greedy z n A) (hb : 2 ≤ b) (hr : Rough (n-b) b)
    (hD : ∀ d ∈ D, FirstOwner z n A d b ∧ d≤5*b)
    (hcard : (nearLabels n b).card ≤ 3) :
    (∑ d ∈ D, (1:ℝ)/d) ≤ 1/(b:ℝ) := by
  have hlabel (d : ℕ) (hd : d ∈ D) :
      (d-b)/2 ∈ nearLabels n b ∧ d=b+2*((d-b)/2) := by
    obtain ⟨p,hp,hbp,hp2,hpd,he⟩ := near_gap_twice_prime hG hb hr
      (hD d hd).1 (hD d hd).2
    have hbn : b<n := by have := (hD d hd).1; unfold FirstOwner at this; omega
    have hg : (d-b)/2=p := by omega
    rw [hg]
    exact ⟨Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hpd,by omega⟩,hbp,hp2⟩,he⟩
  have hc : D.card ≤ (nearLabels n b).card :=
    Finset.card_le_card_of_injOn (fun d => (d-b)/2)
      (fun d hd => (hlabel d hd).1)
      (fun x hx y hy he => by have h1 := (hlabel x hx).2; have h2 := (hlabel y hy).2; change (x-b)/2=(y-b)/2 at he; omega)
  have hbc : 0 < (b:ℝ) := by exact_mod_cast (by omega : 0<b)
  have hpoint (d : ℕ) (hd : d∈D) : (1:ℝ)/d ≤ 1/(3*(b:ℝ)) := by
    have hdn : 3*b < d := by
      by_contra hn
      exact no_first_owner_through_three hG hb hr (by omega) (hD d hd).1
    have hdr : (3:ℝ)*b ≤ d := by exact_mod_cast hdn.le
    exact one_div_le_one_div_of_le (by positivity) hdr
  calc
    _ ≤ ∑ _ ∈ D, (1:ℝ)/(3*(b:ℝ)) := Finset.sum_le_sum hpoint
    _ = (D.card:ℝ)*(1/(3*(b:ℝ))) := by simp
    _ ≤ 3*(1/(3*(b:ℝ))) := mul_le_mul_of_nonneg_right
      (by exact_mod_cast hc.trans hcard) (by positivity)
    _ = _ := by field_simp

/-- The first-entry certificate implies actual greedy rejection. -/
theorem first_owner_rejected {z : Bool} {n d b : ℕ} {A : Finset ℕ}
    (hG : Greedy z n A) (ho : FirstOwner z n A d b) : n-d ∉ A := by
  rcases ho with ⟨hbp,hbd,hdn,hsel,hcop,_,_⟩
  intro hmem
  exact hcop (((ProblemSpec.offset_selected_iff hG (by omega) hdn).1 hmem).2 b hbp hbd hsel)

/-- Explicit four-label obstruction: no enumeration of the huge greedy set
is required. All earlier offsets, including the anchor, are coprime to each
target. The owner is forced rough, so the certificate works for both conventions. -/
theorem actual_four_label_overload (z : Bool) (A : Finset ℕ)
    (hG : Greedy z 19825869467 A) :
    Rough (19825869467-34) 34 ∧
    (∀ d ∈ ({108,120,156,168} : Finset ℕ),
      FirstOwner z 19825869467 A d 34 ∧ 19825869467-d ∉ A ∧ d≤5*34) ∧
    (1:ℝ)/34 < ∑ d ∈ ({108,120,156,168} : Finset ℕ), (1:ℝ)/d := by
  classical
  have hrough : Rough (19825869467-34) 34 := by
    right
    intro p hp hdiv
    by_contra hn
    have hp35 : p < 35 := by omega
    have hc := (by decide : ∀ k : Fin 35, 2≤k.val →
      Nat.Coprime (19825869467-34) k.val) ⟨p,hp35⟩ hp.two_le
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hdiv,dvd_refl p⟩) hc
  have hsel : 19825869467-34 ∈ A := by
    apply rough_forced hG
    unfold roughSet
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_Ico.mpr (by norm_num), by change Rough (19825869467-34) 34; exact hrough⟩
  have hC : ∀ d ∈ ({108,120,156,168} : Finset ℕ), FirstOwner z 19825869467 A d 34 := by
    intro d hd
    have hh : ¬ Nat.Coprime (19825869467-d) (19825869467-34) ∧
        ∀ e : Fin 34, Nat.Coprime (19825869467-d) (19825869467-e.val) := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> decide
    have hdb : d<169 := by simp at hd; omega
    have hdd : 34<d := by simp at hd; omega
    refine ⟨by decide,hdd,by omega,hsel,hh.1,fun _ => hh.2 ⟨0,by decide⟩,?_⟩
    intro e he heb _
    exact hh.2 ⟨e,heb⟩
  refine ⟨hrough, ?_, ?_⟩
  · intro d hd
    exact ⟨hC d hd,first_owner_rejected hG (hC d hd),by simp at hd; omega⟩
  · norm_num [Finset.sum_insert]

/-- The arithmetic conservation regime turns the genuine first-entry
antichain packing problem into an exact root optimum. All vertices represent
distinct positive offsets of the same endpoint. Fixed points are selected
rough offsets and every nonfixed point is assigned to its actual first owner.
Only the restricted near bundles satisfying the three-label tariff are included. -/
theorem actual_near_antichain_capacity {V : Type*} [Fintype V] [DecidableEq V]
    {z : Bool} {n : ℕ} {A : Finset ℕ}
    (hG : Greedy z n A) (off : V → ℕ) (hoff : Function.Injective off)
    (hvalid : ∀ v, 0<off v ∧ off v<n)
    (f : V → V)
    (hfixed : ∀ v, f v=v ↔ n-off v ∈ A)
    (hrough : ∀ r, f r=r → 2≤off r ∧ Rough (n-off r) (off r))
    (hnear : ∀ v, f v≠v →
      FirstOwner z n A (off v) (off (f v)) ∧ off v≤5*off (f v))
    (hlabel : ∀ r, f r=r → (nearLabels n (off r)).card≤3) :
    Antichain f (Finset.univ.filter fun r => f r=r) ∧
    (∀ C : Finset V, Antichain f C →
      vertexValue (fun v => (1:ℝ)/off v) C ≤
        vertexValue (fun v => (1:ℝ)/off v) (Finset.univ.filter fun r => f r=r)) ∧
    vertexValue (fun v => (1:ℝ)/off v) (Finset.univ.filter fun r => f r=r) ≤
      ProblemSpec.forcedWeight n := by
  classical
  let R := Finset.univ.filter fun r => f r=r
  let w : V → ℝ := fun v => (1:ℝ)/off v
  let m : V → ℝ := fun v => if support f v={v} then w v else 0
  have hmemR (v : V) : v∈R ↔ f v=v := by simp [R]
  have hid (v : V) : f (f v)=f v := by
    by_cases hv : f v=v
    · simp only [hv]
    · exact (hfixed _).2 (hnear v hv).1.2.2.2.1
  have hacyc (x y : V) (hxy : Visits f x y) (hyx : Visits f y x) : x=y := by
    rcases (visits_iff_of_idempotent f hid x y).1 hxy with h | h
    · exact h
    rcases (visits_iff_of_idempotent f hid y x).1 hyx with h' | h'
    · exact h'.symm
    · rw [← h, hid] at h'
      exact h'.symm.trans h
  have hleaf (v : V) (hv : f v≠v) : support f v={v} := by
    ext x
    rw [mem_support,visits_iff_of_idempotent f hid,Finset.mem_singleton]
    constructor
    · rintro (h | h)
      · exact h
      · exact (hv (by rw [← h,hid])).elim
    · exact Or.inl
  have hrootMass (r : V) (hr : r∈R) : PackingSurplus.mass m (support f r) ≤ w r := by
    by_cases hs : support f r={r}
    · simp [hs,PackingSurplus.mass,m]
    · let E := (support f r).erase r
      have hchild (v : V) (hv : v∈E) : f v=r ∧ f v≠v := by
        have hh := Finset.mem_erase.mp hv
        rcases (visits_iff_of_idempotent f hid v r).1 ((mem_support f v r).1 hh.2) with h | h
        · exact (hh.1 h).elim
        · exact ⟨h,fun he => hh.1 (he.symm.trans h)⟩
      let D := E.image off
      have hD : ∀ d∈D, FirstOwner z n A d (off r) ∧ d≤5*off r := by
        intro d hd
        obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hd
        simpa only [(hchild v hv).1] using hnear v (hchild v hv).2
      have htariff := near_bundle_le hG (hrough r ((hmemR r).mp hr)).1
        (hrough r ((hmemR r).mp hr)).2 hD (hlabel r ((hmemR r).mp hr))
      have hsum : (∑ v∈E,m v) = ∑ d∈D,(1:ℝ)/d := by
        rw [Finset.sum_image (fun _ _ _ _ he => hoff he)]
        apply Finset.sum_congr rfl
        intro v hv
        simp [m,w,hleaf v (hchild v hv).2]
      have hself : r∈support f r := (mem_support f r r).2 (visits_refl f r)
      unfold PackingSurplus.mass
      rw [← Finset.sum_erase_add _ _ hself]
      change (∑ v∈E,m v) + m r ≤ w r
      rw [hsum]
      simpa [m,w,hs] using htariff
  have hR : Antichain f R := by
    intro r hr s hs hne hbad
    rcases hbad with h | h
    · rw [visits_iff_of_idempotent f hid,(hmemR r).1 hr] at h
      exact hne (h.elim id id)
    · rw [visits_iff_of_idempotent f hid,(hmemR s).1 hs] at h
      exact hne (h.elim id id).symm
  have hcover : PackingSurplus.covered (R.image (support f)) = Finset.univ := by
    ext v
    simp only [Finset.mem_univ, iff_true, PackingSurplus.covered, Finset.mem_biUnion]
    exact ⟨support f (f v), Finset.mem_image.mpr ⟨f v,(hmemR _).2 (hid v),rfl⟩,
      (mem_support f _ _).2 ((visits_iff_of_idempotent f hid v (f v)).2 (Or.inr rfl))⟩
  obtain ⟨P,B,_,_,hpos,hbest,_,hmax⟩ := exact_antichain_maxima f hacyc m w
    (fun v => by dsimp [m,w]; split <;> positivity)
    (fun v hv => by simp [m,hv]) (fun v hv => by simp [m,hv])
  have hBR : B⊆R := by
    intro v hv
    by_contra hn
    have hf : f v≠v := fun he => hn ((hmemR _).2 he)
    have ht := hpos v hv
    simp [PackingSurplus.mass,m,hleaf v hf] at ht
  have hsur : vertexSurplus f m w B ≤ vertexSurplus f m w R :=
    Finset.sum_le_sum_of_subset_of_nonneg hBR (fun v hv _ => sub_nonneg.mpr (hrootMass v hv))
  have hacct := PackingSurplus.accounting m (optionWeight f m w)
    (antichain_pack f R hR) (fun _ _ => Finset.subset_univ _)
  rw [value_image f hacyc m w, surplus_image f hacyc m w,hcover] at hacct
  simp only [Finset.sdiff_self,PackingSurplus.mass,Finset.sum_empty,sub_zero] at hacct
  have hcmp : ∀ C : Finset V, Antichain f C → vertexValue w C ≤ vertexValue w R := by
    intro C hC
    have ht := hbest C hC
    unfold PackingSurplus.mass at hmax
    linarith
  have hrootSub : R.image (fun r => n-off r) ⊆ roughSet n := by
    intro a ha
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp ha
    unfold roughSet
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ico.mpr (by have ht := hvalid r; omega),?_⟩
    rw [show n-(n-off r)=off r by have ht := hvalid r; omega]
    exact (hrough r ((hmemR _).1 hr)).2
  have hrootVal : vertexValue w R = weight n (R.image fun r => n-off r) := by
    unfold vertexValue weight
    rw [Finset.sum_image (fun x _ y _ he => hoff (by have hx := hvalid x; have hy := hvalid y; omega))]
    apply Finset.sum_congr rfl
    intro r _
    rw [show n-(n-off r)=off r by have := hvalid r; omega]
  refine ⟨hR,hcmp,?_⟩
  rw [hrootVal,ProblemSpec.forcedWeight]
  exact Finset.sum_le_sum_of_subset_of_nonneg hrootSub (fun _ _ _ => by positivity)

end GreedyBundleConservation

#print axioms GreedyBundleConservation.first_owner_odd
#print axioms GreedyBundleConservation.near_gap_twice_prime
#print axioms GreedyBundleConservation.no_first_owner_through_three
#print axioms GreedyBundleConservation.nearLabels_card_le_three
#print axioms GreedyBundleConservation.near_bundle_le
#print axioms GreedyBundleConservation.first_owner_rejected
#print axioms GreedyBundleConservation.actual_four_label_overload
#print axioms GreedyBundleConservation.actual_near_antichain_capacity
