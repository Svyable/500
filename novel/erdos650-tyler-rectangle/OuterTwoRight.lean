import OuterTwoCutReplay

/-! # Right-side two-mark cut
The reverse charge ledger uses last-middle and penultimate-middle marks.
The integer-phase half-step can have only one right mark; it is the sole
extra exception. If both endpoint exceptions occur, their shared boundary
produces an unpayable right-middle cell, removing the last possible label. -/
namespace Tyler650.ThreeMiddle
open Finset Tyler650.WindowSymmetry

def lastMiddle (N d : ℕ) (k : ℤ) : ℤ :=
  2*(N:ℤ)-(k+2*(N:ℤ))%(d:ℤ)

theorem last_middle_base {S : Finset ℕ} {N d : ℕ} {k L : ℤ}
    (hL : 3*(N:ℤ)≤L) (hd : d∈S) (dp : 0<d) (du : d≤N) :
    let b := lastMiddle N d k
    b∈middlePool S N k L ∧ b∈row d k L ∧ 2*(N:ℤ)<b+(d:ℤ) := by
  dsimp only
  let b := lastMiddle N d k
  have dn : 0<(d:ℤ) := by exact_mod_cast dp
  have dN : (d:ℤ)≤N := by exact_mod_cast du
  have hr := Int.emod_nonneg (k+2*(N:ℤ)) dn.ne'
  have hu := Int.emod_lt_of_pos (k+2*(N:ℤ)) dn
  have hb1 : (N:ℤ)<b := by dsimp [b,lastMiddle]; omega
  have hb2 : b≤2*(N:ℤ) := by dsimp [b,lastMiddle]; omega
  have hNext : 2*(N:ℤ)<b+(d:ℤ) := by dsimp [b,lastMiddle]; omega
  have hdiv : (d:ℤ)∣k+b := by
    refine ⟨(k+2*(N:ℤ))/(d:ℤ),?_⟩
    have he := Int.emod_add_mul_ediv (k+2*(N:ℤ)) (d:ℤ)
    dsimp [b,lastMiddle]
    omega
  have hrow : b∈row d k L := mem_row.mpr ⟨by omega,by omega,hdiv⟩
  exact ⟨mem_filter.mpr ⟨row_mem_pool hd hrow,hb1,hb2⟩,hrow,hNext⟩

theorem last_middle_right {S : Finset ℕ} {N d : ℕ} {k : ℤ} {t : Bool}
    (hd : d∈S) (dp : 0<d) (du : d≤N) (ha : ¬IsAligned N d k t) :
    lastMiddle N d k+(d:ℤ)∈rightPool S N k (phaseLength N t) := by
  let b := lastMiddle N d k
  have hb := last_middle_base (k:=k) (phaseLength_ge N t) hd dp du
  have hle := (mem_filter.mp hb.1).2.2
  change b≤2*(N:ℤ) at hle
  have hbNext := hb.2.2
  change 2*(N:ℤ)<b+(d:ℤ) at hbNext
  have dN : (d:ℤ)≤N := by exact_mod_cast du
  have hlt : b+(d:ℤ)<phaseLength N t := by
    cases t
    · simp only [phaseLength]
      by_contra! hh
      have he : d=N := by omega
      have hB : b=2*(d:ℤ) := by omega
      have hdiv : (d:ℤ)∣b := by rw [hB]; exact dvd_mul_left _ _
      have h := dvd_sub (mem_row.mp hb.2.1).2.2 hdiv
      rw [show k+b-b=k by ring] at h
      exact ha ⟨rfl,he,h⟩
    · simp [phaseLength]
      omega
  have hrow := row_next hb.2.1 (by omega) hlt
  exact mem_filter.mpr ⟨row_mem_pool hd hrow,hb.2.2⟩

theorem middle_le_last {S : Finset ℕ} {N d : ℕ} {k L y : ℤ}
    (hL : 3*(N:ℤ)≤L) (hd : d∈S) (dp : 0<d) (du : d≤N)
    (hy : y∈middlePool S N k L) (hyR : y∈row d k L) :
    y≤lastMiddle N d k := by
  have hb := last_middle_base (k:=k) hL hd dp du
  let b := lastMiddle N d k
  have hyN := (mem_filter.mp hy).2.2
  obtain ⟨q,hq⟩ := dvd_sub (mem_row.mp hyR).2.2 (mem_row.mp hb.2.1).2.2
  have hdiff : y-b=(d:ℤ)*q := by
    calc
      _=(k+y)-(k+b) := by ring
      _=_ := hq
  have dn : 0<(d:ℤ) := by exact_mod_cast dp
  change y≤b
  by_contra! hh
  have hqpos : 1≤q := by
    by_contra! hn
    have hh' := mul_nonpos_of_nonneg_of_nonpos dn.le (show q≤0 by omega)
    omega
  have he := mul_le_mul_of_nonneg_left hqpos dn.le
  rw [mul_one] at he
  have hbNext := hb.2.2
  change 2*(N:ℤ)<b+(d:ℤ) at hbNext
  omega

theorem last_middle_prev {S : Finset ℕ} {N d : ℕ} {k L : ℤ}
    (hL : 3*(N:ℤ)≤L) (hd : d∈S) (dp : 0<d) (du : d≤N)
    (hm : MultiMiddle S N d k L) :
    lastMiddle N d k-(d:ℤ)∈middlePool S N k L := by
  let b := lastMiddle N d k
  have hb := last_middle_base (k:=k) hL hd dp du
  obtain ⟨a,ha,c,hc,hac,haR,hcR⟩ := hm
  have hle := middle_le_last hL hd dp du hc hcR
  change c≤b at hle
  have haN := (mem_filter.mp ha).2.1
  have haL := (mem_row.mp haR).1
  obtain ⟨q,hq⟩ := dvd_sub (mem_row.mp hb.2.1).2.2 (mem_row.mp haR).2.2
  have hdiff : b-a=(d:ℤ)*q := by
    calc
      _=(k+b)-(k+a) := by ring
      _=_ := hq
  have dn : 0<(d:ℤ) := by exact_mod_cast dp
  have hqpos : 1≤q := by
    by_contra! hn
    have hh := mul_nonpos_of_nonneg_of_nonpos dn.le (show q≤0 by omega)
    omega
  have hh := mul_le_mul_of_nonneg_left hqpos dn.le
  rw [mul_one] at hh
  have hbN := (mem_filter.mp hb.1).2.2
  have hbL := (mem_row.mp hb.2.1).2.1
  have hrow : b-(d:ℤ)∈row d k L := row_prev hb.2.1 (by omega) (by omega)
  exact mem_filter.mpr ⟨row_mem_pool hd hrow,by omega,by omega⟩

def IsHalfBoundary (N d : ℕ) (k : ℤ) (t : Bool) : Prop :=
  t=false ∧ 2*d=N ∧ (d:ℤ)∣k

theorem short_right_pair {S : Finset ℕ} {N d : ℕ} {k : ℤ} {t : Bool}
    (hd : d∈S) (dp : 0<d) (hs : 2*d≤N)
    (he : ¬IsHalfBoundary N d k t) :
    ∃ a∈rightPool S N k (phaseLength N t),
      a+(d:ℤ)∈rightPool S N k (phaseLength N t) ∧
      a∈row d k (phaseLength N t) ∧ a+(d:ℤ)∈row d k (phaseLength N t) ∧
      a≤2*(N:ℤ)+(d:ℤ) := by
  let b := lastMiddle N d k
  have hL := phaseLength_ge N t
  have hn : d≤N := by omega
  have hb := last_middle_base (k:=k) hL hd dp hn
  have hbN := (mem_filter.mp hb.1).2.2
  change b≤2*(N:ℤ) at hbN
  have hbNext := hb.2.2
  change 2*(N:ℤ)<b+(d:ℤ) at hbNext
  have ds : 2*(d:ℤ)≤N := by exact_mod_cast hs
  have dn : 0<(d:ℤ) := by exact_mod_cast dp
  have hlt : b+2*(d:ℤ)<phaseLength N t := by
    cases t
    · simp only [phaseLength]
      by_contra! hh
      have hdN : 2*d=N := by omega
      have hB : b=4*(d:ℤ) := by omega
      have hbdiv : (d:ℤ)∣b := by rw [hB]; exact dvd_mul_left _ _
      have h := dvd_sub (mem_row.mp hb.2.1).2.2 hbdiv
      rw [show k+b-b=k by ring] at h
      exact he ⟨rfl,hdN,h⟩
    · simp [phaseLength]
      omega
  have hfirst := row_next hb.2.1 (by omega) (by omega)
  have hsecond := row_next hfirst (by omega) (by omega)
  exact ⟨b+(d:ℤ),mem_filter.mpr ⟨row_mem_pool hd hfirst,hb.2.2⟩,
    mem_filter.mpr ⟨row_mem_pool hd hsecond,by omega⟩,hfirst,hsecond,by omega⟩

noncomputable def shortRightLabels (S : Finset ℕ) (N : ℕ) (k : ℤ) (t : Bool) : Finset ℕ := by
  classical
  exact S.filter fun d => 2*d≤N ∧ ¬IsHalfBoundary N d k t

theorem short_right_unique {S : Finset ℕ} {N : ℕ} {k : ℤ} {t : Bool}
    (hright : (rightPool S N k (phaseLength N t)).card≤2)
    (steps : ∀ d∈S, 0<d ∧ d≤N) :
    (shortRightLabels S N k t).card≤1 := by
  classical
  apply card_le_one.mpr
  intro d hd e he
  have hdS := (mem_filter.mp hd).1
  have heS := (mem_filter.mp he).1
  obtain ⟨a,ha,ha',_,_,_⟩ := short_right_pair hdS (steps d hdS).1
    (mem_filter.mp hd).2.1 (mem_filter.mp hd).2.2
  obtain ⟨b,hb,hb',_,_,_⟩ := short_right_pair heS (steps e heS).1
    (mem_filter.mp he).2.1 (mem_filter.mp he).2.2
  have dp : 0<(d:ℤ) := by exact_mod_cast (steps d hdS).1
  have ep : 0<(e:ℤ) := by exact_mod_cast (steps e heS).1
  have hac : ({a,a+(d:ℤ)}:Finset ℤ).card=2 := by
    rw [card_insert_of_notMem (by simp; omega),card_singleton]
  have hEq : ({a,a+(d:ℤ)}:Finset ℤ)=rightPool S N k (phaseLength N t) := by
    apply eq_of_subset_of_card_le
    · intro y hy
      simp only [mem_insert,mem_singleton] at hy
      rcases hy with rfl|rfl <;> assumption
    · rw [hac]
      exact hright
  rw [←hEq] at hb hb'
  simp only [mem_insert,mem_singleton] at hb hb'
  rcases hb with h|h <;> rcases hb' with h'|h' <;> omega

def reverseFirst (N : ℕ) (k : ℤ) (d : ℕ) : ℤ×ℤ :=
  (lastMiddle N d k+(d:ℤ),lastMiddle N d k)

def reverseSecond (N : ℕ) (k : ℤ) (d : ℕ) : ℤ×ℤ :=
  (lastMiddle N d k+(d:ℤ),lastMiddle N d k-(d:ℤ))

/-- Reverse charge counting works in an arbitrary certified target cell set,
so a missing cell can be removed without changing the proof. -/
theorem reverse_charge_to {T X : Finset ℕ} {N : ℕ} {k : ℤ} {P : Finset (ℤ×ℤ)}
    (hT : ∀ d∈T, d≤N) (hX : ∀ d∈X, N<2*d)
    (hFmem : ∀ d∈T, reverseFirst N k d∈P)
    (hGmem : ∀ d∈X, reverseSecond N k d∈P) :
    T.card+X.card≤P.card := by
  classical
  let F := T.image (reverseFirst N k)
  let G := X.image (reverseSecond N k)
  have hF : T.card≤F.card := by
    apply card_le_card_of_injOn (reverseFirst N k)
    · intro d hd
      exact mem_image.mpr ⟨d,hd,rfl⟩
    · intro d hd e he hh
      have h1 := congrArg Prod.fst hh
      have h2 := congrArg Prod.snd hh
      dsimp [reverseFirst] at h1 h2
      omega
  have hG : X.card≤G.card := by
    apply card_le_card_of_injOn (reverseSecond N k)
    · intro d hd
      exact mem_image.mpr ⟨d,hd,rfl⟩
    · intro d hd e he hh
      have h1 := congrArg Prod.fst hh
      have h2 := congrArg Prod.snd hh
      dsimp [reverseSecond] at h1 h2
      omega
  have hDis : Disjoint F G := disjoint_left.mpr (by
    intro p hp hq
    obtain ⟨d,hd,hdp⟩ := mem_image.mp hp
    obtain ⟨e,he,hep⟩ := mem_image.mp hq
    have hh := hdp.trans hep.symm
    have h1 := congrArg Prod.fst hh
    have h2 := congrArg Prod.snd hh
    dsimp [reverseFirst,reverseSecond] at h1 h2
    have h1' := hT d hd
    have h2' := hX e he
    omega)
  have hSub : F∪G⊆P := by
    intro p hp
    rcases mem_union.mp hp with hf|hg
    · obtain ⟨d,hd,rfl⟩ := mem_image.mp hf
      exact hFmem d hd
    · obtain ⟨d,hd,rfl⟩ := mem_image.mp hg
      exact hGmem d hd
  have hCard := card_le_card hSub
  rw [card_union_of_disjoint hDis] at hCard
  omega

theorem half_boundary_marks {S : Finset ℕ} {N d : ℕ} {k : ℤ} {t : Bool}
    (hd : d∈S) (dp : 0<d) (he : IsHalfBoundary N d k t) :
    2*(N:ℤ)∈middlePool S N k (phaseLength N t) ∧
      2*(N:ℤ)+(d:ℤ)∈rightPool S N k (phaseLength N t) := by
  obtain ⟨ht,hdN,hk⟩ := he
  have hn : 2*(d:ℤ)=(N:ℤ) := by exact_mod_cast hdN
  have dn : 0<(d:ℤ) := by exact_mod_cast dp
  have hdiv : (d:ℤ)∣k+2*(N:ℤ) := dvd_add hk (by
    refine ⟨4,?_⟩
    omega)
  have hb : 2*(N:ℤ)∈row d k (phaseLength N t) :=
    mem_row.mpr ⟨by omega,by rw [ht]; simp [phaseLength]; omega,hdiv⟩
  have hrow := row_next hb (by omega) (by rw [ht]; simp [phaseLength]; omega)
  exact ⟨mem_filter.mpr ⟨row_mem_pool hd hb,by omega,le_rfl⟩,
    mem_filter.mpr ⟨row_mem_pool hd hrow,by omega⟩⟩

theorem aligned_middle_mark {S : Finset ℕ} {N d : ℕ} {k : ℤ} {t : Bool}
    (hd : d∈S) (dp : 0<d) (ha : IsAligned N d k t) :
    2*(N:ℤ)∈middlePool S N k (phaseLength N t) := by
  obtain ⟨ht,hdN,hk⟩ := ha
  have dn : 0<(N:ℤ) := by exact_mod_cast (show 0<N by omega)
  have hdiv : (d:ℤ)∣k+2*(N:ℤ) := dvd_add hk (by
    rw [hdN]
    exact dvd_mul_left _ _)
  have hb : 2*(N:ℤ)∈row d k (phaseLength N t) :=
    mem_row.mpr ⟨by omega,by rw [ht]; simp [phaseLength]; omega,hdiv⟩
  exact mem_filter.mpr ⟨row_mem_pool hd hb,by omega,le_rfl⟩

/-- A half-boundary midpoint cannot coexist with any other short step when
the right pool has only two marks. It would force a third right hit. -/
theorem half_boundary_no_short {S : Finset ℕ} {N e f : ℕ} {k : ℤ} {t : Bool}
    (hright : (rightPool S N k (phaseLength N t)).card≤2)
    (heS : e∈S) (ep : 0<e) (he : IsHalfBoundary N e k t)
    (hfS : f∈S) (fp : 0<f) (hfN : 2*f≤N) (hf : ¬IsHalfBoundary N f k t) : False := by
  classical
  have hmarks := half_boundary_marks heS ep he
  obtain ⟨ht,heN,hke⟩ := he
  have en : 0<(e:ℤ) := by exact_mod_cast ep
  have fn : 0<(f:ℤ) := by exact_mod_cast fp
  have hN : 2*(e:ℤ)=(N:ℤ) := by exact_mod_cast heN
  have hfe : f<e := by
    by_contra! hn
    have hEq : f=e := by omega
    exact hf (by rw [hEq]; exact ⟨ht,heN,hke⟩)
  obtain ⟨a,ha,ha',haR,ha'R,_⟩ := short_right_pair hfS fp hfN hf
  let p := 2*(N:ℤ)+(e:ℤ)
  have hp : p∈rightPool S N k (phaseLength N t) := hmarks.2
  have hcard : ({a,a+(f:ℤ)}:Finset ℤ).card=2 := by
    rw [card_insert_of_notMem (by simp; omega),card_singleton]
  have hEq : ({a,a+(f:ℤ)}:Finset ℤ)=rightPool S N k (phaseLength N t) := by
    apply eq_of_subset_of_card_le
    · intro y hy
      simp only [mem_insert,mem_singleton] at hy
      rcases hy with rfl|rfl <;> assumption
    · rw [hcard]
      exact hright
  have hp' := hp
  rw [←hEq] at hp'
  simp only [mem_insert,mem_singleton] at hp'
  rcases hp' with h|h
  · have hpR : p∈row f k (phaseLength N t) := h.symm ▸ haR
    have hnew : p-(f:ℤ)∈row f k (phaseLength N t) := row_prev hpR
      (by dsimp [p]; omega) (by rw [ht]; simp [phaseLength]; dsimp [p]; omega)
    have hm : p-(f:ℤ)∈rightPool S N k (phaseLength N t) :=
      mem_filter.mpr ⟨row_mem_pool hfS hnew,by dsimp [p]; omega⟩
    rw [←hEq] at hm
    simp only [mem_insert,mem_singleton] at hm
    rcases hm with hh|hh <;> omega
  · have hpR : p∈row f k (phaseLength N t) := h.symm ▸ ha'R
    have hnew : p+(f:ℤ)∈row f k (phaseLength N t) := row_next hpR
      (by dsimp [p]; omega) (by rw [ht]; simp [phaseLength]; dsimp [p]; omega)
    have hm : p+(f:ℤ)∈rightPool S N k (phaseLength N t) :=
      mem_filter.mpr ⟨row_mem_pool hfS hnew,by dsimp [p]; omega⟩
    rw [←hEq] at hm
    simp only [mem_insert,mem_singleton] at hm
    rcases hm with hh|hh <;> omega

/-- The right-side cut allows at most fourteen labels. In the endpoint cases,
a certifiably unpayable cell removes the last possible extra label. -/
theorem normalized_two_right_at_most14 {S : Finset ℕ} {N : ℕ} {k : ℤ} {t : Bool}
    (hN : 0<N) (steps : ∀ d∈S, 0<d ∧ d≤N)
    (hPool : (pool S k (phaseLength N t)).card≤15)
    (hright : (rightPool S N k (phaseLength N t)).card≤2) :
    S.card≤14 := by
  classical
  let L := phaseLength N t
  let T := S.filter fun d => N<2*d ∧ ¬IsAligned N d k t
  let U := shortRightLabels S N k t
  let A := S.filter fun d => IsAligned N d k t
  let H := S.filter fun d => IsHalfBoundary N d k t
  let X := mixedSubfamily S T N k L
  let C := T.filter fun d => ¬MultiMiddle S N d k L
  let LP := leftPool S N k L
  let MP := middlePool S N k L
  let RP := rightPool S N k L
  let P := RP ×ˢ MP
  have hL := phaseLength_ge N t
  have hU : U.card≤1 := short_right_unique hright steps
  have hA : A.card≤1 := card_le_one.mpr (by
    intro d hd e he
    have hdN := (mem_filter.mp hd).2.2.1
    have heN := (mem_filter.mp he).2.2.1
    omega)
  have hH : H.card≤1 := card_le_one.mpr (by
    intro d hd e he
    have hdN := (mem_filter.mp hd).2.2.1
    have heN := (mem_filter.mp he).2.2.1
    omega)
  have hFT : ∀ d∈T, reverseFirst N k d∈P := by
    intro d hd
    have hd' := mem_filter.mp hd
    have h := last_middle_base (k:=k) hL hd'.1 (steps d hd'.1).1 (steps d hd'.1).2
    exact mem_product.mpr ⟨last_middle_right hd'.1 (steps d hd'.1).1
      (steps d hd'.1).2 hd'.2.2,h.1⟩
  have hGX : ∀ d∈X, reverseSecond N k d∈P := by
    intro d hd
    have hd' := mem_filter.mp (mem_filter.mp hd).1
    exact mem_product.mpr ⟨last_middle_right hd'.1 (steps d hd'.1).1
      (steps d hd'.1).2 hd'.2.2,
      last_middle_prev hL hd'.1 (steps d hd'.1).1 (steps d hd'.1).2 (mem_filter.mp hd).2⟩
  have hTD : ∀ d∈T, d≤N := fun d hd => (steps d (mem_filter.mp hd).1).2
  have hXD : ∀ d∈X, N<2*d := fun d hd => (mem_filter.mp (mem_filter.mp hd).1).2.1
  have hTX : T.card+X.card≤RP.card*MP.card := by
    have h := reverse_charge_to hTD hXD hFT hGX
    simpa only [P,card_product] using h
  have hC : C.card≤LP.card*RP.card := by
    apply int_triples_outer_bound (B:=MP)
    intro d hd
    have h := mem_filter.mp hd
    have hd' := mem_filter.mp h.1
    exact single_middle_triple hd'.1 (steps d hd'.1).1 (steps d hd'.1).2 h.2 hd'.2.2
  have hTC : T.card≤C.card+X.card := by
    have hc : T⊆C∪X := by
      intro d hd
      by_cases hm : MultiMiddle S N d k L
      · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hd,hm⟩))
      · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hd,hm⟩))
    exact (card_le_card hc).trans (card_union_le C X)
  have hCover : S⊆((T∪U)∪A)∪H := by
    intro d hd
    by_cases ha : IsAligned N d k t
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hd,ha⟩))))
    · by_cases hhalf : IsHalfBoundary N d k t
      · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hd,hhalf⟩))
      · by_cases h : N<2*d
        · exact mem_union.mpr (Or.inl (mem_union.mpr
            (Or.inl (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hd,h,ha⟩))))))
        · exact mem_union.mpr (Or.inl (mem_union.mpr
            (Or.inl (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hd,by omega,hhalf⟩))))))
  have hSum : S.card≤T.card+U.card+A.card+H.card := by
    have h1 := card_le_card hCover
    have h2 := card_union_le T U
    have h3 := card_union_le (T∪U) A
    have h4 := card_union_le ((T∪U)∪A) H
    omega
  have hcard := split_pool_card (S:=S) (N:=N) (k:=k) (L:=L) hN
  change LP.card+MP.card+RP.card=(pool S k L).card at hcard
  change (pool S k L).card≤15 at hPool
  change RP.card≤2 at hright
  by_contra! hn
  have hRight2 : RP.card=2 := by
    by_contra! he
    have hc : RP.card=0 ∨ RP.card=1 := by omega
    rcases hc with h|h
    · rw [h,Nat.zero_mul] at hTX
      rw [h,Nat.mul_zero] at hC
      omega
    · rw [h,Nat.one_mul] at hTX
      rw [h,Nat.mul_one] at hC
      rw [h] at hcard
      omega
  rw [hRight2] at hTX hC hcard
  have hU0 : H.Nonempty → U.card=0 := by
    intro h
    obtain ⟨e,he⟩ := h
    by_contra! hu
    obtain ⟨f,hf⟩ := card_pos.mp (show 0<U.card by omega)
    have heS := (mem_filter.mp he).1
    have hfS := (mem_filter.mp hf).1
    exact half_boundary_no_short hright heS (steps e heS).1 (mem_filter.mp he).2
      hfS (steps f hfS).1 (mem_filter.mp hf).2.1 (mem_filter.mp hf).2.2
  have hHU : H.card+U.card≤1 := by
    by_cases h : H.Nonempty
    · have h0 := hU0 h
      omega
    · have h0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h)
      omega
  have hEx : A.card+H.card+U.card≤2 := by omega
  have ha1 : A.card=1 := by omega
  obtain ⟨d,hd⟩ := card_pos.mp (show 0<A.card by omega)
  have hdS := (mem_filter.mp hd).1
  have hM : 2*(N:ℤ)∈MP := aligned_middle_mark hdS (steps d hdS).1 (mem_filter.mp hd).2
  have hRsmall : ∃ y∈RP, 2*y≤5*(N:ℤ) := by
    by_cases h : H.Nonempty
    · obtain ⟨e,he⟩ := h
      have heS := (mem_filter.mp he).1
      have heN : 2*(e:ℤ)=(N:ℤ) := by exact_mod_cast (mem_filter.mp he).2.2.1
      exact ⟨2*(N:ℤ)+(e:ℤ),(half_boundary_marks heS (steps e heS).1 (mem_filter.mp he).2).2,by omega⟩
    · have h0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h)
      have hu : 0<U.card := by omega
      obtain ⟨f,hf⟩ := card_pos.mp hu
      have hfS := (mem_filter.mp hf).1
      obtain ⟨y,hy,_,_,_,hyLe⟩ := short_right_pair hfS (steps f hfS).1
        (mem_filter.mp hf).2.1 (mem_filter.mp hf).2.2
      have hfN : 2*(f:ℤ)≤(N:ℤ) := by exact_mod_cast (mem_filter.mp hf).2.1
      exact ⟨y,hy,by omega⟩
  obtain ⟨y,hy,hyLe⟩ := hRsmall
  let p : ℤ×ℤ := (y,2*(N:ℤ))
  have hp : p∈P := mem_product.mpr ⟨hy,hM⟩
  have hfErase : ∀ f∈T, reverseFirst N k f∈P.erase p := by
    intro f hf
    refine mem_erase.mpr ⟨?_,hFT f hf⟩
    intro heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    dsimp [reverseFirst,p] at h1 h2
    have hlong := (mem_filter.mp hf).2.1
    omega
  have hgErase : ∀ f∈X, reverseSecond N k f∈P.erase p := by
    intro f hf
    refine mem_erase.mpr ⟨?_,hGX f hf⟩
    intro heq
    have h2 := congrArg Prod.snd heq
    dsimp [reverseSecond,p] at h2
    have hlong := (mem_filter.mp (mem_filter.mp hf).1).2.1
    have hfS := (mem_filter.mp (mem_filter.mp hf).1).1
    have h := last_middle_base (k:=k) hL hfS (steps f hfS).1 (steps f hfS).2
    have h2bound := (mem_filter.mp h.1).2.2
    omega
  have hcut := reverse_charge_to hTD hXD hfErase hgErase
  rw [card_erase_of_mem hp] at hcut
  change T.card+X.card≤P.card-1 at hcut
  dsimp [P] at hcut
  rw [card_product,hRight2] at hcut
  omega

theorem actual_two_right_at_most14 {S M : Finset ℕ} {N : ℕ} {x : ℝ}
    (hx : 1≤x) (hN : 0<N) (steps : ∀ d∈S, 0<d ∧ d≤N)
    (marks : ∀ m : ℕ, m∈M ↔ x<(m:ℝ) ∧ (m:ℝ)<x+3*(N:ℝ) ∧ ∃ d∈S, d∣m)
    (hPool : M.card≤15)
    (hright : (M.filter fun (m : ℕ) => x+2*(N:ℝ)<(m:ℝ)).card≤2) :
    S.card≤14 := by
  classical
  obtain ⟨k,t,hphase⟩ := phase_exists x
  have hPC := actual_pool_card hx hphase marks
  have hrEq (m : ℕ) : x+2*(N:ℝ)<(m:ℝ) ↔ 2*(N:ℤ)<(m:ℤ)-k := by
    cases t
    · change x=(k:ℝ) at hphase
      rw [hphase]
      constructor
      · intro h
        have h' : k+2*(N:ℤ)<(m:ℤ) := by exact_mod_cast h
        omega
      · intro h
        have h' : k+2*(N:ℤ)<(m:ℤ) := by omega
        exact_mod_cast h'
    · change (k:ℝ)<x ∧ x<(k:ℝ)+1 at hphase
      constructor
      · intro h
        have h' : (k:ℝ)+2*(N:ℝ)<(m:ℝ) := by linarith [hphase.1,h]
        have h'' : k+2*(N:ℤ)<(m:ℤ) := by exact_mod_cast h'
        omega
      · intro h
        have h' : k+2*(N:ℤ)+1≤(m:ℤ) := by omega
        have h'' : (k:ℝ)+2*(N:ℝ)+1≤(m:ℝ) := by exact_mod_cast h'
        linarith [hphase.2]
  have hImg : (M.filter fun (m : ℕ) => x+2*(N:ℝ)<(m:ℝ)).image
      (fun m : ℕ => (m:ℤ)-k)=rightPool S N k (phaseLength N t) := by
    ext y
    constructor
    · intro hy
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hy
      obtain ⟨hm,hr⟩ := mem_filter.mp hm
      refine mem_filter.mpr ⟨?_,(hrEq m).mp hr⟩
      rw [←actual_pool_image hx hphase marks]
      exact mem_image.mpr ⟨m,hm,rfl⟩
    · intro hy
      obtain ⟨hy,hr⟩ := mem_filter.mp hy
      rw [←actual_pool_image hx hphase marks] at hy
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨m,mem_filter.mpr ⟨hm,(hrEq m).mpr hr⟩,rfl⟩
  have hright' : (rightPool S N k (phaseLength N t)).card≤2 := by
    rw [←hImg,card_image_of_injective]
    · exact hright
    · intro a b he
      change (a:ℤ)-k=(b:ℤ)-k at he
      omega
  exact normalized_two_right_at_most14 hN steps (by rw [←hPC]; exact hPool) hright'

#print axioms half_boundary_no_short
#print axioms last_middle_base
#print axioms last_middle_right
#print axioms last_middle_prev
#print axioms short_right_unique
#print axioms reverse_charge_to
#print axioms normalized_two_right_at_most14
#print axioms actual_two_right_at_most14
end Tyler650.ThreeMiddle
