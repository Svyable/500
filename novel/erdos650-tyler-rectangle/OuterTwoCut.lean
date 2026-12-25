import ThreeMiddleCompleteReplay

/-! # Outer-two charge cut
A long label pays its last-left/first-middle pair and, when mixed, its
last-left/second-middle pair. The two tariffs are disjoint because doubling
a long step exceeds N. A small left inventory allows at most one short label.
This excludes every sixteen-label window with at most two left marks. -/
namespace Tyler650.ThreeMiddle
open Finset Tyler650.WindowSymmetry

def firstMiddle (N d : ℕ) (k : ℤ) : ℤ :=
  (N:ℤ)+(d:ℤ)-(k+(N:ℤ))%(d:ℤ)

theorem first_middle_spec {S : Finset ℕ} {N d : ℕ} {k L : ℤ}
    (hL : 3*(N:ℤ)≤L) (hd : d∈S) (dp : 0<d) (du : d≤N) :
    let b := firstMiddle N d k
    b∈middlePool S N k L ∧ b∈row d k L ∧
      b-(d:ℤ)∈leftPool S N k L ∧ b-(d:ℤ)∈row d k L := by
  dsimp only
  have dn : 0<(d:ℤ) := by exact_mod_cast dp
  have dN : (d:ℤ)≤N := by exact_mod_cast du
  let b := firstMiddle N d k
  have hr := Int.emod_nonneg (k+(N:ℤ)) dn.ne'
  have hu := Int.emod_lt_of_pos (k+(N:ℤ)) dn
  have hb1 : (N:ℤ)<b := by dsimp [b,firstMiddle]; omega
  have hb2 : b≤2*(N:ℤ) := by dsimp [b,firstMiddle]; omega
  have hp : b-(d:ℤ)≤(N:ℤ) := by dsimp [b,firstMiddle]; omega
  have hdiv : (d:ℤ)∣k+b := by
    refine ⟨(k+(N:ℤ))/(d:ℤ)+1,?_⟩
    have he := Int.emod_add_mul_ediv (k+(N:ℤ)) (d:ℤ)
    dsimp [b,firstMiddle]
    rw [mul_add,mul_one]
    omega
  have hrow : b∈row d k L := mem_row.mpr ⟨by omega,by omega,hdiv⟩
  have hprev : b-(d:ℤ)∈row d k L := row_prev hrow (by omega) (by omega)
  exact ⟨mem_filter.mpr ⟨row_mem_pool hd hrow,hb1,hb2⟩,hrow,
    mem_filter.mpr ⟨row_mem_pool hd hprev,hp⟩,hprev⟩

theorem first_middle_le {S : Finset ℕ} {N d : ℕ} {k L y : ℤ}
    (hL : 3*(N:ℤ)≤L) (hd : d∈S) (dp : 0<d) (du : d≤N)
    (hy : y∈middlePool S N k L) (hyR : y∈row d k L) :
    firstMiddle N d k≤y := by
  have hs := first_middle_spec (k:=k) hL hd dp du
  let b := firstMiddle N d k
  have hb := (mem_filter.mp hs.2.2.1).2
  have hyN := (mem_filter.mp hy).2.1
  obtain ⟨q,hq⟩ := dvd_sub (mem_row.mp hyR).2.2 (mem_row.mp hs.2.1).2.2
  have hdiff : y-b=(d:ℤ)*q := by
    calc
      _=(k+y)-(k+b) := by ring
      _=_ := hq
  have dn : 0<(d:ℤ) := by exact_mod_cast dp
  change b≤y
  by_contra! hh
  have hqneg : q≤ -1 := by
    by_contra! hn
    have hh' := mul_nonneg dn.le (show 0≤q by omega)
    omega
  have he := mul_le_mul_of_nonneg_left hqneg dn.le
  rw [mul_neg,mul_one] at he
  change b-(d:ℤ)≤(N:ℤ) at hb
  omega

/-- A mixed row pays a second middle mark after its first. -/
theorem first_middle_second {S : Finset ℕ} {N d : ℕ} {k L : ℤ}
    (hL : 3*(N:ℤ)≤L) (hd : d∈S) (dp : 0<d) (du : d≤N)
    (hm : MultiMiddle S N d k L) :
    firstMiddle N d k+(d:ℤ)∈middlePool S N k L := by
  let b := firstMiddle N d k
  have hb := first_middle_spec (k:=k) hL hd dp du
  obtain ⟨a,ha,c,hc,hac,haR,hcR⟩ := hm
  have hle := first_middle_le hL hd dp du ha haR
  change b≤a at hle
  have hcl := (mem_filter.mp hc).2.2
  have hcL := (mem_row.mp hcR).2.1
  obtain ⟨q,hq⟩ := dvd_sub (mem_row.mp hcR).2.2 (mem_row.mp hb.2.1).2.2
  have hdiff : c-b=(d:ℤ)*q := by
    calc
      _=(k+c)-(k+b) := by ring
      _=_ := hq
  have dn : 0<(d:ℤ) := by exact_mod_cast dp
  have hqpos : 1≤q := by
    by_contra! hn
    have hh := mul_nonpos_of_nonneg_of_nonpos dn.le (show q≤0 by omega)
    omega
  have hh := mul_le_mul_of_nonneg_left hqpos dn.le
  rw [mul_one] at hh
  have hbN := (mem_filter.mp hb.1).2.1
  have hrow : b+(d:ℤ)∈row d k L := row_next hb.2.1 (by omega) (by omega)
  exact mem_filter.mpr ⟨row_mem_pool hd hrow,by omega,by omega⟩

theorem short_left_pair {S : Finset ℕ} {N d : ℕ} {k L : ℤ}
    (hL : 3*(N:ℤ)≤L) (hd : d∈S) (dp : 0<d) (hs : 2*d≤N) :
    ∃ a∈leftPool S N k L, a+(d:ℤ)∈leftPool S N k L := by
  have dn : 0<(d:ℤ) := by exact_mod_cast dp
  have ds : 2*(d:ℤ)≤N := by exact_mod_cast hs
  let a := (d:ℤ)-k%(d:ℤ)
  have hr := Int.emod_nonneg k dn.ne'
  have hu := Int.emod_lt_of_pos k dn
  have aPos : 0<a := by dsimp [a]; omega
  have aLe : a≤(d:ℤ) := by dsimp [a]; omega
  have hdiv : (d:ℤ)∣k+a := by
    refine ⟨k/(d:ℤ)+1,?_⟩
    have he := Int.emod_add_mul_ediv k (d:ℤ)
    dsimp [a]
    rw [mul_add,mul_one]
    omega
  have hrow : a∈row d k L := mem_row.mpr ⟨aPos,by omega,hdiv⟩
  have hrow' : a+(d:ℤ)∈row d k L := row_next hrow (by omega) (by omega)
  exact ⟨a,mem_filter.mpr ⟨row_mem_pool hd hrow,by omega⟩,
    mem_filter.mpr ⟨row_mem_pool hd hrow',by omega⟩⟩

theorem short_left_unique {S : Finset ℕ} {N : ℕ} {k L : ℤ}
    (hL : 3*(N:ℤ)≤L) (hleft : (leftPool S N k L).card≤2)
    (steps : ∀ d∈S, 0<d ∧ d≤N) :
    (S.filter fun d => 2*d≤N).card≤1 := by
  classical
  apply card_le_one.mpr
  intro d hd e he
  obtain ⟨a,ha,ha'⟩ := short_left_pair hL (mem_filter.mp hd).1
    (steps d (mem_filter.mp hd).1).1 (mem_filter.mp hd).2
  obtain ⟨b,hb,hb'⟩ := short_left_pair hL (mem_filter.mp he).1
    (steps e (mem_filter.mp he).1).1 (mem_filter.mp he).2
  have dp : 0<(d:ℤ) := by exact_mod_cast (steps d (mem_filter.mp hd).1).1
  have ep : 0<(e:ℤ) := by exact_mod_cast (steps e (mem_filter.mp he).1).1
  have hac : ({a,a+(d:ℤ)}:Finset ℤ).card=2 := by
    rw [card_insert_of_notMem (by simp; omega),card_singleton]
  have hEq : ({a,a+(d:ℤ)}:Finset ℤ)=leftPool S N k L := by
    apply eq_of_subset_of_card_le
    · intro y hy
      simp only [mem_insert,mem_singleton] at hy
      rcases hy with rfl|rfl <;> assumption
    · rw [hac]
      exact hleft
  rw [←hEq] at hb hb'
  simp only [mem_insert,mem_singleton] at hb hb'
  rcases hb with h|h <;> rcases hb' with h'|h' <;> omega

/-- Distinct centered steps pay distinct pairs of outer endpoints. -/
theorem int_triples_outer_bound {A B C : Finset ℤ} {T : Finset ℕ}
    (single : ∀ d∈T, ∃ b∈B, b-(d:ℤ)∈A ∧ b+(d:ℤ)∈C) :
    T.card≤A.card*C.card := by
  classical
  let b : ℕ→ℤ := fun d => if hd : d∈T then Classical.choose (single d hd) else 0
  have hb (d : ℕ) (hd : d∈T) : b d∈B ∧ b d-(d:ℤ)∈A ∧ b d+(d:ℤ)∈C := by
    simp only [b,dif_pos hd]
    exact Classical.choose_spec (single d hd)
  rw [←card_product]
  refine card_le_card_of_injOn (fun d => (b d-(d:ℤ),b d+(d:ℤ))) ?_ ?_
  · intro d hd
    exact mem_product.mpr ⟨(hb d hd).2.1,(hb d hd).2.2⟩
  · intro d hd e he hh
    have h1 := congrArg Prod.fst hh
    have h2 := congrArg Prod.snd hh
    dsimp at h1 h2
    omega

noncomputable def mixedSubfamily (S T : Finset ℕ) (N : ℕ) (k L : ℤ) : Finset ℕ := by
  classical
  exact T.filter fun d => MultiMiddle S N d k L

/-- A long label pays one left-middle cell, and each long mixed label pays a
second disjoint cell. The argument uses only the strict inequality N<2d. -/
theorem long_left_charges {S : Finset ℕ} {N : ℕ} {k L : ℤ}
    (hL : 3*(N:ℤ)≤L) (steps : ∀ d∈S, 0<d ∧ d≤N) :
    let T := S.filter fun d => N<2*d
    let X := mixedSubfamily S T N k L
    T.card+X.card≤(leftPool S N k L).card*(middlePool S N k L).card := by
  classical
  dsimp only
  let T := S.filter fun d => N<2*d
  let X := mixedSubfamily S T N k L
  let f : ℕ→ℤ×ℤ := fun d => (firstMiddle N d k-(d:ℤ),firstMiddle N d k)
  let g : ℕ→ℤ×ℤ := fun d => (firstMiddle N d k-(d:ℤ),firstMiddle N d k+(d:ℤ))
  let F := T.image f
  let G := X.image g
  let P := leftPool S N k L ×ˢ middlePool S N k L
  have hF : T.card≤F.card := by
    apply card_le_card_of_injOn f
    · intro d hd
      exact mem_image.mpr ⟨d,hd,rfl⟩
    · intro d hd e he hh
      have h1 := congrArg Prod.fst hh
      have h2 := congrArg Prod.snd hh
      dsimp [f] at h1 h2
      omega
  have hG : X.card≤G.card := by
    apply card_le_card_of_injOn g
    · intro d hd
      exact mem_image.mpr ⟨d,hd,rfl⟩
    · intro d hd e he hh
      have h1 := congrArg Prod.fst hh
      have h2 := congrArg Prod.snd hh
      dsimp [g] at h1 h2
      omega
  have hDis : Disjoint F G := disjoint_left.mpr (by
    intro p hp hq
    obtain ⟨d,hd,hdp⟩ := mem_image.mp hp
    obtain ⟨e,he,hep⟩ := mem_image.mp hq
    have hh := hdp.trans hep.symm
    have h1 := congrArg Prod.fst hh
    have h2 := congrArg Prod.snd hh
    dsimp [f,g] at h1 h2
    have de : N<2*e := (mem_filter.mp (mem_filter.mp he).1).2
    have du := (steps d (mem_filter.mp hd).1).2
    omega)
  have hSub : F∪G⊆P := by
    intro p hp
    rcases mem_union.mp hp with hf|hg
    · obtain ⟨d,hd,rfl⟩ := mem_image.mp hf
      have hdS := (mem_filter.mp hd).1
      have h := first_middle_spec (k:=k) hL hdS (steps d hdS).1 (steps d hdS).2
      exact mem_product.mpr ⟨h.2.2.1,h.1⟩
    · obtain ⟨d,hd,rfl⟩ := mem_image.mp hg
      have hdS := (mem_filter.mp (mem_filter.mp hd).1).1
      have h := first_middle_spec (k:=k) hL hdS (steps d hdS).1 (steps d hdS).2
      have h2 := first_middle_second hL hdS (steps d hdS).1 (steps d hdS).2
        (mem_filter.mp hd).2
      exact mem_product.mpr ⟨h.2.2.1,h2⟩
  have hCard := card_le_card hSub
  rw [card_union_of_disjoint hDis] at hCard
  change F.card+G.card≤P.card at hCard
  dsimp [P] at hCard
  rw [card_product] at hCard
  change T.card+X.card≤_
  omega

theorem split_pool_card {S : Finset ℕ} {N : ℕ} {k L : ℤ}
    (hN : 0<N) :
    (leftPool S N k L).card+(middlePool S N k L).card+(rightPool S N k L).card =
      (pool S k L).card := by
  classical
  let A := leftPool S N k L
  let B := middlePool S N k L
  let C := rightPool S N k L
  have hn : 0<(N:ℤ) := by exact_mod_cast hN
  have hAB : Disjoint A B := disjoint_left.mpr (by
    intro y hy hz
    have h1 := (mem_filter.mp hy).2
    have h2 := (mem_filter.mp hz).2.1
    omega)
  have hAC : Disjoint (A∪B) C := disjoint_left.mpr (by
    intro y hy hz
    have h3 := (mem_filter.mp hz).2
    rcases mem_union.mp hy with hy|hy
    · have h1 := (mem_filter.mp hy).2
      omega
    · have h2 := (mem_filter.mp hy).2.2
      omega)
  have hUnion : (A∪B)∪C=pool S k L := by
    ext y
    simp only [A,B,C,leftPool,middlePool,rightPool,mem_union,mem_filter]
    constructor
    · rintro ((⟨hy,_⟩|⟨hy,_,_⟩)|⟨hy,_⟩) <;> exact hy
    · intro hy
      by_cases ha : y≤(N:ℤ)
      · exact Or.inl (Or.inl ⟨hy,ha⟩)
      · by_cases hb : y≤2*(N:ℤ)
        · exact Or.inl (Or.inr ⟨hy,lt_of_not_ge ha,hb⟩)
        · exact Or.inr ⟨hy,lt_of_not_ge hb⟩
  change A.card+B.card+C.card=_
  rw [←card_union_of_disjoint hAB,←card_union_of_disjoint hAC,hUnion]

/-- A common-origin profile on at most 15 marks with at most two left marks
supports at most fourteen labels. Both endpoint phases are allowed. -/
theorem normalized_two_left_at_most14 {S : Finset ℕ} {N : ℕ} {k : ℤ} {t : Bool}
    (hN : 0<N) (steps : ∀ d∈S, 0<d ∧ d≤N)
    (hPool : (pool S k (phaseLength N t)).card≤15)
    (hleft : (leftPool S N k (phaseLength N t)).card≤2) :
    S.card≤14 := by
  classical
  let L := phaseLength N t
  let T := S.filter fun d => N<2*d
  let U := S.filter fun d => 2*d≤N
  let X := mixedSubfamily S T N k L
  let C := T.filter fun d => ¬MultiMiddle S N d k L ∧ ¬IsAligned N d k t
  let A := T.filter fun d => IsAligned N d k t
  let LP := leftPool S N k L
  let MP := middlePool S N k L
  let RP := rightPool S N k L
  have hL := phaseLength_ge N t
  have hU : U.card≤1 := short_left_unique hL hleft steps
  have hTX : T.card+X.card≤LP.card*MP.card := long_left_charges hL steps
  have hA : A.card≤1 := by
    have hSub : A⊆{N} := by
      intro d hd
      exact mem_singleton.mpr (mem_filter.mp hd).2.2.1
    simpa using card_le_card hSub
  have hC : C.card≤LP.card*RP.card := by
    apply int_triples_outer_bound (B:=MP)
    intro d hd
    have h := mem_filter.mp hd
    have hdS := (mem_filter.mp h.1).1
    exact single_middle_triple hdS (steps d hdS).1 (steps d hdS).2 h.2.1 h.2.2
  have hCover : T⊆(C∪X)∪A := by
    intro d hd
    by_cases ha : IsAligned N d k t
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hd,ha⟩))
    · by_cases hx : MultiMiddle S N d k L
      · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hd,hx⟩))))
      · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hd,hx,ha⟩))))
  have ht : T.card≤C.card+X.card+A.card := by
    have h1 := card_le_card hCover
    have h2 := card_union_le C X
    have h3 := card_union_le (C∪X) A
    omega
  have hS : S⊆T∪U := by
    intro d hd
    by_cases h : N<2*d
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hd,h⟩))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hd,by omega⟩))
  have hST : S.card≤T.card+U.card :=
    (card_le_card hS).trans (card_union_le T U)
  have hsum := split_pool_card (S:=S) (N:=N) (k:=k) (L:=L) hN
  change LP.card+MP.card+RP.card=(pool S k L).card at hsum
  change (pool S k L).card≤15 at hPool
  change LP.card≤2 at hleft
  by_contra! hn
  have hLP : LP.card≥1 := by
    have hTpos : 0<T.card := by omega
    obtain ⟨d,hd⟩ := card_pos.mp hTpos
    have hdS := (mem_filter.mp hd).1
    have h := first_middle_spec (k:=k) hL hdS (steps d hdS).1 (steps d hdS).2
    exact card_pos.mpr ⟨_,h.2.2.1⟩
  have hCases : LP.card=1 ∨ LP.card=2 := by omega
  rcases hCases with h|h
  · rw [h,Nat.one_mul] at hTX hC
    rw [h] at hsum
    omega
  · rw [h] at hTX hC hsum
    omega

/-- Actual natural-window consumer, with the original open interval and common
origin, not an arbitrary family of independently phased progressions. -/
theorem actual_two_left_at_most14 {S M : Finset ℕ} {N : ℕ} {x : ℝ}
    (hx : 1≤x) (hN : 0<N) (steps : ∀ d∈S, 0<d ∧ d≤N)
    (marks : ∀ m : ℕ, m∈M ↔ x<(m:ℝ) ∧ (m:ℝ)<x+3*(N:ℝ) ∧ ∃ d∈S, d∣m)
    (hPool : M.card≤15)
    (hleft : (M.filter fun (m : ℕ) => (m:ℝ)≤x+(N:ℝ)).card≤2) :
    S.card≤14 := by
  classical
  obtain ⟨k,t,hphase⟩ := phase_exists x
  have hPC := actual_pool_card hx hphase marks
  have hlEq (m : ℕ) : (m:ℝ)≤x+(N:ℝ) ↔ (m:ℤ)-k≤N := by
    cases t
    · change x=(k:ℝ) at hphase
      rw [hphase]
      constructor
      · intro h
        have h' : (m:ℤ)≤k+(N:ℤ) := by exact_mod_cast h
        omega
      · intro h
        have h' : (m:ℤ)≤k+(N:ℤ) := by omega
        exact_mod_cast h'
    · change (k:ℝ)<x ∧ x<(k:ℝ)+1 at hphase
      constructor
      · intro h
        have h' : (m:ℝ)<(k:ℝ)+(N:ℝ)+1 := by linarith [hphase.2,h]
        have h'' : (m:ℤ)<k+(N:ℤ)+1 := by exact_mod_cast h'
        omega
      · intro h
        have h' : (m:ℤ)≤k+(N:ℤ) := by omega
        have h'' : (m:ℝ)≤(k:ℝ)+(N:ℝ) := by exact_mod_cast h'
        linarith [hphase.1]
  have hImg : (M.filter fun (m : ℕ) => (m:ℝ)≤x+(N:ℝ)).image
      (fun m : ℕ => (m:ℤ)-k)=leftPool S N k (phaseLength N t) := by
    ext y
    constructor
    · intro hy
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hy
      obtain ⟨hm,hl⟩ := mem_filter.mp hm
      refine mem_filter.mpr ⟨?_,(hlEq m).mp hl⟩
      rw [←actual_pool_image hx hphase marks]
      exact mem_image.mpr ⟨m,hm,rfl⟩
    · intro hy
      obtain ⟨hy,hl⟩ := mem_filter.mp hy
      rw [←actual_pool_image hx hphase marks] at hy
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨m,mem_filter.mpr ⟨hm,(hlEq m).mpr hl⟩,rfl⟩
  have hleft' : (leftPool S N k (phaseLength N t)).card≤2 := by
    rw [←hImg,card_image_of_injective]
    · exact hleft
    · intro a b he
      change (a:ℤ)-k=(b:ℤ)-k at he
      omega
  exact normalized_two_left_at_most14 hN steps (by rw [←hPC]; exact hPool) hleft'

#print axioms first_middle_spec
#print axioms first_middle_second
#print axioms short_left_unique
#print axioms int_triples_outer_bound
#print axioms long_left_charges
#print axioms normalized_two_left_at_most14
#print axioms actual_two_left_at_most14
end Tyler650.ThreeMiddle
