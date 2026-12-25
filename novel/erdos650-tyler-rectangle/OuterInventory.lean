import OuterTwoRightReplay

/-! # Actual residual inventory
Compose the two outer-charge cuts with the three-middle theorem and the
ordinary cut-edge injections. Every sixteen-label deficient window has
between four and nine middle marks and at least three marks on each side.
This includes the open-window aligned exception and both endpoint phases. -/
namespace Tyler650.ThreeMiddle
open Finset Tyler650.WindowSymmetry

theorem left_cut_capacity {S : Finset ℕ} {N : ℕ} {k L : ℤ}
    (hL : 3*(N:ℤ)≤L) (steps : ∀ d∈S, 0<d ∧ d≤N) :
    S.card≤(leftPool S N k L).card*(middlePool S N k L).card := by
  classical
  rw [←card_product]
  refine card_le_card_of_injOn
    (fun d => (firstMiddle N d k-(d:ℤ),firstMiddle N d k)) ?_ ?_
  · intro d hd
    have h := first_middle_spec (k:=k) hL hd (steps d hd).1 (steps d hd).2
    exact mem_product.mpr ⟨h.2.2.1,h.1⟩
  · intro d hd e he hh
    have h1 := congrArg Prod.fst hh
    have h2 := congrArg Prod.snd hh
    dsimp at h1 h2
    omega

theorem right_cut_capacity {S : Finset ℕ} {N : ℕ} {k : ℤ} {t : Bool}
    (steps : ∀ d∈S, 0<d ∧ d≤N) :
    S.card≤(rightPool S N k (phaseLength N t)).card*
        (middlePool S N k (phaseLength N t)).card+1 := by
  classical
  let L := phaseLength N t
  let R := S.filter fun d => ¬IsAligned N d k t
  let A := S.filter fun d => IsAligned N d k t
  let P := rightPool S N k L ×ˢ middlePool S N k L
  have hA : A.card≤1 := card_le_one.mpr (by
    intro d hd e he
    have hdN := (mem_filter.mp hd).2.2.1
    have heN := (mem_filter.mp he).2.2.1
    omega)
  have hRle : R.card≤P.card := by
    apply card_le_card_of_injOn (reverseFirst N k)
    · intro d hd
      have hd' := mem_filter.mp hd
      have h := last_middle_base (k:=k) (phaseLength_ge N t) hd'.1
        (steps d hd'.1).1 (steps d hd'.1).2
      exact mem_product.mpr ⟨last_middle_right hd'.1 (steps d hd'.1).1
        (steps d hd'.1).2 hd'.2,h.1⟩
    · intro d hd e he hh
      have h1 := congrArg Prod.fst hh
      have h2 := congrArg Prod.snd hh
      dsimp [reverseFirst] at h1 h2
      omega
  have hSub : S⊆R∪A := by
    intro d hd
    by_cases h : IsAligned N d k t
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hd,h⟩))
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hd,h⟩))
  have hSum := (card_le_card hSub).trans (card_union_le R A)
  have hPC : P.card=(rightPool S N k L).card*(middlePool S N k L).card := by simp only [P,card_product]
  rw [hPC] at hRle
  change S.card≤(rightPool S N k L).card*(middlePool S N k L).card+1
  omega

theorem normalized_deficient_inventory {S : Finset ℕ} {N : ℕ} {k : ℤ} {t : Bool}
    (hN : 0<N) (steps : ∀ d∈S, 0<d ∧ d≤N)
    (hLabels : 16≤S.card) (hPool : (pool S k (phaseLength N t)).card≤15) :
    let l := (leftPool S N k (phaseLength N t)).card
    let m := (middlePool S N k (phaseLength N t)).card
    let r := (rightPool S N k (phaseLength N t)).card
    3 ≤ l ∧ 4 ≤ m ∧ m ≤ 9 ∧ 3 ≤ r ∧ S.card≤l*m ∧ S.card≤r*m+1 := by
  dsimp only
  let l := (leftPool S N k (phaseLength N t)).card
  let m := (middlePool S N k (phaseLength N t)).card
  let r := (rightPool S N k (phaseLength N t)).card
  have hl : 3≤l := by
    by_contra! hn
    have h := normalized_two_left_at_most14 hN steps hPool (show l≤2 by omega)
    omega
  have hr : 3≤r := by
    by_contra! hn
    have h := normalized_two_right_at_most14 hN steps hPool (show r≤2 by omega)
    omega
  have hsum := split_pool_card (S:=S) (N:=N) (k:=k) (L:=phaseLength N t) hN
  change l+m+r=(pool S k (phaseLength N t)).card at hsum
  have hLC : S.card≤l*m := left_cut_capacity (k:=k) (phaseLength_ge N t) steps
  have hRC : S.card≤r*m+1 := right_cut_capacity (k:=k) (t:=t) steps
  have hm : 4 ≤ m := by
    by_contra! hn
    by_cases h3 : m=3
    · have h := normalized_three_middle_at_most15 hN steps hPool h3
      omega
    · have h2 : m≤2 := by omega
      have hL2 := Nat.mul_le_mul_left l h2
      have hR2 := Nat.mul_le_mul_left r h2
      omega
  exact ⟨hl,hm,by omega,hr,hLC,hRC⟩

/-- Both start phases have the same integer half-open cut at any integral
offset, not just at N and 2N. -/
theorem phase_cut_interval {x : ℝ} {k m u : ℤ} {t : Bool} (h : Phase x k t) :
    (m:ℝ) ≤ x+(u:ℝ) ↔ m-k≤u := by
  cases t
  · change x=(k:ℝ) at h
    rw [h]
    constructor
    · intro he
      have he' : m≤k+u := by exact_mod_cast he
      omega
    · intro he
      have he' : m≤k+u := by omega
      exact_mod_cast he'
  · change (k:ℝ)<x ∧ x<(k:ℝ)+1 at h
    constructor
    · intro he
      have he' : (m:ℝ)<(k:ℝ)+(u:ℝ)+1 := by linarith [h.2,he]
      have he'' : m<k+u+1 := by exact_mod_cast he'
      omega
    · intro he
      have he' : m≤k+u := by omega
      have he'' : (m:ℝ)≤(k:ℝ)+(u:ℝ) := by exact_mod_cast he'
      linarith [h.1]

/-- Generic filter transport along the actual natural-window phase adapter. -/
theorem actual_filtered_card {S M : Finset ℕ} {N : ℕ} {x : ℝ} {k : ℤ} {t : Bool}
    (hx : 1≤x) (hphase : Phase x k t)
    (marks : ∀ m : ℕ, m∈M ↔ x<(m:ℝ) ∧ (m:ℝ)<x+3*(N:ℝ) ∧ ∃ d∈S, d∣m)
    (p : ℕ→Prop) (q : ℤ→Prop) [DecidablePred p] [DecidablePred q]
    (h : ∀ m : ℕ, p m ↔ q ((m:ℤ)-k)) :
    (M.filter p).card=((pool S k (phaseLength N t)).filter q).card := by
  classical
  have hImg : (M.filter p).image (fun m : ℕ => (m:ℤ)-k)=
      (pool S k (phaseLength N t)).filter q := by
    ext y
    constructor
    · intro hy
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hy
      obtain ⟨hm,hp⟩ := mem_filter.mp hm
      refine mem_filter.mpr ⟨?_,(h m).mp hp⟩
      rw [←actual_pool_image hx hphase marks]
      exact mem_image.mpr ⟨m,hm,rfl⟩
    · intro hy
      obtain ⟨hy,hq⟩ := mem_filter.mp hy
      rw [←actual_pool_image hx hphase marks] at hy
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨m,mem_filter.mpr ⟨hm,(h m).mpr hq⟩,rfl⟩
  rw [←hImg]
  symm
  apply card_image_of_injective
  intro a b he
  change (a:ℤ)-k=(b:ℤ)-k at he
  omega

theorem actual_deficient_inventory {S M : Finset ℕ} {N : ℕ} {x : ℝ}
    (hx : 1≤x) (hN : 0<N) (steps : ∀ d∈S, 0<d ∧ d≤N)
    (marks : ∀ m : ℕ, m∈M ↔ x<(m:ℝ) ∧ (m:ℝ)<x+3*(N:ℝ) ∧ ∃ d∈S, d∣m)
    (hLabels : 16≤S.card) (hPool : M.card≤15) :
    let l := (M.filter fun (y : ℕ) => (y:ℝ)≤x+(N:ℝ)).card
    let m := (M.filter fun (y : ℕ) => x+(N:ℝ)<(y:ℝ) ∧ (y:ℝ)≤x+2*(N:ℝ)).card
    let r := (M.filter fun (y : ℕ) => x+2*(N:ℝ)<(y:ℝ)).card
    3 ≤ l ∧ 4 ≤ m ∧ m ≤ 9 ∧ 3 ≤ r ∧ S.card≤l*m ∧ S.card≤r*m+1 := by
  classical
  dsimp only
  obtain ⟨k,t,hphase⟩ := phase_exists x
  have hPC := actual_pool_card hx hphase marks
  have hL : (M.filter fun (y : ℕ) => (y:ℝ)≤x+(N:ℝ)).card=
      (leftPool S N k (phaseLength N t)).card := by
    apply actual_filtered_card hx hphase marks
    intro y
    exact_mod_cast (phase_cut_interval (m:=(y:ℤ)) (u:=(N:ℤ)) hphase)
  have hM : (M.filter fun (y : ℕ) => x+(N:ℝ)<(y:ℝ) ∧ (y:ℝ)≤x+2*(N:ℝ)).card=
      (middlePool S N k (phaseLength N t)).card := by
    apply actual_filtered_card hx hphase marks
    intro y
    exact_mod_cast (phase_middle_interval (m:=(y:ℤ)) (N:=N) hphase)
  have hR : (M.filter fun (y : ℕ) => x+2*(N:ℝ)<(y:ℝ)).card=
      (rightPool S N k (phaseLength N t)).card := by
    apply actual_filtered_card hx hphase marks
    intro y
    have hh := phase_cut_interval (m:=(y:ℤ)) (u:=2*(N:ℤ)) hphase
    have hh' : (y:ℝ)≤x+2*(N:ℝ) ↔ (y:ℤ)-k≤2*(N:ℤ) := by exact_mod_cast hh
    simpa only [not_le] using not_congr hh'
  rw [hL,hM,hR]
  exact normalized_deficient_inventory hN steps hLabels (by rw [←hPC]; exact hPool)

#print axioms left_cut_capacity
#print axioms right_cut_capacity
#print axioms normalized_deficient_inventory
#print axioms phase_cut_interval
#print axioms actual_filtered_card
#print axioms actual_deficient_inventory
end Tyler650.ThreeMiddle
