import WindowSymmetryActualReplay

/-! # Two marks per centered label
Unlike a global reflection-fixed start, an arbitrary start may have only
some individually reflection-symmetric rows. A signed distance injection
prices every such row twice, without assumptions about the other rows. -/
namespace Tyler650.WindowSymmetry
open Finset

def centered (S : Finset ℕ) (k L : ℤ) : Finset ℕ :=
  S.filter fun d => (d:ℤ) ∣ 2*k+L

/-- Through an arbitrary common-origin window, every centered step pays
two distinct marks. A potentially colliding full-step payment is moved
to its second full-step mark, and parity blocks every new collision. -/
theorem centered_two_marks {S : Finset ℕ} {N : ℕ} {k L : ℤ}
    (hL : 3*(N:ℤ) ≤ L) (steps : ∀ d∈S, 0 < d ∧ d ≤ N) :
    2*(centered S k L).card  ≤  (pool S k L).card := by
  classical
  let D := centered S k L
  let q : ℕ→ℤ := fun d => if hd : d∈D then Classical.choose ((mem_filter.mp hd).2) else 0
  have hq (d : ℕ) (hd : d∈D) : 2*k+L=(d:ℤ)*q d := by
    simp only [q,dif_pos hd]
    exact Classical.choose_spec ((mem_filter.mp hd).2)
  have dp (d : ℕ) (hd : d∈D) : 0 < (d:ℤ) := by
    exact_mod_cast (steps d (mem_filter.mp hd).1).1
  have du (d : ℕ) (hd : d∈D) : d ≤ N := (steps d (mem_filter.mp hd).1).2
  let shifted : ℕ→Prop := fun d => q d%4=2 ∧ 2*d ≤ N
  let gap : ℕ→ℤ := fun d =>
    if q d%2=0 then (if shifted d then 4*(d:ℤ) else 2*(d:ℤ)) else (d:ℤ)
  have gap_bounds (d : ℕ) (hd : d∈D) : 0 < gap d ∧ gap d ≤ 2*(N:ℤ) := by
    have hp := dp d hd
    have hu := du d hd
    have hu' : (d:ℤ) ≤ N := by exact_mod_cast hu
    by_cases he : q d%2=0
    · by_cases hs : shifted d
      · have h2 : 2*(d:ℤ) ≤ N := by exact_mod_cast hs.2
        simp only [gap,if_pos he,if_pos hs]
        omega
      · simp only [gap,if_pos he,if_neg hs]
        omega
    · simp only [gap,if_neg he]
      omega
  have ratio (d e : ℕ) (hd : d∈D) (he : e∈D) (a : ℤ)
      (h : (e:ℤ)=a*(d:ℤ)) : q d=a*q e := by
    apply mul_left_cancel₀ (dp d hd).ne'
    calc
      (d:ℤ)*q d = 2*k+L := (hq d hd).symm
      _ = (e:ℤ)*q e := hq e he
      _ = (d:ℤ)*(a*q e) := by rw [h]; ring
  have gap_inj (d e : ℕ) (hd : d∈D) (he : e∈D) (h : gap d=gap e) : d=e := by
    have hdN := du d hd
    have heN := du e he
    by_cases hde : q d%2=0
    · by_cases hee : q e%2=0
      · by_cases hds : shifted d
        · by_cases hes : shifted e
          · simp only [gap,if_pos hde,if_pos hee,if_pos hds,if_pos hes] at h
            omega
          · simp only [gap,if_pos hde,if_pos hee,if_pos hds,if_neg hes] at h
            have hratio := ratio d e hd he 2 (by omega)
            have hpar := hds.1
            omega
        · by_cases hes : shifted e
          · simp only [gap,if_pos hde,if_pos hee,if_neg hds,if_pos hes] at h
            have hratio := ratio e d he hd 2 (by omega)
            have hpar := hes.1
            omega
          · simp only [gap,if_pos hde,if_pos hee,if_neg hds,if_neg hes] at h
            omega
      · by_cases hds : shifted d
        · simp only [gap,if_pos hde,if_pos hds,if_neg hee] at h
          have hratio := ratio d e hd he 4 (by omega)
          have hpar := hds.1
          omega
        · simp only [gap,if_pos hde,if_neg hds,if_neg hee] at h
          have hratio := ratio d e hd he 2 (by omega)
          exact False.elim (hds ⟨by omega,by omega⟩)
    · by_cases hee : q e%2=0
      · by_cases hes : shifted e
        · simp only [gap,if_neg hde,if_pos hee,if_pos hes] at h
          have hratio := ratio e d he hd 4 (by omega)
          have hpar := hes.1
          omega
        · simp only [gap,if_neg hde,if_pos hee,if_neg hes] at h
          have hratio := ratio e d he hd 2 (by omega)
          exact False.elim (hes ⟨by omega,by omega⟩)
      · simp only [gap,if_neg hde,if_neg hee] at h
        omega
  let pay : ℕ×Bool→ℤ := fun a =>
    let d := a.1
    (d:ℤ)*(q d/2 +
      (if q d%2=0 then
        (if shifted d then 2 else 1)*(if a.2 then 1 else -1)
       else if a.2 then 1 else 0))-k
  have pay_signed (d : ℕ) (hd : d∈D) (b : Bool) :
      2*pay (d,b)-L=(if b then gap d else -gap d) := by
    let z : ℤ := if q d%2=0 then
        (if shifted d then 2 else 1)*(if b then 1 else -1)
      else if b then 1 else 0
    change 2*((d:ℤ)*(q d/2+z)-k)-L=(if b then gap d else -gap d)
    calc
      _ = (d:ℤ)*(2*(q d/2+z))-(2*k+L) := by ring
      _ = (d:ℤ)*(2*(q d/2+z)-q d) := by rw [hq d hd,mul_sub]
      _ = _ := by
        have hrem : 2*(q d/2)-q d=(if q d%2=0 then 0 else -1) := by
          split <;> omega
        have hz : 2*(q d/2+z)-q d=2*z+(if q d%2=0 then 0 else -1) := by
          rw [←hrem]
          ring
        rw [hz]
        by_cases he : q d%2=0
        · by_cases hs : shifted d
          · cases b <;> simp only [z,gap,if_pos he,if_pos hs] <;> norm_num
            all_goals ring
          · cases b <;> simp only [z,gap,if_pos he,if_neg hs] <;> norm_num
            all_goals ring
        · cases b <;> simp only [z,gap,if_neg he] <;> norm_num
          all_goals ring
  let T := D.product (univ : Finset Bool)
  have hc : T.card=2*D.card := by simp [T,Nat.mul_comm]
  change 2*D.card ≤ (pool S k L).card
  rw [←hc]
  apply card_le_card_of_injOn pay
  · intro a ha
    obtain ⟨d,b⟩ := a
    have hd : d∈D := (mem_product.mp (mem_coe.mp ha)).1
    have hb := gap_bounds d hd
    have hpay := pay_signed d hd b
    have hwin : 0 < pay (d,b) ∧ pay (d,b) < L := by
      cases b <;> simp at hpay <;> omega
    refine mem_coe.mpr (mem_pool.mpr ⟨hwin.1,hwin.2,d,(mem_filter.mp hd).1,?_⟩)
    refine ⟨q d/2+(if q d%2=0 then
      (if shifted d then 2 else 1)*(if b then 1 else -1)
      else if b then 1 else 0),?_⟩
    unfold pay
    dsimp
    ring
  · intro a ha b hb he
    obtain ⟨d,u⟩ := a
    obtain ⟨e,v⟩ := b
    have hd : d∈D := (mem_product.mp (mem_coe.mp ha)).1
    have he' : e∈D := (mem_product.mp (mem_coe.mp hb)).1
    have h1 := pay_signed d hd u
    have h2 := pay_signed e he' v
    have hpd := (gap_bounds d hd).1
    have hpe := (gap_bounds e he').1
    cases u <;> cases v <;> simp at h1 h2
    · exact Prod.ext (gap_inj d e hd he' (by omega)) rfl
    · omega
    · omega
    · exact Prod.ext (gap_inj d e hd he' (by omega)) rfl

theorem actual_centered_two_marks {S M : Finset ℕ} {N : ℕ} {x : ℝ} {k : ℤ} {t : Bool}
    (hx : 1 ≤ x) (hphase : Phase x k t) (steps : ∀ d∈S, 0 < d ∧ d ≤ N)
    (marks : ∀ m : ℕ, m∈M ↔ x < (m:ℝ) ∧ (m:ℝ) < x+3*(N:ℝ) ∧ ∃ d∈S, d∣m) :
    2*(centered S k (phaseLength N t)).card ≤ M.card := by
  rw [actual_pool_card hx hphase marks]
  exact centered_two_marks (phaseLength_ge N t) steps

/-- Every deficient actual window has a strict majority of asymmetric
labels: those for which the doubled midpoint is not divisible by the step. -/
theorem actual_deficient_asymmetric_majority {S M : Finset ℕ} {N : ℕ} {x : ℝ} {k : ℤ} {t : Bool}
    (hx : 1 ≤ x) (hphase : Phase x k t) (steps : ∀ d∈S, 0 < d ∧ d ≤ N)
    (marks : ∀ m : ℕ, m∈M ↔ x < (m:ℝ) ∧ (m:ℝ) < x+3*(N:ℝ) ∧ ∃ d∈S, d∣m)
    (hd : M.card < S.card) :
    (centered S k (phaseLength N t)).card  <  (S\centered S k (phaseLength N t)).card := by
  have h := actual_centered_two_marks hx hphase steps marks
  have hc := card_sdiff_add_card_eq_card (filter_subset (fun d : ℕ => (d:ℤ)∣2*k+phaseLength N t) S)
  change (S\centered S k (phaseLength N t)).card+(centered S k (phaseLength N t)).card=S.card at hc
  omega

theorem actual_deficient_sixteen_asymmetric_nine {S M : Finset ℕ} {N : ℕ} {x : ℝ} {k : ℤ} {t : Bool}
    (hx : 1 ≤ x) (hphase : Phase x k t) (steps : ∀ d∈S, 0 < d ∧ d ≤ N)
    (marks : ∀ m : ℕ, m∈M ↔ x < (m:ℝ) ∧ (m:ℝ) < x+3*(N:ℝ) ∧ ∃ d∈S, d∣m)
    (h16 : S.card=16) (hd : M.card < S.card) :
    9 ≤ (S\centered S k (phaseLength N t)).card := by
  have h := actual_deficient_asymmetric_majority hx hphase steps marks hd
  have hc := card_sdiff_add_card_eq_card (filter_subset (fun d : ℕ => (d:ℤ)∣2*k+phaseLength N t) S)
  change (S\centered S k (phaseLength N t)).card+(centered S k (phaseLength N t)).card=S.card at hc
  omega


/-- A concrete collision of nearest pairs and its secondary repair:
N=4, start 4, steps 2 and 4. Relative nearest pair {4,8} is
available in both rows, but {2,10} belongs to step 2. -/
theorem secondary_payment_control :
    row 4 4 12={4,8} ∧ 4∈row 2 4 12 ∧ 8∈row 2 4 12 ∧
      2∈row 2 4 12 ∧ 10∈row 2 4 12 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · ext j
    simp only [mem_row,mem_insert,mem_singleton]
    omega
  · norm_num [mem_row]
  · norm_num [mem_row]
  · norm_num [mem_row]
  · norm_num [mem_row]

/-- The coefficient two is sharp for the single aligned step. -/
theorem centered_sharp_control :
    (centered ({4}:Finset ℕ) 4 12).card=1 ∧ (pool ({4}:Finset ℕ) 4 12).card=2 := by
  have h : pool ({4}:Finset ℕ) 4 12={4,8} := by
    ext j
    simp only [mem_pool,mem_singleton,exists_eq_left,mem_insert]
    omega
  have hC : centered ({4}:Finset ℕ) 4 12={4} := by
    ext d
    simp only [centered,mem_filter,mem_singleton]
    constructor
    · exact fun hh => hh.1
    · intro hh
      subst d
      exact ⟨rfl,by decide⟩
  rw [h,hC]
  decide

#print axioms secondary_payment_control
#print axioms centered_sharp_control


theorem positive_row_nonempty {d N : ℕ} {k L : ℤ}
    (hd : 0  <  d) (hdu : d  ≤  N) (hL : 3*(N:ℤ)  ≤  L) : (row d k L).Nonempty := by
  have hdp : 0  <  (d:ℤ) := by exact_mod_cast hd
  have hdu' : (d:ℤ)  ≤  N := by exact_mod_cast hdu
  let j := (d:ℤ)*(k/(d:ℤ)+1)-k
  have hm := Int.emod_add_mul_ediv k (d:ℤ)
  have hj : j=(d:ℤ)-k%(d:ℤ) := by
    dsimp [j]
    rw [mul_add,mul_one]
    linarith
  have hlo := Int.emod_nonneg k hdp.ne'
  have hhi := Int.emod_lt_of_pos k hdp
  refine ⟨j,mem_row.mpr ⟨by omega,by omega,?_⟩⟩
  refine ⟨k/(d:ℤ)+1,?_⟩
  dsimp [j]
  ring

/-- The divisibility test is exactly geometric reflection symmetry of
the nonempty individual row, not a guessed surrogate. -/
theorem centered_iff_row_symmetric {d : ℕ} {k L : ℤ} (hne : (row d k L).Nonempty) :
    (d:ℤ)∣2*k+L ↔ ∀ j∈row d k L, L-j∈row d k L := by
  constructor
  · intro h j hj
    obtain ⟨hl,hu,hm⟩ := mem_row.mp hj
    refine mem_row.mpr ⟨by omega,by omega,?_⟩
    rw [show k+(L-j)=2*k+L-(k+j) by ring]
    exact dvd_sub h hm
  · intro h
    obtain ⟨j,hj⟩ := hne
    have h1 := (mem_row.mp hj).2.2
    have h2 := (mem_row.mp (h j hj)).2.2
    rw [show 2*k+L=(k+j)+(k+(L-j)) by ring]
    exact dvd_add h1 h2

theorem half_subset_modulus_no_deficit {T S : Finset ℕ} {N : ℕ} {k L Q : ℤ}
    (hL : 3*(N:ℤ)  ≤  L) (steps : ∀ d∈S, 0 < d ∧ d ≤ N)
    (hT : T⊆S) (hhalf : S.card ≤ 2*T.card)
    (hQ : CommonPeriod T Q) (hdiv : Q∣2*k+L) :
    S.card ≤ (pool S k L).card := by
  have hsub : T⊆centered S k L := by
    intro d hd
    exact mem_filter.mpr ⟨hT hd,dvd_trans (hQ d hd) hdiv⟩
  have hc := card_le_card hsub
  have hcap := centered_two_marks hL steps
  omega

#print axioms positive_row_nonempty
#print axioms centered_iff_row_symmetric
#print axioms half_subset_modulus_no_deficit

#print axioms centered_two_marks
#print axioms actual_centered_two_marks
#print axioms actual_deficient_asymmetric_majority
#print axioms actual_deficient_sixteen_asymmetric_nine
end Tyler650.WindowSymmetry
