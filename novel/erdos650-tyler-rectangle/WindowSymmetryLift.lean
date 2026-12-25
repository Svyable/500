import WindowSymmetryControlsReplay
namespace Tyler650.WindowSymmetry
open Finset

theorem row_reflect_image {S : Finset ℕ} {P : ℤ} (h : CommonPeriod S P)
    {d : ℕ} (hd : d∈S) (k L : ℤ) :
    row d (P-k-L) L=(row d k L).image (fun j => L-j) := by
  ext j
  constructor
  · intro hj
    have h' : L-(L-j)∈row d (P-k-L) L := by
      rw [show L-(L-j)=j by omega]
      exact hj
    exact mem_image.mpr ⟨L-j,(row_reflect h hd k L (L-j)).mp h',by omega⟩
  · intro hj
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
    exact (row_reflect h hd k L a).mpr ha

theorem row_reflectResidue_card {S : Finset ℕ} {P : ℤ} (h : CommonPeriod S P)
    {d : ℕ} (hd : d∈S) (L k : ℤ) :
    (row d (reflectResidue P L k) L).card=(row d k L).card := by
  have hz : CommonPeriod S 0 := fun d _ => dvd_zero _
  rw [reflectResidue,←row_mod h hd (-L-k) L,show -L-k=0-k-L by ring,row_reflect_image hz hd]
  exact card_image_of_injective _ (by intro a b he; change L-a=L-b at he; omega)

theorem actual_row_image {S M : Finset ℕ} {N d : ℕ} {x : ℝ} {k : ℤ} {t : Bool}
    (hx : 1 ≤ x) (hphase : Phase x k t) (hd : d∈S)
    (marks : ∀ m : ℕ, m∈M ↔ x < (m:ℝ) ∧ (m:ℝ) < x+3*(N:ℝ) ∧ ∃ f∈S, f∣m) :
    (M.filter fun m => d∣m).image (fun m : ℕ => (m:ℤ)-k)=row d k (phaseLength N t) := by
  ext j
  constructor
  · intro hj
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hj
    have hh := mem_filter.mp hm
    have hpool : (m:ℤ)-k∈pool S k (phaseLength N t) := by
      rw [←actual_pool_image hx hphase marks]
      exact mem_image.mpr ⟨m,hh.1,rfl⟩
    have hwin := mem_pool.mp hpool
    refine mem_row.mpr ⟨hwin.1,hwin.2.1,?_⟩
    rw [show k+((m:ℤ)-k)=(m:ℤ) by ring]
    exact_mod_cast hh.2
  · intro hj
    have hh := mem_row.mp hj
    have hpool : j∈pool S k (phaseLength N t) := mem_pool.mpr ⟨hh.1,hh.2.1,d,hd,hh.2.2⟩
    rw [←actual_pool_image hx hphase marks] at hpool
    obtain ⟨m,hm,he⟩ := mem_image.mp hpool
    refine mem_image.mpr ⟨m,mem_filter.mpr ⟨hm,?_⟩,he⟩
    have hdiv : (d:ℤ)∣(m:ℤ) := by
      have h0 : k+j=(m:ℤ) := by omega
      rw [←h0]
      exact hh.2.2
    exact_mod_cast hdiv

theorem actual_row_card {S M : Finset ℕ} {N d : ℕ} {x : ℝ} {k : ℤ} {t : Bool}
    (hx : 1 ≤ x) (hphase : Phase x k t) (hd : d∈S)
    (marks : ∀ m : ℕ, m∈M ↔ x < (m:ℝ) ∧ (m:ℝ) < x+3*(N:ℝ) ∧ ∃ f∈S, f∣m) :
    (M.filter fun m => d∣m).card=(row d k (phaseLength N t)).card := by
  rw [←actual_row_image hx hphase hd marks]
  symm
  apply card_image_of_injective
  intro a b he
  change (a:ℤ)-k=(b:ℤ)-k at he
  omega

/-- Reverse witness transport: lift a residue by one common period, then
choose the integer or half-integer start. The exact natural mark union,
including every selected row, is preserved. -/
theorem residue_actual_lift {S : Finset ℕ} {N : ℕ} {P r : ℤ} (t : Bool)
    (hp : 0 < P) (hr : 0 ≤ r) (hP : CommonPeriod S P) :
    ∃ x : ℝ, ∃ M : Finset ℕ, 1 ≤ x ∧ Phase x (r+P) t ∧
      (∀ m : ℕ, m∈M ↔ x < (m:ℝ) ∧ (m:ℝ) < x+3*(N:ℝ) ∧ ∃ d∈S, d∣m) ∧
      M.card=(pool S r (phaseLength N t)).card := by
  let k := r+P
  let x : ℝ := if t then (k:ℝ)+1/2 else (k:ℝ)
  let L := phaseLength N t
  have hk : 1 ≤ k := by omega
  have hkr : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hx : 1 ≤ x := by
    cases t
    · exact hkr
    · change 1 ≤ (k:ℝ)+1/2
      linarith
  have hphase : Phase x k t := by
    cases t
    · rfl
    · change (k:ℝ) < (k:ℝ)+1/2 ∧ (k:ℝ)+1/2 < (k:ℝ)+1
      constructor <;> linarith
  let M := (pool S k L).image (fun j => (k+j).toNat)
  have marks (m : ℕ) : m∈M ↔ x < (m:ℝ) ∧ (m:ℝ) < x+3*(N:ℝ) ∧ ∃ d∈S, d∣m := by
    constructor
    · intro hm
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
      obtain ⟨hlo,hhi,d,hd,hdiv⟩ := mem_pool.mp hj
      have hm : (((k+j).toNat:ℕ):ℤ)=k+j := Int.toNat_of_nonneg (by omega)
      have hwin := (phase_interval (N:=N) (m:=k+j) hphase).mpr (by dsimp [L] at hhi; constructor <;> omega)
      have hwin' : x < ((k+j).toNat:ℝ) ∧ ((k+j).toNat:ℝ) < x+3*(N:ℝ) := by
        have hcast : ((k+j).toNat:ℝ)=((k+j:ℤ):ℝ) := by exact_mod_cast hm
        rw [hcast]
        exact hwin
      have hdiv' : (d:ℤ)∣(((k+j).toNat:ℕ):ℤ) := by rw [hm]; exact hdiv
      exact ⟨hwin'.1,hwin'.2,d,hd,by exact_mod_cast hdiv'⟩
    · rintro ⟨hlo,hhi,d,hd,hdiv⟩
      have hwin := (phase_interval (N:=N) (m:=(m:ℤ)) hphase).mp
        (by exact_mod_cast (And.intro hlo hhi))
      let j := (m:ℤ)-k
      refine mem_image.mpr ⟨j,mem_pool.mpr ⟨hwin.1,hwin.2,d,hd,?_⟩,?_⟩
      · rw [show k+j=(m:ℤ) by dsimp [j]; ring]
        exact_mod_cast hdiv
      · rw [show k+j=(m:ℤ) by dsimp [j]; ring]
        simp
  refine ⟨x,M,hx,hphase,marks,?_⟩
  rw [actual_pool_card hx hphase marks]
  rw [show k=r+P from rfl,pool_translate hP r L]

/-- Positive common period given by the least common multiple of all steps. -/
noncomputable def period (S : Finset ℕ) : ℤ := (S.lcm id:ℕ)

theorem period_common (S : Finset ℕ) : CommonPeriod S (period S) := by
  intro d hd
  have h : d∣S.lcm id := Finset.dvd_lcm hd
  unfold period
  exact_mod_cast h

theorem period_pos {S : Finset ℕ} (h : ∀ d∈S, 0 < d) : 0 < period S := by
  have hne : S.lcm id≠0 := Finset.lcm_ne_zero_iff.mpr (fun d hd => (h d hd).ne')
  have hp : 0 < S.lcm id := Nat.pos_of_ne_zero hne
  unfold period
  exact_mod_cast hp

theorem fixed_residue_iff_dvd {P L k : ℤ} (hk : 0 ≤ k ∧ k < P) :
    reflectResidue P L k=k ↔ P∣2*k+L := by
  constructor
  · intro h
    have hm : (-L-k) ≡ k [ZMOD P] := by
      change (-L-k)%P=k%P
      rw [Int.emod_eq_of_lt hk.1 hk.2]
      exact h
    have hh := Int.modEq_iff_dvd.mp hm
    rw [show k-(-L-k)=2*k+L by ring] at hh
    exact hh
  · intro h
    have hm : (-L-k) ≡ k [ZMOD P] := Int.modEq_iff_dvd.mpr (by
      rw [show k-(-L-k)=2*k+L by ring]; exact h)
    change (-L-k)%P=k%P at hm
    rw [Int.emod_eq_of_lt hk.1 hk.2] at hm
    exact hm

/-- Exact fixed-residue classifier. Let c=(-L) mod P. A canonical fixed
residue satisfies 2k=c or 2k=c+P. Thus there is one fixed class for odd P,
two for even P and even c, and none for even P and odd c. In every case
the separate payment theorem excludes fixed classes from the bad census. -/
theorem fixed_residue_two_choices {P L k : ℤ} (hp : 0 < P) (hk : 0 ≤ k ∧ k < P) :
    reflectResidue P L k=k ↔ 2*k=(-L)%P ∨ 2*k=(-L)%P+P := by
  rw [fixed_residue_iff_dvd hk]
  let c := (-L)%P
  have hc : 0 ≤ c ∧ c < P := ⟨Int.emod_nonneg _ hp.ne',Int.emod_lt_of_pos _ hp⟩
  constructor
  · intro h
    have hm : (2*k) ≡ -L [ZMOD P] := Int.modEq_iff_dvd.mpr (by
      rw [show -L-2*k=-(2*k+L) by ring]
      exact dvd_neg.mpr h)
    change (2*k)%P=c at hm
    have hq := Int.emod_add_mul_ediv (2*k) P
    rw [hm] at hq
    have hq0 : 0 ≤ 2*k/P := by
      by_contra! hn
      have h1 := mul_le_mul_of_nonneg_left (show 2*k/P ≤ (-1:ℤ) by omega) hp.le
      simp only [mul_neg_one] at h1
      linarith [hc.2,hk.1,hq]
    have hq2 : 2*k/P < 2 := by
      by_contra! hn
      have h1 := mul_le_mul_of_nonneg_left hn hp.le
      linarith [hc.1,hk.2,hq]
    have hh : 2*k/P=0 ∨ 2*k/P=1 := by omega
    rcases hh with hh|hh
    · left
      rw [hh,mul_zero,add_zero] at hq
      exact hq.symm
    · right
      rw [hh,mul_one] at hq
      exact hq.symm
  · intro h
    have hcEq : c ≡ -L [ZMOD P] := by simp [c,Int.ModEq]
    have hkEq : 2*k ≡ c [ZMOD P] := by
      rcases h with h|h
      · rw [h]
      · rw [h]; simp [c,Int.ModEq]
    have he := Int.modEq_iff_dvd.mp (hkEq.trans hcEq)
    rw [show -L-2*k=-(2*k+L) by ring] at he
    exact dvd_neg.mp he

/-- Existence of a genuinely deficient positive real window is exactly
existence of a canonical deficient representative in one of the two phase
types. No synthetic residue is treated as an admissible absolute start. -/
theorem actual_deficit_iff_representative {S : Finset ℕ} {N : ℕ} {P : ℤ}
    (hp : 0 < P) (hP : CommonPeriod S P)
    (steps : ∀ d∈S, 0 < d ∧ d ≤ N) :
    (∃ x : ℝ, ∃ M : Finset ℕ, 1 ≤ x ∧
      (∀ m : ℕ, m∈M ↔ x < (m:ℝ) ∧ (m:ℝ) < x+3*(N:ℝ) ∧ ∃ d∈S, d∣m)
      ∧ M.card < S.card) ↔
    ∃ t : Bool, (representatives S P (phaseLength N t)).Nonempty := by
  constructor
  · rintro ⟨x,M,hx,marks,hd⟩
    obtain ⟨t,r,hr,_⟩ := actual_deficit_representative hx steps marks hp hP hd
    exact ⟨t,r,hr⟩
  · rintro ⟨t,r,hr⟩
    have hb : r∈bad S P (phaseLength N t) := (mem_filter.mp hr).1
    have hnonneg : 0 ≤ r := (mem_Ico.mp (mem_filter.mp hb).1).1
    obtain ⟨x,M,hx,_,marks,hcard⟩ := residue_actual_lift t hp hnonneg hP
    exact ⟨x,M,hx,marks,by rw [hcard]; exact (mem_filter.mp hb).2⟩

#print axioms row_reflectResidue_card
#print axioms actual_row_card
#print axioms residue_actual_lift
#print axioms period_common
#print axioms period_pos
#print axioms fixed_residue_two_choices
#print axioms actual_deficit_iff_representative
end Tyler650.WindowSymmetry
