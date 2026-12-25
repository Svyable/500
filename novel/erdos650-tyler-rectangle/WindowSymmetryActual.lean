import WindowSymmetryReplay

namespace Tyler650.WindowSymmetry
open Finset

def Phase (x : ℝ) (k : ℤ) (t : Bool) : Prop :=
  if t then (k:ℝ) < x ∧ x < (k:ℝ)+1 else x=(k:ℝ)

theorem phase_exists (x : ℝ) : ∃ k : ℤ, ∃ t : Bool, Phase x k t := by
  by_cases h : x=(⌊x⌋:ℝ)
  · exact ⟨⌊x⌋,false,by simpa [Phase] using h⟩
  · exact ⟨⌊x⌋,true,by
      change (⌊x⌋:ℝ) < x ∧ x < (⌊x⌋:ℝ)+1
      exact ⟨lt_of_le_of_ne (Int.floor_le x) (fun he => h he.symm),Int.lt_floor_add_one x⟩⟩

theorem phase_nonneg {x : ℝ} {k : ℤ} {t : Bool}
    (hx : 1 ≤ x) (h : Phase x k t) : 0 ≤ k := by
  have hk : 0 ≤ (k:ℝ) := by
    cases t
    · change x=(k:ℝ) at h
      linarith
    · change (k:ℝ) < x ∧ x < (k:ℝ)+1 at h
      linarith [h.2]
  exact_mod_cast hk

/-- Integer starts have 3N-1 possible integer marks; every noninteger start
in the same unit cell has exactly the same 3N possible integer marks. -/
theorem phase_interval {x : ℝ} {k m : ℤ} {N : ℕ} {t : Bool}
    (h : Phase x k t) :
    x < (m:ℝ) ∧ (m:ℝ) < x+3*(N:ℝ) ↔
      0 < m-k ∧ m-k < phaseLength N t := by
  cases t
  · simp only [Phase,if_false] at h
    change x < (m:ℝ) ∧ (m:ℝ) < x+3*(N:ℝ) ↔ 0 < m-k ∧ m-k < 3*(N:ℤ)
    rw [h]
    constructor
    · intro h'
      have h1 : k < m := by exact_mod_cast h'.1
      have h2 : m < k+3*(N:ℤ) := by exact_mod_cast h'.2
      omega
    · intro h'
      have h1 : k < m := by omega
      have h2 : m < k+3*(N:ℤ) := by omega
      exact ⟨by exact_mod_cast h1,by exact_mod_cast h2⟩
  · simp only [Phase,if_true] at h
    change x < (m:ℝ) ∧ (m:ℝ) < x+3*(N:ℝ) ↔ 0 < m-k ∧ m-k < 3*(N:ℤ)+1
    constructor
    · intro h'
      have h1 : k < m := by exact_mod_cast h.1.trans h'.1
      have h2r : (m:ℝ) < (k:ℝ)+3*(N:ℝ)+1 := by linarith [h.2,h'.2]
      have h2 : m < k+3*(N:ℤ)+1 := by exact_mod_cast h2r
      omega
    · intro h'
      have h1 : k+1 ≤ m := by omega
      have h2 : m ≤ k+3*(N:ℤ) := by omega
      have h1r : (k:ℝ)+1 ≤ (m:ℝ) := by exact_mod_cast h1
      have h2r : (m:ℝ) ≤ (k:ℝ)+3*(N:ℝ) := by exact_mod_cast h2
      exact ⟨lt_of_lt_of_le h.2 h1r,by linarith [h.1,h2r]⟩

/-- Adapter to the exact natural mark union, not an independently phased
arithmetic progression model. -/
theorem actual_pool_image {S M : Finset ℕ} {N : ℕ} {x : ℝ} {k : ℤ} {t : Bool}
    (hx : 1 ≤ x) (hphase : Phase x k t)
    (marks : ∀ m : ℕ, m∈M ↔ x < (m:ℝ) ∧ (m:ℝ) < x+3*(N:ℝ) ∧ ∃ d∈S, d∣m) :
    M.image (fun m : ℕ => (m:ℤ)-k)=pool S k (phaseLength N t) := by
  ext j
  constructor
  · intro hj
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hj
    obtain ⟨hlo,hhi,d,hd,hdiv⟩ := (marks m).mp hm
    have hwin := (phase_interval (N:=N) (m:=(m:ℤ)) hphase).mp
      (by exact_mod_cast (And.intro hlo hhi))
    refine mem_pool.mpr ⟨hwin.1,hwin.2,d,hd,?_⟩
    rw [show k+((m:ℤ)-k)=(m:ℤ) by ring]
    exact_mod_cast hdiv
  · intro hj
    obtain ⟨hlo,hhi,d,hd,hdiv⟩ := mem_pool.mp hj
    have hk := phase_nonneg hx hphase
    let m := (k+j).toNat
    have hm : (m:ℤ)=k+j := Int.toNat_of_nonneg (by omega)
    have hwin : x < (m:ℝ) ∧ (m:ℝ) < x+3*(N:ℝ) := by
      have hh := (phase_interval (N:=N) (m:=(m:ℤ)) hphase).mpr (by rw [hm]; constructor <;> omega)
      exact_mod_cast hh
    have hdiv' : d∣m := by
      have hh : (d:ℤ)∣(m:ℤ) := by rw [hm]; exact hdiv
      exact_mod_cast hh
    exact mem_image.mpr ⟨m,(marks m).mpr ⟨hwin.1,hwin.2,d,hd,hdiv'⟩,by rw [hm]; ring⟩

theorem actual_pool_card {S M : Finset ℕ} {N : ℕ} {x : ℝ} {k : ℤ} {t : Bool}
    (hx : 1 ≤ x) (hphase : Phase x k t)
    (marks : ∀ m : ℕ, m∈M ↔ x < (m:ℝ) ∧ (m:ℝ) < x+3*(N:ℝ) ∧ ∃ d∈S, d∣m) :
    M.card=(pool S k (phaseLength N t)).card := by
  rw [←actual_pool_image hx hphase marks]
  symm
  apply card_image_of_injective
  intro a b he
  change (a:ℤ)-k=(b:ℤ)-k at he
  omega

theorem phaseLength_ge (N : ℕ) (t : Bool) : 3*(N:ℤ) ≤ phaseLength N t := by
  cases t <;> simp [phaseLength]

/-- Exact actual F3Book.Window-shaped consumer: if the start is a fixed
reflection residue, the window cannot be deficient. -/
theorem actual_fixed_no_deficit {S M : Finset ℕ} {N : ℕ} {x : ℝ} {k P : ℤ} {t : Bool}
    (hx : 1 ≤ x) (hphase : Phase x k t)
    (steps : ∀ d∈S, 0 < d ∧ d ≤ N)
    (marks : ∀ m : ℕ, m∈M ↔ x < (m:ℝ) ∧ (m:ℝ) < x+3*(N:ℝ) ∧ ∃ d∈S, d∣m)
    (hP : CommonPeriod S P)
    (hfixed : reflectResidue P (phaseLength N t) (k%P)=k%P) :
    S.card ≤ M.card := by
  rw [actual_pool_card hx hphase marks,common_mod hP]
  exact fixed_residue_no_deficit (phaseLength_ge N t) steps hP hfixed

/-- Every actual deficient window reduces to one admissible reflection
representative, with exactly the same number of distinct marks. -/
theorem actual_deficit_representative {S M : Finset ℕ} {N : ℕ} {x : ℝ} {P : ℤ}
    (hx : 1 ≤ x) (steps : ∀ d∈S, 0 < d ∧ d ≤ N)
    (marks : ∀ m : ℕ, m∈M ↔ x < (m:ℝ) ∧ (m:ℝ) < x+3*(N:ℝ) ∧ ∃ d∈S, d∣m)
    (hp : 0 < P) (hP : CommonPeriod S P) (hd : M.card < S.card) :
    ∃ t : Bool, ∃ r∈representatives S P (phaseLength N t),
      (pool S r (phaseLength N t)).card=M.card := by
  obtain ⟨k,t,hphase⟩ := phase_exists x
  let L := phaseLength N t
  let r := k%P
  have hcard : (pool S r L).card=M.card := by
    change (pool S (k%P) L).card=M.card
    rw [←common_mod hP k L]
    exact (actual_pool_card hx hphase marks).symm
  have hr : r∈bad S P L :=
    mem_filter.mpr ⟨mem_Ico.mpr ⟨Int.emod_nonneg _ hp.ne',Int.emod_lt_of_pos _ hp⟩,by rw [hcard]; exact hd⟩
  rcases lt_trichotomy r (reflectResidue P L r) with hl|he|hg
  · exact ⟨t,r,mem_filter.mpr ⟨hr,hl⟩,hcard⟩
  · have hh := fixed_residue_no_deficit (phaseLength_ge N t) steps hP he.symm
    rw [hcard] at hh
    omega
  · have hrf := bad_reflect_mem hp hP hr
    refine ⟨t,reflectResidue P L r,mem_filter.mpr ⟨hrf,?_⟩,?_⟩
    · rw [bad_reflect_invol hr]
      exact hg
    · rw [reflectResidue_card hP]
      exact hcard

#print axioms phase_interval
#print axioms actual_pool_image
#print axioms actual_pool_card
#print axioms actual_fixed_no_deficit
#print axioms actual_deficit_representative
end Tyler650.WindowSymmetry
