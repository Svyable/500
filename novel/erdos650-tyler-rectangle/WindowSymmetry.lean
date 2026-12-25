import Mathlib

/-! # Common-origin window reflection quotient
Exact open-window phase, common-period translations, and the fixed-class
payment injection. The natural-window consumer below retains the original
positive start and exact union vocabulary of F3Book.Window. -/
namespace Tyler650.WindowSymmetry
open Finset

def phaseLength (N : ℕ) (t : Bool) : ℤ := 3*(N:ℤ) + if t then 1 else 0

noncomputable def pool (S : Finset ℕ) (k L : ℤ) : Finset ℤ :=
  (Ioo 0 L).filter fun j => ∃ d∈S, (d:ℤ) ∣ k+j

noncomputable def row (d : ℕ) (k L : ℤ) : Finset ℤ :=
  (Ioo 0 L).filter fun j => (d:ℤ) ∣ k+j

def CommonPeriod (S : Finset ℕ) (P : ℤ) : Prop :=
  ∀ d∈S, (d:ℤ) ∣ P

theorem mem_pool {S : Finset ℕ} {k L j : ℤ} :
    j∈pool S k L ↔ 0<j ∧ j<L ∧ ∃ d∈S, (d:ℤ) ∣ k+j := by
  simp [pool,and_assoc]

theorem mem_row {d : ℕ} {k L j : ℤ} :
    j∈row d k L ↔ 0<j ∧ j<L ∧ (d:ℤ) ∣ k+j := by
  simp [row,and_assoc]

theorem dvd_add_period {d a p : ℤ} (h : d∣p) : d∣a+p ↔ d∣a := by
  constructor
  · intro h'
    simpa using dvd_sub h' h
  · intro h'
    exact dvd_add h' h

theorem dvd_reflect_period {d a p : ℤ} (h : d∣p) : d∣p-a ↔ d∣a := by
  constructor
  · intro h'
    simpa using dvd_sub h h'
  · intro h'
    exact dvd_sub h h'

theorem pool_translate {S : Finset ℕ} {P : ℤ} (h : CommonPeriod S P) (k L : ℤ) :
    pool S (k+P) L=pool S k L := by
  ext j
  simp only [mem_pool]
  have hc (d : ℕ) (hd : d∈S) : (d:ℤ)∣k+P+j ↔ (d:ℤ)∣k+j := by
    rw [show k+P+j=k+j+P by ring]
    exact dvd_add_period (h d hd)
  constructor
  · rintro ⟨hj,hL,d,hd,hdiv⟩
    exact ⟨hj,hL,d,hd,(hc d hd).mp hdiv⟩
  · rintro ⟨hj,hL,d,hd,hdiv⟩
    exact ⟨hj,hL,d,hd,(hc d hd).mpr hdiv⟩

theorem mem_reflect {S : Finset ℕ} {P : ℤ} (h : CommonPeriod S P) (k L j : ℤ) :
    L-j∈pool S (P-k-L) L ↔ j∈pool S k L := by
  simp only [mem_pool]
  have hc (d : ℕ) (hd : d∈S) : (d:ℤ)∣P-k-L+(L-j) ↔ (d:ℤ)∣k+j := by
    rw [show P-k-L+(L-j)=P-(k+j) by ring]
    exact dvd_reflect_period (h d hd)
  constructor
  · rintro ⟨hj,hL,d,hd,hdiv⟩
    exact ⟨by omega,by omega,d,hd,(hc d hd).mp hdiv⟩
  · rintro ⟨hj,hL,d,hd,hdiv⟩
    exact ⟨by omega,by omega,d,hd,(hc d hd).mpr hdiv⟩

theorem row_reflect {S : Finset ℕ} {P : ℤ} (h : CommonPeriod S P)
    {d : ℕ} (hd : d∈S) (k L j : ℤ) :
    L-j∈row d (P-k-L) L ↔ j∈row d k L := by
  simp only [mem_row]
  rw [show P-k-L+(L-j)=P-(k+j) by ring,dvd_reflect_period (h d hd)]
  constructor <;> rintro ⟨h1,h2,h3⟩ <;> exact ⟨by omega,by omega,h3⟩

theorem pool_reflect_image {S : Finset ℕ} {P : ℤ} (h : CommonPeriod S P) (k L : ℤ) :
    pool S (P-k-L) L=(pool S k L).image (fun j => L-j) := by
  ext j
  constructor
  · intro hj
    have h' : L-(L-j)∈pool S (P-k-L) L := by
      rw [show L-(L-j)=j by omega]
      exact hj
    exact mem_image.mpr ⟨L-j,(mem_reflect h k L (L-j)).mp h',by omega⟩
  · rintro hj
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
    exact (mem_reflect h k L a).mpr ha

theorem pool_reflect_card {S : Finset ℕ} {P : ℤ} (h : CommonPeriod S P) (k L : ℤ) :
    (pool S (P-k-L) L).card=(pool S k L).card := by
  rw [pool_reflect_image h]
  exact card_image_of_injective _ (by intro a b hab; change L-a=L-b at hab; omega)

theorem common_mod {S : Finset ℕ} {P : ℤ} (h : CommonPeriod S P) (k L : ℤ) :
    pool S k L=pool S (k%P) L := by
  have hm : CommonPeriod S (P*(k/P)) := by
    intro d hd
    exact dvd_mul_of_dvd_left (h d hd) _
  have hk : k%P+P*(k/P)=k := Int.emod_add_mul_ediv k P
  simpa only [hk] using pool_translate hm (k%P) L

theorem row_mod {S : Finset ℕ} {P : ℤ} (h : CommonPeriod S P)
    {d : ℕ} (hd : d∈S) (k L : ℤ) :
    row d k L=row d (k%P) L := by
  ext j
  simp only [mem_row]
  have hm : (d:ℤ)∣P*(k/P) := dvd_mul_of_dvd_left (h d hd) _
  have hk : k%P+P*(k/P)=k := Int.emod_add_mul_ediv k P
  rw [show k+j=k%P+j+P*(k/P) by calc
    k+j = (k%P+P*(k/P))+j := by rw [hk]
    _ = _ := by ring,dvd_add_period hm]

/-- Every reflection-fixed start pays for every selected step by a distinct
interior mark. Even quotient labels pay to the right of the centre;
odd quotient labels pay to the left. The open boundaries are strict. -/
theorem fixed_window_no_deficit {S : Finset ℕ} {N : ℕ} {k L : ℤ}
    (hL : 3*(N:ℤ)≤L)
    (steps : ∀ d∈S, 0<d ∧ d≤N)
    (fixed : ∀ d∈S, (d:ℤ)∣2*k+L) :
    S.card≤(pool S k L).card := by
  classical
  let q : ℕ→ℤ := fun d => if hd : d∈S then Classical.choose (fixed d hd) else 0
  have hq (d : ℕ) (hd : d∈S) : 2*k+L=(d:ℤ)*q d := by
    simp only [q,dif_pos hd]
    exact Classical.choose_spec (fixed d hd)
  let pay : ℕ→ℤ := fun d =>
    (d:ℤ)*(q d/2+(if q d%2=0 then 1 else 0))-k
  have even_pay (d : ℕ) (hd : d∈S) (he : q d%2=0) :
      2*pay d-L=2*(d:ℤ) := by
    simp only [pay,if_pos he]
    calc
      _ = (d:ℤ)*(2*(q d/2+1))-(2*k+L) := by ring
      _ = (d:ℤ)*(2*(q d/2+1)-q d) := by rw [hq d hd,mul_sub]
      _ = 2*(d:ℤ) := by
        have hh : 2*(q d/2+1)-q d=2 := by omega
        rw [hh,mul_comm]
  have odd_pay (d : ℕ) (hd : d∈S) (he : q d%2≠0) :
      2*pay d-L=-(d:ℤ) := by
    simp only [pay,if_neg he,add_zero]
    calc
      _ = (d:ℤ)*(2*(q d/2))-(2*k+L) := by ring
      _ = (d:ℤ)*(2*(q d/2)-q d) := by rw [hq d hd,mul_sub]
      _ = -(d:ℤ) := by
        have hh : 2*(q d/2)-q d=(-1:ℤ) := by omega
        rw [hh,mul_neg_one]
  apply card_le_card_of_injOn pay
  · intro d hd
    have hd' : d∈S := mem_coe.mp hd
    have dp : 0<(d:ℤ) := by exact_mod_cast (steps d hd').1
    have du : (d:ℤ)≤N := by exact_mod_cast (steps d hd').2
    have hwin : 0<pay d ∧ pay d<L := by
      by_cases he : q d%2=0
      · have hh := even_pay d hd' he
        omega
      · have hh := odd_pay d hd' he
        omega
    refine mem_coe.mpr (mem_pool.mpr ⟨hwin.1,hwin.2,d,hd',?_⟩)
    refine ⟨q d/2+(if q d%2=0 then 1 else 0),?_⟩
    unfold pay
    ring
  · intro d hd e he hsame
    have hd' : d∈S := mem_coe.mp hd
    have he' : e∈S := mem_coe.mp he
    have dp : 0<(d:ℤ) := by exact_mod_cast (steps d hd').1
    have ep : 0<(e:ℤ) := by exact_mod_cast (steps e he').1
    by_cases hb : q d%2=0 <;> by_cases hc : q e%2=0
    · have h1 := even_pay d hd' hb
      have h2 := even_pay e he' hc
      omega
    · have h1 := even_pay d hd' hb
      have h2 := odd_pay e he' hc
      omega
    · have h1 := odd_pay d hd' hb
      have h2 := even_pay e he' hc
      omega
    · have h1 := odd_pay d hd' hb
      have h2 := odd_pay e he' hc
      omega

def reflectResidue (P L k : ℤ) : ℤ := (-L-k)%P

theorem reflectResidue_range {P : ℤ} (hp : 0<P) (L k : ℤ) :
    0≤reflectResidue P L k ∧ reflectResidue P L k<P :=
  ⟨Int.emod_nonneg _ hp.ne',Int.emod_lt_of_pos _ hp⟩

theorem reflectResidue_twice (P L k : ℤ) :
    reflectResidue P L (reflectResidue P L k)=k%P := by
  have h : ((-L-k)%P) ≡ (-L-k) [ZMOD P] := by simp [Int.ModEq]
  have h' := h.sub_left (-L)
  change (-L-((-L-k)%P))%P=(-L-(-L-k))%P at h'
  change (-L-((-L-k)%P))%P=k%P
  rw [show -L-(-L-k)=k by ring] at h'
  exact h'

theorem reflectResidue_card {S : Finset ℕ} {P : ℤ} (h : CommonPeriod S P) (L k : ℤ) :
    (pool S (reflectResidue P L k) L).card=(pool S k L).card := by
  have hz : CommonPeriod S 0 := fun d _ => dvd_zero _
  have hcard := pool_reflect_card hz k L
  rw [show 0-k-L=(-L-k) by ring,common_mod h (-L-k) L] at hcard
  exact hcard

theorem fixed_residue_no_deficit {S : Finset ℕ} {N : ℕ} {P L k : ℤ}
    (hL : 3*(N:ℤ)≤L) (steps : ∀ d∈S, 0<d ∧ d≤N)
    (hP : CommonPeriod S P) (hf : reflectResidue P L k=k) :
    S.card≤(pool S k L).card := by
  have hmodeq : (-L-k) ≡ k [ZMOD P] := by
    unfold Int.ModEq
    calc
      (-L-k)%P = k := hf
      _ = k%P := by
        rw [←hf]
        simp [reflectResidue]
  have hdiv : P∣2*k+L := by
    have h := Int.modEq_iff_dvd.mp hmodeq
    rw [show k-(-L-k)=2*k+L by ring] at h
    exact h
  exact fixed_window_no_deficit hL steps (fun d hd => dvd_trans (hP d hd) hdiv)

noncomputable def bad (S : Finset ℕ) (P L : ℤ) : Finset ℤ :=
  (Ico 0 P).filter fun k => (pool S k L).card<S.card

noncomputable def representatives (S : Finset ℕ) (P L : ℤ) : Finset ℤ :=
  (bad S P L).filter fun k => k<reflectResidue P L k

theorem bad_reflect_mem {S : Finset ℕ} {P L k : ℤ} (hp : 0<P)
    (hP : CommonPeriod S P) (hk : k∈bad S P L) :
    reflectResidue P L k∈bad S P L := by
  have hr := reflectResidue_range hp L k
  exact mem_filter.mpr ⟨mem_Ico.mpr hr,by
    rw [reflectResidue_card hP]; exact (mem_filter.mp hk).2⟩

theorem bad_reflect_invol {S : Finset ℕ} {P L k : ℤ} (hk : k∈bad S P L) :
    reflectResidue P L (reflectResidue P L k)=k := by
  have hr := mem_Ico.mp (mem_filter.mp hk).1
  rw [reflectResidue_twice,Int.emod_eq_of_lt hr.1 hr.2]

/-- Reflection acts freely on the actual deficient-residue census. There is
no division by two for arbitrary windows, only for this proved free set. -/
theorem bad_card_twice_representatives {S : Finset ℕ} {N : ℕ} {P L : ℤ}
    (hp : 0<P) (hL : 3*(N:ℤ)≤L) (steps : ∀ d∈S, 0<d ∧ d≤N)
    (hP : CommonPeriod S P) :
    (bad S P L).card=2*(representatives S P L).card := by
  classical
  let B := bad S P L
  let R := representatives S P L
  let f := reflectResidue P L
  have hfree (k : ℤ) (hk : k∈B) : f k≠k := by
    intro h
    exact (not_le_of_gt (mem_filter.mp hk).2) (fixed_residue_no_deficit hL steps hP h)
  have hdis : Disjoint R (R.image f) := by
    apply disjoint_left.mpr
    intro k hk hki
    obtain ⟨a,ha,he⟩ := mem_image.mp hki
    have haB : a∈B := (mem_filter.mp ha).1
    have haLt : a<f a := (mem_filter.mp ha).2
    have hkLt : k<f k := (mem_filter.mp hk).2
    have hinv : f (f a)=a := bad_reflect_invol haB
    rw [←he,hinv] at hkLt
    omega
  have hcover : B=R∪R.image f := by
    ext k
    constructor
    · intro hk
      rcases lt_trichotomy k (f k) with hl|he|hg
      · exact mem_union_left _ (mem_filter.mpr ⟨hk,hl⟩)
      · exact False.elim (hfree k hk he.symm)
      · have hfk : f k∈B := bad_reflect_mem hp hP hk
        have hinv : f (f k)=k := bad_reflect_invol hk
        have hr : f k∈R := mem_filter.mpr ⟨hfk,by
          change f k<f (f k)
          rw [hinv]
          exact hg⟩
        exact mem_union_right _ (mem_image.mpr ⟨f k,hr,hinv⟩)
    · intro hk
      rcases mem_union.mp hk with hk|hk
      · exact (mem_filter.mp hk).1
      · obtain ⟨a,ha,rfl⟩ := mem_image.mp hk
        exact bad_reflect_mem hp hP (mem_filter.mp ha).1
  have hinj : Set.InjOn f R := by
    intro a ha b hb he
    have haB : a∈B := (mem_filter.mp (mem_coe.mp ha)).1
    have hbB : b∈B := (mem_filter.mp (mem_coe.mp hb)).1
    calc
      a = f (f a) := (bad_reflect_invol haB).symm
      _ = f (f b) := congrArg f he
      _ = b := bad_reflect_invol hbB
  change B.card=2*R.card
  rw [hcover,card_union_of_disjoint hdis,card_image_of_injOn hinj]
  omega

#print axioms pool_translate
#print axioms pool_reflect_image
#print axioms row_reflect
#print axioms common_mod
#print axioms fixed_window_no_deficit
#print axioms fixed_residue_no_deficit
#print axioms bad_card_twice_representatives
end Tyler650.WindowSymmetry
