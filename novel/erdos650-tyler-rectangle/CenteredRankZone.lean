import CenteredCapReplay

/-! # Centered rank zones for the exact common-origin window
The radial coefficient model is an exact bijection, not a phase-independent
row approximation. Low and far ranks of the centered long rows occupy
disjoint radial bands, and the three far-rank types have bounded fibers. -/
namespace Tyler650.WindowSymmetry
open Finset

theorem coeff_hit {d : ℕ} {k L q n : ℤ}
    (hq : 2*k+L=(d:ℤ)*q) (hpar : n%2=q%2)
    (hlo : -L < (d:ℤ)*n) (hhi : (d:ℤ)*n < L) :
    ∃ y∈row d k L, 2*y-L=(d:ℤ)*n := by
  let z := (q+n)/2
  let y := (d:ℤ)*z-k
  have hz : 2*z=q+n := by dsimp [z]; omega
  have hy : 2*y-L=(d:ℤ)*n := by
    calc
      2*y-L = (d:ℤ)*(2*z)-(2*k+L) := by dsimp [y]; ring
      _ = (d:ℤ)*n := by rw [hz,hq]; ring
  refine ⟨y,mem_row.mpr ⟨by omega,by omega,?_⟩,hy⟩
  exact ⟨z,by dsimp [y]; ring⟩

theorem row_coeff {d : ℕ} {k L q y : ℤ}
    (hq : 2*k+L=(d:ℤ)*q) (hy : y∈row d k L) :
    ∃ n : ℤ, n%2=q%2 ∧ -L < (d:ℤ)*n ∧ (d:ℤ)*n < L ∧ 2*y-L=(d:ℤ)*n := by
  obtain ⟨hl,hu,z,hz⟩ := mem_row.mp hy
  have he : 2*y-L=(d:ℤ)*(2*z-q) := by
    calc
      _ = 2*(k+y)-(2*k+L) := by ring
      _ = _ := by rw [hz,hq]; ring
  exact ⟨2*z-q,by omega,by omega,by omega,he⟩

theorem coeff_valid {d : ℕ} {L a n : ℤ} (dp : 0 < (d:ℤ))
    (ha : (d:ℤ)*a < L) (hn : -a ≤ n ∧ n ≤ a) :
    -L < (d:ℤ)*n ∧ (d:ℤ)*n < L := by
  have h1 := mul_le_mul_of_nonneg_left hn.1 dp.le
  have h2 := mul_le_mul_of_nonneg_left hn.2 dp.le
  rw [mul_neg] at h1
  exact ⟨by linarith,by linarith⟩

theorem coeff_bounded {d : ℕ} {L z n : ℤ} (dp : 0 < (d:ℤ))
    (hL : L ≤ (d:ℤ)*z) (hn : -L < (d:ℤ)*n ∧ (d:ℤ)*n < L) :
    -z < n ∧ n < z := by
  constructor
  · by_contra! hh
    have h := mul_le_mul_of_nonneg_left hh dp.le
    rw [mul_neg] at h
    linarith [hn.1]
  · by_contra! hh
    have h := mul_le_mul_of_nonneg_left hh dp.le
    linarith [hn.2]

theorem row_coeff_lower {d : ℕ} {k L q : ℤ} {A : Finset ℤ}
    (dp : 0 < (d:ℤ)) (hq : 2*k+L=(d:ℤ)*q)
    (hA : ∀ n∈A, n%2=q%2 ∧ -L < (d:ℤ)*n ∧ (d:ℤ)*n < L) :
    A.card ≤ (row d k L).card := by
  have hs : A.image (fun n => (d:ℤ)*n)⊆(row d k L).image (fun y => 2*y-L) := by
    intro g hg
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hg
    obtain ⟨y,hy,he⟩ := coeff_hit hq (hA n hn).1 (hA n hn).2.1 (hA n hn).2.2
    exact mem_image.mpr ⟨y,hy,he⟩
  have hc := card_le_card hs
  rwa [card_image_of_injective _ (show Function.Injective (fun n : ℤ => (d:ℤ)*n) from fun a b h => mul_left_cancel₀ dp.ne' h),
    card_image_of_injective _ (by intro a b h; change 2*a-L=2*b-L at h; omega)] at hc

theorem row_coeff_exact {d : ℕ} {k L q : ℤ} {A : Finset ℤ}
    (dp : 0 < (d:ℤ)) (hq : 2*k+L=(d:ℤ)*q)
    (hA : ∀ n, n∈A ↔ n%2=q%2 ∧ -L < (d:ℤ)*n ∧ (d:ℤ)*n < L) :
    (row d k L).card=A.card := by
  have hlow := row_coeff_lower dp hq (fun n hn => (hA n).mp hn)
  have hsub : (row d k L).image (fun y => 2*y-L)⊆A.image (fun n => (d:ℤ)*n) := by
    intro g hg
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hg
    obtain ⟨n,hpar,hl,hu,he⟩ := row_coeff hq hy
    exact mem_image.mpr ⟨n,(hA n).mpr ⟨hpar,hl,hu⟩,he.symm⟩
  have hc := card_le_card hsub
  rw [card_image_of_injective _ (by intro a b h; change 2*a-L=2*b-L at h; omega),
    card_image_of_injective _ (show Function.Injective (fun n : ℤ => (d:ℤ)*n) from fun a b h => mul_left_cancel₀ dp.ne' h)] at hc
  exact le_antisymm hc hlow

theorem even_short_card {d : ℕ} {k L q : ℤ} (dp : 0 < (d:ℤ)) (hq : 2*k+L=(d:ℤ)*q)
    (he : q%2=0) (hl : (d:ℤ)*2 < L) (hu : L ≤ (d:ℤ)*4) :
    (row d k L).card=3 := by
  have h := row_coeff_exact (A:={-2,0,2}) dp hq (by
    intro n
    constructor
    · intro hn
      simp only [mem_insert,mem_singleton] at hn
      have hpar : n%2=q%2 := by omega
      have hvalid := coeff_valid dp hl (show (-2:ℤ) ≤ n ∧ n ≤ 2 by omega)
      exact ⟨hpar,hvalid⟩
    · rintro ⟨hpar,hlo,hhi⟩
      have hb := coeff_bounded dp hu ⟨hlo,hhi⟩
      simp only [mem_insert,mem_singleton]
      omega)
  have hc : ({-2,0,2}:Finset ℤ).card=3 := by decide
  exact h.trans hc

theorem even_long_card {d : ℕ} {k L q : ℤ} (dp : 0 < (d:ℤ)) (hq : 2*k+L=(d:ℤ)*q)
    (he : q%2=0) (hl : (d:ℤ)*4 < L) (hu : L ≤ (d:ℤ)*6) :
    (row d k L).card=5 := by
  have h := row_coeff_exact (A:={-4,-2,0,2,4}) dp hq (by
    intro n
    constructor
    · intro hn
      simp only [mem_insert,mem_singleton] at hn
      have hpar : n%2=q%2 := by omega
      have hvalid := coeff_valid dp hl (show (-4:ℤ) ≤ n ∧ n ≤ 4 by omega)
      exact ⟨hpar,hvalid⟩
    · rintro ⟨hpar,hlo,hhi⟩
      have hb := coeff_bounded dp hu ⟨hlo,hhi⟩
      simp only [mem_insert,mem_singleton]
      omega)
  have hc : ({-4,-2,0,2,4}:Finset ℤ).card=5 := by decide
  exact h.trans hc

theorem odd_two_card {d : ℕ} {k L q : ℤ} (dp : 0 < (d:ℤ)) (hq : 2*k+L=(d:ℤ)*q)
    (he : q%2≠0) (hl : (d:ℤ) < L) (hu : L ≤ (d:ℤ)*3) :
    (row d k L).card=2 := by
  have h := row_coeff_exact (A:={-1,1}) dp hq (by
    intro n
    constructor
    · intro hn
      simp only [mem_insert,mem_singleton] at hn
      exact ⟨by omega,coeff_valid (a:=1) dp (by simpa using hl) (show (-1:ℤ) ≤ n ∧ n ≤ 1 by omega)⟩
    · rintro ⟨hpar,hlo,hhi⟩
      have hb := coeff_bounded dp hu ⟨hlo,hhi⟩
      simp only [mem_insert,mem_singleton]
      omega)
  have hc : ({-1,1}:Finset ℤ).card=2 := by decide
  exact h.trans hc

theorem odd_four_card {d : ℕ} {k L q : ℤ} (dp : 0 < (d:ℤ)) (hq : 2*k+L=(d:ℤ)*q)
    (he : q%2≠0) (hl : (d:ℤ)*3 < L) (hu : L ≤ (d:ℤ)*5) :
    (row d k L).card=4 := by
  have h := row_coeff_exact (A:={-3,-1,1,3}) dp hq (by
    intro n
    constructor
    · intro hn
      simp only [mem_insert,mem_singleton] at hn
      exact ⟨by omega,coeff_valid dp hl (show (-3:ℤ) ≤ n ∧ n ≤ 3 by omega)⟩
    · rintro ⟨hpar,hlo,hhi⟩
      have hb := coeff_bounded dp hu ⟨hlo,hhi⟩
      simp only [mem_insert,mem_singleton]
      omega)
  have hc : ({-3,-1,1,3}:Finset ℤ).card=4 := by decide
  exact h.trans hc

theorem odd_six_card {d : ℕ} {k L q : ℤ} (dp : 0 < (d:ℤ)) (hq : 2*k+L=(d:ℤ)*q)
    (he : q%2≠0) (hl : (d:ℤ)*5 < L) (hu : L ≤ (d:ℤ)*7) :
    (row d k L).card=6 := by
  have h := row_coeff_exact (A:={-5,-3,-1,1,3,5}) dp hq (by
    intro n
    constructor
    · intro hn
      simp only [mem_insert,mem_singleton] at hn
      exact ⟨by omega,coeff_valid dp hl (show (-5:ℤ) ≤ n ∧ n ≤ 5 by omega)⟩
    · rintro ⟨hpar,hlo,hhi⟩
      have hb := coeff_bounded dp hu ⟨hlo,hhi⟩
      simp only [mem_insert,mem_singleton]
      omega)
  have hc : ({-5,-3,-1,1,3,5}:Finset ℤ).card=6 := by decide
  exact h.trans hc

theorem even_at_most_six_bound {d : ℕ} {k L q : ℤ} (dp : 0 < (d:ℤ)) (hq : 2*k+L=(d:ℤ)*q)
    (he : q%2=0) (hc : (row d k L).card ≤ 6) : L ≤ (d:ℤ)*6 := by
  by_contra! hl
  have h := row_coeff_lower (A:={-6,-4,-2,0,2,4,6}) dp hq (by
    intro n hn
    simp only [mem_insert,mem_singleton] at hn
    exact ⟨by omega,coeff_valid dp hl (show (-6:ℤ) ≤ n ∧ n ≤ 6 by omega)⟩)
  have hA : ({-6,-4,-2,0,2,4,6}:Finset ℤ).card=7 := by decide
  omega

theorem odd_at_most_six_bound {d : ℕ} {k L q : ℤ} (dp : 0 < (d:ℤ)) (hq : 2*k+L=(d:ℤ)*q)
    (he : q%2≠0) (hc : (row d k L).card ≤ 6) : L ≤ (d:ℤ)*7 := by
  by_contra! hl
  have h := row_coeff_lower (A:={-7,-5,-3,-1,1,3,5,7}) dp hq (by
    intro n hn
    simp only [mem_insert,mem_singleton] at hn
    exact ⟨by omega,coeff_valid dp hl (show (-7:ℤ) ≤ n ∧ n ≤ 7 by omega)⟩)
  have hA : ({-7,-5,-3,-1,1,3,5,7}:Finset ℤ).card=8 := by decide
  omega

/-- Exact parity and hit-count rank zones. The only possible two-hit centered
row is the aligned N step at L=3N; it is excluded from the 3–6 inventory. -/
theorem centered_zone {d N : ℕ} {k L q : ℤ}
    (dp : 0 < d) (du : d ≤ N) (hL : 3*(N:ℤ) ≤ L) (hq : 2*k+L=(d:ℤ)*q)
    (hc : (row d k L).card ≤ 6) :
    ((row d k L).card=2 ∧ q%2≠0 ∧ d=N ∧ L=3*(N:ℤ)) ∨
    ((row d k L).card=3 ∧ q%2=0 ∧ (d:ℤ)*2 < L ∧ L ≤ (d:ℤ)*4) ∨
    ((row d k L).card=4 ∧ q%2≠0 ∧ (d:ℤ)*3 < L ∧ L ≤ (d:ℤ)*5) ∨
    ((row d k L).card=5 ∧ q%2=0 ∧ (d:ℤ)*4 < L ∧ L ≤ (d:ℤ)*6) ∨
    ((row d k L).card=6 ∧ q%2≠0 ∧ (d:ℤ)*5 < L ∧ L ≤ (d:ℤ)*7) := by
  have dp' : 0 < (d:ℤ) := by exact_mod_cast dp
  have du' : (d:ℤ) ≤ N := by exact_mod_cast du
  have h2 : (d:ℤ)*2 < L := by omega
  by_cases he : q%2=0
  · have hu := even_at_most_six_bound dp' hq he hc
    by_cases h4 : L ≤ (d:ℤ)*4
    · exact Or.inr (Or.inl ⟨even_short_card dp' hq he h2 h4,he,h2,h4⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨even_long_card dp' hq he (lt_of_not_ge h4) hu,he,lt_of_not_ge h4,hu⟩)))
  · have hu := odd_at_most_six_bound dp' hq he hc
    by_cases h3 : L ≤ (d:ℤ)*3
    · exact Or.inl ⟨odd_two_card dp' hq he (by omega) h3,he,by omega,by omega⟩
    · by_cases h5 : L ≤ (d:ℤ)*5
      · exact Or.inr (Or.inr (Or.inl ⟨odd_four_card dp' hq he (lt_of_not_ge h3) h5,he,lt_of_not_ge h3,h5⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨odd_six_card dp' hq he (lt_of_not_ge h5) hu,he,lt_of_not_ge h5,hu⟩)))


noncomputable def centeredRank (S : Finset ℕ) (k L : ℤ) (h : ℕ) : Finset ℕ :=
  (centered S k L).filter fun d => (row d k L).card=h

theorem radial_hit {S : Finset ℕ} {d : ℕ} {k L q n : ℤ}
    (hd : d∈S) (hq : 2*k+L=(d:ℤ)*q) (hp : n%2=q%2)
    (lo : -L < (d:ℤ)*n) (hi : (d:ℤ)*n < L) :
    (d:ℤ)*n∈(pool S k L).image (fun y => 2*y-L) := by
  obtain ⟨y,hy,he⟩ := coeff_hit hq hp lo hi
  obtain ⟨hl,hu,hdiv⟩ := mem_row.mp hy
  exact mem_image.mpr ⟨y,mem_pool.mpr ⟨hl,hu,d,hd,hdiv⟩,he⟩

theorem radial_both {S : Finset ℕ} {d : ℕ} {k L q n g : ℤ}
    (hd : d∈S) (hq : 2*k+L=(d:ℤ)*q) (hp : n%2=q%2)
    (hg : g=(d:ℤ)*n) (lo : 0 < g) (hi : g < L) :
    g∈(pool S k L).image (fun y => 2*y-L) ∧
      -g∈(pool S k L).image (fun y => 2*y-L) := by
  constructor
  · rw [hg]
    exact radial_hit hd hq hp (by omega) (by omega)
  · rw [hg,←mul_neg]
    exact radial_hit hd hq (by omega) (by rw [mul_neg]; omega) (by rw [mul_neg]; omega)


/-- Saturation geometry in signed doubled midpoint coordinates. -/
def PackedCenteredWith (S : Finset ℕ) (N : ℕ) (k L : ℤ) (A : Finset ℕ) : Prop :=
  ∀ y∈pool S k L, let g := 2*y-L
    g=0 ∨ (N∈centered S k L ∧ (g=(N:ℤ) ∨ g= -(N:ℤ))) ∨
    (∃ d∈centeredRank S k L 4, L ≤ 5*(d:ℤ) ∧ 3*(d:ℤ) ≤ 2*(N:ℤ) ∧
      (∃ r∈A, 3*(d:ℤ)=2*(r:ℤ)) ∧
      (g=(d:ℤ) ∨ g= -(d:ℤ))) ∨
    (∃ d∈A, L ≤ 4*(d:ℤ) ∧ d ≤ N ∧
      (g=2*(d:ℤ) ∨ g= -2*(d:ℤ)))

def PackedCentered (S : Finset ℕ) (N : ℕ) (k L : ℤ) : Prop :=
  PackedCenteredWith S N k L (centeredRank S k L 3)

set_option maxHeartbeats 750000 in
/-- One near gap for each 4–6-hit centered row, with disjoint rank zones.
Far gaps can coincide across types but not within a type. -/
theorem centered_rank_zone_bound {S : Finset ℕ} {N : ℕ} {k L : ℤ}
    (hL : 3*(N:ℤ) ≤ L) (steps : ∀ d∈S, 0 < d ∧ d ≤ N) :
    let a := (centeredRank S k L 3).card
    let b := (centeredRank S k L 5).card
    let c := (centeredRank S k L 4).card
    let e := (centeredRank S k L 6).card
    2*(b+c+e+max (a+e) (max (a+b-1) (max a (max b (max c e))))) + (if 0 < a+b then 1 else 0) ≤
      (pool S k L).card ∧
    (a+b+c+e=7 → (pool S k L).card ≤ 15 → PackedCentered S N k L) ∧
    (L=3*(N:ℤ) → N∈centeredRank S k L 2 → a+b+c+e=6 →
      (pool S k L).card ≤ 15 →
      ∃ X : Finset ℕ, PackedCenteredWith S N k L X ∧ (X.card ≤ 4 ∨ c ≤ 2)) := by
  classical
  dsimp
  let A := centeredRank S k L 3
  let B := centeredRank S k L 5
  let C := centeredRank S k L 4
  let E := centeredRank S k L 6
  let D := centered S k L
  let R := (pool S k L).image (fun y => 2*y-L)
  let q : ℕ→ℤ := fun d => if hd : d∈D then Classical.choose ((mem_filter.mp hd).2) else 0
  have hq (d : ℕ) (hd : d∈D) : 2*k+L=(d:ℤ)*q d := by
    simp only [q,dif_pos hd]
    exact Classical.choose_spec ((mem_filter.mp hd).2)
  have data (d h : ℕ) (hd : d∈centeredRank S k L h) :
      d∈S ∧ 0 < (d:ℤ) ∧ d ≤ N ∧ 2*k+L=(d:ℤ)*q d ∧ (row d k L).card=h := by
    have hD : d∈D := (mem_filter.mp hd).1
    have hS : d∈S := (mem_filter.mp hD).1
    exact ⟨hS,by exact_mod_cast (steps d hS).1,(steps d hS).2,hq d hD,(mem_filter.mp hd).2⟩
  have zoneA (d : ℕ) (hd : d∈A) :
      q d%2 =0 ∧ (d:ℤ)*2 < L ∧ L ≤ (d:ℤ)*4 := by
    obtain ⟨hS,dp,du,hq',hc⟩ := data d 3 hd
    rcases centered_zone (by exact_mod_cast dp) du hL hq' (by omega) with h2|h3|h4|h5|h6
    · omega
    · exact h3.2
    · omega
    · omega
    · omega
  have zoneB (d : ℕ) (hd : d∈B) :
      q d%2 =0 ∧ (d:ℤ)*4 < L ∧ L ≤ (d:ℤ)*6 := by
    obtain ⟨hS,dp,du,hq',hc⟩ := data d 5 hd
    rcases centered_zone (by exact_mod_cast dp) du hL hq' (by omega) with h2|h3|h4|h5|h6
    · omega
    · omega
    · omega
    · exact h5.2
    · omega
  have zoneC (d : ℕ) (hd : d∈C) :
      q d%2 ≠0 ∧ (d:ℤ)*3 < L ∧ L ≤ (d:ℤ)*5 := by
    obtain ⟨hS,dp,du,hq',hc⟩ := data d 4 hd
    rcases centered_zone (by exact_mod_cast dp) du hL hq' (by omega) with h2|h3|h4|h5|h6
    · omega
    · omega
    · exact h4.2
    · omega
    · omega
  have zoneE (d : ℕ) (hd : d∈E) :
      q d%2 ≠0 ∧ (d:ℤ)*5 < L ∧ L ≤ (d:ℤ)*7 := by
    obtain ⟨hS,dp,du,hq',hc⟩ := data d 6 hd
    rcases centered_zone (by exact_mod_cast dp) du hL hq' (by omega) with h2|h3|h4|h5|h6
    · omega
    · omega
    · omega
    · omega
    · exact h6.2

  let NB := B.image (fun d : ℕ => 2*(d:ℤ))
  let NC := C.image (fun d : ℕ => (d:ℤ))
  let NE := E.image (fun d : ℕ => (d:ℤ))
  let FA := A.image (fun d : ℕ => 2*(d:ℤ))
  let FB := B.image (fun d : ℕ => 4*(d:ℤ))
  let FC := C.image (fun d : ℕ => 3*(d:ℤ))
  let FE := E.image (fun d : ℕ => 5*(d:ℤ))
  let U := (NB∪NC)∪NE
  let V := ((FA∪FB)∪FC)∪FE
  have boundsNB (g : ℤ) (hg : g∈NB) : L ≤ 3*g ∧ 2*g < L ∧ 0 < g ∧ g∈R ∧ -g∈R := by
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hg
    obtain ⟨hS,dp,du,hq',hc⟩ := data d 5 hd
    obtain ⟨hp,hl,hu⟩ := zoneB d hd
    have hr := radial_both (n:=2) hS hq' (by omega) (show 2*(d:ℤ)=(d:ℤ)*2 by ring) (by omega) (by omega)
    exact ⟨by omega,by omega,by omega,hr⟩
  have cardNB : NB.card=B.card := by
    apply card_image_of_injective
    intro a b h
    change 2*(a:ℤ)=2*(b:ℤ) at h
    omega
  have boundsNC (g : ℤ) (hg : g∈NC) : L ≤ 5*g ∧ 3*g < L ∧ 0 < g ∧ g∈R ∧ -g∈R := by
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hg
    obtain ⟨hS,dp,du,hq',hc⟩ := data d 4 hd
    obtain ⟨hp,hl,hu⟩ := zoneC d hd
    have hr := radial_both (n:=1) hS hq' (by omega) (show 1*(d:ℤ)=(d:ℤ)*1 by ring) (by omega) (by omega)
    exact ⟨by omega,by omega,by omega,by simpa only [one_mul] using hr⟩
  have cardNC : NC.card=C.card := by
    apply card_image_of_injective
    intro a b h
    change (a:ℤ)=(b:ℤ) at h
    omega
  have boundsNE (g : ℤ) (hg : g∈NE) : 5*g < L ∧ 0 < g ∧ g∈R ∧ -g∈R := by
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hg
    obtain ⟨hS,dp,du,hq',hc⟩ := data d 6 hd
    obtain ⟨hp,hl,hu⟩ := zoneE d hd
    have hr := radial_both (n:=1) hS hq' (by omega) (show 1*(d:ℤ)=(d:ℤ)*1 by ring) (by omega) (by omega)
    exact ⟨by omega,by omega,by simpa only [one_mul] using hr⟩
  have cardNE : NE.card=E.card := by
    apply card_image_of_injective
    intro a b h
    change (a:ℤ)=(b:ℤ) at h
    omega
  have boundsFA (g : ℤ) (hg : g∈FA) : L ≤ 2*g ∧ 0 < g ∧ g∈R ∧ -g∈R := by
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hg
    obtain ⟨hS,dp,du,hq',hc⟩ := data d 3 hd
    obtain ⟨hp,hl,hu⟩ := zoneA d hd
    have hr := radial_both (n:=2) hS hq' (by omega) (show 2*(d:ℤ)=(d:ℤ)*2 by ring) (by omega) (by omega)
    exact ⟨by omega,by omega,hr⟩
  have cardFA : FA.card=A.card := by
    apply card_image_of_injective
    intro a b h
    change 2*(a:ℤ)=2*(b:ℤ) at h
    omega
  have boundsFB (g : ℤ) (hg : g∈FB) : L ≤ 2*g ∧ 0 < g ∧ g∈R ∧ -g∈R := by
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hg
    obtain ⟨hS,dp,du,hq',hc⟩ := data d 5 hd
    obtain ⟨hp,hl,hu⟩ := zoneB d hd
    have hr := radial_both (n:=4) hS hq' (by omega) (show 4*(d:ℤ)=(d:ℤ)*4 by ring) (by omega) (by omega)
    exact ⟨by omega,by omega,hr⟩
  have cardFB : FB.card=B.card := by
    apply card_image_of_injective
    intro a b h
    change 4*(a:ℤ)=4*(b:ℤ) at h
    omega
  have boundsFC (g : ℤ) (hg : g∈FC) : L ≤ 2*g ∧ 0 < g ∧ g∈R ∧ -g∈R := by
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hg
    obtain ⟨hS,dp,du,hq',hc⟩ := data d 4 hd
    obtain ⟨hp,hl,hu⟩ := zoneC d hd
    have hr := radial_both (n:=3) hS hq' (by omega) (show 3*(d:ℤ)=(d:ℤ)*3 by ring) (by omega) (by omega)
    exact ⟨by omega,by omega,hr⟩
  have cardFC : FC.card=C.card := by
    apply card_image_of_injective
    intro a b h
    change 3*(a:ℤ)=3*(b:ℤ) at h
    omega
  have boundsFE (g : ℤ) (hg : g∈FE) : L ≤ 2*g ∧ 0 < g ∧ g∈R ∧ -g∈R := by
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hg
    obtain ⟨hS,dp,du,hq',hc⟩ := data d 6 hd
    obtain ⟨hp,hl,hu⟩ := zoneE d hd
    have hr := radial_both (n:=5) hS hq' (by omega) (show 5*(d:ℤ)=(d:ℤ)*5 by ring) (by omega) (by omega)
    exact ⟨by omega,by omega,hr⟩
  have cardFE : FE.card=E.card := by
    apply card_image_of_injective
    intro a b h
    change 5*(a:ℤ)=5*(b:ℤ) at h
    omega

  have hNC : Disjoint NB NC := disjoint_left.mpr (by
    intro g hb hc
    have h1 := (boundsNB g hb).1
    have h2 := (boundsNC g hc).2.1
    omega)
  have hNE : Disjoint (NB∪NC) NE := disjoint_left.mpr (by
    intro g hh he
    have h := (boundsNE g he).1
    rcases mem_union.mp hh with hb|hc
    · have hb' := (boundsNB g hb).1
      omega
    · have hc' := (boundsNC g hc).1
      omega)
  have hU : U.card=B.card+C.card+E.card := by
    dsimp [U]
    rw [card_union_of_disjoint hNE,card_union_of_disjoint hNC,cardNB,cardNC,cardNE]
  have ub (g : ℤ) (hg : g∈U) : 2*g < L ∧ 0 < g ∧ g∈R ∧ -g∈R := by
    rcases mem_union.mp hg with hg|hg
    · rcases mem_union.mp hg with hb|hc
      · exact (boundsNB g hb).2
      · have h := boundsNC g hc
        exact ⟨by omega,h.2.2⟩
    · have h := boundsNE g hg
      exact ⟨by omega,h.2⟩
  have vb (g : ℤ) (hg : g∈V) : L ≤ 2*g ∧ 0 < g ∧ g∈R ∧ -g∈R := by
    rcases mem_union.mp hg with hg|hg
    · rcases mem_union.mp hg with hg|hg
      · rcases mem_union.mp hg with hg|hg
        · exact boundsFA g hg
        · exact boundsFB g hg
      · exact boundsFC g hg
    · exact boundsFE g hg
  have hUV : Disjoint U V := disjoint_left.mpr (by
    intro g hu hv
    have h1 := (ub g hu).1
    have h2 := (vb g hv).1
    omega)
  have leA : A.card ≤ V.card := by
    rw [←cardFA]
    apply card_le_card
    intro g hg
    exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl hg)))))
  have leB : B.card ≤ V.card := by
    rw [←cardFB]
    apply card_le_card
    intro g hg
    exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_union.mpr (Or.inr hg)))))
  have leC : C.card ≤ V.card := by
    rw [←cardFC]
    apply card_le_card
    intro g hg
    exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr hg)))
  have leE : E.card ≤ V.card := by
    rw [←cardFE]
    apply card_le_card
    intro g hg
    exact mem_union.mpr (Or.inr hg)


  have aUpper (g : ℤ) (hg : g∈FA) : g ≤ 2*(N:ℤ) := by
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hg
    have hn := (data d 3 hd).2.2.1
    have hn' : (d:ℤ) ≤ N := by exact_mod_cast hn
    omega
  have eLower (g : ℤ) (hg : g∈FE) : 5*L ≤ 7*g := by
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hg
    have h := (zoneE d hd).2.2
    omega
  have bLower (g : ℤ) (hg : g∈FB) : 2*L ≤ 3*g := by
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hg
    have h := (zoneB d hd).2.2
    omega
  have disjAE : Disjoint FA FE := disjoint_left.mpr (by
    intro g ha he
    have h1 := aUpper g ha
    have h2 := eLower g he
    have hp := (boundsFA g ha).2.1
    omega)
  have subFA : FA⊆V := by
    intro g hg
    exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl hg)))))
  have subFB : FB⊆V := by
    intro g hg
    exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_union.mpr (Or.inr hg)))))
  have subFE : FE⊆V := by
    intro g hg
    exact mem_union.mpr (Or.inr hg)
  have leAE : A.card+E.card ≤ V.card := by
    rw [←cardFA,←cardFE,←card_union_of_disjoint disjAE]
    apply card_le_card
    intro g hg
    exact (mem_union.mp hg).elim (fun ha => subFA ha) (fun he => subFE he)
  have leAB : A.card+B.card-1 ≤ V.card := by
    have hi : (FA∩FB).card ≤ 1 := by
      calc
        _ ≤ ({2*(N:ℤ)}:Finset ℤ).card := by
          apply card_le_card
          intro g hg
          obtain ⟨ha,hb⟩ := mem_inter.mp hg
          have h1 := aUpper g ha
          have h2 := bLower g hb
          exact mem_singleton.mpr (by omega)
        _ = 1 := card_singleton _
    have hu : (FA∪FB).card ≤ V.card := by
      apply card_le_card
      intro g hg
      exact (mem_union.mp hg).elim (fun ha => subFA ha) (fun hb => subFB hb)
    have hc := card_union_add_card_inter FA FB
    omega
  let W := U∪V
  have hW : B.card+C.card+E.card+max (A.card+E.card) (max (A.card+B.card-1) (max A.card (max B.card (max C.card E.card)))) ≤ W.card := by
    have hm : max (A.card+E.card) (max (A.card+B.card-1) (max A.card (max B.card (max C.card E.card)))) ≤ V.card :=
      max_le leAE (max_le leAB (max_le leA (max_le leB (max_le leC leE))))
    dsimp [W]
    rw [card_union_of_disjoint hUV,hU]
    omega
  have wb (g : ℤ) (hg : g∈W) : 0 < g ∧ g∈R ∧ -g∈R := by
    rcases mem_union.mp hg with hu|hv
    · exact (ub g hu).2
    · exact (vb g hv).2
  let Z := W∪W.image (fun g => -g)
  have hZdisj : Disjoint W (W.image (fun g => -g)) := disjoint_left.mpr (by
    intro g hg hn
    obtain ⟨a,ha,he⟩ := mem_image.mp hn
    have h1 := (wb g hg).1
    have h2 := (wb a ha).1
    omega)
  have hZcard : Z.card=2*W.card := by
    dsimp [Z]
    rw [card_union_of_disjoint hZdisj,card_image_of_injective _ (by intro a b h; change -a= -b at h; omega)]
    omega
  have hZR : Z⊆R := by
    intro g hg
    rcases mem_union.mp hg with hg|hg
    · exact (wb g hg).2.1
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp hg
      exact (wb a ha).2.2
  have hR : R.card=(pool S k L).card := by
    apply card_image_of_injective
    intro a b h
    change 2*a-L=2*b-L at h
    omega
  have zeroR (hab : 0 < A.card+B.card) : (0:ℤ)∈R := by
    have hw : 0 < L := by
      by_cases ha : A.Nonempty
      · obtain ⟨d,hd⟩ := ha
        have h := (zoneA d hd).2.1
        have dp := (data d 3 hd).2.1
        omega
      · have ha0 : A.card=0 := by
          rw [card_eq_zero]
          exact not_nonempty_iff_eq_empty.mp ha
        have hb : B.Nonempty := card_pos.mp (by omega)
        obtain ⟨d,hd⟩ := hb
        have h := (zoneB d hd).2.1
        have dp := (data d 5 hd).2.1
        omega
    by_cases ha : A.Nonempty
    · obtain ⟨d,hd⟩ := ha
      obtain ⟨hS,dp,du,hq',hc⟩ := data d 3 hd
      have hp := (zoneA d hd).1
      have hzero := radial_hit (n:=0) hS hq' (by omega) (by rw [mul_zero]; omega) (by rw [mul_zero]; exact hw)
      rwa [mul_zero] at hzero
    · have ha0 : A.card=0 := by
        rw [card_eq_zero]
        exact not_nonempty_iff_eq_empty.mp ha
      obtain ⟨d,hd⟩ : B.Nonempty := card_pos.mp (by omega)
      obtain ⟨hS,dp,du,hq',hc⟩ := data d 5 hd
      have hp := (zoneB d hd).1
      have hzero := radial_hit (n:=0) hS hq' (by omega) (by rw [mul_zero]; omega) (by rw [mul_zero]; exact hw)
      rwa [mul_zero] at hzero
  have zeroZ : (0:ℤ)∉Z := by
    intro hz
    rcases mem_union.mp hz with hw|hw
    · exact lt_irrefl _ (wb 0 hw).1
    · obtain ⟨g,hg,he⟩ := mem_image.mp hw
      have hp := (wb g hg).1
      omega
  have hsub (hab : 0 < A.card+B.card) : insert 0 Z⊆R := by
    intro g hg
    rcases mem_insert.mp hg with h|h
    · rw [h]
      exact zeroR hab
    · exact hZR h

  constructor
  · by_cases hab : 0 < A.card+B.card
    · have hc := card_le_card (hsub hab)
      rw [card_insert_of_notMem zeroZ,hZcard,hR] at hc
      change 2*(B.card+C.card+E.card+max (A.card+E.card) (max (A.card+B.card-1) (max A.card (max B.card (max C.card E.card))))) +
        (if 0 < A.card+B.card then 1 else 0) ≤ (pool S k L).card
      simp only [if_pos hab]
      omega
    · have hc := card_le_card hZR
      rw [hZcard,hR] at hc
      change 2*(B.card+C.card+E.card+max (A.card+E.card) (max (A.card+B.card-1) (max A.card (max B.card (max C.card E.card))))) +
        (if 0 < A.card+B.card then 1 else 0) ≤ (pool S k L).card
      simp only [if_neg hab]
      omega
  · constructor
    · intro h7 h15
      change A.card+B.card+C.card+E.card=7 at h7
      have hWcap : W.card ≤ 7 := by
        have hc := card_le_card hZR
        rw [hZcard,hR] at hc
        omega
      have hWexact : W.card=B.card+C.card+E.card+V.card := by
        dsimp [W]
        rw [card_union_of_disjoint hUV,hU]
      have hVcard : V.card=A.card := by omega
      have ha : 3 ≤ A.card := by omega
      have hab : 0 < A.card+B.card := by omega
      have he0 : E.card=0 := by omega
      have hVeq : V=FA := (eq_of_subset_of_card_le subFA (by omega)).symm
      have heEmpty : E=∅ := card_eq_zero.mp he0
      have hPacked : R=insert 0 Z := by
        apply (eq_of_subset_of_card_le (hsub hab) _).symm
        rw [card_insert_of_notMem zeroZ,hZcard,hR]
        omega
      have classifyPositive (g : ℤ) (hg : g∈W) :
          (N∈centered S k L ∧ g=(N:ℤ)) ∨
          (∃ d∈C, L ≤ 5*(d:ℤ) ∧ 3*(d:ℤ) ≤ 2*(N:ℤ) ∧
            (∃ r∈A, 3*(d:ℤ)=2*(r:ℤ)) ∧ g=(d:ℤ)) ∨
          (∃ d∈A, L ≤ 4*(d:ℤ) ∧ d ≤ N ∧ g=2*(d:ℤ)) := by
        rcases mem_union.mp hg with hu|hv
        · rcases mem_union.mp hu with hu|hu
          · rcases mem_union.mp hu with hb|hc
            · obtain ⟨d,hd,rfl⟩ := mem_image.mp hb
              have hfb : 4*(d:ℤ)∈FB := mem_image.mpr ⟨d,hd,rfl⟩
              have hv := subFB hfb
              rw [hVeq] at hv
              obtain ⟨a,ha,hea⟩ := mem_image.mp hv
              have hb' := bLower (4*(d:ℤ)) hfb
              have han := (data a 3 ha).2.2.1
              have han' : (a:ℤ) ≤ N := by exact_mod_cast han
              have hae : a=N := by omega
              have hgd : 2*(d:ℤ)=(N:ℤ) := by omega
              exact Or.inl ⟨by rw [←hae]; exact (mem_filter.mp ha).1,hgd⟩
            · obtain ⟨d,hd,rfl⟩ := mem_image.mp hc
              have hfc : 3*(d:ℤ)∈FC := mem_image.mpr ⟨d,hd,rfl⟩
              have hv : 3*(d:ℤ)∈V := mem_union.mpr (Or.inl (mem_union.mpr (Or.inr hfc)))
              rw [hVeq] at hv
              obtain ⟨r,hr,he⟩ := mem_image.mp hv
              exact Or.inr (Or.inl ⟨d,hd,(by have h := (zoneC d hd).2.2; omega),aUpper _ hv,⟨r,hr,he.symm⟩,rfl⟩)
          · obtain ⟨d,hd,_⟩ := mem_image.mp hu
            rw [heEmpty] at hd
            simp at hd
        · rw [hVeq] at hv
          obtain ⟨d,hd,rfl⟩ := mem_image.mp hv
          exact Or.inr (Or.inr ⟨d,hd,(by have h := (zoneA d hd).2.2; omega),(data d 3 hd).2.2.1,rfl⟩)
      intro y hy
      dsimp only
      have hg : 2*y-L∈R := mem_image.mpr ⟨y,hy,rfl⟩
      rw [hPacked] at hg
      rcases mem_insert.mp hg with hz|hz
      · exact Or.inl hz
      · rcases mem_union.mp hz with hw|hn
        · rcases classifyPositive _ hw with h|h|h
          · exact Or.inr (Or.inl ⟨h.1,Or.inl h.2⟩)
          · obtain ⟨d,hd,h1,h2,hm,he⟩ := h
            exact Or.inr (Or.inr (Or.inl ⟨d,hd,h1,h2,hm,Or.inl he⟩))
          · obtain ⟨d,hd,h1,h2,he⟩ := h
            exact Or.inr (Or.inr (Or.inr ⟨d,hd,h1,h2,Or.inl he⟩))
        · obtain ⟨g,hg,he⟩ := mem_image.mp hn
          rcases classifyPositive _ hg with h|h|h
          · exact Or.inr (Or.inl ⟨h.1,Or.inr (by omega)⟩)
          · obtain ⟨d,hd,h1,h2,hm,he'⟩ := h
            exact Or.inr (Or.inr (Or.inl ⟨d,hd,h1,h2,hm,Or.inr (by omega)⟩))
          · obtain ⟨d,hd,h1,h2,he'⟩ := h
            exact Or.inr (Or.inr (Or.inr ⟨d,hd,h1,h2,Or.inr (by omega)⟩))

    · intro hAlign hN h6 h15
      change A.card+B.card+C.card+E.card=6 at h6
      have hND : N∈D := (mem_filter.mp hN).1
      have hNS : N∈S := (mem_filter.mp hND).1
      have hn : 0 < (N:ℤ) := by exact_mod_cast (steps N hNS).1
      have hNr := (mem_filter.mp hN).2
      have hNodd : q N%2≠0 := by
        rcases centered_zone (steps N hNS).1 le_rfl hL (hq N hND) (by omega) with h2|h3|h4|h5|h6
        · exact h2.2.1
        · omega
        · omega
        · omega
        · omega
      have notNA : N∉A := by
        intro hNA
        have hr := (mem_filter.mp hNA).2
        omega
      have disjAB : Disjoint FA FB := disjoint_left.mpr (by
        intro g ha hb
        have h1 := aUpper g ha
        have h2 := bLower g hb
        obtain ⟨d,hd,he⟩ := mem_image.mp ha
        have hdN := (data d 3 hd).2.2.1
        have hdN' : (d:ℤ) ≤ N := by exact_mod_cast hdN
        have hde : d=N := by omega
        rw [hde] at hd
        exact notNA hd)
      have leABfull : A.card+B.card ≤ V.card := by
        rw [←cardFA,←cardFB,←card_union_of_disjoint disjAB]
        apply card_le_card
        intro g hg
        exact (mem_union.mp hg).elim (fun ha => subFA ha) (fun hb => subFB hb)
      let WP := insert (N:ℤ) W
      have nHits := radial_both (n:=1) hNS (hq N hND) (by omega)
        (show (N:ℤ)=(N:ℤ)*1 by ring) hn (by omega)
      have wpb (g : ℤ) (hg : g∈WP) : 0 < g ∧ g∈R ∧ -g∈R := by
        rcases mem_insert.mp hg with h|h
        · rw [h]
          exact ⟨hn,nHits⟩
        · exact wb g h
      let ZP := WP∪WP.image (fun g => -g)
      have hZPdisj : Disjoint WP (WP.image (fun g => -g)) := disjoint_left.mpr (by
        intro g hg hh
        obtain ⟨a,ha,he⟩ := mem_image.mp hh
        have h1 := (wpb g hg).1
        have h2 := (wpb a ha).1
        omega)
      have hZPcard : ZP.card=2*WP.card := by
        dsimp [ZP]
        rw [card_union_of_disjoint hZPdisj,card_image_of_injective _ (by intro a b h; change -a= -b at h; omega)]
        omega
      have hZPR : ZP⊆R := by
        intro g hg
        rcases mem_union.mp hg with hg|hg
        · exact (wpb g hg).2.1
        · obtain ⟨a,ha,rfl⟩ := mem_image.mp hg
          exact (wpb a ha).2.2
      have hWPcap : WP.card ≤ 7 := by
        have h := card_le_card hZPR
        rw [hZPcard,hR] at h
        omega
      have hWexact : W.card=B.card+C.card+E.card+V.card := by
        dsimp [W]
        rw [card_union_of_disjoint hUV,hU]
      have hWle : W.card ≤ WP.card := card_le_card (subset_insert _ _)
      have hbcap : B.card ≤ 1 := by omega
      have nInNB (h : (N:ℤ)∈W) : (N:ℤ)∈NB := by
        rcases mem_union.mp h with hu|hv
        · rcases mem_union.mp hu with hu|he
          · rcases mem_union.mp hu with hb|hc
            · exact hb
            · have hh := (boundsNC _ hc).2.1
              omega
          · have hh := (boundsNE _ he).1
            omega
        · have hh := (vb _ hv).1
          omega
      have hBhalf (d : ℕ) (hd : d∈B) : 2*(d:ℤ)=(N:ℤ) := by
        by_cases h : (N:ℤ)∈W
        · obtain ⟨f,hf,he⟩ := mem_image.mp (nInNB h)
          have hdf := card_le_one.mp hbcap d hd f hf
          rw [hdf]
          exact he
        · have hCard : WP.card=W.card+1 := card_insert_of_notMem h
          have hpos : 0 < B.card := card_pos.mpr ⟨d,hd⟩
          omega
      have hWPcard : WP.card=7 := by
        by_cases h : (N:ℤ)∈W
        · obtain ⟨f,hf,_⟩ := mem_image.mp (nInNB h)
          have hpos : 0 < B.card := card_pos.mpr ⟨f,hf⟩
          omega
        · have hCard : WP.card=W.card+1 := card_insert_of_notMem h
          omega
      have hVcard : V.card=A.card+B.card := by
        by_cases h : (N:ℤ)∈W
        · obtain ⟨f,hf,_⟩ := mem_image.mp (nInNB h)
          have hpos : 0 < B.card := card_pos.mpr ⟨f,hf⟩
          omega
        · have hCard : WP.card=W.card+1 := card_insert_of_notMem h
          omega
      have hVeq : V=FA∪FB := by
        apply (eq_of_subset_of_card_le (fun g hg => (mem_union.mp hg).elim (fun ha => subFA ha) (fun hb => subFB hb)) _).symm
        rw [card_union_of_disjoint disjAB,cardFA,cardFB]
        omega
      have hFBval (g : ℤ) (hg : g∈FB) : g=2*(N:ℤ) := by
        obtain ⟨d,hd,rfl⟩ := mem_image.mp hg
        have he := hBhalf d hd
        omega
      have noOddFar (d : ℕ) (hd : d∈D) (m : ℤ) (hm : m=3 ∨ m=5)
          (he : m*(d:ℤ)=2*(N:ℤ)) : False := by
        have hratio : m*q N=2*q d := by
          have hdp : 0 < (d:ℤ) := by exact_mod_cast (steps d (mem_filter.mp hd).1).1
          apply mul_left_cancel₀ hdp.ne'
          calc
            (d:ℤ)*(m*q N) = (m*(d:ℤ))*q N := by ring
            _ = 2*(2*k+L) := by rw [he,hq N hND]; ring
            _ = (d:ℤ)*(2*q d) := by rw [hq d hd]; ring
        rcases hm with rfl|rfl <;> omega
      have eEmpty : E=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro d hd
        have hfe : 5*(d:ℤ)∈FE := mem_image.mpr ⟨d,hd,rfl⟩
        have hv := subFE hfe
        rw [hVeq] at hv
        rcases mem_union.mp hv with ha|hb
        · exact disjoint_left.mp disjAE ha hfe
        · exact noOddFar d (mem_filter.mp hd).1 5 (Or.inr rfl) (hFBval _ hb)
      have matchC (g : ℤ) (hg : g∈FC) : g∈FA := by
        have hv : g∈V := mem_union.mpr (Or.inl (mem_union.mpr (Or.inr hg)))
        rw [hVeq] at hv
        rcases mem_union.mp hv with ha|hb
        · exact ha
        · obtain ⟨d,hd,he⟩ := mem_image.mp hg
          exact (noOddFar d (mem_filter.mp hd).1 3 (Or.inl rfl) (by rw [he,hFBval _ hb])).elim
      have hcA : C.card ≤ A.card := by
        rw [←cardFC,←cardFA]
        exact card_le_card matchC
      have e0 : E.card=0 := card_eq_zero.mpr eEmpty
      let X := if B.card=0 then A else insert N A
      have aX : A⊆X := by
        intro d hd
        by_cases hb : B.card=0
        · simpa [X,hb] using hd
        · simp [X,hb,hd]
      have bX (hb : 0 < B.card) : N∈X := by
        simp [X,show B.card≠0 by omega]
      have hXcap : X.card ≤ 4 ∨ C.card ≤ 2 := by
        by_cases hb : B.card=0
        · by_cases ha : A.card ≤ 4
          · left
            simpa [X,hb] using ha
          · right
            omega
        · right
          omega
      have hab : 0 < A.card+B.card := by omega
      have zeroZP : (0:ℤ)∉ZP := by
        intro hz
        rcases mem_union.mp hz with hw|hw
        · exact lt_irrefl _ (wpb 0 hw).1
        · obtain ⟨g,hg,he⟩ := mem_image.mp hw
          have h := (wpb g hg).1
          omega
      have hSub : insert 0 ZP⊆R := by
        intro g hg
        rcases mem_insert.mp hg with h|h
        · rw [h]
          exact zeroR hab
        · exact hZPR h
      have hPacked : R=insert 0 ZP := by
        apply (eq_of_subset_of_card_le hSub _).symm
        rw [card_insert_of_notMem zeroZP,hZPcard,hR,hWPcard]
        omega
      have classify (g : ℤ) (hg : g∈WP) :
          (N∈centered S k L ∧ g=(N:ℤ)) ∨
          (∃ d∈C, L ≤ 5*(d:ℤ) ∧ 3*(d:ℤ) ≤ 2*(N:ℤ) ∧
            (∃ r∈X, 3*(d:ℤ)=2*(r:ℤ)) ∧ g=(d:ℤ)) ∨
          (∃ d∈X, L ≤ 4*(d:ℤ) ∧ d ≤ N ∧ g=2*(d:ℤ)) := by
        rcases mem_insert.mp hg with h|h
        · exact Or.inl ⟨hND,h⟩
        · rcases mem_union.mp h with hu|hv
          · rcases mem_union.mp hu with hu|hu
            · rcases mem_union.mp hu with hb|hc
              · obtain ⟨d,hd,rfl⟩ := mem_image.mp hb
                exact Or.inl ⟨hND,hBhalf d hd⟩
              · obtain ⟨d,hd,rfl⟩ := mem_image.mp hc
                have hfc : 3*(d:ℤ)∈FC := mem_image.mpr ⟨d,hd,rfl⟩
                have hv := matchC _ hfc
                obtain ⟨r,hr,he⟩ := mem_image.mp hv
                exact Or.inr (Or.inl ⟨d,hd,(by have h := (zoneC d hd).2.2; omega),aUpper _ hv,⟨r,aX hr,he.symm⟩,rfl⟩)
            · obtain ⟨d,hd,_⟩ := mem_image.mp hu
              rw [eEmpty] at hd
              simp at hd
          · rw [hVeq] at hv
            rcases mem_union.mp hv with ha|hb
            · obtain ⟨d,hd,rfl⟩ := mem_image.mp ha
              exact Or.inr (Or.inr ⟨d,aX hd,(by have h := (zoneA d hd).2.2; omega),(data d 3 hd).2.2.1,rfl⟩)
            · obtain ⟨d,hd,rfl⟩ := mem_image.mp hb
              have hbpos : 0 < B.card := card_pos.mpr ⟨d,hd⟩
              have hg := hBhalf d hd
              exact Or.inr (Or.inr ⟨N,bX hbpos,by omega,le_rfl,by omega⟩)
      refine ⟨X,?_,hXcap⟩
      intro y hy
      dsimp only
      have hg : 2*y-L∈R := mem_image.mpr ⟨y,hy,rfl⟩
      rw [hPacked] at hg
      rcases mem_insert.mp hg with hz|hz
      · exact Or.inl hz
      · rcases mem_union.mp hz with hw|hn
        · rcases classify _ hw with h|h|h
          · exact Or.inr (Or.inl ⟨h.1,Or.inl h.2⟩)
          · obtain ⟨d,hd,h1,h2,hm,he⟩ := h
            exact Or.inr (Or.inr (Or.inl ⟨d,hd,h1,h2,hm,Or.inl he⟩))
          · obtain ⟨d,hd,h1,h2,he⟩ := h
            exact Or.inr (Or.inr (Or.inr ⟨d,hd,h1,h2,Or.inl he⟩))
        · obtain ⟨g,hg,he⟩ := mem_image.mp hn
          rcases classify _ hg with h|h|h
          · exact Or.inr (Or.inl ⟨h.1,Or.inr (by omega)⟩)
          · obtain ⟨d,hd,h1,h2,hm,he'⟩ := h
            exact Or.inr (Or.inr (Or.inl ⟨d,hd,h1,h2,hm,Or.inr (by omega)⟩))
          · obtain ⟨d,hd,h1,h2,he'⟩ := h
            exact Or.inr (Or.inr (Or.inr ⟨d,hd,h1,h2,Or.inr (by omega)⟩))


/-- In an actual deficient sixteen-label window, at most five centered
long rows (four, five, or six hits) can survive. If seven centered
rows have 3–6 hits, at least three must have three hits. At exactly three,
the remaining four are one five-hit and three four-hit rows. -/
theorem actual_deficient_rank_profile {S M : Finset ℕ} {N : ℕ} {x : ℝ} {k : ℤ} {t : Bool}
    (hx : 1 ≤ x) (hphase : Phase x k t) (steps : ∀ d∈S, 0 < d ∧ d ≤ N)
    (marks : ∀ m : ℕ, m∈M ↔ x < (m:ℝ) ∧ (m:ℝ) < x+3*(N:ℝ) ∧ ∃ d∈S, d∣m)
    (h16 : S.card=16) (hd : M.card < S.card) :
    let L := phaseLength N t
    let a := (centeredRank S k L 3).card
    let b := (centeredRank S k L 5).card
    let c := (centeredRank S k L 4).card
    let e := (centeredRank S k L 6).card
    b+c+e ≤ 5 ∧
    (a+b+c+e=7 → 3 ≤ a ∧
      (a=3 → b=1 ∧ c=3 ∧ e=0)) := by
  let L := phaseLength N t
  let a := (centeredRank S k L 3).card
  let b := (centeredRank S k L 5).card
  let c := (centeredRank S k L 4).card
  let e := (centeredRank S k L 6).card
  let m := max (a+e) (max (a+b-1) (max a (max b (max c e))))
  have hbound := (centered_rank_zone_bound (S:=S) (k:=k) (L:=L) (phaseLength_ge N t) steps).1
  rw [←actual_pool_card hx hphase marks] at hbound
  change 2*(b+c+e+m)+(if 0 < a+b then 1 else 0) ≤ M.card at hbound
  have hbasic : max a (max b (max c e)) ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  have ha : a ≤ m := (le_max_left _ _).trans hbasic
  have hb : b ≤ m := (le_max_left b _).trans ((le_max_right _ _).trans hbasic)
  have hc : c ≤ m := (le_max_left c e).trans ((le_max_right b _).trans ((le_max_right _ _).trans hbasic))
  have he : e ≤ m := (le_max_right c e).trans ((le_max_right b _).trans ((le_max_right _ _).trans hbasic))
  have hAE : a+e ≤ m := le_max_left _ _
  have hAB : a+b-1 ≤ m := (le_max_left _ _).trans (le_max_right _ _)

  change b+c+e ≤ 5 ∧ (a+b+c+e=7 → 3 ≤ a ∧
    (a=3 → b=1 ∧ c=3 ∧ e=0))
  constructor
  · omega
  · intro hs
    refine ⟨by omega,?_⟩
    intro htwo
    have hh : 0 < a+b := by omega
    simp only [if_pos hh] at hbound
    omega


set_option maxHeartbeats 500000 in
/-- In the saturated pool, each asymmetric label must be the mean of two
distinct four-hit centered steps. The endpoints and every intermediate
point are taken from the actual common-origin open row. -/
theorem packed_asymmetric_pair_with {S A : Finset ℕ} {N d : ℕ} {k L : ℤ}
    (hL : 3*(N:ℤ) ≤ L) (hd : d∈S) (dp : 0 < d) (du : d ≤ N)
    (hp : PackedCenteredWith S N k L A) (ha : d∉centered S k L) :
    ∃ a∈centeredRank S k L 4, ∃ b∈centeredRank S k L 4,
      a≠b ∧ 2*d=a+b ∧
      (∃ r∈A, ∃ u∈A,
       ∃ v∈A, ∃ s∈A,
         r < u ∧ u < v ∧ v < s ∧ 3*d=r+s) := by
  have dn : 0 < (d:ℤ) := by exact_mod_cast dp
  have dnN : (d:ℤ) ≤ N := by exact_mod_cast du
  have nd : ¬(d:ℤ)∣2*k+L := by
    intro h
    exact ha (mem_filter.mpr ⟨hd,h⟩)
  let f := (d:ℤ)-k%(d:ℤ)
  let l := L-1-(k+L-1)%(d:ℤ)
  have hfr := Int.emod_nonneg k dn.ne'
  have hfu := Int.emod_lt_of_pos k dn
  have hlr := Int.emod_nonneg (k+L-1) dn.ne'
  have hlu := Int.emod_lt_of_pos (k+L-1) dn
  have fwin : 0 < f ∧ f ≤ (d:ℤ) := by dsimp [f]; omega
  have lwin : L-(d:ℤ) ≤ l ∧ l < L := by dsimp [l]; omega
  have fdiv : (d:ℤ)∣k+f := by
    refine ⟨k/(d:ℤ)+1,?_⟩
    have h := Int.emod_add_mul_ediv k (d:ℤ)
    dsimp [f]
    rw [mul_add,mul_one]
    omega
  have ldiv : (d:ℤ)∣k+l := by
    refine ⟨(k+L-1)/(d:ℤ),?_⟩
    have h := Int.emod_add_mul_ediv (k+L-1) (d:ℤ)
    dsimp [l]
    omega
  have fpool : f∈pool S k L := mem_pool.mpr ⟨fwin.1,by omega,d,hd,fdiv⟩
  have lpool : l∈pool S k L := mem_pool.mpr ⟨by omega,lwin.2,d,hd,ldiv⟩
  let p := L-2*f
  let q := 2*l-L
  have pn : (N:ℤ) ≤ p := by dsimp [p]; omega
  have qn : (N:ℤ) ≤ q := by dsimp [q]; omega

  have endFar (y : ℤ) (hy : y∈pool S k L) (h : (N:ℤ) ≤ 2*y-L ∨ 2*y-L ≤ -(N:ℤ))
      (hy' : y=f ∨ y=l) :
      ∃ a∈A, L ≤ 4*(a:ℤ) ∧ a ≤ N ∧
        (2*y-L=2*(a:ℤ) ∨ 2*y-L= -2*(a:ℤ)) := by
    rcases hp y hy with hz|hz|hz|hz
    · omega
    · obtain ⟨hN,hz⟩ := hz
      have hdlt : d < N := by
        by_contra! h
        have he : d=N := by omega
        rw [he] at ha
        exact ha hN
      have hdlt' : (d:ℤ) < N := by exact_mod_cast hdlt
      rcases hz with hz|hz <;> rcases hy' with he|he <;> rw [he] at hz <;> omega
    · obtain ⟨e,he,h1,h2,hm,hz⟩ := hz
      omega
    · exact hz
  obtain ⟨u,hu,hu1,hu2,hu3⟩ := endFar f fpool (Or.inr (by dsimp [p] at pn; omega)) (Or.inl rfl)
  obtain ⟨v,hv,hv1,hv2,hv3⟩ := endFar l lpool (Or.inl (by dsimp [q] at qn; omega)) (Or.inr rfl)
  have upos : 0 < (u:ℤ) := by omega
  have vpos : 0 < (v:ℤ) := by omega
  have pu : p=2*(u:ℤ) := by dsimp [p]; omega
  have qv : q=2*(v:ℤ) := by dsimp [q]; omega
  have huN : (u:ℤ) ≤ N := by exact_mod_cast hu2
  have hvN : (v:ℤ) ≤ N := by exact_mod_cast hv2
  have pfar : L ≤ 2*p ∧ p ≤ 2*(N:ℤ) := by omega
  have qfar : L ≤ 2*q ∧ q ≤ 2*(N:ℤ) := by omega
  have hdhalf : (N:ℤ) ≤ 2*(d:ℤ) := by dsimp [p] at pfar; omega
  obtain ⟨j,hj⟩ := dvd_sub ldiv fdiv
  have hspan : l-f=(d:ℤ)*j := by
    calc
      _ = (k+l)-(k+f) := by ring
      _ = _ := hj
  have hspan2 : p+q=2*((d:ℤ)*j) := by dsimp [p,q]; linarith [hspan]
  have hjmin : 2 ≤ j := by
    by_contra! hj'
    have h := mul_le_mul_of_nonneg_left (show j ≤ 1 by omega) dn.le
    rw [mul_one] at h
    dsimp [p,q] at pfar qfar
    omega
  have hjmax : j ≤ 4 := by
    by_contra! hj'
    have h := mul_le_mul_of_nonneg_left (show (5:ℤ) ≤ j by omega) dn.le
    omega
  have intermediate (i : ℤ) (hi : 0 ≤ i) (hi' : i ≤ j) :
      f+(d:ℤ)*i ∈ pool S k L := by
    have h1 := mul_nonneg dn.le hi
    have h2 := mul_le_mul_of_nonneg_left hi' dn.le
    refine mem_pool.mpr ⟨by omega,by omega,d,hd,?_⟩
    rw [show k+(f+(d:ℤ)*i)=k+f+(d:ℤ)*i by ring]
    exact dvd_add fdiv (dvd_mul_right _ _)
  have noEven (i : ℤ) (hi : 0 ≤ i) (hi' : i ≤ j) (he : j=2*i) : False := by
    let y := f+(d:ℤ)*i
    have hy : y∈pool S k L := intermediate i hi hi'
    have hg : 2*(2*y-L)=q-p := by
      dsimp [y,p,q]
      rw [he,mul_comm 2 i] at hspan
      nlinarith
    have lo : -(N:ℤ) < 2*(2*y-L) := by omega
    have hu : 2*(2*y-L) < (N:ℤ) := by omega
    have hz : 2*y-L=0 := by
      rcases hp y hy with hz|hz|hz|hz
      · exact hz
      · obtain ⟨_,hh⟩ := hz
        omega
      · obtain ⟨a,ha,h1,h2,hm,hh⟩ := hz
        omega
      · obtain ⟨a,ha,h1,h2,hh⟩ := hz
        omega
    have ydiv : (d:ℤ)∣k+y := by
      dsimp [y]
      rw [show k+(f+(d:ℤ)*i)=k+f+(d:ℤ)*i by ring]
      exact dvd_add fdiv (dvd_mul_right _ _)
    apply nd
    rw [show 2*k+L=(k+y)+(k+y) by omega]
    exact dvd_add ydiv ydiv
  have hj3 : j=3 := by
    rcases (show j=2 ∨ j=3 ∨ j=4 by omega) with h2|h3|h4
    · exact (noEven 1 (by omega) (by omega) (by omega)).elim
    · exact h3
    · exact (noEven 2 (by omega) (by omega) (by omega)).elim
  let y₁ := f+(d:ℤ)
  let y₂ := f+2*(d:ℤ)
  have hy₁ : y₁∈pool S k L := by
    simpa [y₁] using intermediate 1 (by omega) (by omega)
  have hy₂ : y₂∈pool S k L := by
    simpa [y₂,mul_comm] using intermediate 2 (by omega) (by omega)
  have g₁ : 3*(2*y₁-L)=q-2*p := by dsimp [y₁,p,q]; rw [hj3] at hspan; omega
  have g₂ : 3*(2*y₂-L)=2*q-p := by dsimp [y₂,p,q]; rw [hj3] at hspan; omega
  have h₁ : -(N:ℤ) < 2*y₁-L ∧ 2*y₁-L < 0 := by omega
  have h₂ : 0 < 2*y₂-L ∧ 2*y₂-L < (N:ℤ) := by omega
  have near (y : ℤ) (hy : y∈pool S k L)
      (h : -(N:ℤ) < 2*y-L ∧ 2*y-L < (N:ℤ)) (hnz : 2*y-L≠0) :
      ∃ a∈centeredRank S k L 4, (∃ r∈A, 3*(a:ℤ)=2*(r:ℤ)) ∧
        (2*y-L=(a:ℤ) ∨ 2*y-L= -(a:ℤ)) := by
    rcases hp y hy with hz|hz|hz|hz
    · exact (hnz hz).elim
    · obtain ⟨_,hh⟩ := hz
      omega
    · obtain ⟨a,ha,_,_,hm,hh⟩ := hz
      exact ⟨a,ha,hm,hh⟩
    · obtain ⟨a,ha,h1,h2,hh⟩ := hz
      omega
  obtain ⟨a,ha',⟨r,hr,hmr⟩,hga⟩ := near y₁ hy₁ (by omega) (by omega)
  obtain ⟨b,hb',⟨s,hs,hms⟩,hgb⟩ := near y₂ hy₂ (by omega) (by omega)
  have hga' : 2*y₁-L= -(a:ℤ) := by omega
  have hgb' : 2*y₂-L=(b:ℤ) := by omega
  have hab : a≠b := by
    intro hab
    have hEq : p=q := by omega
    apply nd
    have hsum : 2*k+L=(k+f)+(k+l) := by dsimp [p,q] at hEq; omega
    rw [hsum]
    exact dvd_add fdiv ldiv
  have hsum : 2*d=a+b := by dsimp [y₁,y₂] at hga' hgb'; omega
  have hne : u≠v := by
    intro he
    have hpq : p=q := by omega
    have hEq : (a:ℤ)=(b:ℤ) := by omega
    exact hab (by exact_mod_cast hEq)
  refine ⟨a,ha',b,hb',hab,hsum,?_⟩
  by_cases huv : u < v
  · exact ⟨r,hr,u,hu,v,hv,s,hs,by omega,huv,by omega,by omega⟩
  · exact ⟨s,hs,v,hv,u,hu,r,hr,by omega,by omega,by omega,by omega⟩



theorem packed_asymmetric_pair {S : Finset ℕ} {N d : ℕ} {k L : ℤ}
    (hL : 3*(N:ℤ) ≤ L) (hd : d∈S) (dp : 0 < d) (du : d ≤ N)
    (hp : PackedCentered S N k L) (ha : d∉centered S k L) :
    ∃ a∈centeredRank S k L 4, ∃ b∈centeredRank S k L 4,
      a≠b ∧ 2*d=a+b ∧
      (∃ r∈centeredRank S k L 3, ∃ u∈centeredRank S k L 3,
       ∃ v∈centeredRank S k L 3, ∃ s∈centeredRank S k L 3,
         r < u ∧ u < v ∧ v < s ∧ 3*d=r+s) :=
  packed_asymmetric_pair_with hL hd dp du hp ha


/-- The packed outer chain or the small near-pair ledger makes the
asymmetric label unique. Shared by both saturation branches. -/
theorem packed_asymmetric_at_most_one {S A : Finset ℕ} {N : ℕ} {k L : ℤ}
    (hL : 3*(N:ℤ) ≤ L) (steps : ∀ d∈S, 0 < d ∧ d ≤ N)
    (hpack : PackedCenteredWith S N k L A)
    (hCap : A.card ≤ 4 ∨ (centeredRank S k L 4).card ≤ 2) :
    (S\centered S k L).card ≤ 1 := by
  classical
  let C := centeredRank S k L 4
  let D := centered S k L
  change (S\D).card ≤ 1
  apply card_le_one.mpr
  intro d hd f hf
  obtain ⟨hS,hD⟩ := mem_sdiff.mp hd
  obtain ⟨hS',hD'⟩ := mem_sdiff.mp hf
  obtain ⟨u,hu,v,hv,hne,hsum,⟨r,hr,p,hp,q,hq,s,hs',hrp,hpq,hqs,hds⟩⟩ :=
    packed_asymmetric_pair_with hL hS (steps d hS).1 (steps d hS).2 hpack hD
  obtain ⟨u',hu',v',hv',hne',hsum',⟨r',hr',p',hp',q',hq',s',hs'',hrp',hpq',hqs',hfs⟩⟩ :=
    packed_asymmetric_pair_with hL hS' (steps f hS').1 (steps f hS').2 hpack hD'
  by_cases hsmall : A.card ≤ 4
  · have chainSubset (r p q s : ℕ) (hr : r∈A) (hp : p∈A) (hq : q∈A) (hs' : s∈A) :
        ({r,p,q,s}:Finset ℕ)⊆A := by
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl
      · exact hr
      · exact hp
      · exact hq
      · exact hs'
    have chainCard (r p q s : ℕ) (hrp : r < p) (hpq : p < q) (hqs : q < s) :
        ({r,p,q,s}:Finset ℕ).card=4 := by
      simp [show r≠p by omega,show r≠q by omega,show r≠s by omega,
        show p≠q by omega,show p≠s by omega,show q≠s by omega]
    have eq1 : ({r,p,q,s}:Finset ℕ)=A :=
      eq_of_subset_of_card_le (chainSubset r p q s hr hp hq hs') (by rw [chainCard r p q s hrp hpq hqs]; exact hsmall)
    have eq2 : ({r',p',q',s'}:Finset ℕ)=A :=
      eq_of_subset_of_card_le (chainSubset r' p' q' s' hr' hp' hq' hs'') (by rw [chainCard r' p' q' s' hrp' hpq' hqs']; exact hsmall)
    have hr1 : r∈({r',p',q',s'}:Finset ℕ) := by rw [eq2]; exact hr
    have hr2 : r'∈({r,p,q,s}:Finset ℕ) := by rw [eq1]; exact hr'
    have hs1 : s∈({r',p',q',s'}:Finset ℕ) := by rw [eq2]; exact hs'
    have hs2 : s'∈({r,p,q,s}:Finset ℕ) := by rw [eq1]; exact hs''
    simp only [mem_insert,mem_singleton] at hr1 hr2 hs1 hs2
    have hR : r=r' := by omega
    have hSfin : s=s' := by omega
    omega
  · have hc2 : C.card ≤ 2 := hCap.resolve_left hsmall
    have pairEq (u v : ℕ) (hu : u∈C) (hv : v∈C) (hne : u≠v) :
        ({u,v}:Finset ℕ)=C := by
      apply eq_of_subset_of_card_le
      · intro x hx
        simp only [mem_insert,mem_singleton] at hx
        rcases hx with rfl|rfl
        · exact hu
        · exact hv
      · have hpair : ({u,v}:Finset ℕ).card=2 := by simp [hne]
        rw [hpair]
        exact hc2
    have hEq1 := pairEq u v hu hv hne
    have hEq2 := pairEq u' v' hu' hv' hne'
    have hsumEq : ({u,v}:Finset ℕ).sum id=({u',v'}:Finset ℕ).sum id := by rw [hEq1,hEq2]
    simp [hne,hne'] at hsumEq
    omega

/-- The complete seven-center saturation exclusion, independent of any
assumed hit cap on the other rows. The centered cap prices at most seven
total centered labels, including any potential aligned-two row. Each
remaining asymmetric label is the mean of two distinct centered four-hit
steps. Seven-center saturation forces at most one asymmetric label. -/
theorem seven_centered_saturated_labels {S : Finset ℕ} {N : ℕ} {k L : ℤ}
    (hL : 3*(N:ℤ) ≤ L) (steps : ∀ d∈S, 0 < d ∧ d ≤ N)
    (h15 : (pool S k L).card ≤ 15)
    (h7 : (centeredRank S k L 3).card+(centeredRank S k L 5).card+
          (centeredRank S k L 4).card+(centeredRank S k L 6).card=7) :
    S.card ≤ 8 := by
  classical
  let a := (centeredRank S k L 3).card
  let b := (centeredRank S k L 5).card
  let c := (centeredRank S k L 4).card
  let e := (centeredRank S k L 6).card
  let m := max (a+e) (max (a+b-1) (max a (max b (max c e))))
  let C := centeredRank S k L 4
  let D := centered S k L
  have hs := centered_rank_zone_bound (S:=S) (k:=k) (L:=L) hL steps
  have hbound := hs.1
  change 2*(b+c+e+m)+(if 0 < a+b then 1 else 0) ≤ (pool S k L).card at hbound
  change a+b+c+e=7 at h7
  have hbasic : max a (max b (max c e)) ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  have ha : a ≤ m := (le_max_left _ _).trans hbasic
  have hb : b ≤ m := (le_max_left b _).trans ((le_max_right _ _).trans hbasic)
  have hc' : c ≤ m := (le_max_left c e).trans ((le_max_right b _).trans ((le_max_right _ _).trans hbasic))
  have he : e ≤ m := (le_max_right c e).trans ((le_max_right b _).trans ((le_max_right _ _).trans hbasic))
  have hAE : a+e ≤ m := le_max_left _ _
  have hAB : a+b-1 ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have hpack := hs.2.1 h7 h15

  let A := centeredRank S k L 3
  have hCap : A.card ≤ 4 ∨ C.card ≤ 2 := by
    change a ≤ 4 ∨ c ≤ 2
    omega
  have hAsym := packed_asymmetric_at_most_one hL steps hpack hCap
  change (S\D).card ≤ 1 at hAsym
  have hC := centered_two_marks (k:=k) hL steps
  have hD := card_sdiff_add_card_eq_card (filter_subset (fun d : ℕ => (d:ℤ)∣2*k+L) S)
  change (S\D).card+D.card=S.card at hD
  change 2*D.card ≤ (pool S k L).card at hC
  omega

theorem actual_seven_centered_saturated_labels {S M : Finset ℕ} {N : ℕ} {x : ℝ} {k : ℤ} {t : Bool}
    (hx : 1 ≤ x) (hphase : Phase x k t) (steps : ∀ d∈S, 0 < d ∧ d ≤ N)
    (marks : ∀ m : ℕ, m∈M ↔ x < (m:ℝ) ∧ (m:ℝ) < x+3*(N:ℝ) ∧ ∃ d∈S, d∣m)
    (h15 : M.card ≤ 15)
    (h7 : let L := phaseLength N t
      (centeredRank S k L 3).card+(centeredRank S k L 5).card+
      (centeredRank S k L 4).card+(centeredRank S k L 6).card=7) :
    S.card ≤ 8 := by
  exact seven_centered_saturated_labels (phaseLength_ge N t) steps
    (by rw [←actual_pool_card hx hphase marks]; exact h15) h7


/-- Aligned-two plus six other centered short rows also saturates at eight.
The common-origin odd quotient is essential in rejecting the shared far
gap of the four/six-hit rows with the half-step. -/
theorem aligned_seven_centered_saturated_labels {S : Finset ℕ} {N : ℕ} {k L : ℤ}
    (hL : L=3*(N:ℤ)) (steps : ∀ d∈S, 0 < d ∧ d ≤ N)
    (hN : N∈centeredRank S k L 2)
    (h15 : (pool S k L).card ≤ 15)
    (h6 : (centeredRank S k L 3).card+(centeredRank S k L 5).card+
      (centeredRank S k L 4).card+(centeredRank S k L 6).card=6) :
    S.card ≤ 8 := by
  classical
  have hL' : 3*(N:ℤ) ≤ L := by omega
  have hs := centered_rank_zone_bound (S:=S) (k:=k) (L:=L) hL' steps
  obtain ⟨X,hpack,hCap⟩ := hs.2.2 hL hN h6 h15
  have hAsym := packed_asymmetric_at_most_one hL' steps hpack hCap
  have hC := centered_two_marks (k:=k) hL' steps
  have hD := card_sdiff_add_card_eq_card (filter_subset (fun d : ℕ => (d:ℤ)∣2*k+L) S)
  change (S\centered S k L).card+(centered S k L).card=S.card at hD
  omega

theorem actual_aligned_seven_centered_saturated_labels {S M : Finset ℕ} {N : ℕ} {x : ℝ} {k : ℤ} {t : Bool}
    (hx : 1 ≤ x) (hphase : Phase x k t) (steps : ∀ d∈S, 0 < d ∧ d ≤ N)
    (marks : ∀ m : ℕ, m∈M ↔ x < (m:ℝ) ∧ (m:ℝ) < x+3*(N:ℝ) ∧ ∃ d∈S, d∣m)
    (hL : phaseLength N t=3*(N:ℤ))
    (hN : N∈centeredRank S k (phaseLength N t) 2)
    (h15 : M.card ≤ 15)
    (h6 : let L := phaseLength N t
      (centeredRank S k L 3).card+(centeredRank S k L 5).card+
      (centeredRank S k L 4).card+(centeredRank S k L 6).card=6) :
    S.card ≤ 8 := by
  exact aligned_seven_centered_saturated_labels hL steps hN
    (by rw [←actual_pool_card hx hphase marks]; exact h15) h6


/-- All centered rows in the at-most-six-hit regime are exhausted by the
two through six rank classes; the two-hit class can contain only N in
the integral phase. Combining both sharp saturation branches upgrades
the deficient sixteen-label asymmetric requirement from nine to ten. -/
theorem deficient_sixteen_at_most_six_asymmetric_ten {S : Finset ℕ} {N : ℕ} {k L : ℤ}
    (hL : 3*(N:ℤ) ≤ L) (steps : ∀ d∈S, 0 < d ∧ d ≤ N)
    (hhits : ∀ d∈S, (row d k L).card ≤ 6)
    (h16 : S.card=16) (h15 : (pool S k L).card ≤ 15) :
    10 ≤ (S\centered S k L).card := by
  classical
  let D := centered S k L
  let D2 := centeredRank S k L 2
  let D3 := centeredRank S k L 3
  let D4 := centeredRank S k L 4
  let D5 := centeredRank S k L 5
  let D6 := centeredRank S k L 6
  have zone (d : ℕ) (hd : d∈D) :
      ((row d k L).card=2 ∧ d=N ∧ L=3*(N:ℤ)) ∨
        (row d k L).card=3 ∨ (row d k L).card=4 ∨
        (row d k L).card=5 ∨ (row d k L).card=6 := by
    obtain ⟨hs,hc⟩ := mem_filter.mp hd
    obtain ⟨q,hq⟩ := hc
    rcases centered_zone (steps d hs).1 (steps d hs).2 hL hq (hhits d hs) with h2|h3|h4|h5|h6
    · exact Or.inl ⟨h2.1,h2.2.2⟩
    · exact Or.inr (Or.inl h3.1)
    · exact Or.inr (Or.inr (Or.inl h4.1))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h5.1)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h6.1)))
  have hD2uniq (d : ℕ) (hd : d∈D2) : d=N ∧ L=3*(N:ℤ) := by
    obtain ⟨hD,hc⟩ := mem_filter.mp hd
    rcases zone d hD with h2|h3|h4|h5|h6
    · exact h2.2
    · omega
    · omega
    · omega
    · omega
  have cardD2 : D2.card ≤ 1 := card_le_one.mpr (by
    intro a ha b hb
    have h1 := (hD2uniq a ha).1
    have h2 := (hD2uniq b hb).1
    omega)
  have deq : D=(((D2∪D3)∪D5)∪D4)∪D6 := by
    ext d
    simp only [D2,D3,D4,D5,D6,centeredRank,mem_union,mem_filter]
    constructor
    · intro hd
      rcases zone d hd with h2|h3|h4|h5|h6
      · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hd,h2.1⟩)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hd,h3⟩)))
      · exact Or.inl (Or.inr ⟨hd,h4⟩)
      · exact Or.inl (Or.inl (Or.inr ⟨hd,h5⟩))
      · exact Or.inr ⟨hd,h6⟩
    · rintro ((((h|h)|h)|h)|h) <;> exact h.1
  have disj0 : Disjoint (D2) D3 := disjoint_left.mpr (by
    intro d ha hb
    simp only [D2,D3,centeredRank,mem_filter] at ha hb
    omega)
  have disj1 : Disjoint (D2∪D3) D5 := disjoint_left.mpr (by
    intro d ha hb
    simp only [D2,D3,D5,centeredRank,mem_union,mem_filter] at ha hb
    omega)
  have disj2 : Disjoint ((D2∪D3)∪D5) D4 := disjoint_left.mpr (by
    intro d ha hb
    simp only [D2,D3,D4,D5,centeredRank,mem_union,mem_filter] at ha hb
    omega)
  have disj3 : Disjoint (((D2∪D3)∪D5)∪D4) D6 := disjoint_left.mpr (by
    intro d ha hb
    simp only [D2,D3,D4,D5,D6,centeredRank,mem_union,mem_filter] at ha hb
    omega)

  have hSum : D.card=D2.card+D3.card+D5.card+D4.card+D6.card := by
    rw [deq,card_union_of_disjoint disj3,card_union_of_disjoint disj2,
      card_union_of_disjoint disj1,card_union_of_disjoint disj0]
  have hCenter := centered_two_marks (k:=k) hL steps
  change 2*D.card ≤ (pool S k L).card at hCenter
  have hDle : D.card ≤ 6 := by
    by_contra! h
    have h7 : D.card=7 := by omega
    by_cases hD2 : D2.card=0
    · have hh : D3.card+D5.card+D4.card+D6.card=7 := by omega
      have hcap := seven_centered_saturated_labels hL steps h15 hh
      omega
    · obtain ⟨d,hd⟩ := card_pos.mp (show 0 < D2.card by omega)
      obtain ⟨hdN,hL'⟩ := hD2uniq d hd
      rw [hdN] at hd
      have hh : D3.card+D5.card+D4.card+D6.card=6 := by omega
      have hcap := aligned_seven_centered_saturated_labels hL' steps hd h15 hh
      omega
  have hD := card_sdiff_add_card_eq_card (filter_subset (fun d : ℕ => (d:ℤ)∣2*k+L) S)
  change (S\D).card+D.card=S.card at hD
  change 10 ≤ (S\D).card
  omega

theorem actual_deficient_sixteen_at_most_six_asymmetric_ten
    {S M : Finset ℕ} {N : ℕ} {x : ℝ} {k : ℤ} {t : Bool}
    (hx : 1 ≤ x) (hphase : Phase x k t) (steps : ∀ d∈S, 0 < d ∧ d ≤ N)
    (marks : ∀ m : ℕ, m∈M ↔ x < (m:ℝ) ∧ (m:ℝ) < x+3*(N:ℝ) ∧ ∃ d∈S, d∣m)
    (hhits : ∀ d∈S, (row d k (phaseLength N t)).card ≤ 6)
    (h16 : S.card=16) (h15 : M.card ≤ 15) :
    10 ≤ (S\centered S k (phaseLength N t)).card := by
  exact deficient_sixteen_at_most_six_asymmetric_ten (phaseLength_ge N t) steps hhits h16
    (by rw [←actual_pool_card hx hphase marks]; exact h15)

/-- Exact common-origin attaining control: seven centered 3–6-hit
rows, one asymmetric four-hit row, and exactly fifteen marks. -/
theorem sharp_seven_centered_control :
    let S : Finset ℕ := {252,264,276,366,378,390,402,414}
    let L : ℤ := 1242
    let k : ℤ := 6928813089
    S.card=8 ∧ (pool S k L).card=15 ∧
    (centeredRank S k L 3).card+(centeredRank S k L 5).card+
      (centeredRank S k L 4).card+(centeredRank S k L 6).card=7 := by
  classical
  let S : Finset ℕ := {252,264,276,366,378,390,402,414}
  let M : Finset ℤ := {207,219,231,243,255,483,495,621,747,759,987,999,1011,1023,1035}
  have hPool : pool S 6928813089 1242=M := by
    ext y
    simp only [mem_pool,S,M,mem_insert,mem_singleton]
    constructor
    · rintro ⟨hl,hu,d,hd,hdiv⟩
      rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        obtain ⟨j,hj⟩ := hdiv <;> omega
    · intro hm
      rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals first
        | exact ⟨by decide,by decide,252,by decide,by decide⟩
        | exact ⟨by decide,by decide,264,by decide,by decide⟩
        | exact ⟨by decide,by decide,276,by decide,by decide⟩
        | exact ⟨by decide,by decide,366,by decide,by decide⟩
        | exact ⟨by decide,by decide,378,by decide,by decide⟩
        | exact ⟨by decide,by decide,390,by decide,by decide⟩
        | exact ⟨by decide,by decide,402,by decide,by decide⟩
  have row252 : (row 252 6928813089 1242).card=4 :=
    odd_four_card (q:=54990585) (by decide) (by decide) (by decide) (by decide) (by decide)
  have row276 : (row 276 6928813089 1242).card=4 :=
    odd_four_card (q:=50208795) (by decide) (by decide) (by decide) (by decide) (by decide)
  have row366 : (row 366 6928813089 1242).card=3 :=
    even_short_card (q:=37862370) (by decide) (by decide) (by decide) (by decide) (by decide)
  have row378 : (row 378 6928813089 1242).card=3 :=
    even_short_card (q:=36660390) (by decide) (by decide) (by decide) (by decide) (by decide)
  have row390 : (row 390 6928813089 1242).card=3 :=
    even_short_card (q:=35532378) (by decide) (by decide) (by decide) (by decide) (by decide)
  have row402 : (row 402 6928813089 1242).card=3 :=
    even_short_card (q:=34471710) (by decide) (by decide) (by decide) (by decide) (by decide)
  have row414 : (row 414 6928813089 1242).card=3 :=
    even_short_card (q:=33472530) (by decide) (by decide) (by decide) (by decide) (by decide)
  change S.card=8 ∧ (pool S 6928813089 1242).card=15 ∧ _
  refine ⟨by decide,by rw [hPool]; decide,?_⟩

  have hCentered : centered S 6928813089 1242={252,276,366,378,390,402,414} := by
    ext d
    simp only [centered,mem_filter,S,mem_insert,mem_singleton]
    constructor
    · rintro ⟨hmem,hdiv⟩
      rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num at hdiv
      all_goals norm_num
    · intro hd
      rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  have hRank3 : centeredRank S 6928813089 1242 3={366,378,390,402,414} := by
    rw [centeredRank,hCentered]
    ext d
    simp only [mem_filter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨hmem,hcard⟩
      rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [row252,row276,row366,row378,row390,row402,row414] at hcard
      all_goals norm_num
    · intro hd
      rcases hd with rfl|rfl|rfl|rfl|rfl <;> norm_num [row252,row276,row366,row378,row390,row402,row414]
  have hRank5 : centeredRank S 6928813089 1242 5=∅ := by
    rw [centeredRank,hCentered]
    ext d
    simp only [mem_filter,mem_insert,mem_singleton,notMem_empty]
    constructor
    · rintro ⟨hmem,hcard⟩
      rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [row252,row276,row366,row378,row390,row402,row414] at hcard
    · intro hd; exact hd.elim
  have hRank4 : centeredRank S 6928813089 1242 4={252,276} := by
    rw [centeredRank,hCentered]
    ext d
    simp only [mem_filter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨hmem,hcard⟩
      rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [row252,row276,row366,row378,row390,row402,row414] at hcard
      all_goals norm_num
    · intro hd
      rcases hd with rfl|rfl <;> norm_num [row252,row276,row366,row378,row390,row402,row414]
  have hRank6 : centeredRank S 6928813089 1242 6=∅ := by
    rw [centeredRank,hCentered]
    ext d
    simp only [mem_filter,mem_insert,mem_singleton,notMem_empty]
    constructor
    · rintro ⟨hmem,hcard⟩
      rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [row252,row276,row366,row378,row390,row402,row414] at hcard
    · intro hd; exact hd.elim
  rw [hRank3,hRank5,hRank4,hRank6]
  decide

/-- Exact aligned-two saturation control at N=420. -/
theorem sharp_aligned_seven_centered_control :
    let S : Finset ℕ := {252,264,276,378,390,402,414,420}
    let L : ℤ := 1260
    let k : ℤ := 265035960
    S.card=8 ∧ (pool S k L).card=15 ∧ 420∈centeredRank S k L 2 ∧
    (centeredRank S k L 3).card+(centeredRank S k L 5).card+
      (centeredRank S k L 4).card+(centeredRank S k L 6).card=6 := by
  classical
  let S : Finset ℕ := {252,264,276,378,390,402,414,420}
  let M : Finset ℤ := {216,228,240,252,420,492,504,630,756,768,840,1008,1020,1032,1044}
  have hPool : pool S 265035960 1260=M := by
    ext y
    simp only [mem_pool,S,M,mem_insert,mem_singleton]
    constructor
    · rintro ⟨hl,hu,d,hd,hdiv⟩
      rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        obtain ⟨j,hj⟩ := hdiv <;> omega
    · intro hm
      rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact ⟨by decide,by decide,276,by decide,by decide⟩
      · exact ⟨by decide,by decide,402,by decide,by decide⟩
      · exact ⟨by decide,by decide,264,by decide,by decide⟩
      · exact ⟨by decide,by decide,252,by decide,by decide⟩
      · exact ⟨by decide,by decide,420,by decide,by decide⟩
      · exact ⟨by decide,by decide,276,by decide,by decide⟩
      · exact ⟨by decide,by decide,252,by decide,by decide⟩
      · exact ⟨by decide,by decide,378,by decide,by decide⟩
      · exact ⟨by decide,by decide,252,by decide,by decide⟩
      · exact ⟨by decide,by decide,264,by decide,by decide⟩
      · exact ⟨by decide,by decide,420,by decide,by decide⟩
      · exact ⟨by decide,by decide,252,by decide,by decide⟩
      · exact ⟨by decide,by decide,390,by decide,by decide⟩
      · exact ⟨by decide,by decide,264,by decide,by decide⟩
      · exact ⟨by decide,by decide,276,by decide,by decide⟩
  have row252 : (row 252 265035960 1260).card=4 :=
    odd_four_card (q:=2103465) (by decide) (by decide) (by decide) (by decide) (by decide)
  have row276 : (row 276 265035960 1260).card=4 :=
    odd_four_card (q:=1920555) (by decide) (by decide) (by decide) (by decide) (by decide)
  have row378 : (row 378 265035960 1260).card=3 :=
    even_short_card (q:=1402310) (by decide) (by decide) (by decide) (by decide) (by decide)
  have row390 : (row 390 265035960 1260).card=3 :=
    even_short_card (q:=1359162) (by decide) (by decide) (by decide) (by decide) (by decide)
  have row402 : (row 402 265035960 1260).card=3 :=
    even_short_card (q:=1318590) (by decide) (by decide) (by decide) (by decide) (by decide)
  have row414 : (row 414 265035960 1260).card=3 :=
    even_short_card (q:=1280370) (by decide) (by decide) (by decide) (by decide) (by decide)
  have row420 : (row 420 265035960 1260).card=2 :=
    odd_two_card (q:=1262079) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hCentered : centered S 265035960 1260={252,276,378,390,402,414,420} := by
    ext d
    simp only [centered,mem_filter,S,mem_insert,mem_singleton]
    constructor
    · rintro ⟨hmem,hdiv⟩
      rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num at hdiv
      all_goals norm_num
    · intro hd
      rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  have hRank2 : centeredRank S 265035960 1260 2={420} := by
    rw [centeredRank,hCentered]
    ext d
    simp only [mem_filter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨hmem,hcard⟩
      rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [row252,row276,row378,row390,row402,row414,row420] at hcard
      all_goals norm_num
    · intro hd
      rcases hd with rfl
      norm_num [row252,row276,row378,row390,row402,row414,row420]
  have hRank3 : centeredRank S 265035960 1260 3={378,390,402,414} := by
    rw [centeredRank,hCentered]
    ext d
    simp only [mem_filter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨hmem,hcard⟩
      rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [row252,row276,row378,row390,row402,row414,row420] at hcard
      all_goals norm_num
    · intro hd
      rcases hd with rfl|rfl|rfl|rfl <;> norm_num [row252,row276,row378,row390,row402,row414,row420]
  have hRank5 : centeredRank S 265035960 1260 5=∅ := by
    rw [centeredRank,hCentered]
    ext d
    simp only [mem_filter,mem_insert,mem_singleton,notMem_empty]
    constructor
    · rintro ⟨hmem,hcard⟩
      rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [row252,row276,row378,row390,row402,row414,row420] at hcard
    · intro hd; exact hd.elim
  have hRank4 : centeredRank S 265035960 1260 4={252,276} := by
    rw [centeredRank,hCentered]
    ext d
    simp only [mem_filter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨hmem,hcard⟩
      rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [row252,row276,row378,row390,row402,row414,row420] at hcard
      all_goals norm_num
    · intro hd
      rcases hd with rfl|rfl <;> norm_num [row252,row276,row378,row390,row402,row414,row420]
  have hRank6 : centeredRank S 265035960 1260 6=∅ := by
    rw [centeredRank,hCentered]
    ext d
    simp only [mem_filter,mem_insert,mem_singleton,notMem_empty]
    constructor
    · rintro ⟨hmem,hcard⟩
      rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [row252,row276,row378,row390,row402,row414,row420] at hcard
    · intro hd; exact hd.elim
  change S.card=8 ∧ (pool S 265035960 1260).card=15 ∧ _
  rw [hPool,hRank2,hRank3,hRank5,hRank4,hRank6]
  decide

#print axioms row_coeff_exact
#print axioms centered_zone
#print axioms centered_rank_zone_bound
#print axioms actual_deficient_rank_profile
#print axioms packed_asymmetric_pair
#print axioms seven_centered_saturated_labels
#print axioms actual_seven_centered_saturated_labels
#print axioms sharp_seven_centered_control
#print axioms packed_asymmetric_pair_with
#print axioms packed_asymmetric_at_most_one
#print axioms aligned_seven_centered_saturated_labels
#print axioms actual_aligned_seven_centered_saturated_labels
#print axioms deficient_sixteen_at_most_six_asymmetric_ten
#print axioms actual_deficient_sixteen_at_most_six_asymmetric_ten
#print axioms sharp_aligned_seven_centered_control
end Tyler650.WindowSymmetry
