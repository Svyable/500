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
def PackedCentered (S : Finset ℕ) (N : ℕ) (k L : ℤ) : Prop :=
  ∀ y∈pool S k L, let g := 2*y-L
    g=0 ∨ (N∈centered S k L ∧ (g=(N:ℤ) ∨ g= -(N:ℤ))) ∨
    (∃ d∈centeredRank S k L 4, L ≤ 5*(d:ℤ) ∧ 3*(d:ℤ) ≤ 2*(N:ℤ) ∧
      (g=(d:ℤ) ∨ g= -(d:ℤ))) ∨
    (∃ d∈centeredRank S k L 3, L ≤ 4*(d:ℤ) ∧ d ≤ N ∧
      (g=2*(d:ℤ) ∨ g= -2*(d:ℤ)))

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
    (a+b+c+e=7 → (pool S k L).card ≤ 15 → PackedCentered S N k L) := by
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
      simp only [if_pos hab]
      omega
    · have hc := card_le_card hZR
      rw [hZcard,hR] at hc
      simp only [if_neg hab]
      omega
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
        (∃ d∈C, L ≤ 5*(d:ℤ) ∧ 3*(d:ℤ) ≤ 2*(N:ℤ) ∧ g=(d:ℤ)) ∨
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
            exact Or.inr (Or.inl ⟨d,hd,(zoneC d hd).2.2,aUpper _ hv,rfl⟩)
        · obtain ⟨d,hd,_⟩ := mem_image.mp hu
          rw [heEmpty] at hd
          simp at hd
      · rw [hVeq] at hv
        obtain ⟨d,hd,rfl⟩ := mem_image.mp hv
        exact Or.inr (Or.inr ⟨d,hd,(zoneA d hd).2.2,(data d 3 hd).2.2.1,rfl⟩)
    intro y hy
    dsimp only
    have hg : 2*y-L∈R := mem_image.mpr ⟨y,hy,rfl⟩
    rw [hPacked] at hg
    rcases mem_insert.mp hg with hz|hz
    · exact Or.inl hz
    · rcases mem_union.mp hz with hw|hn
      · rcases classifyPositive _ hw with h|h|h
        · exact Or.inr (Or.inl ⟨h.1,Or.inl h.2⟩)
        · obtain ⟨d,hd,h1,h2,he⟩ := h
          exact Or.inr (Or.inr (Or.inl ⟨d,hd,h1,h2,Or.inl he⟩))
        · obtain ⟨d,hd,h1,h2,he⟩ := h
          exact Or.inr (Or.inr (Or.inr ⟨d,hd,h1,h2,Or.inl he⟩))
      · obtain ⟨g,hg,he⟩ := mem_image.mp hn
        rcases classifyPositive _ hg with h|h|h
        · exact Or.inr (Or.inl ⟨h.1,Or.inr (by omega)⟩)
        · obtain ⟨d,hd,h1,h2,he'⟩ := h
          exact Or.inr (Or.inr (Or.inl ⟨d,hd,h1,h2,Or.inr (by omega)⟩))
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


/-- In the saturated pool, each asymmetric label must be the mean of two
distinct four-hit centered steps. The endpoints and every intermediate
point are taken from the actual common-origin open row. -/
theorem packed_asymmetric_pair {S : Finset ℕ} {N d : ℕ} {k L : ℤ}
    (hL : 3*(N:ℤ) ≤ L) (hd : d∈S) (dp : 0 < d) (du : d ≤ N)
    (hp : PackedCentered S N k L) (ha : d∉centered S k L) :
    ∃ a∈centeredRank S k L 4, ∃ b∈centeredRank S k L 4,
      a≠b ∧ 2*d=a+b := by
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
      (hy' : y=f ∨ y=l) : L ≤ 2*(2*y-L) ∧ 2*y-L ≤ 2*(N:ℤ) ∨
        L ≤ -2*(2*y-L) ∧ -2*(N:ℤ) ≤ 2*y-L := by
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
    · obtain ⟨e,he,h1,h2,hz⟩ := hz
      omega
    · obtain ⟨e,he,h1,h2,hz⟩ := hz
      have h2' : (e:ℤ) ≤ N := by exact_mod_cast h2
      omega
  have ffar := endFar f fpool (Or.inr (by dsimp [p] at pn; omega)) (Or.inl rfl)
  have lfar := endFar l lpool (Or.inl (by dsimp [q] at qn; omega)) (Or.inr rfl)
  have pfar : L ≤ 2*p ∧ p ≤ 2*(N:ℤ) := by dsimp [p]; omega
  have qfar : L ≤ 2*q ∧ q ≤ 2*(N:ℤ) := by dsimp [q]; omega
  have hdhalf : (N:ℤ) ≤ 2*(d:ℤ) := by dsimp [p] at pfar; omega
  obtain ⟨j,hj⟩ := dvd_sub ldiv fdiv
  have hspan : l-f=(d:ℤ)*j := by convert hj using 1 <;> ring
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
      · obtain ⟨a,ha,h1,h2,hh⟩ := hz
        omega
      · obtain ⟨a,ha,h1,h2,hh⟩ := hz
        omega
    have ydiv : (d:ℤ)∣k+y := by
      dsimp [y]
      rw [show k+(f+(d:ℤ)*i)=k+f+(d:ℤ)*i by ring]
      exact dvd_add fdiv (dvd_mul_right _ _)
    apply nd
    convert dvd_add ydiv ydiv using 1
    omega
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
      ∃ a∈centeredRank S k L 4, 2*y-L=(a:ℤ) ∨ 2*y-L= -(a:ℤ) := by
    rcases hp y hy with hz|hz|hz|hz
    · exact (hnz hz).elim
    · obtain ⟨_,hh⟩ := hz
      omega
    · obtain ⟨a,ha,_,_,hh⟩ := hz
      exact ⟨a,ha,hh⟩
    · obtain ⟨a,ha,h1,h2,hh⟩ := hz
      omega
  obtain ⟨a,ha',hga⟩ := near y₁ hy₁ (by omega) (by omega)
  obtain ⟨b,hb',hgb⟩ := near y₂ hy₂ (by omega) (by omega)
  have hga' : 2*y₁-L= -(a:ℤ) := by omega
  have hgb' : 2*y₂-L=(b:ℤ) := by omega
  have hab : a≠b := by
    intro hab
    have hEq : p=q := by omega
    apply nd
    have hh := dvd_add fdiv ldiv
    convert hh using 1
    dsimp [p,q] at hEq
    omega
  exact ⟨a,ha',b,hb',hab,by dsimp [y₁,y₂] at hga' hgb'; omega⟩


/-- The complete seven-center saturation exclusion, independent of any
assumed hit cap on the other rows. The centered cap prices at most seven
total centered labels, including any potential aligned-two row. Each
remaining asymmetric label is the mean of two distinct centered four-hit
steps, so at most three such labels fit. -/
theorem seven_centered_saturated_labels {S : Finset ℕ} {N : ℕ} {k L : ℤ}
    (hL : 3*(N:ℤ) ≤ L) (steps : ∀ d∈S, 0 < d ∧ d ≤ N)
    (h15 : (pool S k L).card ≤ 15)
    (h7 : (centeredRank S k L 3).card+(centeredRank S k L 5).card+
          (centeredRank S k L 4).card+(centeredRank S k L 6).card=7) :
    S.card ≤ 10 := by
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
  have hc : C.card ≤ 3 := by
    change c ≤ 3
    omega
  have hpack := hs.2 h7 h15
  let T := (C.powersetCard 2).image (fun A : Finset ℕ => A.sum id / 2)
  have hST : S\D⊆T := by
    intro d hd
    obtain ⟨hS,hD⟩ := mem_sdiff.mp hd
    obtain ⟨u,hu,v,hv,hne,heq⟩ := packed_asymmetric_pair hL hS (steps d hS).1 (steps d hS).2 hpack hD
    refine mem_image.mpr ⟨{u,v},mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩
    · intro w hw
      simp only [mem_insert,mem_singleton] at hw
      rcases hw with rfl|rfl
      · exact hu
      · exact hv
    · simp [hne]
    · simp [hne]
      omega
  have ht : T.card ≤ 3 := by
    calc
      _ ≤ (C.powersetCard 2).card := card_image_le
      _ = C.card.choose 2 := card_powersetCard _ _
      _ ≤ 3 := by
        rcases (show C.card=0 ∨ C.card=1 ∨ C.card=2 ∨ C.card=3 by omega) with h0|h1|h2|h3
        · rw [h0]; decide
        · rw [h1]; decide
        · rw [h2]; decide
        · rw [h3]; decide
  have hA := card_le_card hST
  have hC := centered_two_marks hL steps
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
    S.card ≤ 10 := by
  exact seven_centered_saturated_labels (phaseLength_ge N t) steps
    (by rw [←actual_pool_card hx hphase marks]; exact h15) h7

#print axioms row_coeff_exact
#print axioms centered_zone
#print axioms centered_rank_zone_bound
#print axioms actual_deficient_rank_profile
#print axioms packed_asymmetric_pair
#print axioms seven_centered_saturated_labels
#print axioms actual_seven_centered_saturated_labels
end Tyler650.WindowSymmetry
