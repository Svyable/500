import Anchor
import Mathlib.Data.Nat.Factorization.Induction

/-! A uniform failure of the prescribed fundamental period anchor test. -/
namespace Atlas426.Newman.Mixed

def point (m u s i : ℤ) := (m+1)*i + (if u ∣ i then s else 0)

def tile (m : ℕ) (u s : ℤ) :=
  (Finset.range m).image fun i : ℕ => point m u s i

def mark (m u x : ℤ) := if m+1 ∣ x then u else 0
def witness (m u : ℤ) : Set ℤ := {x | m ∣ x - mark m u x}

variable {m : ℕ} {u s : ℤ}

private theorem residue (hs : (m : ℤ) ∣ s) (i : ℤ) :
    (m : ℤ) ∣ point m u s i - i := by
  unfold point
  rw [Int.add_mul, Int.one_mul, show (m : ℤ)*i + i + (if u ∣ i then s else 0) - i =
    (m : ℤ)*i + (if u ∣ i then s else 0) by omega]
  exact dvd_add (dvd_mul_right _ _) (by split <;> simp [hs])

theorem size (u : ℤ) (hs : (m : ℤ) ∣ s) : (tile m u s).card = m := by
  unfold tile
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj e
  dsimp only at e
  have h := residue (u := u) hs i
  rw [e] at h
  have hd := Int.dvd_sub h (residue (u := u) hs j)
  rw [show point m u s j - ↑i - (point m u s j - ↑j) = (j : ℤ) - ↑i by omega,
    ← Int.modEq_iff_dvd] at hd
  unfold Int.ModEq at hd
  simp only [Finset.mem_coe, Finset.mem_range] at hi hj
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at hd
  omega

private theorem lookup {v : ℤ} (hv : u ∣ v) (hu : u ∣ (m : ℤ)) (hs : (m : ℤ) ∣ s) (t i : ℤ) :
    t - point m u s i ∈ witness m v ↔
    i ≡ t - mark m v (t - (if u ∣ t then s else 0)) [ZMOD (m : ℤ)] := by
  let b := fun x : ℤ => if u ∣ x then s else 0
  have eq (x : ℤ) : u ∣ mark m v x := by unfold mark; split <;> simp [hv]
  have same (x : ℤ) (h : (m : ℤ) ∣ t - mark m v x - i) : b i = b t := by
    have h' := dvd_add (dvd_trans hu h) (eq x)
    rw [show t - mark m v x - i + mark m v x = t - i by omega] at h'
    have iff : u ∣ t ↔ u ∣ i := by
      simpa using (Int.dvd_add_right (c := i) h')
    simp only [b, iff]
  rw [Int.modEq_iff_dvd]
  change (m : ℤ) ∣ t - point m u s i - mark m v (t - point m u s i) ↔
    (m : ℤ) ∣ t - mark m v (t - b t) - i
  rw [show t - point m u s i - mark m v (t - point m u s i) =
    -(point m u s i - i) + (t - mark m v (t - point m u s i) - i) by omega,
    Int.dvd_add_right (dvd_neg.mpr (residue hs i))]
  have key (e : b i = b t) : mark m v (t - point m u s i) = mark m v (t - b t) := by
    change mark m v (t - (((m : ℤ)+1)*i + b i)) = _
    rw [e, show t - (((m : ℤ)+1)*i + b t) = -(((m : ℤ)+1)*i) + (t - b t) by omega]
    simp only [mark, Int.dvd_add_right (dvd_neg.mpr (Int.dvd_mul_right ((m : ℤ)+1) i))]
  constructor
  · intro h
    rwa [key (same _ h)] at h
  · intro h
    rwa [key (same _ h)]

theorem tiles_mark (hm : 0 < m) {v : ℤ} (hv : u ∣ v) (hu : u ∣ (m : ℤ)) (hs : (m : ℤ) ∣ s) :
    Tiles (tile m u s) (witness m v) := by
  intro t
  let a := t - mark m v (t - (if u ∣ t then s else 0))
  let i := a % (m : ℤ)
  have hi : 0 ≤ i := Int.emod_nonneg _ (by omega)
  have hl : i < (m : ℤ) := Int.emod_lt_of_pos _ (by omega)
  refine ⟨point m u s i, ⟨Finset.mem_image.mpr ⟨i.toNat, Finset.mem_range.mpr (by omega),
    by rw [Int.toNat_of_nonneg hi]⟩, (lookup hv hu hs t i).mpr ?_⟩, ?_⟩
  · exact Int.emod_eq_of_lt hi hl
  · rintro y ⟨hy,h⟩
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    have hj' := Finset.mem_range.mp hj
    have e : (j : ℤ) % (m : ℤ) = i := (lookup hv hu hs t j).mp h
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at e
    rw [e]

theorem tiles (hm : 0 < m) (hu : u ∣ (m : ℤ)) (hs : (m : ℤ) ∣ s) :
    Tiles (tile m u s) (witness m u) :=
  tiles_mark hm (dvd_refl _) hu hs

theorem fundamental {n : ℤ} (hu : 0 < u) (hl : u < n) :
    Fundamental (witness n u) (n*(n+1)) := by
  have hn : 0 < n := by omega
  have small : ¬ n ∣ u := fun h => by have := Int.le_of_dvd hu h; omega
  have reg : ¬ n+1 ∣ n := fun h => by have := Int.le_of_dvd hn h; omega
  have reg₂ : ¬ n+1 ∣ n+n := by
    intro h
    have e := Int.dvd_sub h (dvd_refl (n+1))
    rw [show n+n-(n+1) = n-1 by omega] at e
    have := Int.le_of_dvd (by omega : 0 < n-1) e
    omega
  have regular (x : ℤ) (hx : ¬ n+1 ∣ x) : x ∈ witness n u ↔ n ∣ x := by
    simp [witness, mark, hx]
  refine ⟨Int.mul_pos hn (by omega), fun t => ?_⟩
  constructor
  · intro h
    have ht : n ∣ t := by
      by_cases e : n+1 ∣ n+t
      · have h' : ¬ n+1 ∣ n+n+t := by
          intro g
          have := Int.dvd_sub g e
          rw [show n+n+t-(n+t) = n by omega] at this
          exact reg this
        have d := dvd_add (dvd_refl n) (dvd_refl n)
        exact (Int.dvd_add_right d).mp ((regular _ h').mp
          ((h _).mpr ((regular _ reg₂).mpr d)))
      · exact (Int.dvd_add_right (dvd_refl n)).mp ((regular _ e).mp
          ((h _).mpr ((regular _ reg).mpr (dvd_refl n))))
    have ht' : n+1 ∣ t := by
      by_contra e
      have bad := (h 0).mp (by rw [zero_add]; exact (regular _ e).mpr ht)
      exact small (by simpa [witness, mark] using bad)
    obtain ⟨k,rfl⟩ := ht
    have hk := Int.dvd_sub (dvd_mul_right (n+1) k) ht'
    rw [Int.add_mul, Int.one_mul, add_sub_cancel_left] at hk
    obtain ⟨l,rfl⟩ := hk
    exact ⟨l, (mul_assoc _ _ _).symm⟩
  · intro h x
    have d := dvd_trans (dvd_mul_right n (n+1)) h
    have e := dvd_trans (dvd_mul_left (n+1) n) h
    have eq : mark n u (x+t) = mark n u x := by simp only [mark, Int.dvd_add_left e]
    change n ∣ x+t-mark n u (x+t) ↔ n ∣ x-mark n u x
    rw [eq, show x+t-mark n u x = x-mark n u x+t by omega, Int.dvd_add_left d]

def base (m : ℕ) := tile m 1 0

theorem base_tiles (hm : 0 < m) (hu : u ∣ (m : ℤ)) :
    Tiles (base m) (witness m u) := by
  have e : base m = tile m u 0 := by simp [base, tile, point]
  rw [e]
  exact tiles hm hu (dvd_zero _)

variable {C : Set ℤ}

theorem block {a : ℕ} (h : Tiles (tile m a m) C) {x : ℤ} (hx : x ∈ C)
    {i : ℕ} (hi : i < m) (hnd : ¬ a ∣ i)
    (hy : x + m - point m 1 0 i ∈ C) : False := by
  have h0 : (m : ℤ) ∈ tile m a m :=
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp [point]⟩
  have h1 : point m 1 0 i ∈ tile m a m :=
    Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, by simp [point, Int.natCast_dvd_natCast, hnd]⟩
  have e := (h (x+m)).unique ⟨h0, by simpa⟩ ⟨h1,hy⟩
  have d := residue (u := 1) (m := m) (dvd_zero _) i
  rw [← e] at d
  have hd : m ∣ i := Int.natCast_dvd_natCast.mp (by
    simpa using Int.dvd_sub (dvd_refl (m : ℤ)) d)
  exact hnd (by rw [Nat.eq_zero_of_dvd_of_lt hd hi]; exact dvd_zero _)

/-- The three tiles force period m, even without assuming any periodicity. -/
theorem forced {a b : ℕ} (hm : 0 < m) (hab : m = a*b) (hc : a.Coprime b)
    (h : Tiles (base m) C) (ha : Tiles (tile m a m) C) (hb : Tiles (tile m b m) C) :
    ∀ x : ℤ, x + m ∈ C ↔ x ∈ C := by
  have forward (x : ℤ) (hx : x ∈ C) : x + m ∈ C := by
    obtain ⟨y,⟨hy,ht⟩,_⟩ := h (x+m)
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
    have il := Finset.mem_range.mp hi
    have da : a ∣ i := by_contra fun hn => block ha hx il hn ht
    have db : b ∣ i := by_contra fun hn => block hb hx il hn ht
    have d : m ∣ i := hab.symm ▸ hc.mul_dvd_of_dvd_of_dvd da db
    rw [Nat.eq_zero_of_dvd_of_lt d il] at ht
    simpa [point] using ht
  intro x
  refine ⟨fun hx => ?_, forward x⟩
  obtain ⟨y,⟨hy,ht⟩,_⟩ := h x
  have h0 : (0 : ℤ) ∈ base m :=
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hm, by simp [point]⟩
  have e := (h (x+m)).unique ⟨hy, by rw [show x+(m : ℤ)-y = x-y+m by omega]; exact forward _ ht⟩
    ⟨h0, by simpa using hx⟩
  simpa [e] using ht

def Test (m : ℕ) : Prop :=
  ∀ (D : Set (Finset ℤ)) (A : Finset ℤ), A ∈ D → A.card = m → ∀ P : ℤ,
    (∃ C, (∀ B ∈ D, Tiles B C) ∧ Fundamental C P) ↔
      ∀ B ∈ D, ∃ C, Tiles A C ∧ Tiles B C ∧ Fundamental C P

def family (m a b : ℕ) : Set (Finset ℤ) := {base m, tile m a m, tile m b m}
def target (m : ℕ) : ℤ := (m : ℤ)*((m : ℤ)+1)

theorem failure {a b : ℕ} (ha : 1 < a) (hb : 1 < b) (hc : a.Coprime b)
    (hab : m = a*b) :
    (∀ B ∈ family m a b, ∃ C, Tiles (base m) C ∧ Tiles B C ∧ Fundamental C (target m)) ∧
    ¬ (∃ C, (∀ B ∈ family m a b, Tiles B C) ∧ Fundamental C (target m)) := by
  have al : a < m := hab.symm ▸ lt_mul_of_one_lt_right (show 0 < a by omega) hb
  have bl : b < m := hab.symm ▸ lt_mul_of_one_lt_left (show 0 < b by omega) ha
  have hm : 0 < m := by omega
  have da : (a : ℤ) ∣ m := Int.natCast_dvd_natCast.mpr (hab.symm ▸ dvd_mul_right _ _)
  have db : (b : ℤ) ∣ m := Int.natCast_dvd_natCast.mpr (hab.symm ▸ dvd_mul_left _ _)
  constructor
  · intro B hB
    simp only [family, Set.mem_insert_iff, Set.mem_singleton_iff] at hB
    rcases hB with rfl | rfl | rfl
    · exact ⟨_, base_tiles hm da, base_tiles hm da, fundamental (by omega) (by omega)⟩
    · exact ⟨_, base_tiles hm da, tiles hm da (dvd_refl _), fundamental (by omega) (by omega)⟩
    · exact ⟨_, base_tiles hm db, tiles hm db (dvd_refl _), fundamental (by omega) (by omega)⟩
  · rintro ⟨C,h,hP⟩
    have d := (hP.2 m).mp (forced hm hab hc (h _ (by simp [family]))
      (h _ (by simp [family])) (h _ (by simp [family])))
    have pos : (0 : ℤ) < m := by omega
    exact (not_lt_of_ge (Int.le_of_dvd pos d)) (lt_mul_of_one_lt_right pos (by omega))

theorem classification (hm : 2 ≤ m) :
    Test m ↔ ∃ p k : ℕ, p.Prime ∧ m = p^(k+1) := by
  constructor
  · intro h
    induction m using Nat.recOnPosPrimePosCoprime with
    | zero | one => omega
    | prime_pow p n hp hn => exact ⟨p,n-1,hp,by rw [Nat.sub_add_cancel hn]⟩
    | coprime a b ha hb hc _ _ =>
      have e := failure ha hb hc rfl
      exact (e.2 ((h _ (base (a*b)) (by simp [family]) (size 1 (dvd_zero _)) _).mpr e.1)).elim
  · rintro ⟨p,k,hp,rfl⟩ D A hA hs P
    exact anchor_period_iff hp hA hs P

end Atlas426.Newman.Mixed

#print axioms Atlas426.Newman.Mixed.failure
#print axioms Atlas426.Newman.Mixed.classification

namespace Atlas426.Newman.Mixed

theorem lattice {m : ℕ} (hm : 0 < m) (u : ℤ) {s : ℤ} (hs : (m : ℤ) ∣ s) :
    Tiles (tile m u s) {x | (m : ℤ) ∣ x} := by
  intro t
  have test (i : ℤ) : (m : ℤ) ∣ t - point m u s i ↔ i ≡ t [ZMOD (m : ℤ)] := by
    rw [Int.modEq_iff_dvd, show t-i = (point m u s i-i)+(t-point m u s i) by omega,
      Int.dvd_add_right (residue hs i)]
  let i := t % (m : ℤ)
  have hi : 0 ≤ i := Int.emod_nonneg _ (by omega)
  have hl : i < (m : ℤ) := Int.emod_lt_of_pos _ (by omega)
  refine ⟨point m u s i, ⟨Finset.mem_image.mpr ⟨i.toNat, Finset.mem_range.mpr (by omega),
    by rw [Int.toNat_of_nonneg hi]⟩, (test i).mpr (Int.emod_eq_of_lt hi hl)⟩, ?_⟩
  rintro y ⟨hy,h⟩
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
  have hj' := Finset.mem_range.mp hj
  have e : (j : ℤ) % (m : ℤ) = i := (test j).mp h
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at e
  rw [e]

/-- The simultaneous fundamental-period spectrum is exactly the singleton {m}. -/
theorem spectrum {m a b : ℕ} (hm : 0 < m) (hab : m = a*b) (hc : a.Coprime b) (P : ℤ) :
    (∃ C, (∀ B ∈ family m a b, Tiles B C) ∧ Fundamental C P) ↔ P = m := by
  constructor
  · rintro ⟨C,h,hP⟩
    have hA := h (base m) (by simp [family])
    have d := (hP.2 m).mp (forced hm hab hc hA
      (h _ (by simp [family])) (h _ (by simp [family])))
    have le := Int.le_of_dvd (show (0 : ℤ) < m by omega) d
    have hp := hP.1
    by_contra ne
    have h0 : (0 : ℤ) ∈ base m :=
      Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hm, by simp [point]⟩
    have hy : ((m : ℤ)+1)*P ∈ base m :=
      Finset.mem_image.mpr ⟨P.toNat, Finset.mem_range.mpr (by omega),
        by simp [point, Int.toNat_of_nonneg hp.le]⟩
    obtain ⟨z,⟨_,hz⟩,_⟩ := hA 0
    have ht := (hP.2 _).mpr (dvd_mul_left P ((m : ℤ)+1)) (0-z)
    have e := (hA (0-z+((m : ℤ)+1)*P)).unique
      ⟨h0, by rw [sub_zero]; exact ht.mpr hz⟩ ⟨hy, by simpa using hz⟩
    exact (Int.mul_pos (by omega : 0 < (m : ℤ)+1) hp).ne e
  · rintro rfl
    refine ⟨{x | (m : ℤ) ∣ x}, ?_, by exact_mod_cast hm, fun t => ?_⟩
    · intro B hB
      simp only [family, Set.mem_insert_iff, Set.mem_singleton_iff] at hB
      rcases hB with rfl | rfl | rfl
      · exact lattice hm 1 (dvd_zero _)
      · exact lattice hm a (dvd_refl _)
      · exact lattice hm b (dvd_refl _)
    · exact ⟨fun h => by simpa using (h 0).mpr (dvd_zero (m : ℤ)),
        fun d _ => Int.dvd_add_left d⟩

end Atlas426.Newman.Mixed

#print axioms Atlas426.Newman.Mixed.spectrum
