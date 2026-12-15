import Spectrum

/-! A six-tile obstruction at size 3990 and least period 3990 · 3991. -/
namespace Atlas426.Newman.Grid

abbrev Row := Fin 2
abbrev Col := Fin 3
abbrev Cell := Row × Col

def row (i : Row) : ℤ := if i = 0 then 2 else 3
def col (j : Col) : ℤ := if j = 0 then 5 else if j = 1 then 7 else 19
def left (i : Row) : ℤ := if i = 0 then 1995 else 1330
def right (j : Col) : ℤ := if j = 0 then 798 else if j = 1 then 570 else 210

-- The two offsets are 1 on the indicated coordinate and 0 on all others.
def a (i : Row) (x : ℤ) := if row i ∣ x then (0 : ℤ) else 9799440
def b (j : Col) (x : ℤ) := if col j ∣ x then (0 : ℤ) else 6120660
def pt (e : Cell) (x : ℤ) := 3991*x + a e.1 x + b e.2 x
def tile (e : Cell) := (Finset.range 3990).image fun x : ℕ => pt e x

def u (i : Row) (z : ℤ) := if 307 ∣ z then (0 : ℤ) else left i
def v (j : Col) (z : ℤ) := if 13 ∣ z then (0 : ℤ) else right j
def witness (d : Cell) : Set ℤ := {z | 3990 ∣ z - u d.1 z - v d.2 z}

private theorem coord (e : Cell) (x : ℤ) :
    3990 ∣ pt e x - x ∧ 13 ∣ pt e x - a e.1 x ∧ 307 ∣ pt e x - b e.2 x := by
  unfold pt a b
  split <;> split <;> omega

theorem size (e : Cell) : (tile e).card = 3990 := by
  unfold tile
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro x hx y hy eq
  have h := (coord e x).1
  have k := (coord e y).1
  simp only [Finset.mem_coe, Finset.mem_range] at hx hy
  change pt e x = pt e y at eq
  rw [eq] at h
  omega

private theorem per (d : Cell) (z t : ℤ) (ht : 15924090 ∣ t) :
    z+t ∈ witness d ↔ z ∈ witness d := by
  have e : 307 ∣ z+t ↔ 307 ∣ z := by omega
  have f : 13 ∣ z+t ↔ 13 ∣ z := by omega
  simp only [witness, Set.mem_ofPred_eq, u, v, e, f]
  omega

private theorem uniqueZero (d : Cell) (z : ℤ) (hz : z ∈ witness d) (h : 3990 ∣ z) :
    15924090 ∣ z := by
  change 3990 ∣ z - u d.1 z - v d.2 z at hz
  have small : 0 < left d.1 ∧ left d.1 ≤ 1995 ∧ 0 < right d.2 ∧ right d.2 ≤ 798 := by
    rcases d with ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> decide
  unfold u v at hz
  split at hz <;> split at hz <;> omega

theorem least (d : Cell) : Fundamental (witness d) 15924090 := by
  refine ⟨by decide,fun t => ⟨fun h => ?_,fun ht z => per d z t ht⟩⟩
  have h0 : 0 ∈ witness d := by simp [witness,u,v]
  have step (k : ℕ) : (k : ℤ)*t ∈ witness d := by
    induction k with
    | zero => simpa using h0
    | succ k ih => rw [Nat.cast_succ,add_mul,one_mul]; exact (h _).mpr ih
  have ht := step 3991
  change 3990 ∣ 3991*t - u d.1 (3991*t) - v d.2 (3991*t) at ht
  have x : 307 ∣ 3991*t := by omega
  have y : 13 ∣ 3991*t := by omega
  simp only [u,v,ite_eq_left x,ite_eq_left y,sub_zero] at ht
  exact uniqueZero d t (by simpa using (h 0).mpr h0) (by omega)

private def F (d e : Cell) (t x : ℤ) :=
  (t - u d.1 (t - pt e x) - v d.2 (t - pt e x)) % 3990

private theorem fix_iff (d e : Cell) (t x : ℤ) (lo : 0 ≤ x) (hi : x < 3990) :
    t - pt e x ∈ witness d ↔ F d e t x = x := by
  have h := (coord e x).1
  change 3990 ∣ t - pt e x - u d.1 (t - pt e x) - v d.2 (t - pt e x) ↔ _
  unfold F
  omega

private theorem dvd_sub_iff_right {k a b : ℤ} (h : k ∣ b) :
    k ∣ a-b ↔ k ∣ a := by
  exact ⟨fun ha => by simpa only [sub_add_cancel] using dvd_add ha h,
    fun ha => dvd_sub ha h⟩

private theorem transfer (d e : Cell) (t x y : ℤ) :
    (e.1 ≠ d.1 ∨ b e.2 x = b e.2 y → a e.1 (F d e t x) = a e.1 (F d e t y)) ∧
    (e.2 ≠ d.2 ∨ a e.1 x = a e.1 y → b e.2 (F d e t x) = b e.2 (F d e t y)) := by
  have hx := (coord e x).2
  have hy := (coord e y).2
  have hr : ∀ i : Row, row i ∣ 3990 ∧ (∀ j : Col, row i ∣ right j) ∧
      ∀ k : Row, i ≠ k → row i ∣ left k := by decide
  have hc : ∀ j : Col, col j ∣ 3990 ∧ (∀ i : Row, col j ∣ left i) ∧
      ∀ k : Col, j ≠ k → col j ∣ right k := by decide
  have dv (j : Col) (z : ℤ) : row e.1 ∣ v j z := by
    unfold v; split; exact dvd_zero _; exact (hr _).2.1 _
  have du (i : Row) (z : ℤ) : col e.2 ∣ u i z := by
    unfold u; split; exact dvd_zero _; exact (hc _).2.1 _
  have reduce (k z : ℤ) (h : k ∣ 3990) : k ∣ z % 3990 ↔ k ∣ z := by
    rw [Int.emod_def,dvd_sub_iff_right (dvd_mul_of_dvd_left h _)]
  constructor
  · intro h
    have hu : row e.1 ∣ u d.1 (t - pt e x) - u d.1 (t - pt e y) := by
      rcases h with h|h
      · have hh (z : ℤ) : row e.1 ∣ u d.1 z := by
          unfold u; split; exact dvd_zero _; exact (hr _).2.2 _ h
        exact dvd_sub (hh _) (hh _)
      · have eq : 307 ∣ t - pt e x ↔ 307 ∣ t - pt e y := by omega
        simp [u,eq]
    have he : row e.1 ∣ F d e t x ↔ row e.1 ∣ F d e t y := by
      unfold F
      rw [reduce _ _ (hr _).1,reduce _ _ (hr _).1,dvd_sub_iff_right (dv _ _),
        dvd_sub_iff_right (dv _ _)]
      apply dvd_iff_dvd_of_dvd_sub
      convert dvd_neg.mpr hu using 1
      ring
    simp only [a,he]
  · intro h
    have hv : col e.2 ∣ v d.2 (t - pt e x) - v d.2 (t - pt e y) := by
      rcases h with h|h
      · have hh (z : ℤ) : col e.2 ∣ v d.2 z := by
          unfold v; split; exact dvd_zero _; exact (hc _).2.2 _ h
        exact dvd_sub (hh _) (hh _)
      · have eq : 13 ∣ t - pt e x ↔ 13 ∣ t - pt e y := by omega
        simp [v,eq]
    have he : col e.2 ∣ F d e t x ↔ col e.2 ∣ F d e t y := by
      unfold F
      rw [reduce _ _ (hc _).1,reduce _ _ (hc _).1]
      apply dvd_iff_dvd_of_dvd_sub
      convert dvd_sub (dvd_sub (du d.1 (t - pt e y)) (du d.1 (t - pt e x))) hv using 1
      ring
    simp only [b,he]

private theorem constant (d e : Cell) (ne : e ≠ d) (t x y : ℤ) :
    F d e t (F d e t (F d e t x)) = F d e t (F d e t (F d e t y)) := by
  have h := transfer d e t x y
  have k := transfer d e t (F d e t x) (F d e t y)
  have same : a e.1 (F d e t (F d e t x)) = a e.1 (F d e t (F d e t y)) ∧
      b e.2 (F d e t (F d e t x)) = b e.2 (F d e t (F d e t y)) := by
    by_cases r : e.1 = d.1
    · have c : e.2 ≠ d.2 := fun eq => ne (Prod.ext r eq)
      exact ⟨k.1 (.inr (h.2 (.inl c))),k.2 (.inl c)⟩
    · exact ⟨k.1 (.inl r),k.2 (.inr (h.1 (.inl r)))⟩
  generalize F d e t (F d e t x) = X at *
  generalize F d e t (F d e t y) = Y at *
  have hx := (coord e X).2
  have hy := (coord e Y).2
  have eu : 307 ∣ t - pt e X ↔ 307 ∣ t - pt e Y := by omega
  have ev : 13 ∣ t - pt e X ↔ 13 ∣ t - pt e Y := by omega
  simp only [F,u,v,eu,ev]

theorem deletion (d e : Cell) (ne : e ≠ d) : Tiles (tile e) (witness d) := by
  intro t
  let f := F d e t
  let x := f (f (f 0))
  have lo : 0 ≤ x := Int.emod_nonneg _ (by decide : (3990 : ℤ) ≠ 0)
  have hi : x < 3990 := Int.emod_lt_of_pos _ (by decide : (0 : ℤ) < 3990)
  refine ⟨pt e x,⟨Finset.mem_image.mpr ⟨x.toNat,Finset.mem_range.mpr (by omega),
    by rw [Int.toNat_of_nonneg lo]⟩,(fix_iff d e t x lo hi).mpr (constant d e ne t (f 0) 0)⟩,?_⟩
  rintro z ⟨hz,hc⟩
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
  have yl := Finset.mem_range.mp hy
  have eq := (fix_iff d e t y (by omega) (by omega)).mp hc
  have h := constant d e ne t y 0
  rw [eq,eq,eq] at h
  exact congrArg (pt e) h

private theorem row_dvd (i : Row) (x : ℤ) : row i ∣ x % 3990 ↔ row i ∣ x := by
  unfold row; split <;> omega

private theorem col_dvd (j : Col) (x : ℤ) : col j ∣ x % 3990 ↔ col j ∣ x := by
  have h : ∀ j : Col, col j ∣ (3990 : ℤ) := by decide
  rw [Int.emod_def,dvd_sub_iff_right (dvd_mul_of_dvd_left (h j) _)]

-- If both conditional divisibilities hold, a coprime dilation takes a
-- tile difference onto x-y modulo the prescribed period.
private theorem collisionCRT (D : ℤ) (r : 3990 ∣ D) (s : 13 ∣ D)
    (w : 307 ∣ D) : 15924090 ∣ D := by
  obtain ⟨a,ha⟩ := r
  obtain ⟨b,hb⟩ := s
  obtain ⟨c,hc⟩ := w
  have h' : D = 3991 * (5*b-118*c) := by linarith
  exact ⟨a-(5*b-118*c), by linarith⟩

private theorem dilation3990 (d k : ℤ)
    (hk : k = 1 + 3990 * ((1-d) % 3991)) : k ≡ 1 [ZMOD 3990] := by
  rw [Int.modEq_iff_dvd,hk]
  exact ⟨-((1-d) % 3991), by ring⟩

private theorem dilation3991 (d k : ℤ)
    (hk : k = 1 + 3990 * ((1-d) % 3991)) : k ≡ d [ZMOD 3991] := by
  rw [Int.modEq_iff_dvd,hk]
  exact ⟨-((1-d) % 3991) - ((1-d) / 3991), by omega⟩

private theorem collisionRow (e : Cell) (d k z : ℤ) (hz : z = d % 3990)
    (p : k ≡ d [ZMOD 13]) (hr : row e.1 ∣ d → 13 ∣ d) :
    k * pt e z ≡ d [ZMOD 13] := by
  have h₁ := (coord e z).2.1
  by_cases h : row e.1 ∣ d
  · have eq : a e.1 z = 0 := ite_eq_left (by rw [hz]; exact (row_dvd _ _).mpr h)
    have q : pt e z ≡ 0 [ZMOD 13] := Int.modEq_iff_dvd.mpr (by omega)
    have hh := hr h
    exact (p.mul q).trans (Int.modEq_iff_dvd.mpr (by simp [hh]))
  · have eq : a e.1 z = 9799440 := ite_eq_right (fun h' => h ((row_dvd _ _).mp (by rw [hz] at h'; exact h')))
    have q : pt e z ≡ 1 [ZMOD 13] := Int.modEq_iff_dvd.mpr (by omega)
    simpa only [mul_one] using p.mul q

private theorem collisionCol (e : Cell) (d k z : ℤ) (hz : z = d % 3990)
    (p : k ≡ d [ZMOD 307]) (hc : col e.2 ∣ d → 307 ∣ d) :
    k * pt e z ≡ d [ZMOD 307] := by
  have h₂ := (coord e z).2.2
  by_cases h : col e.2 ∣ d
  · have eq : b e.2 z = 0 := ite_eq_left (by rw [hz]; exact (col_dvd _ _).mpr h)
    have q : pt e z ≡ 0 [ZMOD 307] := Int.modEq_iff_dvd.mpr (by omega)
    have hh := hc h
    exact (p.mul q).trans (Int.modEq_iff_dvd.mpr (by simp [hh]))
  · have eq : b e.2 z = 6120660 := ite_eq_right (fun h' => h ((col_dvd _ _).mp (hz ▸ h')))
    have q : pt e z ≡ 1 [ZMOD 307] := Int.modEq_iff_dvd.mpr (by omega)
    simpa only [mul_one] using p.mul q

private theorem collisionBase (e : Cell) (d k z : ℤ) (hz : z = d % 3990)
    (p : k ≡ 1 [ZMOD 3990]) : k * pt e z ≡ d [ZMOD 3990] := by
  have h₀ := (coord e z).1
  have q : pt e z ≡ d [ZMOD 3990] := Int.modEq_iff_dvd.mpr (by omega)
  simpa only [one_mul] using p.mul q

private theorem collisionUnique {C : Set ℤ} (hp : Fundamental C 15924090)
    (e : Cell) (ht : Tiles (tile e) C) {x y : ℤ} (hx : x ∈ C) (hy : y ∈ C)
    (k : ℕ) (hk0 : 0 < k) (hk : k.Coprime (tile e).card) (z : ℤ)
    (lo : 0 ≤ z) (hi : z < 3990)
    (shift : 15924090 ∣ x-y-(k : ℤ)*pt e z) : pt e z = 0 := by
  have mem := ((hp.2 _).mpr shift y).mpr hy
  rw [show y+(x-y-(k : ℤ)*pt e z) = x-(k : ℤ)*pt e z by ring] at mem
  have ez : pt e z ∈ tile e := Finset.mem_image.mpr
    ⟨z.toNat,Finset.mem_range.mpr (by omega),by rw [Int.toNat_of_nonneg lo]⟩
  have e0 : (0 : ℤ) ∈ tile e := Finset.mem_image.mpr
    ⟨0,Finset.mem_range.mpr (by decide),by simp [pt,a,b]⟩
  exact (tiles_dilate ht k hk0 hk x).unique ⟨ez,mem⟩ ⟨e0,by simpa using hx⟩

private theorem collisionConclude (d z : ℤ) (hz : z = d % 3990)
    (h : 3990 ∣ -z) : 3990 ∣ d := by omega

private theorem collide {C : Set ℤ} (hp : Fundamental C 15924090)
    (e : Cell) (ht : Tiles (tile e) C) {x y : ℤ} (hx : x ∈ C) (hy : y ∈ C)
    (hr : row e.1 ∣ x-y → 13 ∣ x-y) (hc : col e.2 ∣ x-y → 307 ∣ x-y) :
    3990 ∣ x-y := by
  let d := x-y
  let z := d % 3990
  let k := 1 + 3990 * ((1-d) % 3991).toNat
  have hk : k.Coprime (tile e).card := by
    rw [size]
    exact (Nat.coprime_add_mul_left_left _ _ _).mpr (Nat.coprime_one_left _)
  have ks : (k : ℤ) = 1 + 3990 * ((1-d) % 3991) := by
    simp only [k,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide : (3991 : ℤ) ≠ 0))]
  have p := dilation3991 d (k : ℤ) ks
  have r := collisionBase e d (k : ℤ) z rfl (dilation3990 d (k : ℤ) ks)
  have s := collisionRow e d (k : ℤ) z rfl (p.of_dvd (by decide)) hr
  have w := collisionCol e d (k : ℤ) z rfl (p.of_dvd (by decide)) hc
  have shift := collisionCRT _ r.dvd s.dvd w.dvd
  have eq := collisionUnique hp e ht hx hy k (by unfold k; omega) hk z
    (Int.emod_nonneg _ (by decide)) (Int.emod_lt_of_pos _ (by decide)) shift
  exact collisionConclude d z rfl (by simpa only [eq,zero_sub] using (coord e z).1)

private theorem alternatives {C : Set ℤ} (hp : Fundamental C 15924090)
    (ht : ∀ e, Tiles (tile e) C) {x y : ℤ} (hx : x ∈ C) (hy : y ∈ C)
    (bad : ¬ 3990 ∣ x-y) :
    (6 ∣ x-y ∧ ¬ 13 ∣ x-y) ∨ (665 ∣ x-y ∧ ¬ 307 ∣ x-y) := by
  by_contra no
  have r : (2 ∣ x-y → 13 ∣ x-y) ∨ (3 ∣ x-y → 13 ∣ x-y) := by omega
  have c : (5 ∣ x-y → 307 ∣ x-y) ∨ (7 ∣ x-y → 307 ∣ x-y) ∨
      (19 ∣ x-y → 307 ∣ x-y) := by
    by_cases h : 307 ∣ x-y
    · exact .inl (fun _ => h)
    · by_cases h5 : 5 ∣ x-y
      · by_cases h7 : 7 ∣ x-y
        · right; right
          intro h19
          apply False.elim
          apply no
          exact .inr ⟨by
            obtain ⟨a,ha⟩ := h5
            obtain ⟨b,hb⟩ := h7
            obtain ⟨c,hc⟩ := h19
            have h' : x-y = 35 * (3*b-2*a) := by linarith
            exact ⟨6*c-11*(3*b-2*a), by linarith⟩,h⟩
        · exact .inr (.inl (fun h => (h7 h).elim))
      · exact .inl (fun h => (h5 h).elim)
  obtain ⟨i,hi⟩ : ∃ i : Row, row i ∣ x-y → 13 ∣ x-y := by
    rcases r with h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
  obtain ⟨j,hj⟩ : ∃ j : Col, col j ∣ x-y → 307 ∣ x-y := by
    rcases c with h|h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  exact bad (collide hp (i,j) (ht _) hx hy hi hj)

private theorem shorter {C : Set ℤ} (hp : Fundamental C 15924090)
    (ht : Tiles (tile (0,0)) C) (q : ℤ) (hq : q = 13 ∨ q = 307)
    (h : ∀ x ∈ C, ∀ y ∈ C, q ∣ x-y → 3990 ∣ x-y) : False := by
  have move (x : ℤ) (hx : x ∈ C) (s : ℤ) (hs : 3990 ∣ s) (hs' : q ∣ s) : x+s ∈ C := by
    have hc : Nat.Coprime 3991 (tile (0,0)).card := by rw [size]; decide
    obtain ⟨w,⟨hw,hw'⟩,_⟩ := tiles_dilate ht 3991 (by decide) hc (x+s)
    change x+s-3991*w ∈ C at hw'
    have hd := h _ hw' _ hx (by rcases hq with rfl|rfl <;> omega)
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hw
    have jl := Finset.mem_range.mp hj
    have h0 := (coord (0,0) j).1
    have je : j = 0 := by omega
    simpa [je,pt,a,b] using hw'
  have div := (hp.2 (3990*q)).mp (by
    intro x
    constructor
    · intro hx
      simpa using move _ hx (-(3990*q)) (by simp) (by simp)
    · exact fun hx => move _ hx _ (dvd_mul_right _ _) (dvd_mul_left _ _))
  rcases hq with rfl|rfl <;> omega

theorem failure : ¬ ∃ C, (∀ e, Tiles (tile e) C) ∧ Fundamental C 15924090 := by
  rintro ⟨C,ht,hp⟩
  have pair (x : ℤ) (hx : x ∈ C) (y : ℤ) (hy : y ∈ C) : 6 ∣ x-y ∨ 665 ∣ x-y := by
    by_cases h : 3990 ∣ x-y
    · omega
    · have := alternatives hp ht hx hy h; omega
  by_cases all : ∀ x ∈ C, ∀ y ∈ C, 6 ∣ x-y
  · apply shorter hp (ht _) 13 (.inl rfl)
    intro x hx y hy hd
    by_contra bad
    have := alternatives hp ht hx hy bad
    have := all x hx y hy
    omega
  · push Not at all
    obtain ⟨x,hx,y,hy,ne⟩ := all
    have same (z : ℤ) (hz : z ∈ C) : 665 ∣ x-z := by
      have := pair x hx y hy
      have := pair x hx z hz
      have := pair y hy z hz
      omega
    apply shorter hp (ht _) 307 (.inr rfl)
    intro v hv w hw hd
    by_contra bad
    have := alternatives hp ht hv hw bad
    have := same v hv
    have := same w hw
    omega


def Works (S : Finset (Finset ℤ)) : Prop :=
  ∃ C, (∀ A ∈ S, Tiles A C) ∧ Fundamental C (3990 * (3990 + 1))

/-- Every subfamily of at most ω(3990) tiles works, but the family does not. -/
theorem counterexample :
    ∃ S : Finset (Finset ℤ), S.card = 6 ∧ (∀ A ∈ S, A.card = 3990) ∧
      (∀ T ⊆ S, T.card ≤ (3990 : ℕ).primeFactors.card → Works T) ∧ ¬ Works S := by
  classical
  let S := Finset.univ.image tile
  have bad : ¬ Works S := by
    rintro ⟨C,ht,hp⟩
    exact failure ⟨C,fun e => ht _ (Finset.mem_image.mpr ⟨e,Finset.mem_univ _,rfl⟩),hp⟩
  have inj : Function.Injective tile := by
    intro d e eq
    by_contra h
    apply failure
    refine ⟨witness d,fun i => ?_,least d⟩
    by_cases hi : i = d
    · rw [hi,eq]
      exact deletion d e (Ne.symm h)
    exact deletion d i hi
  have card : S.card = 6 := by
    unfold S
    rw [Finset.card_image_of_injective _ inj, Finset.card_univ]
    decide
  refine ⟨S,card,?_,?_,bad⟩
  · intro A h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact size i
  · intro T sub bound
    have count : (3990 : ℕ).primeFactors.card = 5 := by decide +kernel
    obtain ⟨A,hA,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show T.card < S.card by omega)
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hA
    refine ⟨witness d,?_,least d⟩
    intro B hB
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp (sub hB)
    exact deletion d e (fun h => hn (h ▸ hB))

end Atlas426.Newman.Grid

#print axioms Atlas426.Newman.Grid.deletion
#print axioms Atlas426.Newman.Grid.least
#print axioms Atlas426.Newman.Grid.failure
#print axioms Atlas426.Newman.Grid.counterexample
