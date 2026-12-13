import Horizons
set_option autoImplicit false
namespace Distinction

-- Rational algebra of the FLRW apparent-horizon prescription. h=H²,
-- k is signed spatial curvature divided by a², p is a positive area scale.
theorem apparent_index (h k p lam : Rat) (hp : 0 < p) (hd : 0 < h+k) :
    index (p/(h+k)) lam p = vacuum lam (h+k) := by
  have a := Rat.mul_inv_cancel (3*p) (Rat.ne_of_gt (Rat.mul_pos (by decide) hp))
  have b := Rat.mul_inv_cancel (3*(h+k)) (Rat.ne_of_gt (Rat.mul_pos (by decide) hd))
  have c := Rat.mul_inv_cancel (h+k) (Rat.ne_of_gt hd)
  simp only [index, vacuum, Rat.div_def]
  grind

theorem curvature_test (h k p lam : Rat) (hp : 0 < p) (hh : 0 < h)
    (hd : 0 < h+k) (hl : 0 < lam) :
    index (p/(h+k)) lam p = vacuum lam h ↔ k = 0 := by
  rw [index_iff _ _ _ _ hl hp hh]
  have a := Rat.mul_inv_cancel (h+k) (Rat.ne_of_gt hd)
  have b := Rat.mul_inv_cancel p (Rat.ne_of_gt hp)
  simp only [Rat.div_def]
  constructor <;> intro e <;> grind

-- A finite-time converse to the dust saturation law. V denotes a³.
-- No differentiation, continuum field equation or distance fit is assumed.
def conserved (lam h V : Rat) := (3*h-lam)*V
def odds (c : Rat) := (1-c)/c

theorem ratio_identity (lam h : Rat) (hl : 0 < lam) (hh : 0 < h) :
    odds (vacuum lam h) * lam = 3*h-lam := by
  have a := Rat.mul_inv_cancel (3*h) (Rat.ne_of_gt (Rat.mul_pos (by decide) hh))
  have b := Rat.mul_inv_cancel lam (Rat.ne_of_gt hl)
  have c : vacuum lam h ≠ 0 := by
    simp only [vacuum, Rat.div_def]
    intro e
    grind
  have d := Rat.mul_inv_cancel _ c
  simp only [odds, vacuum, Rat.div_def] at *
  grind

theorem dust_iff (lam h g V W : Rat) (hl : 0 < lam) (hh : 0 < h) (hg : 0 < g) :
    V * odds (vacuum lam h) = W * odds (vacuum lam g) ↔
    conserved lam h V = conserved lam g W := by
  unfold conserved
  rw [← ratio_identity lam h hl hh, ← ratio_identity lam g hl hg]
  have b := Rat.mul_inv_cancel lam (Rat.ne_of_gt hl)
  constructor <;> intro e <;> grind

-- Same H² and saturation history can have opposite expansion signs.
theorem sign_blind (v lam : Rat) (hv : 1 < v) :
    vacuum lam ((-v)*(-v)) = vacuum lam (v*v) ∧
    trapped (radial (-v)) ∧ antiTrapped (radial v) := by
  obtain ⟨e,p,q⟩ := compactness_ambiguous v hv
  exact ⟨congrArg (vacuum lam) e,p,q⟩

-- Spherical lapse model. Two distinct roots determine both parameters.
def quad (r s : Rat) := r*r + r*s + s*s

theorem lapse_root (m lam r : Rat) (hr : 0 < r) :
    lapse m lam r = 0 ↔ 6*m + lam*r*r*r = 3*r := by
  have a := Rat.mul_inv_cancel r (Rat.ne_of_gt hr)
  have b := Rat.mul_inv_cancel 3 (by decide)
  simp only [lapse, Rat.div_def]
  constructor <;> intro e <;> grind

theorem two_radii (m lam r s : Rat) (hr : 0 < r) (hs : 0 < s) (diff : r ≠ s) :
    lapse m lam r = 0 ∧ lapse m lam s = 0 ↔
    lam * quad r s = 3 ∧ 6*m = lam*r*s*(r+s) := by
  rw [lapse_root _ _ _ hr, lapse_root _ _ _ hs]
  have nz : r-s ≠ 0 := by grind
  have a := Rat.mul_inv_cancel _ nz
  unfold quad
  constructor
  · rintro ⟨e,f⟩
    have fac : (r-s)*(lam*(r*r+r*s+s*s)-3) = 0 := by grind
    have u : lam*(r*r+r*s+s*s) = 3 := by grind
    exact ⟨u,by grind⟩
  · rintro ⟨u,v⟩
    constructor <;> grind

theorem parameters_unique (m n a b r s : Rat) (hr : 0 < r) (hs : 0 < s) (diff : r ≠ s)
    (p : lapse m a r = 0 ∧ lapse m a s = 0)
    (q : lapse n b r = 0 ∧ lapse n b s = 0) :
    m = n ∧ a = b := by
  obtain ⟨i,j⟩ := (two_radii _ _ _ _ hr hs diff).mp p
  obtain ⟨k,l⟩ := (two_radii _ _ _ _ hr hs diff).mp q
  have nz : quad r s ≠ 0 := by intro e; rw [e] at i; grind
  have u := Rat.mul_inv_cancel _ nz
  have v : a = b := by grind
  constructor <;> grind

theorem one_radius_ambiguous :
    lapse (1/3) 1 1 = 0 ∧ lapse (1/6) 2 1 = 0 := by decide +kernel

-- Horizon fractions use the areal entropy model I=p*r². The mixed term
-- is positive for positive lam, so the two fractions cannot sum to one.
theorem paired_index (m lam r s p : Rat) (hr : 0 < r) (hs : 0 < s) (diff : r ≠ s)
    (hp : 0 < p) (roots : lapse m lam r = 0 ∧ lapse m lam s = 0) :
    index (p*r*r) lam p + index (p*s*s) lam p + lam*r*s/3 = 1 := by
  have a := ((two_radii _ _ _ _ hr hs diff).mp roots).1
  have b := Rat.mul_inv_cancel (3*p) (Rat.ne_of_gt (Rat.mul_pos (by decide) hp))
  have c := Rat.mul_inv_cancel 3 (by decide)
  simp only [index, quad, Rat.div_def] at *
  grind

end Distinction
