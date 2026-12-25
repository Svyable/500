module
public import Order
@[expose] public section
namespace Piles

/-- Exact integer mass budget for the inherited corner exchange family. -/
def cornerF (j t : ℕ) : ℤ :=
  ((t:ℤ)^2*((j:ℤ)-t)-2*((t:ℤ)+2)^2) /
    (((j:ℤ)-2*t)*((t:ℤ)+2))

def cornerD (j t : ℕ) : ℤ := ((t:ℤ)+2)*cornerF j t

def cornerE (j t : ℕ) : ℤ := (t:ℤ)*cornerF j t-2

def cornerMass (j t : ℕ) : ℤ :=
  (j:ℤ)^2*cornerD j t-(t:ℤ)^2*(cornerD j t-j+t)+
    ((t:ℤ)+2)^2*cornerE j t

/-- The quotient is maximal among integer F in this specific family
subject to the mass budget. This is an exact discrete optimization,
not a claim of global optimality over pile games. -/
theorem cornerF_maximal (j t : ℕ) (h : 2*t < j) (f : ℤ) :
    f ≤ cornerF j t ↔
    ((j:ℤ)-2*t)*((t:ℤ)+2)*f + 2*((t:ℤ)+2)^2 ≤
      (t:ℤ)^2*((j:ℤ)-t) := by
  let a := (t:ℤ)^2*((j:ℤ)-t)-2*((t:ℤ)+2)^2
  let d := ((j:ℤ)-2*t)*((t:ℤ)+2)
  have hd : 0 < d := by
    unfold d
    exact mul_pos (by omega) (by positivity)
  change f ≤ a/d ↔ d*f + 2*((t:ℤ)+2)^2 ≤ (t:ℤ)^2*((j:ℤ)-t)
  have eq := Int.emod_add_mul_ediv a d
  have m0 := Int.emod_nonneg a hd.ne'
  have m1 := Int.emod_lt_of_pos a hd
  constructor
  · intro hf
    have hm := mul_le_mul_of_nonneg_left hf hd.le
    unfold a at eq
    linarith only [eq,m0,hm]
  · intro hf
    by_contra! hn
    have hm := mul_le_mul_of_nonneg_left (show a/d+1 ≤ f by omega) hd.le
    unfold a at eq
    linarith only [eq,m1,hm,hf]

theorem optimized_corner_witness (j t : ℕ) (ht : 64 ≤ t)
    (hlo : 2*t+2 ≤ j) (hhi : j ≤ 2*t+3) :
    ((j:ℤ)*cornerD j t+tri j ∈ budgets (j+1) (cornerMass j t)) ∧
    ((j:ℤ)+1)*j*cornerD j t ≤ cornerMass j t := by
  let T := (t:ℤ)
  let J := (j:ℤ)
  let F := cornerF j t
  let D := cornerD j t
  let E := cornerE j t
  have ht0 : 64 ≤ T := by dsimp [T]; omega
  have hj0 : 2*T+2 ≤ J := by dsimp [T,J]; omega
  have hj1 : J ≤ 2*T+3 := by dsimp [T,J]; omega
  have dD : D = (T+2)*F := rfl
  have eE : E = T*F-2 := rfl
  have ts : 64*T ≤ T^2 := by nlinarith
  have fbig : 3*T ≤ F := by
    apply (cornerF_maximal j t (by omega) (3*T)).mpr
    change (J-2*T)*(T+2)*(3*T)+2*(T+2)^2 ≤ T^2*(J-T)
    have h1 := mul_le_mul_of_nonneg_right (show J-2*T ≤ 3 by omega)
      (show 0 ≤ (T+2)*(3*T) by positivity)
    have h2 := mul_le_mul_of_nonneg_left (show T+2 ≤ J-T by omega) (sq_nonneg T)
    have h3 := mul_le_mul_of_nonneg_left ts (show 0 ≤ T+2 by positivity)
    nlinarith only [h1,h2,h3,ht0,ts]
  have tf : 3*T^2 ≤ T*F := by nlinarith only [mul_le_mul_of_nonneg_left fbig (show 0 ≤ T by omega)]
  have ed : T+2 ≤ E := by rw [eE]; omega
  have dd : J ≤ D := by rw [dD]; linarith only [hj1,tf,fbig]
  have sep : E+(T+2) ≤ D-J := by rw [eE,dD]; linarith only [hj1,fbig,ht0]
  have bill : (T+2)*E + tri (t+2) ≤ T*D + tri t := by
    have h1 := twice (show 0 < t by omega)
    have h2 := twice (show 0 < t+2 by omega)
    push_cast at h2
    rw [eE,dD]
    unfold T
    linarith only [h1,h2]
  have win : J*D+tri j ∈ budgets (j+1)
      (J*J*D-T*T*(D-J+T)+(T+2)*(T+2)*E) := by
    have hp := replace_corner (j := j) (t := t) (q := t+2) (by omega) (by omega)
      (by nlinarith) D E dd (by push_cast; exact ed) (by push_cast; exact sep)
      (by push_cast; exact bill)
    push_cast at hp
    exact hp
  have paid := (cornerF_maximal j t (by omega) F).mp le_rfl
  change (J-2*T)*(T+2)*F+2*(T+2)^2 ≤ T^2*(J-T) at paid
  have mass : (J+1)*J*D ≤ J*J*D-T*T*(D-J+T)+(T+2)*(T+2)*E := by
    rw [dD,eE]
    linarith only [paid]
  have mm : cornerMass j t = J*J*D-T*T*(D-J+T)+(T+2)*(T+2)*E := by
    unfold cornerMass J T D E
    ring
  rw [mm]
  exact ⟨win,mass⟩

/-- Every residue-uniform threshold must miss the entire constructive
counterexample. The bound uses the actual total, not a rounded proxy. -/
theorem optimized_corner_lower (j t : ℕ) (ht : 64 ≤ t)
    (hlo : 2*t+2 ≤ j) (hhi : j ≤ 2*t+3)
    {b : ℤ} (h : Uniform (j+1) b) :
    cornerMass j t / ((j:ℤ)+1)^2 < b := by
  obtain ⟨win,mass⟩ := optimized_corner_witness j t ht hlo hhi
  let d := ((j:ℤ)+1)^2
  have dp : 0 < d := by unfold d; positivity
  by_contra! bad
  change b ≤ cornerMass j t/d at bad
  have need : d*b ≤ cornerMass j t := by
    have hm := Int.emod_nonneg (cornerMass j t) dp.ne'
    have he := Int.emod_add_mul_ediv (cornerMass j t) d
    linarith only [hm,he,mul_le_mul_of_nonneg_left bad dp.le]
  have test := threshold_test (Nat.succ_pos j) h
    (by push_cast; unfold d at need; simpa [pow_two] using need) win
  have triK : tri (j+1) = tri j+j := by rw [tri,tri,Fin.sum_univ_castSucc]; simp
  rw [triK] at test
  push_cast at test
  have jp : 0 < (j:ℤ) := by omega
  linarith only [test,mass,jp,sq_nonneg (j:ℤ)]

/-- The fixed-total integer threshold has a much sharper constructive
lower side and retains the earlier certified cubic upper side.
Parity is encoded in j-2t = 2 or 3. -/
theorem optimized_cubic_bracket (k : ℕ) (hk : 131 ≤ k) :
    ∃ b : ℤ, IsLeast {a : ℤ | Uniform k a} b ∧
      cornerMass (k-1) ((k-3)/2) / (k:ℤ)^2 < b ∧
      b ≤ 1073741824*(k:ℤ)^3 := by
  cases k with
  | zero => omega
  | succ j =>
    obtain ⟨b,hb,_,hu⟩ := cubic_order (j+1) (by omega)
    have hlo := optimized_corner_lower j ((j+1-3)/2) (by omega) (by omega) (by omega) hb.1
    simpa only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using
      (show ∃ b : ℤ, IsLeast {a : ℤ | Uniform (j+1) a} b ∧
        cornerMass j ((j+1-3)/2) / ((j:ℤ)+1)^2 < b ∧
        b ≤ 1073741824*((j+1:ℕ):ℤ)^3 from ⟨b,hb,hlo,hu⟩)

#print axioms cornerF_maximal
#print axioms optimized_corner_witness
#print axioms optimized_corner_lower
#print axioms optimized_cubic_bracket
end Piles
