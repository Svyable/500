import Markov

namespace Markov

theorem factor {p n : Nat} (hp : Prime p) (x y : Int)
    (h : (↑(p^n) : Int) ∣ x*y) (hx : ¬(↑p : Int) ∣ x) : (↑(p^n) : Int) ∣ y := by
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul] at h
  rw [← Int.natAbs_dvd_natAbs] at hx ⊢
  exact cancel hp h hx

theorem primeFactor {p : Nat} (hp : Prime p) {x y : Int}
    (h : (↑p : Int) ∣ x*y) : (↑p : Int) ∣ x ∨ (↑p : Int) ∣ y := by
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul] at h
  rw [← Int.natAbs_dvd_natAbs, ← Int.natAbs_dvd_natAbs]
  exact splitPrime hp h


-- Add and subtract the two cleared companion congruences.
theorem chord {a b z w m L B D : Int} (hm : 4 ≤ m)
    (he : a*a+b*b+m*m = 3*m*a*b) (hf : z*z+w*w+m*m = 3*m*z*w)
    (s : 2*L*(b+z) = 3*m*B+2*D) (t : 2*L*(a+w) = 3*m*D+2*B) :
    B*(2*L*a-B) = D*(2*L*z-D) := by
  have e : (b+z)*(b+z-2*z-3*m*a) = (a+w)*(a+w-2*a-3*m*z) := by clear s t; grind
  have e' := congrArg (fun r => 2*L*(2*L*r)) e
  have aux : (2*L*(b+z))*(2*L*(b+z)-4*L*z-6*L*m*a) =
      (2*L*(a+w))*(2*L*(a+w)-4*L*a-6*L*m*z) := by clear he hf s t e; grind
  rw [s,t] at aux
  have pos := Int.mul_le_mul hm hm (by omega) (by omega)
  apply Int.eq_of_mul_eq_mul_left (show 9*m*m-4 ≠ 0 by grind)
  clear he hf s t e e'; grind

theorem norm_product {a b z m L B D : Int}
    (he : a*a+b*b+m*m = 3*m*a*b) (s : 2*L*(b+z) = 3*m*B+2*D)
    (h : B*(2*L*a-B) = D*(2*L*z-D)) :
    m ∣ (B*B+D*D)*((2*L*a-B)*(2*L*a-B)+D*D) := by
  let r := 2*D-2*L*z
  have div : m ∣ (2*L*a)*(2*L*a)+r*r := by
    refine ⟨4*L*L*(3*a*b-m) - 3*B*(2*L*b+r), ?_⟩
    have e : 2*L*b-r = 3*m*B := by unfold r; grind
    have := congrArg (fun t => t*(2*L*b+r)) e
    have := congrArg (fun t => 4*L*L*t) he
    grind
  have e : (B*B+D*D)*((2*L*a-B)*(2*L*a-B)+D*D) =
      ((2*L*a)*(2*L*a)+r*r)*(D*D) := by
    have := congrArg (fun x => x*x) h
    have := congrArg (fun x => 2*x*D*D) h
    unfold r
    grind
  rw [e]
  exact Int.dvd_mul_of_dvd_left div

private theorem scale {a m L X Y u v : Int}
    (ha : 1 ≤ a) (hl : 1 ≤ L) (hm : 4 ≤ m) (am : 2*a ≤ m)
    (bound : -m ≤ a*(u+v) ∧ a*(u+v) ≤ m)
    (hy : -L ≤ Y ∧ Y ≤ L)
    (eq : 2*L*(u+v) = 3*m*X+2*Y) :
    -L ≤ a*X ∧ a*X ≤ L := by
  have := Int.mul_le_mul_of_nonneg_left bound.1 (show 0 ≤ L by omega)
  have := Int.mul_le_mul_of_nonneg_left bound.2 (show 0 ≤ L by omega)
  have := Int.mul_le_mul_of_nonneg_left am (show 0 ≤ L by omega)
  have := Int.mul_le_mul_of_nonneg_left hy.1 (show 0 ≤ a by omega)
  have := Int.mul_le_mul_of_nonneg_left hy.2 (show 0 ≤ a by omega)
  have := congrArg (fun x => a*x) eq
  constructor
  · apply Int.le_of_not_gt
    intro bad
    have := Int.mul_lt_mul_of_pos_left bad (show 0 < m by omega)
    grind
  · apply Int.le_of_not_gt
    intro bad
    have := Int.mul_lt_mul_of_pos_left bad (show 0 < m by omega)
    grind

private theorem sq {x y : Int} (h : -y ≤ x ∧ x ≤ y) : x*x ≤ y*y := by
  have := Int.mul_nonneg (show 0 ≤ y-x by omega) (show 0 ≤ y+x by omega)
  grind

private theorem sq0 (x : Int) : 0 ≤ x*x := by
  by_cases h : x < 0
  · have := Int.mul_pos (show 0 < -x by omega) (show 0 < -x by omega)
    grind
  · exact Int.mul_nonneg (by omega) (by omega)

private theorem shortLeft {a z B D L : Int} (ha : 1 ≤ a) (hl : 1 ≤ L)
    (hz : z < -a ∨ a < z) (dn : D ≠ 0)
    (ch : B*(2*L*a-B) = D*(2*L*z-D))
    (bx : -L ≤ a*B ∧ a*B ≤ L) (dx : -L ≤ a*D ∧ a*D ≤ L) :
    2*a*a ≤ L := by
  have neq : a*B-z*D ≠ 0 := by
    intro eq
    have := congrArg (fun x => 2*L*x) eq
    have e : (B-D)*(B+D) = 0 := by grind
    rcases Int.mul_eq_zero.mp e with e|e
    · have : B = D := by omega
      subst B
      have := Int.eq_of_mul_eq_mul_right dn (show a*D = z*D by omega)
      omega
    · have : B = -D := by omega
      subst B
      have := Int.eq_of_mul_eq_mul_right dn (show (-a)*D = z*D by grind)
      omega
  have al := Int.mul_pos (show 0 < a by omega) (show 0 < L by omega)
  have pos := Int.mul_pos (show 0 < a by omega) al
  have lim : 2*L*a*a ≤ L*L := by
    have := sq bx
    have := sq dx
    have := sq0 (a*B)
    have := sq0 (a*D)
    have := congrArg (fun x => a*a*x) ch
    rcases Int.lt_or_gt_of_ne neq with n|n
    · have := Int.mul_le_mul_of_nonneg_left (show a*B-z*D ≤ -1 by omega)
        (show 0 ≤ a*(a*L) by omega)
      grind
    · have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ a*B-z*D by omega)
        (show 0 ≤ a*(a*L) by omega)
      grind
  apply Int.le_of_not_gt
  intro bad
  have := Int.mul_lt_mul_of_pos_left bad (show 0 < L by omega)
  grind

/-- A factor of the maximum comes from each of the two norms. -/
def NormSplit (m L : Int) : Prop :=
  ∃ u v : Nat, u*v = m.natAbs ∧ (u : Int) ≤ 2*L*L ∧ (v : Int) ≤ 5*L*L*L

private theorem unpack {m L U V : Int}
    (hu : 0 < U) (hv : 0 < V) (bu : U ≤ 2*L*L) (bv : V ≤ 5*L*L*L)
    (h : m ∣ U*V) : NormSplit m L := by
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul] at h
  obtain ⟨u,v,du,dv,e⟩ := Nat.dvd_mul.mp h
  have := Int.natAbs_of_nonneg (show 0 ≤ U by omega)
  have := Int.natAbs_of_nonneg (show 0 ≤ V by omega)
  have := Nat.le_of_dvd (by omega) du
  have := Nat.le_of_dvd (by omega) dv
  exact ⟨u,v,e,by omega,by omega⟩

private theorem unscale {a B L : Int} (ha : 1 ≤ a) (bx : -L ≤ a*B ∧ a*B ≤ L) :
    -L ≤ B ∧ B ≤ L := by
  by_cases h : 0 ≤ B
  · have := Int.mul_le_mul_of_nonneg_right ha h
    grind
  · have := Int.mul_le_mul_of_nonneg_right ha (show 0 ≤ -B by omega)
    grind

private theorem sizes {a B D L : Int}
    (ha : 1 ≤ a) (hl : 1 ≤ L) (aa : 2*a*a ≤ L)
    (bx : -L ≤ B ∧ B ≤ L) (dx : -L ≤ D ∧ D ≤ L) :
    (2*L*a-B)*(2*L*a-B)+D*D ≤ 5*L*L*L := by
  have := Int.mul_le_mul_of_nonneg_left ha (show 0 ≤ L by omega)
  have sb := sq (show -(3*(L*a)) ≤ 2*L*a-B ∧ 2*L*a-B ≤ 3*(L*a) by grind)
  have sd := sq (show -(L*a) ≤ D ∧ D ≤ L*a by grind)
  have := Int.mul_le_mul_of_nonneg_left aa (sq0 L)
  grind

def UnitsAt (m a w : Int) : Prop :=
  ∀ {p : Nat}, Prime p → (p:Int) ∣ m → (¬(p:Int) ∣ a) ∧ (¬(p:Int) ∣ w)

def ThreeSplit (m L : Int) : Prop :=
  NormSplit m L ∧ ∀ {p n : Nat}, Prime p → 2 < p → 0 < n →
    (↑(p^n) : Int) ∣ m → (¬(p:Int) ∣ L) → (↑(p^n) : Int) ≤ 5*L*L*L

private theorem intact {a w m L B D : Int} (units : UnitsAt m a w)
    (t : 2*L*(a+w) = 3*m*D+2*B)
    {p n : Nat} (hp : Prime p) (hp2 : 2 < p) (hn : 0 < n)
    (pm : (↑(p^n) : Int) ∣ m) (pl : ¬(p:Int) ∣ L)
    (prod : m ∣ (B*B+D*D)*((2*L*a-B)*(2*L*a-B)+D*D)) :
    (↑(p^n) : Int) ∣ B*B+D*D ∨ (↑(p^n) : Int) ∣ (2*L*a-B)*(2*L*a-B)+D*D := by
  have div := Int.dvd_trans pm prod
  by_cases pu : (p:Int) ∣ B*B+D*D
  · left
    apply factor hp _ _ (by rw [Int.mul_comm]; exact div)
    intro pv
    have pm' : (p:Int) ∣ m :=
      Int.dvd_trans (Int.ofNat_dvd.mpr (by simpa using Nat.pow_dvd_pow p (show 1 ≤ n from hn))) pm
    obtain ⟨pa,pw⟩ := units hp pm'
    have p2 : ¬(p:Int) ∣ 2 := fun h => by have := Int.le_of_dvd (by decide) h; omega
    have p2l : ¬(p:Int) ∣ 2*L := fun h => pl ((primeFactor hp h).resolve_left p2)
    have diff := Int.dvd_sub pv pu
    rw [show (2*L*a-B)*(2*L*a-B)+D*D-(B*B+D*D) = (2*L*a)*(2*L*a-2*B) by grind] at diff
    have last := (primeFactor hp diff).resolve_left
      (fun h => pa ((primeFactor hp h).resolve_left p2l))
    have first : (p:Int) ∣ 3*m*D := Int.dvd_mul_of_dvd_left (Int.dvd_trans pm' (Int.dvd_mul_left 3 m))
    have bad := Int.dvd_sub first last
    rw [show 3*m*D-(2*L*a-2*B) = 2*L*w by grind] at bad
    exact pw ((primeFactor hp bad).resolve_left p2l)
  · exact Or.inr (factor hp _ _ div pu)

theorem split_norm {a b z w m L B D : Int}
    (units : UnitsAt m a w) (ha : 1 ≤ a) (hl : 1 ≤ L) (hm : 4 ≤ m) (am : 2*a ≤ m)
    (hz : z < -a ∨ a < z)
    (bs : -m ≤ a*(b+z) ∧ a*(b+z) ≤ m)
    (ts : -m ≤ a*(a+w) ∧ a*(a+w) ≤ m)
    (dn : D ≠ 0) (ds : -L ≤ D ∧ D ≤ L)
    (he : a*a+b*b+m*m = 3*m*a*b) (hf : z*z+w*w+m*m = 3*m*z*w)
    (s : 2*L*(b+z) = 3*m*B+2*D) (t : 2*L*(a+w) = 3*m*D+2*B) :
    ThreeSplit m L := by
  have ch := chord hm he hf s t
  have bx := scale ha hl hm am bs ds s
  have bb := unscale ha bx
  have dx := scale ha hl hm am ts bb t
  have aa := shortLeft ha hl hz dn ch bx dx
  have pos : 0 < D*D := by
    have := sq0 D
    have := Int.mul_ne_zero dn dn
    omega
  have := sq0 B
  have := sq0 (2*L*a-B)
  have := sq bb
  have := sq ds
  have bu : B*B+D*D ≤ 2*L*L := by grind
  have bv := sizes ha hl aa bb ds
  have prod := norm_product he s ch
  refine ⟨unpack (by omega) (by omega) bu bv prod, ?_⟩
  intro p n hp hp2 hn pm pl
  rcases intact units t hp hp2 hn pm pl prod with u|v
  · have low := Int.le_of_dvd (by omega) u
    have := Int.mul_le_mul_of_nonneg_left hl (sq0 L)
    grind
  · exact Int.le_trans (Int.le_of_dvd (by omega) v) bv

end Markov
