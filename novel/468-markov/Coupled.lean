import Markov
import Norm

namespace Markov

theorem half {a b m : Int} (hm : 2 ≤ m) (ha : 1 ≤ a) (hb : a ≤ b) (ht : b ≤ m)
    (he : a*a+b*b+m*m = 3*m*a*b) : 2*(a*b) ≤ m := by
  have aa := Int.mul_le_mul ha ha (by omega) (by omega)
  have bb := Int.mul_le_mul (show 1 ≤ b by omega) (show 1 ≤ b by omega) (by omega) (by omega)
  have bm := Int.mul_le_mul ht ht (by omega) (by omega)
  have am := Int.mul_le_mul (show a ≤ m by omega) (show a ≤ m by omega) (by omega) (by omega)
  have ab : a*b ≤ m := by
    apply Int.le_of_not_gt
    intro bad
    have := Int.mul_lt_mul_of_pos_left bad (show 0 < m by omega)
    grind
  have sq := Int.mul_le_mul_of_nonneg_left ab (show 0 ≤ a*b by
    exact Int.mul_nonneg (by omega) (by omega))
  have aux := Int.mul_nonneg (show 0 ≤ a*a-1 by grind) (show 0 ≤ b*b-1 by grind)
  apply Int.le_of_not_gt
  intro bad
  have := Int.mul_le_mul_of_nonneg_left (show m+1 ≤ 2*(a*b) by omega) (show 0 ≤ m by omega)
  grind

private theorem primitive {a b m : Int}
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ m)
    (he : a*a+b*b+m*m = 3*m*a*b)
    {p : Nat} (hp : Prime p) (pm : (p:Int) ∣ m)
    (pa : (p:Int) ∣ a) (pb : (p:Int) ∣ b) : False := by
  have hm : 2 ≤ m := by
    have := Int.le_of_dvd (show 0 < m by omega) pm
    have := hp.1
    omega
  have ab := half hm ha hab hb he
  have := Int.mul_le_mul_of_nonneg_right ha (show 0 ≤ b by omega)
  have bm : b < m := by grind
  let x := 3*a*b-m
  have px : (p:Int) ∣ x :=
    Int.dvd_sub (Int.dvd_mul_of_dvd_left (Int.dvd_trans pa (Int.dvd_mul_left 3 a))) pm
  have xm : x < m := by unfold x; grind
  have hx : 1 ≤ x := by
    have := Int.mul_pos (show 0 < a by omega) (show 0 < a by omega)
    have := Int.mul_pos (show 0 < b by omega) (show 0 < b by omega)
    apply Int.le_of_not_gt
    intro bad
    have := Int.mul_le_mul_of_nonneg_left (show x ≤ 0 by omega) (show 0 ≤ m by omega)
    unfold x at *
    grind
  have eq : a*a+b*b+x*x=3*x*a*b := by unfold x; grind
  by_cases h : b ≤ x
  · exact primitive ha hab h eq hp px pa pb
  by_cases h' : a ≤ x
  · exact primitive ha h' (show x ≤ b by omega)
      (by grind) hp pb pa px
  · exact primitive hx (show x ≤ a by omega) hab
      (by grind) hp pb px pa
termination_by m.natAbs
decreasing_by all_goals omega

theorem units {a b m : Int} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ m)
    (he : a*a+b*b+m*m = 3*m*a*b)
    {p : Nat} (hp : Prime p) (pm : (p:Int) ∣ m) :
    ¬(p:Int) ∣ a ∧ ¬(p:Int) ∣ b := by
  have both : (p:Int) ∣ a*a+b*b := by
    rw [show a*a+b*b = 3*m*a*b-m*m by omega]
    exact Int.dvd_sub (Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_left
      (Int.dvd_trans pm (Int.dvd_mul_left 3 m)))) (Int.dvd_mul_of_dvd_left pm)
  constructor
  · intro pa
    have pb := Int.dvd_sub both (show (p:Int) ∣ a*a from Int.dvd_mul_of_dvd_left pa)
    rw [show a*a+b*b-a*a = b*b by omega] at pb
    exact primitive ha hab hb he hp pm pa ((primeFactor hp pb).elim id id)
  · intro pb
    have pa := Int.dvd_sub both (show (p:Int) ∣ b*b from Int.dvd_mul_of_dvd_left pb)
    rw [show a*a+b*b-b*b = a*a by omega] at pa
    exact primitive ha hab hb he hp pm ((primeFactor hp pa).elim id id) pb

private theorem signChoice {p n : Nat} {m x y q u v : Int}
    (hp : Prime p) (hp2 : 2 < p) (hn : 0 < n)
    (hd : (↑(p^n) : Int) ∣ q) (hq : q = 3*m-2 ∨ q = 3*m+2)
    (hx : x*x+m*m=q*u) (hy : y*y+m*m=q*v) :
    (↑(p^n) : Int) ∣ x-y ∨ (↑(p^n) : Int) ∣ x+y := by
  have prod : (↑(p^n) : Int) ∣ (x-y)*(x+y) := by
    rw [show (x-y)*(x+y) = q*(u-v) by grind]
    exact Int.dvd_trans hd (Int.dvd_mul_right _ _)
  by_cases hs : (↑p : Int) ∣ x-y
  · left
    apply factor hp (x+y) (x-y) (by rwa [Int.mul_comm])
    intro ht
    have pq : (↑p : Int) ∣ q :=
      Int.dvd_trans (Int.ofNat_dvd.mpr (by simpa using Nat.pow_dvd_pow p (show 1 ≤ n from hn))) hd
    have np : ¬(↑p : Int) ∣ 2 := fun h => by have := Int.le_of_dvd (by decide) h; omega
    have px := (primeFactor hp (show (↑p : Int) ∣ 2*x by
      rw [show 2*x = (x-y)+(x+y) by omega]; exact Int.dvd_add hs ht)).resolve_left np
    have pm := (primeFactor hp (show (↑p : Int) ∣ m*m by
      rw [show m*m = q*u-x*x by omega]
      exact Int.dvd_sub (Int.dvd_trans pq (Int.dvd_mul_right _ _))
        (Int.dvd_trans px (Int.dvd_mul_right _ _)))).elim id id
    have p3 := Int.dvd_trans pm (Int.dvd_mul_left 3 m)
    apply np
    rcases hq with e | e
    · rw [show (2 : Int) = 3*m-q by omega]; exact Int.dvd_sub p3 pq
    · rw [show (2 : Int) = q-3*m by omega]; exact Int.dvd_sub pq p3
  · exact .inr (factor hp _ _ prod hs)

-- Common denominator L. J and K are the two signed shadow numerators.
private theorem squeeze {L J K m W Z t : Int}
    (hl : 1 ≤ L) (hm : 4 ≤ m) (hw : 2 ≤ W) (hz : 1 ≤ Z)
    (prod : 2*(W*Z) ≤ m) (tj : -L < 2*J ∧ J < L)
    (tr : -(2*W-1) ≤ t ∧ t ≤ 2*W-1) (gap : t ≤ -1 ∨ 2 ≤ t)
    (eq : (3*m+2)*(K-J) = 2*L*t - 4*J) :
    Z < L ∧ K-J ≠ 0 ∧ -L < K-J ∧ K-J < L := by
  have lo := Int.mul_le_mul_of_nonneg_left tr.1 (show 0 ≤ L by omega)
  have hi := Int.mul_le_mul_of_nonneg_left tr.2 (show 0 ≤ L by omega)
  have lw := Int.mul_le_mul_of_nonneg_left hw (show 0 ≤ L by omega)
  have mw := Int.mul_le_mul_of_nonneg_left hz (show 0 ≤ W by omega)
  have wm := Int.mul_le_mul_of_nonneg_left (show 2*W ≤ m by grind) (show 0 ≤ L by omega)
  have lm := Int.mul_le_mul_of_nonneg_left hm (show 0 ≤ L by omega)
  have nz : K-J ≠ 0 := by
    intro e
    rw [e, Int.mul_zero] at eq
    rcases gap with h|h
    · have := Int.mul_le_mul_of_nonneg_left h (show 0 ≤ L by omega)
      grind
    · have := Int.mul_le_mul_of_nonneg_left h (show 0 ≤ L by omega)
      grind
  have lim : 3*m+2 < 5*L*W := by
    rcases Int.lt_or_gt_of_ne nz with h|h
    · have := Int.mul_le_mul_of_nonneg_left (show K-J ≤ -1 by omega) (show 0 ≤ 3*m+2 by omega)
      grind
    · have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ K-J by omega) (show 0 ≤ 3*m+2 by omega)
      grind
  refine ⟨?_, nz, ?_, ?_⟩
  · apply Int.lt_of_not_ge
    intro bad
    have := Int.mul_le_mul_of_nonneg_left bad (show 0 ≤ W by omega)
    grind
  · apply Int.lt_of_not_ge
    intro bad
    have := Int.mul_le_mul_of_nonneg_left bad (show 0 ≤ 3*m+2 by omega)
    grind
  · apply Int.lt_of_not_ge
    intro bad
    have := Int.mul_le_mul_of_nonneg_left bad (show 0 ≤ 3*m+2 by omega)
    grind

private theorem normBound {L a b m z Z D B : Int}
    (hl : 1 ≤ L) (ha : 1 ≤ a) (az : a ≤ Z) (hz : Z < L) (two : 2 ≤ Z)
    (sz : -Z ≤ z ∧ z ≤ Z) (sd : -L < D ∧ D < L)
    (eq : 2*L*(b+z) = 3*m*B + 2*D)
    (he : a*a+b*b+m*m = 3*m*a*b) :
    m ≤ 8*L*L*L*L ∧ m ≤ 16*L*L*Z*Z := by
  let r := 2*D-2*L*z
  have div : m ∣ (2*L*a)*(2*L*a)+r*r := by
    refine ⟨4*L*L*(3*a*b-m) - 3*B*(2*L*b+r), ?_⟩
    have e : 2*L*b-r = 3*m*B := by unfold r; grind
    have := congrArg (fun t => t*(2*L*b+r)) e
    have := congrArg (fun t => 4*L*L*t) he
    grind
  have apos := Int.mul_pos (show 0 < 2*L by omega) (show 0 < a by omega)
  have rr : 0 ≤ r*r := by
    by_cases h : 0 ≤ r
    · exact Int.mul_nonneg h h
    · have := Int.mul_nonneg (show 0 ≤ -r by omega) (show 0 ≤ -r by omega)
      grind
  have := Int.mul_pos apos apos
  have low := Int.le_of_dvd (by omega) div
  refine ⟨?_, ?_⟩
  case refine_2 =>
    have lz := Int.mul_le_mul_of_nonneg_left (show 2 ≤ Z by omega) (show 0 ≤ L by omega)
    have p := Int.mul_le_mul_of_nonneg_left sz.1 (show 0 ≤ L by omega)
    have q := Int.mul_le_mul_of_nonneg_left sz.2 (show 0 ≤ L by omega)
    have t := Int.mul_le_mul_of_nonneg_left az (show 0 ≤ L by omega)
    have v := Int.mul_nonneg (show 0 ≤ 3*L*Z-r by unfold r; grind)
      (show 0 ≤ 3*L*Z+r by unfold r; grind)
    have w := Int.mul_le_mul (show 2*L*a ≤ 2*L*Z by grind)
      (show 2*L*a ≤ 2*L*Z by grind) (by omega) (by grind)
    have := Int.mul_pos (show 0 < L*Z by grind) (show 0 < L*Z by grind)
    grind
  have high : 2*L*a ≤ 2*L*L :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have s := Int.mul_le_mul high high (by omega) (by omega)
  have p := Int.mul_le_mul_of_nonneg_left (show z ≤ L-1 by omega) (show 0 ≤ L by omega)
  have q := Int.mul_le_mul_of_nonneg_left (show 1-L ≤ z by omega) (show 0 ≤ L by omega)
  have r1 : 0 ≤ 2*L*L-r := by unfold r; grind
  have r2 : 0 ≤ 2*L*L+r := by unfold r; grind
  have := Int.mul_nonneg r1 r2
  grind

private theorem box {a b d z : Int} (ha : 1 ≤ a) (hb : 0 ≤ b)
    {m : Int} (ab : 2*(a*b) ≤ m) (ad : 2*(a*d) ≤ m) (zz : -d ≤ z ∧ z ≤ d) :
    -m ≤ a*(b+z) ∧ a*(b+z) ≤ m := by
  have := Int.mul_nonneg (show 0 ≤ a by omega) hb
  have := Int.mul_le_mul_of_nonneg_left zz.1 (show 0 ≤ a by omega)
  have := Int.mul_le_mul_of_nonneg_left zz.2 (show 0 ≤ a by omega)
  grind

private theorem narrow {m L c d Z : Int} (hl : 1 ≤ L) (hc : 2 ≤ c)
    (hz : Z < L) (id : Z = c ∨ Z = d) (top : m ≤ 3*c*d)
    (cap : m ≤ 16*L*L*Z*Z) : m ≤ 16*L*L*c*c := by
  rcases id with rfl|rfl
  · exact cap
  have cl := Int.mul_le_mul hl hc (by omega) (by omega)
  have p := Int.mul_pos (show 0 < L by omega) (show 0 < c by omega)
  have := Int.mul_le_mul_of_nonneg_left cl (Int.le_of_lt p)
  have := Int.mul_lt_mul_of_pos_left hz (show 0 < c by omega)
  grind

private theorem combine {a b m L W Z z t c d : Int}
    (hc : 2 ≤ c) (top : m ≤ 3*c*d) (id : Z = c ∨ Z = d)
    (ha : 1 ≤ a) (hm : 4 ≤ m) (hl : 1 ≤ L)
    (he : a*a+b*b+m*m = 3*m*a*b)
    (hw : 2 ≤ W) (az : a ≤ Z) (prod : 2*(W*Z) ≤ m)
    (sz : -Z ≤ z ∧ z ≤ Z)
    (tr : -(2*W-1) ≤ t ∧ t ≤ 2*W-1) (gap : t ≤ -1 ∨ 2 ≤ t)
    (xs : -m ≤ 2*(b+z-t) ∧ b+z-t ≤ m)
    (units : UnitsAt m a (t-a)) (am : 2*a ≤ m) (hz' : z < -a ∨ a < z)
    (bs : -m ≤ a*(b+z) ∧ a*(b+z) ≤ m) (ts : -m ≤ a*(a+(t-a)) ∧ a*(a+(t-a)) ≤ m)
    (hf : z*z+(t-a)*(t-a)+m*m = 3*m*z*(t-a))
    (minus : 3*m-2 ∣ L*(b+z-t)) (plus : 3*m+2 ∣ L*(b+z+t)) :
    m ≤ 8*L*L*L*L ∧ ThreeSplit m L ∧ m ≤ 16*L*L*c*c := by
  obtain ⟨J,hj⟩ := minus
  obtain ⟨K,hk⟩ := plus
  have tj : -L < 2*J ∧ J < L := by
    have := Int.mul_le_mul_of_nonneg_left xs.1 (show 0 ≤ L by omega)
    have := Int.mul_le_mul_of_nonneg_left xs.2 (show 0 ≤ L by omega)
    have := Int.mul_le_mul_of_nonneg_left hm (show 0 ≤ L by omega)
    constructor
    · apply Int.lt_of_not_ge
      intro bad
      have := Int.mul_le_mul_of_nonneg_left bad (show 0 ≤ 3*m-2 by omega)
      grind
    · apply Int.lt_of_not_ge
      intro bad
      have := Int.mul_le_mul_of_nonneg_left bad (show 0 ≤ 3*m-2 by omega)
      grind
  have eq : (3*m+2)*(K-J) = 2*L*t - 4*J := by grind
  obtain ⟨hz,nz,sd⟩ := squeeze hl hm hw (by omega) prod tj tr gap eq
  have s : 2*L*(b+z) = 3*m*(K+J)+2*(K-J) := by grind
  have u : 2*L*(a+(t-a)) = 3*m*(K-J)+2*(K+J) := by grind
  have cap := normBound hl ha az hz (by omega) sz sd s he
  exact ⟨cap.1, split_norm units ha hl hm am hz' bs ts nz (by omega) he hf s u,
    narrow hl hc hz id top cap.2⟩

private theorem paired {a b c d m L : Int}
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ m)
    (ac : a < c) (cd : c ≤ d) (hd : d ≤ m)
    (he : a*a+b*b+m*m = 3*m*a*b) (hf : c*c+d*d+m*m = 3*m*c*d)
    (hl : 1 ≤ L)
    (minus : 3*m-2 ∣ L*((b-a)-(d-c)) ∨ 3*m-2 ∣ L*((b-a)+(d-c)))
    (plus : 3*m+2 ∣ L*((b+a)-(d+c)) ∨ 3*m+2 ∣ L*((b+a)+(d+c))) :
    m ≤ 8*L*L*L*L ∧ ThreeSplit m L ∧ m ≤ 16*L*L*c*c := by
  have ba := half (by omega) ha hab hb he
  have dc := half (by omega) (by omega) cd hd hf
  have bm := Int.mul_le_mul_of_nonneg_right ha (show 0 ≤ b by omega)
  have dm := Int.mul_le_mul_of_nonneg_right (show 2 ≤ c by omega) (show 0 ≤ d by omega)
  have bm' : 2*b ≤ m := by grind
  have dm' : 4*d ≤ m := by grind
  have hm : 4 ≤ m := by omega
  have dc' : 2*(d*c) ≤ m := by rwa [Int.mul_comm d c]
  have ad : 2*(a*d) ≤ m := by
    have := Int.mul_le_mul_of_nonneg_right (show a ≤ c by omega) (show 0 ≤ d by omega)
    omega
  have aa : 2*(a*a) ≤ m := by
    have := Int.mul_le_mul_of_nonneg_left hab (show 0 ≤ a by omega)
    omega
  have ok : ∀ w : Int, w = c ∨ w = -c ∨ w = d ∨ w = -d → UnitsAt m a w := by
    intro w hw p hp pm
    obtain ⟨pc,pd⟩ := units (by omega) cd hd hf hp pm
    refine ⟨(units ha hab hb he hp pm).1, ?_⟩
    rcases hw with rfl|rfl|rfl|rfl <;> simp [Int.dvd_neg, pc, pd]
  have top : m ≤ 3*c*d := by
    apply Int.le_of_not_gt
    intro bad
    have := Int.mul_lt_mul_of_pos_left bad (show 0 < m by omega)
    have := Int.mul_pos (show 0 < c by omega) (show 0 < c by omega)
    have := Int.mul_pos (show 0 < d by omega) (show 0 < d by omega)
    grind
  rcases minus with x|x <;> rcases plus with y|y
  · exact combine (z := -d) (t := a-c) (by omega) top (by omega) ha hm hl he (by omega) (by omega) dc
      (by omega) (by omega) (by omega) (by omega)
      (ok _ (by omega)) (by omega) (by omega) (box ha (by omega) ba ad (by omega))
      (box ha (by omega) aa ad (by omega)) (by clear he; grind)
      (by rwa [show b+ -d-(a-c) = b-a-(d-c) by omega])
      (by rwa [show b+ -d+(a-c) = b+a-(d+c) by omega])
  · exact combine (z := c) (t := a+d) (by omega) top (by omega) ha hm hl he (by omega) (by omega) dc'
      (by omega) (by omega) (by omega) (by omega)
      (ok _ (by omega)) (by omega) (by omega) (box ha (by omega) ba ad (by omega))
      (box ha (by omega) aa ad (by omega)) (by clear he; grind)
      (by rwa [show b+c-(a+d) = b-a-(d-c) by omega])
      (by rwa [show b+c+(a+d) = b+a+(d+c) by omega])
  · exact combine (z := -c) (t := a-d) (by omega) top (by omega) ha hm hl he (by omega) (by omega) dc'
      (by omega) (by omega) (by omega) (by omega)
      (ok _ (by omega)) (by omega) (by omega) (box ha (by omega) ba ad (by omega))
      (box ha (by omega) aa ad (by omega)) (by clear he; grind)
      (by rwa [show b+ -c-(a-d) = b-a+(d-c) by omega])
      (by rwa [show b+ -c+(a-d) = b+a-(d+c) by omega])
  · exact combine (z := d) (t := a+c) (by omega) top (by omega) ha hm hl he (by omega) (by omega) dc
      (by omega) (by omega) (by omega) (by omega)
      (ok _ (by omega)) (by omega) (by omega) (box ha (by omega) ba ad (by omega))
      (box ha (by omega) aa ad (by omega)) (by clear he; grind)
      (by rwa [show b+d-(a+c) = b-a+(d-c) by omega])
      (by rwa [show b+d+(a+c) = b+a+(d+c) by omega])

private theorem clear {p n f L : Nat} (mult : f ∣ L) {m x y q u v : Int}
    (hp : Prime p) (hp2 : 2 < p) (hn : 0 < n)
    (hd : q = ↑(p^n)*↑f) (hq : q = 3*m-2 ∨ q = 3*m+2)
    (hx : x*x+m*m=q*u) (hy : y*y+m*m=q*v) :
    q ∣ ↑L*(x-y) ∨ q ∣ ↑L*(x+y) := by
  obtain ⟨g,rfl⟩ := mult
  have aux : ∀ z : Int, (↑(p^n) : Int) ∣ z → q ∣ ↑(f*g)*z := by
    rintro z ⟨k,rfl⟩
    exact ⟨↑g*k, by rw [hd, Int.natCast_mul]; grind⟩
  exact (signChoice hp hp2 hn (show (↑(p^n) : Int) ∣ q from ⟨↑f, hd⟩) hq hx hy).imp
    (aux _) (aux _)

theorem collision_ordered {a b c d m p r n k f g : Nat}
    (hp : Prime p) (hp2 : 2 < p) (hn : 0 < n)
    (hr : Prime r) (hr2 : 2 < r) (hk : 0 < k)
    (hm : 3*m-2 = p^n*f) (ht : 3*m+2 = r^k*g)
    (h : Triple a b m) (j : Triple c d m) (ac : a < c) :
    m ≤ 8*(Nat.lcm f g)*(Nat.lcm f g)*(Nat.lcm f g)*(Nat.lcm f g) ∧
      ThreeSplit m (Nat.lcm f g) ∧ m ≤ 16*(Nat.lcm f g)^2*c^2 := by
  obtain ⟨ha,hab,hb,he⟩ := h
  obtain ⟨_,cd,hd,hj⟩ := j
  have pf : 0 < f := by by_cases e : f = 0 <;> first | omega | simp [e] at hm; omega
  have pg : 0 < g := by by_cases e : g = 0 <;> first | omega | simp [e] at ht
  have hl : (1 : Int) ≤ ↑(Nat.lcm f g) := Int.ofNat_le.mpr (Nat.lcm_pos pf pg)
  have e := congrArg Int.ofNat he
  have e' := congrArg Int.ofNat hj
  have em := congrArg Int.ofNat hm
  have ep := congrArg Int.ofNat ht
  simp only [Int.ofNat_eq_natCast, Int.ofNat_sub (show 2 ≤ 3*m by omega),
    Int.natCast_add, Int.natCast_mul] at e e' em ep
  have s := clear (Nat.dvd_lcm_left f g) hp hp2 hn em (Or.inl rfl)
    (x := (b:Int)-a) (y := (d:Int)-c) (u := (a:Int)*b) (v := (c:Int)*d)
    (by grind) (by grind)
  have t := clear (Nat.dvd_lcm_right f g) hr hr2 hk ep (Or.inr rfl)
    (x := (b:Int)+a) (y := (d:Int)+c) (u := (a:Int)*b) (v := (c:Int)*d)
    (by grind) (by grind)
  have bound := paired (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) e e' hl s t
  refine ⟨Int.ofNat_le.mp ?_, bound.2.1, Int.ofNat_le.mp ?_⟩
  · simp only [Int.natCast_mul]; exact bound.1
  · rw [show 16*(Nat.lcm f g)^2*c^2 = 16*(Nat.lcm f g)*(Nat.lcm f g)*c*c by grind]
    simp only [Int.natCast_mul]; exact bound.2.2

/-- Every distinct pair forces a lower bound on the least common multiple of the cofactors. -/
theorem collision_bound {a b c d m p r n k f g : Nat}
    (hp : Prime p) (hp2 : 2 < p) (hn : 0 < n)
    (hr : Prime r) (hr2 : 2 < r) (hk : 0 < k)
    (hm : 3*m-2 = p^n*f) (ht : 3*m+2 = r^k*g)
    (h : Triple a b m) (j : Triple c d m) (ne : ¬(a = c ∧ b = d)) :
    m ≤ 8*(Nat.lcm f g)^4 := by
  have aux : m ≤ 8*(Nat.lcm f g)*(Nat.lcm f g)*(Nat.lcm f g)*(Nat.lcm f g) := by
    rcases Nat.lt_trichotomy a c with lt|eq|gt
    · exact (collision_ordered hp hp2 hn hr hr2 hk hm ht h j lt).1
    · subst c; exact False.elim (ne ⟨rfl, sameLeft h j⟩)
    · exact (collision_ordered hp hp2 hn hr hr2 hk hm ht j h gt).1
  grind

theorem unique_coupled {a b c d m p r n k f g : Nat}
    (hp : Prime p) (hp2 : 2 < p) (hn : 0 < n)
    (hr : Prime r) (hr2 : 2 < r) (hk : 0 < k)
    (hm : 3*m-2 = p^n*f) (ht : 3*m+2 = r^k*g)
    (small : 8*(Nat.lcm f g)^4 < m) (h : Triple a b m) (j : Triple c d m) :
    a = c ∧ b = d := by
  apply Classical.byContradiction
  intro ne
  exact Nat.not_lt_of_ge (collision_bound hp hp2 hn hr hr2 hk hm ht h j ne) small


/-- Distinct triples require a bounded factorization of their common maximum,
and every odd prime power dividing the maximum satisfies the cubic bound. -/
theorem collision_three {a b c d m p r n k f g : Nat}
    (hp : Prime p) (hp2 : 2 < p) (hn : 0 < n)
    (hr : Prime r) (hr2 : 2 < r) (hk : 0 < k)
    (hm : 3*m-2 = p^n*f) (ht : 3*m+2 = r^k*g)
    (h : Triple a b m) (j : Triple c d m) (ne : ¬(a = c ∧ b = d)) :
    (∃ u v : Nat, u*v = m ∧ u ≤ 2*(Nat.lcm f g)^2 ∧ v ≤ 5*(Nat.lcm f g)^3) ∧
    (∀ s e : Nat, Prime s → 2 < s → 0 < e → s^e ∣ m → s^e ≤ 5*(Nat.lcm f g)^3) := by
  have data : ThreeSplit m (Nat.lcm f g) := by
    rcases Nat.lt_trichotomy a c with lt|eq|gt
    · exact (collision_ordered hp hp2 hn hr hr2 hk hm ht h j lt).2.1
    · subst c; exact False.elim (ne ⟨rfl, sameLeft h j⟩)
    · exact (collision_ordered hp hp2 hn hr hr2 hk hm ht j h gt).2.1
  have cube : 5*(Nat.lcm f g)^3 = 5*(Nat.lcm f g)*(Nat.lcm f g)*(Nat.lcm f g) := by grind
  rw [cube, show 2*(Nat.lcm f g)^2 = 2*(Nat.lcm f g)*(Nat.lcm f g) by grind]
  constructor
  · obtain ⟨u,v,eq,bu,bv⟩ := data.1
    refine ⟨u,v,eq,Int.ofNat_le.mp ?_,Int.ofNat_le.mp ?_⟩
    · simp only [Int.natCast_mul]; exact bu
    · simp only [Int.natCast_mul]; exact bv
  · intro s e hs hs2 he sm
    have sdm : s ∣ m := Nat.dvd_trans
      (by simpa using Nat.pow_dvd_pow s (show 1 ≤ e from he)) sm
    have cop : ¬s ∣ Nat.lcm f g := by
      intro sl
      have s3 := Nat.dvd_trans sdm (Nat.dvd_mul_left m 3)
      have ha := h.1
      have hab := h.2.1
      have hb := h.2.2.1
      have s2 : s ∣ 2 := by
        rcases splitPrime hs (Nat.dvd_trans sl
          (Nat.lcm_dvd (Nat.dvd_mul_right f g) (Nat.dvd_mul_left g f))) with sf|sg
        · have sq : s ∣ 3*m-2 := Nat.dvd_trans sf ⟨p^n, by rw [hm, Nat.mul_comm]⟩
          exact (Nat.dvd_add_right sq).mp (by rwa [show 3*m-2+2 = 3*m by omega])
        · exact (Nat.dvd_add_right s3).mp (Nat.dvd_trans sg ⟨r^k, by rw [ht, Nat.mul_comm]⟩)
      have := Nat.le_of_dvd (by decide) s2
      omega
    have bound := data.2 hs hs2 he (Int.ofNat_dvd.mpr sm) (fun e => cop (Int.ofNat_dvd.mp e))
    apply Int.ofNat_le.mp
    simp only [Int.natCast_mul]; exact bound

theorem unique_three {a b c d m p r n k f g s e : Nat}
    (hp : Prime p) (hp2 : 2 < p) (hn : 0 < n)
    (hr : Prime r) (hr2 : 2 < r) (hk : 0 < k)
    (hm : 3*m-2 = p^n*f) (ht : 3*m+2 = r^k*g)
    (hs : Prime s) (hs2 : 2 < s) (he : 0 < e) (sm : s^e ∣ m)
    (large : 5*(Nat.lcm f g)^3 < s^e)
    (h : Triple a b m) (j : Triple c d m) : a = c ∧ b = d := by
  apply Classical.byContradiction
  intro ne
  exact Nat.not_lt_of_ge ((collision_three hp hp2 hn hr hr2 hk hm ht h j ne).2 s e hs hs2 he sm) large

end Markov
