import First

namespace Markov

/-- Exact obstruction for a divisor Q of m² with complementary factor H. -/
def Obstruction (m H : Int) : Prop :=
  ∃ x y : Int, 0 < x ∧ 0 < y ∧ x*x+y*y+3*m*x*y = H*H

private theorem normIdentity {a b z w m : Int}
    (e : a*a+b*b+m*m = 3*m*a*b) (f : z*z+w*w+m*m = 3*m*z*w) :
    let U := b*z-a*w
    let V := 3*m*a*w-b*w-a*z
    U*U+V*V+3*m*U*V = m*m*(m*m) := by
  dsimp
  calc
    _ = (a*a+b*b-3*m*a*b)*(z*z+w*w-3*m*z*w) := by clear e f; grind
    _ = (- (m*m)) * (- (m*m)) := by
      rw [show a*a+b*b-3*m*a*b = -(m*m) by omega,
          show z*z+w*w-3*m*z*w = -(m*m) by omega]
    _ = _ := by grind

private theorem normalize {U V Q H m : Int}
    (q : 0 < Q) (split : m*m = Q*H)
    (hu : 0 < U) (hv : 0 < V) (du : Q ∣ U) (dv : Q ∣ V)
    (e : U*U+V*V+3*m*U*V = m*m*(m*m)) : Obstruction m H := by
  obtain ⟨x,rfl⟩ := du
  obtain ⟨y,rfl⟩ := dv
  refine ⟨x,y,Int.pos_of_mul_pos_right hu q,Int.pos_of_mul_pos_right hv q,?_⟩
  apply Int.eq_of_mul_eq_mul_left (show Q*Q ≠ 0 by have := Int.mul_pos q q; omega)
  rw [split] at e
  grind

private theorem oneSide {a b z w m Q H i j : Int}
    (e : a*a+b*b+m*m = 3*m*a*b) (f : z*z+w*w+m*m = 3*m*z*w)
    (inv : i*a+j*(m*m) = 1)
    (hm : 0 < m) (ha : 1 ≤ a) (bm : b ≤ m) (hw : 1 ≤ w) (zm : z ≤ m)
    (pos : 0 < b*z-a*w) (q : 0 < Q) (split : m*m = Q*H)
    (du : Q ∣ b*z-a*w) : Obstruction m H := by
  have dv : Q ∣ 3*m*a*w-b*w-a*z := by
    have inv' : i*a+(j*H)*Q = 1 := by rw [split] at inv; grind
    apply cancelUnit inv'
    rw [show a*(3*m*a*w-b*w-a*z) = (b-3*m*a)*(b*z-a*w)+m*m*z by
      have := congrArg (fun t => t*z) e
      clear f inv inv'; grind]
    exact Int.dvd_add (Int.dvd_mul_of_dvd_right du)
      (Int.dvd_mul_of_dvd_left (show Q ∣ m*m from ⟨H,split⟩))
  have pv : 0 < 3*m*a*w-b*w-a*z := by
    have := Int.mul_le_mul_of_nonneg_right bm (show 0 ≤ w by omega)
    have := Int.mul_le_mul_of_nonneg_left zm (show 0 ≤ a by omega)
    have := Int.mul_le_mul_of_nonneg_left ha (show 0 ≤ m*w by
      exact Int.mul_nonneg (by omega) (by omega))
    have := Int.mul_le_mul_of_nonneg_left hw (show 0 ≤ m*a by
      exact Int.mul_nonneg (by omega) (by omega))
    have := Int.mul_pos (show 0 < m by omega) (show 0 < a by omega)
    clear e f inv; grind
  exact normalize q split pos pv du dv (normIdentity e f)

theorem crossed_norm {a b c d m : Nat} {Q H : Int}
    (h : Triple a b m) (g : Triple c d m) (ac : a < c)
    (q : 0 < Q) (split : (m:Int)*m = Q*H)
    (orient : Q ∣ (b:Int)*c-(a:Int)*d ∨ Q ∣ (b:Int)*d-(a:Int)*c) :
    Obstruction m H := by
  obtain ⟨i,j,inv⟩ := inverse h
  obtain ⟨ha,ab,bm,he⟩ := h
  obtain ⟨hc,cd,dm,hf⟩ := g
  have x := congrArg Int.ofNat he
  have y := congrArg Int.ofNat hf
  simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul] at x y
  have db := reverseOrder (by omega) (by omega) (by omega) (by omega) (by omega) x y
  have := Int.mul_lt_mul_of_pos_left (show (a:Int) < c by omega) (show (0:Int) < d by omega)
  have := Int.mul_lt_mul_of_pos_right db (show (0:Int) < c by omega)
  have := Int.mul_le_mul_of_nonneg_left (show (c:Int) ≤ d by omega) (show (0:Int) ≤ b by omega)
  have := Int.mul_le_mul_of_nonneg_left (show (c:Int) ≤ d by omega) (show (0:Int) ≤ a by omega)
  rcases orient with o|o
  · exact oneSide x y inv (by omega) (by omega) (by omega) (by omega) (by omega)
      (by grind) q split o
  · have y' : (d:Int)*d+(c:Int)*c+(m:Int)*m = 3*(m:Int)*d*c := by grind
    exact oneSide x y' inv (by omega) (by omega) (by omega) (by omega) (by omega)
      (by grind) q split o

private theorem obstruction_ordered {a b c d m p n h : Nat}
    (left : Triple a b m) (right : Triple c d m) (ac : a < c)
    (hp : Prime p) (hp2 : 2 < p) (hn : 0 < n) (mh : m = p^n*h) :
    Obstruction m ((h:Int)*h) := by
  have pm : p^n ∣ m := ⟨h,mh⟩
  have pd : (p:Int) ∣ (m:Int) := Int.ofNat_dvd.mpr
    (Nat.dvd_trans (by simpa using Nat.pow_dvd_pow p (show 1 ≤ n from hn)) pm)
  have pp : (0:Int) < ↑(p^(n+n)) := Int.ofNat_lt.mpr (Nat.pow_pos (by omega))
  apply crossed_norm left right ac pp
  · rw [mh,Nat.pow_add,Int.natCast_mul,Int.natCast_mul]
    grind
  obtain ⟨ha,ab,bm,he⟩ := left
  obtain ⟨hc,cd,dm,hf⟩ := right
  have x := congrArg Int.ofNat he
  have y := congrArg Int.ofNat hf
  simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul] at x y
  exact crossed x y hp hp2 hn (Int.ofNat_dvd.mpr pm)
    (units (by omega) (by omega) (by omega) x hp pd).1
    (units (by omega) (by omega) (by omega) y hp pd).1

theorem collision_norm {a b c d m p n h : Nat}
    (left : Triple a b m) (right : Triple c d m) (ne : ¬(a=c ∧ b=d))
    (hp : Prime p) (hp2 : 2 < p) (hn : 0 < n) (mh : m = p^n*h) :
    Obstruction m ((h:Int)*h) := by
  rcases Nat.lt_trichotomy a c with lt|eq|gt
  · exact obstruction_ordered left right lt hp hp2 hn mh
  · subst c; exact False.elim (ne ⟨rfl,sameLeft left right⟩)
  · exact obstruction_ordered right left gt hp hp2 hn mh

private theorem square_three (x : Int) : 3 ∣ x ∨ 3 ∣ x*x-1 := by
  have e := Int.emod_add_mul_ediv x 3
  by_cases h : x%3 = 0
  · exact Or.inl (Int.dvd_iff_emod_eq_zero.mpr h)
  right
  by_cases h1 : x%3 = 1
  · have eq : x-1 = 3*(x/3) := by omega
    rw [show x*x-1 = (x-1)*(x+1) by grind,eq]
    exact Int.dvd_mul_of_dvd_left (Int.dvd_mul_right _ _)
  · have eq : x+1 = 3*(x/3+1) := by omega
    rw [show x*x-1 = (x+1)*(x-1) by grind,eq]
    exact Int.dvd_mul_of_dvd_left (Int.dvd_mul_right _ _)

private theorem step_three {x y m H : Int} (e : x*x+y*y+3*m*x*y=H*H) :
    3 ∣ x*y := by
  rcases square_three x with hx|⟨i,hi⟩
  · exact Int.dvd_mul_of_dvd_left hx
  rcases square_three y with hy|⟨j,hj⟩
  · exact Int.dvd_mul_of_dvd_right hy
  have eq : x*x+y*y+3*(m*x*y)=H*H := by grind
  rcases square_three H with h|⟨k,hk⟩
  · obtain ⟨k,hk⟩ := (show (3:Int) ∣ H*H from Int.dvd_mul_of_dvd_left h)
    omega
  · omega

theorem norm_window {m H : Int} (o : Obstruction m H) :
    ∃ k : Int, 1 ≤ k ∧ 3 ∣ k ∧ (3*m+2)*k ≤ H*H ∧ H*H ≤ 3*m*k+k*k+1 := by
  obtain ⟨x,y,hx,hy,e⟩ := o
  have := Int.mul_pos hx hy
  have diff : 0 ≤ (x-y)*(x-y) := by
    by_cases h : x ≤ y
    · have := Int.mul_nonneg (show 0 ≤ y-x by omega) (show 0 ≤ y-x by omega)
      grind
    exact Int.mul_nonneg (by omega) (by omega)
  have := Int.mul_pos hx hx
  have := Int.mul_pos hy hy
  have := Int.mul_nonneg (show 0 ≤ x*x-1 by omega) (show 0 ≤ y*y-1 by omega)
  exact ⟨x*y, by omega, step_three e, by grind, by grind⟩

def Gap3 (m H k : Int) : Prop :=
  0 ≤ k ∧ 3 ∣ k ∧ 3*m*k+k*k+1 < H*H ∧ H*H < (3*m+2)*(k+3)

theorem gap3_excludes {m H k : Int} (hm : 0 < m) (gap : Gap3 m H k) :
    ¬Obstruction m H := by
  intro o
  obtain ⟨n,hn,dn,lo,hi⟩ := norm_window o
  obtain ⟨hk,dk,a,b⟩ := gap
  by_cases le : n ≤ k
  · have := Int.mul_le_mul le le (by omega) (by omega)
    have := Int.mul_le_mul_of_nonneg_left le (show 0 ≤ 3*m by omega)
    omega
  · have := Int.mul_le_mul_of_nonneg_left (show k+3 ≤ n by omega) (show 0 ≤ 3*m+2 by omega)
    omega

theorem unique_gap3 {m p n h : Nat} {k : Int}
    (hp : Prime p) (hp2 : 2 < p) (hn : 0 < n) (mh : m = p^n*h)
    (gap : Gap3 m ((h:Int)*h) k)
    {a b c d : Nat} (left : Triple a b m) (right : Triple c d m) : a=c ∧ b=d := by
  apply Classical.byContradiction
  intro ne
  have := left.1
  have := left.2.1
  have := left.2.2.1
  exact gap3_excludes (by omega) gap (collision_norm left right ne hp hp2 hn mh)

private theorem slope_ordered {a b c d m : Nat} {t u Q H : Int}
    (rt : Root m t) (st : Short a b m t) (ru : Root m u) (su : Short c d m u)
    (ac : a < c) (hq : 0 < Q) (split : (m:Int)*m = Q*H)
    (near : Q ∣ t-u ∨ Q ∣ t+u-3*m) : Obstruction m H := by
  have qm : Q ∣ (m:Int)*m := ⟨H,split⟩
  have l := Int.dvd_trans qm st.2.2.2
  have r := Int.dvd_trans qm su.2.2.2
  apply crossed_norm (of_root rt st) (of_root ru su) ac hq split
  rcases near with same|opp
  · left
    rw [show (b:Int)*c-(a:Int)*d = (t-u)*(a*c)-(t*a-b)*c+(u*c-d)*a by grind]
    exact Int.dvd_add (Int.dvd_sub (Int.dvd_mul_of_dvd_left same)
      (Int.dvd_mul_of_dvd_left l)) (Int.dvd_mul_of_dvd_left r)
  · right
    have prod : Q ∣ t*u-1 := by
      rw [show t*u-1 = (t+u-3*m)*t-(t*t-3*m*t+1) by grind]
      exact Int.dvd_sub (Int.dvd_mul_of_dvd_left opp) (Int.dvd_trans qm rt)
    rw [show (b:Int)*d-(a:Int)*c = (t*u-1)*(a*c)-(t*a-b)*d-(u*c-d)*(t*a) by grind]
    exact Int.dvd_sub (Int.dvd_sub (Int.dvd_mul_of_dvd_left prod)
      (Int.dvd_mul_of_dvd_left l)) (Int.dvd_mul_of_dvd_left r)

theorem pass_norm {m : Nat} {t u Q H : Int} (hm : 2 ≤ m)
    (pt : Pass m t) (pu : Pass m u) (ne : ¬(m:Int)*m ∣ t-u)
    (hq : 0 < Q) (split : (m:Int)*m = Q*H)
    (near : Q ∣ t-u ∨ Q ∣ t+u-3*m) : Obstruction m H := by
  obtain ⟨rt,a,b,st⟩ := (active_iff hm t).mp ((pass_iff hm t).mp pt)
  obtain ⟨ru,c,d,su⟩ := (active_iff hm u).mp ((pass_iff hm u).mp pu)
  rcases Nat.lt_trichotomy a c with lt|eq|gt
  · exact slope_ordered rt st ru su lt hq split near
  · subst c
    exact False.elim (ne ((same_slope_iff rt st ru su).mpr
      ⟨rfl,sameLeft (of_root rt st) (of_root ru su)⟩))
  · apply slope_ordered ru su rt st gt hq split
    rw [show u-t = -(t-u) by omega,Int.dvd_neg,Int.add_comm u t]
    exact near

theorem pass_gap {m : Nat} {t u Q H k : Int} (hm : 2 ≤ m)
    (pt : Pass m t) (pu : Pass m u)
    (hq : 0 < Q) (split : (m:Int)*m = Q*H)
    (near : Q ∣ t-u ∨ Q ∣ t+u-3*m) (gap : Gap3 m H k) :
    (m:Int)*m ∣ t-u := by
  apply Classical.byContradiction
  intro ne
  exact gap3_excludes (by omega) gap (pass_norm hm pt pu ne hq split near)

/-- Each positive solution forces a lower bound on its product xy because
the cofactor divides the sum of its two squares. -/
theorem cofactor_power {m h : Int} (hm : 0 < m) (hh : 0 < h) (hd : h ∣ m)
    (o : Obstruction m (h*h)) : 9*m*m*(h-1) < (h*h*h*h)*(h*h*h*h) := by
  obtain ⟨x,y,hx,hy,eq⟩ := o
  have dv : h ∣ x*x+y*y := by
    rw [show x*x+y*y = (h*h)*(h*h)-3*m*x*y by omega]
    exact Int.dvd_sub (Int.dvd_mul_of_dvd_left (Int.dvd_mul_right _ _))
      (Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_left (Int.dvd_trans hd (Int.dvd_mul_left 3 m))))
  have xx := Int.mul_pos hx hx
  have yy := Int.mul_pos hy hy
  have xy := Int.mul_pos hx hy
  have := Int.le_of_dvd (by omega) dv
  have := Int.mul_nonneg (show 0 ≤ x*x-1 by omega) (show 0 ≤ y*y-1 by omega)
  have low : h-1 ≤ x*y*(x*y) := by grind
  have mp := Int.mul_pos hm hm
  have bound := Int.mul_le_mul_of_nonneg_left low (show 0 ≤ 9*m*m by grind)
  have ht : 3*m*x*y < (h*h)*(h*h) := by omega
  have pos : 0 < 3*m*x*y := by
    have := Int.mul_pos hm xy
    grind
  have := Int.mul_lt_mul_of_pos_left ht pos
  have := Int.mul_lt_mul_of_pos_right ht (show 0 < h*h*(h*h) by omega)
  grind

theorem unique_power {m p n h : Nat}
    (hp : Prime p) (hp2 : 2 < p) (hn : 0 < n) (mh : m = p^n*h)
    (large : h^8 ≤ 9*m*m*(h-1))
    {a b c d : Nat} (left : Triple a b m) (right : Triple c d m) : a=c ∧ b=d := by
  apply Classical.byContradiction
  intro ne
  have ha := left.1
  have ab := left.2.1
  have bm := left.2.2.1
  have hh : 0 < h := by
    by_cases hz : h = 0
    · subst h; simp at mh; omega
    omega
  have lim := cofactor_power (show (0:Int) < m by omega) (show (0:Int) < h by omega)
    (Int.ofNat_dvd.mpr (show h ∣ m from ⟨p^n,by rw [mh,Nat.mul_comm]⟩))
    (collision_norm left right ne hp hp2 hn mh)
  have up := Int.ofNat_le.mpr large
  simp only [Int.natCast_mul, Int.natCast_pow, Int.ofNat_sub (show 1 ≤ h by omega)] at up
  grind


/-- The two factors come from the same roots. Their common divisor divides four. -/
theorem paired_norms {m : Nat} {t u : Int} (hm : 2 ≤ m)
    (pt : Pass m t) (pu : Pass m u) (ne : ¬(m:Int)*m ∣ t-u) :
    ∃ A B : Nat, A*B=m*m ∧ 0 < A ∧ 0 < B ∧ Nat.gcd A B ∣ 4 ∧
      (A:Int) ∣ t-u ∧ (B:Int) ∣ t+u-3*m ∧ Obstruction m A ∧ Obstruction m B := by
  have prod : (m:Int)*m ∣ (t-u)*(t+u-3*m) := by
    rw [show (t-u)*(t+u-3*m) = (t*t-3*m*t+1)-(u*u-3*m*u+1) by grind]
    exact Int.dvd_sub pt.1 pu.1
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_mul,Int.natAbs_mul] at prod
  obtain ⟨A,B,ad,bd,ab⟩ := Nat.dvd_mul.mp prod
  change A*B = m*m at ab
  have ap : 0 < A := by
    by_cases e : A=0
    · subst A; have := Nat.mul_pos (show 0 < m by omega) (show 0 < m by omega); rw [Nat.zero_mul] at ab; omega
    omega
  have bp : 0 < B := by
    by_cases e : B=0
    · subst B; have := Nat.mul_pos (show 0 < m by omega) (show 0 < m by omega); rw [Nat.mul_zero] at ab; omega
    omega
  have da : (A:Int) ∣ t-u := by rw [← Int.natAbs_dvd_natAbs]; exact ad
  have db : (B:Int) ∣ t+u-3*m := by rw [← Int.natAbs_dvd_natAbs]; exact bd
  have split : (m:Int)*m = (A:Int)*B := by rw [← Int.natCast_mul,← ab,Int.natCast_mul]
  refine ⟨A,B,ab,ap,bp,?_,da,db,
    pass_norm hm pt pu ne (by omega) (by rwa [Int.mul_comm (B:Int)]) (.inr db),
    pass_norm hm pt pu ne (by omega) split (.inl da)⟩
  let G := (↑(Nat.gcd A B) : Int)
  have ga : G ∣ (A:Int) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_left A B)
  have gb : G ∣ (B:Int) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right A B)
  have g : G ∣ 2*t-3*m := by
    rw [show 2*t-3*m = (t-u)+(t+u-3*m) by omega]
    exact Int.dvd_add (Int.dvd_trans ga da) (Int.dvd_trans gb db)
  have gm : G ∣ (m:Int)*m := by rw [split]; exact Int.dvd_mul_of_dvd_left ga
  apply Int.ofNat_dvd.mp
  change G ∣ (4:Int)
  rw [show (4:Int) = 4*(t*t-3*m*t+1)+9*((m:Int)*m)-(2*t-3*m)*(2*t-3*m) by grind]
  exact Int.dvd_sub (Int.dvd_add (Int.dvd_mul_of_dvd_right (Int.dvd_trans gm pt.1))
    (Int.dvd_mul_of_dvd_right gm)) (Int.dvd_mul_of_dvd_left g)

/-- Both residual squares must occur at the same positive multiple of three. -/
def Squares (m H : Int) : Prop :=
  ∃ k i j : Int, 0 < k ∧ 3 ∣ k ∧ H*H-(3*m+2)*k = i*i ∧ H*H-(3*m-2)*k = j*j

theorem squares_iff {m H : Int} : Squares m H ↔ Obstruction m H := by
  constructor
  · rintro ⟨k,i,j,hk,_,e,f⟩
    have diff : j*j-i*i = 4*k := by grind
    have sq : ∀ x : Int, 0 ≤ x*x := by
      intro x
      by_cases h : 0 ≤ x
      · exact Int.mul_nonneg h h
      have := Int.mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ -x by omega)
      grind
    have par : (j+i)%2 = 0 := by
      by_cases even : (j+i)%2 = 0
      · exact even
      obtain ⟨a,ha⟩ : ∃ a : Int, j+i=2*a+1 := ⟨(j+i)/2, by omega⟩
      obtain ⟨b,hb⟩ : ∃ b : Int, j-i=2*b+1 := ⟨(j-i)/2, by omega⟩
      have odd : 4*k = 2*(2*a*b+a+b)+1 := by
        rw [← diff,show j*j-i*i=(j+i)*(j-i) by grind,ha,hb]
        grind
      omega
    let J := (j.natAbs : Int)
    have js : J*J = j*j := by
      unfold J
      rw [← Int.natCast_mul, ← Int.natAbs_mul,Int.natAbs_of_nonneg (sq j)]
    have jp : 0 ≤ J := by unfold J; omega
    have hi : -J < i ∧ i < J := by
      constructor
      · apply Int.lt_of_not_ge
        intro bad
        have := Int.mul_le_mul (show J ≤ -i by omega) (show J ≤ -i by omega) jp (by omega)
        grind
      · apply Int.lt_of_not_ge
        intro bad
        have := Int.mul_le_mul bad bad jp (by omega)
        omega
    obtain ⟨x,hx⟩ : ∃ x : Int, 2*x = J+i := ⟨(J+i)/2,by unfold J; omega⟩
    obtain ⟨y,hy⟩ : ∃ y : Int, 2*y = J-i := ⟨(J-i)/2,by unfold J; omega⟩
    have prod : x*y=k := by
      have mul : 4*(x*y) = (2*x)*(2*y) := by grind
      rw [hx,hy] at mul
      grind
    refine ⟨x,y,by omega,by omega,?_⟩
    have sub : x-y=i := by omega
    have := congrArg (fun z => z*z) sub
    rw [show 3*m*x*y = 3*m*(x*y) by grind,prod]
    grind
  · rintro ⟨x,y,hx,hy,e⟩
    exact ⟨x*y,x-y,x+y,Int.mul_pos hx hy,step_three e,by grind,by grind⟩

theorem exclude_pair {m : Nat} (hm : 2 ≤ m)
    (block : ∀ A B : Nat, A*B=m*m → 0 < A → 0 < B → Nat.gcd A B ∣ 4 →
      Squares m A → Squares m B → False)
    {t u : Int} (pt : Pass m t) (pu : Pass m u) : (m:Int)*m ∣ t-u := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨A,B,ab,ap,bp,g,_,_,x,y⟩ := paired_norms hm pt pu ne
  exact block A B ab ap bp g (squares_iff.mpr x) (squares_iff.mpr y)


/-- A common divisor with either signed difference must leave a large quotient. -/
theorem pass_spacing {m : Nat} {t u Q H : Int} (hm : 2 ≤ m)
    (pt : Pass m t) (pu : Pass m u) (ne : ¬(m:Int)*m ∣ t-u)
    (hq : 0 < Q) (split : (m:Int)*m = Q*H)
    (near : Q ∣ t-u ∨ Q ∣ t+u-3*m) : 9*(m:Int)+10 ≤ H*H := by
  obtain ⟨x,y,hx,hy,e⟩ := pass_norm hm pt pu ne hq split near
  have pos := Int.mul_pos hx hy
  have div := step_three e
  have lb : 3 ≤ x*y := by omega
  have x2 := Int.mul_pos hx hx
  have y2 := Int.mul_pos hy hy
  have sum : 10 ≤ x*x+y*y := by
    by_cases a : 3 ≤ x
    · have := Int.mul_le_mul a a (by omega) (by omega)
      omega
    by_cases b : 3 ≤ y
    · have := Int.mul_le_mul b b (by omega) (by omega)
      omega
    have := Int.mul_le_mul (show x ≤ 2 by omega) (show y ≤ 2 by omega) (by omega) (by omega)
    have three : x*y=3 := by omega
    have : x=1 ∨ x=2 := by omega
    rcases this with rfl|rfl <;> grind
  have := Int.mul_le_mul_of_nonneg_left lb (show (0:Int) ≤ m by omega)
  grind

end Markov
