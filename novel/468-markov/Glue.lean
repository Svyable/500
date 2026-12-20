import Gap

namespace Markov

def N (m u v : Int) := u*u+v*v+3*m*u*v

/-- Four entries of a candidate product matrix. No determinant or triple
equation is assumed. -/
structure Joint (m p q r s : Nat) : Prop where
  pos : 0 < p
  order : p ≤ q
  gap : q < r
  cap : r ≤ m*p
  unit : ∃ i j : Int, i*p+j*((m:Int)*m) = 1
  first : N m ((s:Int)-p) (3*(m:Int)*p-r-q) = (m:Int)*m*(m*m)
  second : N m ((r:Int)-q) (3*(m:Int)*q-p-s) = (m:Int)*m*(m*m)
  cross : (m:Int)*m ∣ ((r:Int)-q)*(3*(m:Int)*p-r-q)

theorem det_forced {m p q r s : Nat} (hm : 2 ≤ m) (h : Joint m p q r s) :
    p*s=q*r := by
  have e := h.first.trans h.second.symm
  unfold N at e
  have := Int.mul_le_mul (show (2:Int) ≤ m by omega) (show (2:Int) ≤ m by omega)
    (by omega) (by omega)
  apply Int.ofNat_inj.mp
  rw [Int.natCast_mul,Int.natCast_mul]
  apply Int.eq_of_mul_eq_mul_left (show 9*(m:Int)*m-4 ≠ 0 by grind)
  grind

private theorem factorMatrix {p q r s : Nat} (hp : 0 < p) (eq : p*s=q*r) :
    ∃ a b c d : Nat, 0 < a ∧ 0 < c ∧ p=a*c ∧ q=a*d ∧ r=b*c ∧ s=b*d := by
  obtain ⟨a,c,d,ha,co,pc,qd⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left q hp)
  rw [Nat.mul_comm c a] at pc
  rw [Nat.mul_comm d a] at qd
  have hc : 0 < c := by
    by_cases e : c=0
    · subst c; simp at pc; omega
    omega
  have det : c*s=d*r := by
    apply Nat.mul_left_cancel ha
    rw [← Nat.mul_assoc,← Nat.mul_assoc,← pc,← qd,eq]
  obtain ⟨b,rb⟩ := co.dvd_of_dvd_mul_left (show c ∣ d*r from ⟨s,det.symm⟩)
  refine ⟨a,b,c,d,ha,hc,pc,qd,by rw [rb,Nat.mul_comm],?_⟩
  apply Nat.mul_left_cancel hc
  rw [det,rb]
  grind

-- Cancel the common part of x and M. The remaining denominator divides
-- its own coprime numerator squared, so the denominator is one.
theorem integral {x y M k : Int} (pos : 0 < M)
    (prod : x*y = k*(M*M)) (cong : M ∣ x-y) : M ∣ x := by
  obtain ⟨w,hw⟩ := cong
  have eq : x*x = M*(M*k+x*w) := by
    have := congrArg (fun z => z*x) hw
    grind
  obtain ⟨g,a,b,hg,co,he,hf⟩ := Nat.exists_coprime'
    (Nat.gcd_pos_of_pos_left x.natAbs (show 0 < M.natAbs by omega))
  have gm : (g:Int) ∣ M := by
    rw [← Int.natAbs_dvd_natAbs,he]
    exact Nat.dvd_mul_left g a
  have gx : (g:Int) ∣ x := by
    rw [← Int.natAbs_dvd_natAbs,hf]
    exact Nat.dvd_mul_left g b
  have dd : M*g ∣ x*x := by
    rw [eq]
    exact Int.mul_dvd_mul_left M (Int.dvd_add (Int.dvd_mul_of_dvd_left gm) (Int.dvd_mul_of_dvd_left gx))
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_mul,Int.natAbs_mul,he,hf] at dd
  change a*g*g ∣ b*g*(b*g) at dd
  have sub : a ∣ b*b := by
    obtain ⟨l,el⟩ := dd
    exact ⟨l,Nat.mul_left_cancel (Nat.mul_pos hg hg) (show g*g*(b*b) = g*g*(a*l) by grind)⟩
  have one := (co.pow_right 2).eq_one_of_dvd (by simpa [Nat.pow_two] using sub)
  rw [← Int.natAbs_dvd_natAbs,he,hf,one,Nat.one_mul]
  exact Nat.dvd_mul_left g b

private theorem glue {p q r s m : Int} (hm : 2 ≤ m) (det : p*s=q*r)
    (norm : N m (s-p) (3*m*p-r-q) = m*m*(m*m))
    (cross : m*m ∣ (r-q)*(3*m*p-r-q)) :
    (m*m ∣ p*(s-p)+r*(3*m*p-r-q)) ∧ (m*m ∣ p*(s-p)+q*(3*m*p-r-q)) := by
  let U := s-p
  let V := 3*m*p-r-q
  let X := p*U+r*V
  let Y := p*U+q*V
  have e : X*Y = p*p*(m*m*(m*m)) := by
    rw [← norm]
    change (p*U+r*V)*(p*U+q*V) = p*p*(U*U+V*V+3*m*U*V)
    have := congrArg (fun t => t*(V*V)) det
    have aux : p*U = q*r-p*p := by unfold U; grind
    have := congrArg (fun t => t*V) aux
    unfold U V at *
    grind
  have d : m*m ∣ X-Y := by
    rw [show X-Y = (r-q)*(3*m*p-r-q) by unfold X Y V; grind]
    exact cross
  have dx := integral (Int.mul_pos (show 0 < m by omega) (by omega)) e d
  have dy := Int.dvd_sub dx d
  rw [show X-(X-Y)=Y by omega] at dy
  exact ⟨dx,dy⟩

private theorem forceNorm {m a b c d i j : Int} (hm : 2 ≤ m)
    (ha : 0 < a) (hc : 0 < c) (ab : a ≤ b) (cd : c ≤ d)
    (bm : b ≤ m*a) (dm : d ≤ m*c)
    (unit : i*(a*c)+j*(m*m)=1)
    (norm : N m (b*d-a*c) (3*m*(a*c)-b*c-a*d) = m*m*(m*m))
    (row : m*m ∣ a*c*(b*d-a*c)+b*c*(3*m*(a*c)-b*c-a*d))
    (col : m*m ∣ a*c*(b*d-a*c)+a*d*(3*m*(a*c)-b*c-a*d)) :
    a*a+b*b+m*m=3*m*a*b ∧ c*c+d*d+m*m=3*m*c*d := by
  let x := 3*m*a*b-a*a-b*b
  let y := 3*m*c*d-c*c-d*d
  have prod : x*y = m*m*(m*m) := by
    rw [← norm]
    unfold N x y
    clear norm unit
    grind
  have dx : m*m ∣ x := by
    have u : (i*a)*c+j*(m*m)=1 := by grind
    apply cancelUnit u
    apply cancelUnit u
    rw [show c*(c*x) = a*c*(b*d-a*c)+b*c*(3*m*(a*c)-b*c-a*d) by
      unfold x; clear norm prod unit; grind]
    exact row
  have dy : m*m ∣ y := by
    have u : (i*c)*a+j*(m*m)=1 := by grind
    apply cancelUnit u
    apply cancelUnit u
    rw [show a*(a*y) = a*c*(b*d-a*c)+a*d*(3*m*(a*c)-b*c-a*d) by
      unfold y; clear norm prod unit; grind]
    exact col
  have positive : ∀ l k : Int, 0 < l → l ≤ k → k ≤ m*l → 0 < 3*m*l*k-l*l-k*k := by
    intro l k hl lk km
    have := Int.mul_le_mul lk lk (by omega) (by omega)
    have := Int.mul_le_mul_of_nonneg_right km (show 0 ≤ k by omega)
    have := Int.mul_pos (Int.mul_pos (show 0 < m by omega) hl) (show 0 < k by omega)
    clear norm prod unit row col
    grind
  have xp : 0 < x := positive a b ha ab bm
  have yp : 0 < y := positive c d hc cd dm
  have xl := Int.le_of_dvd xp dx
  have yl := Int.le_of_dvd yp dy
  have mp := Int.mul_pos (show 0 < m by omega) (show 0 < m by omega)
  have xe : x=m*m := by
    have := Int.mul_le_mul_of_nonneg_left yl (Int.le_of_lt xp)
    apply Int.eq_of_mul_eq_mul_right (show m*m ≠ 0 by omega)
    have := Int.mul_le_mul_of_nonneg_right xl (Int.le_of_lt mp)
    omega
  have ye := Int.eq_of_mul_eq_mul_left (show m*m ≠ 0 by omega) (show m*m*y=m*m*(m*m) by rw [xe] at prod; exact prod)
  unfold x at xe
  unfold y at ye
  omega

private theorem tighten {a b m : Int} (hm : 2 ≤ m) (ha : 1 ≤ a) (ab : a ≤ b)
    (bound : b ≤ m*a) (eq : a*a+b*b+m*m=3*m*a*b) : b ≤ m := by
  have := Int.mul_le_mul_of_nonneg_right bound (show 0 ≤ b by omega)
  have := Int.mul_le_mul_of_nonneg_left ab (show 0 ≤ a by omega)
  have := Int.mul_le_mul_of_nonneg_right ha (show 0 ≤ b by omega)
  have := Int.mul_le_mul_of_nonneg_left (show b ≤ a*b by grind) (show 0 ≤ m by omega)
  have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ m by omega) (show 0 ≤ a*b by omega)
  apply Int.le_of_not_gt
  intro bad
  have := Int.mul_lt_mul_of_pos_left bad (show 0 < m by omega)
  grind

theorem recover {m p q r s : Nat} (hm : 2 ≤ m) (h : Joint m p q r s) :
    ∃ a b c d, Triple a b m ∧ Triple c d m ∧ ¬(a=c ∧ b=d) ∧
      p=a*c ∧ q=a*d ∧ r=b*c ∧ s=b*d := by
  have det := congrArg Int.ofNat (det_forced hm h)
  simp only [Int.ofNat_eq_natCast,Int.natCast_mul] at det
  obtain ⟨row,col⟩ := glue (by omega) det h.first h.cross
  obtain ⟨a,b,c,d,ha,hc,rfl,rfl,rfl,rfl⟩ := factorMatrix h.pos (det_forced hm h)
  obtain ⟨_,pq,qr,cap,⟨i,j,inv⟩,norm,_,_⟩ := h
  have cd := Nat.le_of_mul_le_mul_left pq ha
  have ab := Nat.le_of_mul_le_mul_right (Nat.le_trans pq (Nat.le_of_lt qr)) hc
  have bm' := Nat.le_of_mul_le_mul_right (show b*c ≤ m*a*c by rwa [Nat.mul_assoc]) hc
  have dm' := Nat.le_of_mul_le_mul_left (show a*d ≤ a*(m*c) by
    rw [← Nat.mul_assoc,Nat.mul_comm a m,Nat.mul_assoc]
    exact Nat.le_trans (Nat.le_of_lt qr) cap) ha
  have ib := Int.ofNat_le.mpr bm'
  have id := Int.ofNat_le.mpr dm'
  simp only [Int.natCast_mul] at ib id
  simp only [Int.natCast_mul] at inv norm row col
  have e := forceNorm (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) inv norm row col
  have bm := Int.ofNat_le.mp (tighten (by omega) (by omega) (by omega) ib e.1)
  have dm := Int.ofNat_le.mp (tighten (by omega) (by omega) (by omega) id e.2)
  refine ⟨a,b,c,d,⟨ha,ab,bm,?_⟩,⟨hc,cd,dm,?_⟩,?_,rfl,rfl,rfl,rfl⟩
  · apply Int.ofNat_inj.mp
    simp only [Int.natCast_add,Int.natCast_mul]
    exact e.1
  · apply Int.ofNat_inj.mp
    simp only [Int.natCast_add,Int.natCast_mul]
    exact e.2
  · rintro ⟨rfl,rfl⟩
    rw [Nat.mul_comm] at qr
    omega

private theorem encode {a b c d m : Nat} (left : Triple a b m) (right : Triple c d m)
    (gap : a*d < b*c) : Joint m (a*c) (a*d) (b*c) (b*d) := by
  obtain ⟨i,j,ia⟩ := inverse left
  obtain ⟨k,l,ic⟩ := inverse right
  obtain ⟨ha,ab,bm,he⟩ := left
  obtain ⟨hc,cd,dm,hf⟩ := right
  have x := congrArg Int.ofNat he
  have y := congrArg Int.ofNat hf
  simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul] at x y
  have cap := Nat.mul_le_mul_right c (Nat.le_trans bm (show m ≤ m*a by
    simpa using Nat.mul_le_mul_left m ha))
  rw [Nat.mul_assoc] at cap
  refine ⟨Nat.mul_pos ha hc,Nat.mul_le_mul_left _ cd,gap,cap,?_,?_,?_,?_⟩
  · refine ⟨i*k,j*(k*c)+l,?_⟩
    rw [Int.natCast_mul]
    have := congrArg (fun t => t*(k*c)) ia
    clear x y
    grind
  · simp only [Int.natCast_mul,N]
    clear ia ic
    calc
      _ = ((a:Int)*a+b*b-3*m*a*b)*((c:Int)*c+d*d-3*m*c*d) := by
        clear x y; grind
      _ = _ := by
        rw [show (a:Int)*a+b*b-3*m*a*b = -((m:Int)*m) by grind,
          show (c:Int)*c+d*d-3*m*c*d = -((m:Int)*m) by grind]
        grind
  · simp only [Int.natCast_mul,N]
    clear ia ic
    calc
      _ = ((a:Int)*a+b*b-3*m*a*b)*((c:Int)*c+d*d-3*m*c*d) := by
        clear x y; grind
      _ = _ := by
        rw [show (a:Int)*a+b*b-3*m*a*b = -((m:Int)*m) by grind,
          show (c:Int)*c+d*d-3*m*c*d = -((m:Int)*m) by grind]
        grind
  · simp only [Int.natCast_mul]
    refine ⟨(c:Int)*c-(a:Int)*a,?_⟩
    have := congrArg (fun z => z*((c:Int)*c)) x
    have := congrArg (fun z => z*((a:Int)*a)) y
    clear ia ic
    grind

private theorem ordered {a b c d m : Nat} (h : Triple a b m) (g : Triple c d m)
    (lt : a < c) : a*d < b*c := by
  obtain ⟨ha,_,bm,he⟩ := h
  obtain ⟨_,cd,dm,hf⟩ := g
  have x := congrArg Int.ofNat he
  have y := congrArg Int.ofNat hf
  simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_mul] at x y
  have db := reverseOrder (by omega) (by omega) (by omega) (by omega) (by omega) x y
  have l := Nat.mul_lt_mul_of_pos_right lt (show 0 < d by omega)
  have r := Nat.mul_lt_mul_of_pos_right (show d < b by omega) (show 0 < c by omega)
  rw [Nat.mul_comm c d] at l
  omega

theorem joint_iff {m : Nat} (hm : 2 ≤ m) :
    (∃ p q r s, Joint m p q r s) ↔
    (∃ a b c d, Triple a b m ∧ Triple c d m ∧ ¬(a=c ∧ b=d)) := by
  constructor
  · rintro ⟨p,q,r,s,h⟩
    obtain ⟨a,b,c,d,l,g,ne,_⟩ := recover hm h
    exact ⟨a,b,c,d,l,g,ne⟩
  · rintro ⟨a,b,c,d,l,g,ne⟩
    rcases Nat.lt_trichotomy a c with lt|eq|gt
    · exact ⟨_,_,_,_,encode l g (ordered l g lt)⟩
    · subst c; exact False.elim (ne ⟨rfl,sameLeft l g⟩)
    · exact ⟨_,_,_,_,encode g l (ordered g l gt)⟩


def delta (m : Int) := 9*m*m-4
def coord (m f g : Int) := (3*m*f+2*g)/delta m

/-- The inverse of the two linear equations. Only the four norm entries
and the maximum enter these tests. -/
def Aligned (m U V X W : Int) : Prop :=
  let p := coord m (V+X) (W+U)
  let q := coord m (W+U) (V+X)
  0 < p ∧ p ≤ q ∧ q+X ≤ m*p ∧
  3*m*p-2*q = V+X ∧ 3*m*q-2*p = W+U ∧
  ∃ i j : Int, i*p+j*(m*m) = 1

def Paired (m : Int) : Prop :=
  ∃ A B x y z w : Int, 0 < A ∧ 0 < B ∧ A*B = m*m ∧
    0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < w ∧
    N m x y = B*B ∧ N m z w = A*A ∧
    Aligned m (A*x) (A*y) (B*z) (B*w)

private theorem scaleN {m A B x y : Int} (ab : A*B=m*m) :
    N m (A*x) (A*y) = m*m*(m*m) ↔ N m x y = B*B ∨ A=0 := by
  have id : N m (A*x) (A*y) - m*m*(m*m) = (A*A)*(N m x y-B*B) := by
    rw [← ab]
    unfold N
    grind
  rw [← Int.sub_eq_zero, id,Int.mul_eq_zero,Int.mul_eq_zero,Int.sub_eq_zero]
  grind

theorem assembleExact {m : Nat} {A B x y z w : Int} (ha : 0 < A) (hb : 0 < B)
    (ab : A*B=(m:Int)*m) (hx : 0 < x) (hz : 0 < z)
    (f : N m x y=B*B) (g : N m z w=A*A)
    (align : Aligned m (A*x) (A*y) (B*z) (B*w)) :
    ∃ p q r s, Joint m p q r s ∧
      (s:Int)-p=A*x ∧ 3*(m:Int)*p-r-q=A*y ∧
      (r:Int)-q=B*z ∧ 3*(m:Int)*q-p-s=B*w := by
  let p := coord m (A*y+B*z) (B*w+A*x)
  let q := coord m (B*w+A*x) (A*y+B*z)
  obtain ⟨hp,pq,cap,eq,eq',unit⟩ := align
  change 0 < p at hp
  change p ≤ q at pq
  change q+B*z ≤ (m:Int)*p at cap
  change 3*(m:Int)*p-2*q=A*y+B*z at eq
  change 3*(m:Int)*q-2*p=B*w+A*x at eq'
  have := Int.mul_pos hb hz
  have := Int.mul_pos ha hx
  let r := q+B*z
  let s := p+A*x
  have rp : 0 ≤ r := by unfold r; omega
  have sp : 0 ≤ s := by unfold s; omega
  have u : s-p=A*x := by unfold s; omega
  have v : 3*(m:Int)*p-r-q=A*y := by unfold r; omega
  have xx : r-q=B*z := by unfold r; omega
  have ww : 3*(m:Int)*q-p-s=B*w := by unfold s; omega
  refine ⟨p.toNat,q.toNat,r.toNat,s.toNat,?_,?_,?_,?_,?_⟩
  rotate_left
  · omega
  · rw [Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg rp,Int.toNat_of_nonneg (by omega)]
    exact v
  · omega
  · rw [Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg sp]
    exact ww
  refine ⟨by omega,by omega,by unfold r; omega,?_,?_,?_,?_,?_⟩
  · apply Int.ofNat_le.mp
    rw [Int.natCast_mul,Int.toNat_of_nonneg rp,Int.toNat_of_nonneg (by omega)]
    exact cap
  · rw [Int.toNat_of_nonneg (by omega)]
    exact unit
  · rw [Int.toNat_of_nonneg sp,Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg rp,
        Int.toNat_of_nonneg (by omega),u,v]
    exact (scaleN ab).mpr (.inl f)
  · rw [Int.toNat_of_nonneg rp,Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega),
        Int.toNat_of_nonneg sp,xx,ww]
    exact (scaleN (show B*A=(m:Int)*m by rw [Int.mul_comm,ab])).mpr (.inl g)
  · rw [Int.toNat_of_nonneg rp,Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega),xx,v]
    exact ⟨z*y,by rw [← ab]; grind⟩

theorem assemble {m : Nat} (pair : Paired m) : ∃ p q r s, Joint m p q r s := by
  obtain ⟨A,B,x,y,z,w,ha,hb,ab,hx,_,hz,_,f,g,align⟩ := pair
  obtain ⟨p,q,r,s,h,_⟩ := assembleExact ha hb ab hx hz f g align
  exact ⟨p,q,r,s,h⟩

private theorem splitSide {m a b z w A B i j : Int}
    (hm : 0 < m) (ha : 1 ≤ a) (bm : b ≤ m) (hw : 1 ≤ w) (zm : z ≤ m)
    (e : a*a+b*b+m*m=3*m*a*b) (inv : i*a+j*(m*m)=1)
    (norm : N m (b*z-a*w) (3*m*(a*w)-b*w-a*z) = m*m*(m*m))
    (pos : 0 < b*z-a*w) (ap : 0 < A) (ab : A*B=m*m) (du : A ∣ b*z-a*w) :
    ∃ x y : Int, 0 < x ∧ 0 < y ∧ N m x y = B*B ∧
      A*x = b*z-a*w ∧ A*y = 3*m*(a*w)-b*w-a*z := by
  have dv : A ∣ 3*m*(a*w)-b*w-a*z := by
    have inv' : i*a+(j*B)*A=1 := by rw [← ab] at inv; grind
    apply cancelUnit inv'
    rw [show a*(3*m*(a*w)-b*w-a*z) = (b-3*m*a)*(b*z-a*w)+m*m*z by
      have := congrArg (fun t => t*z) e
      clear norm inv inv'; grind]
    exact Int.dvd_add (Int.dvd_mul_of_dvd_right du)
      (Int.dvd_mul_of_dvd_left (show A ∣ m*m from ⟨B,ab.symm⟩))
  have pv : 0 < 3*m*(a*w)-b*w-a*z := by
    have := Int.mul_le_mul_of_nonneg_right bm (show 0 ≤ w by omega)
    have := Int.mul_le_mul_of_nonneg_left zm (show 0 ≤ a by omega)
    have := Int.mul_le_mul_of_nonneg_left ha (show 0 ≤ m*w by
      exact Int.mul_nonneg (by omega) (by omega))
    have := Int.mul_le_mul_of_nonneg_left hw (show 0 ≤ m*a by
      exact Int.mul_nonneg (by omega) (by omega))
    have := Int.mul_pos hm (show 0 < a by omega)
    clear e norm inv; grind
  obtain ⟨x,ex⟩ := du
  obtain ⟨y,ey⟩ := dv
  rw [ex,ey] at norm
  rw [ex] at pos
  rw [ey] at pv
  exact ⟨x,y,Int.pos_of_mul_pos_right pos ap,Int.pos_of_mul_pos_right pv ap,
    ((scaleN ab).mp norm).resolve_right (by omega),ex.symm,ey.symm⟩

private theorem invertCoord {m p q : Int} (hm : 2 ≤ m) :
    coord m (3*m*p-2*q) (3*m*q-2*p) = p := by
  have := Int.mul_le_mul hm hm (by omega) (by omega)
  unfold coord delta
  rw [show 3*m*(3*m*p-2*q)+2*(3*m*q-2*p) = (9*m*m-4)*p by grind]
  exact Int.mul_ediv_cancel_left p (by grind)

private theorem toPair {a b c d m : Nat} (hm : 2 ≤ m) (left : Triple a b m)
    (right : Triple c d m) (lt : a < c) : Paired m := by
  have ord := ordered left right lt
  have jnt := encode left right ord
  obtain ⟨i,j,inv⟩ := inverse left
  obtain ⟨ha,hab,bm,he⟩ := left
  obtain ⟨hc,cd,dm,hf⟩ := right
  have e := congrArg Int.ofNat he
  have f := congrArg Int.ofNat hf
  have n₁ := jnt.first
  have n₂ := jnt.second
  have unit := jnt.unit
  have cap := Int.ofNat_le.mpr jnt.cap
  have pq := Int.ofNat_le.mpr jnt.order
  have pp := Int.ofNat_lt.mpr jnt.pos
  have qr := Int.ofNat_lt.mpr ord
  simp only [Int.ofNat_eq_natCast,Int.natCast_mul,Int.natCast_add] at e f n₁ n₂ unit cap pq pp qr
  have db := reverseOrder (by omega) (by omega) (by omega) (by omega) (by omega) e f
  have l := Int.mul_lt_mul_of_pos_right (show (a:Int) < b by omega) (show (0:Int) < d by omega)
  have r := Int.mul_le_mul_of_nonneg_left (show (c:Int) ≤ d by omega) (show (0:Int) ≤ a by omega)
  have ux : (m:Int)*m ∣ ((b:Int)*d-a*c)*((b:Int)*c-a*d) := by
    refine ⟨(a:Int)*b-(c:Int)*d,?_⟩
    have := congrArg (fun t => t*((c:Int)*d)) e
    have := congrArg (fun t => t*((a:Int)*b)) f
    clear n₁ n₂ inv; grind
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_mul,Int.natAbs_mul] at ux
  obtain ⟨A,B,du,dx,ab⟩ := Nat.dvd_mul.mp ux
  change A*B=m*m at ab
  have ab' : (A:Int)*B=(m:Int)*m := by rw [← Int.natCast_mul,ab,Int.natCast_mul]
  have mp := Int.mul_pos (show (0:Int) < m by omega) (show (0:Int) < m by omega)
  have ap : (0:Int) < A := by
    by_cases z : A=0
    · subst A; simp at ab'; omega
    omega
  have bp : (0:Int) < B := Int.pos_of_mul_pos_right (by omega) ap
  obtain ⟨x,y,hx,hy,nx,u,v⟩ := splitSide (z := d) (w := c) (by omega) (by omega)
    (by omega) (by omega) (by omega) e inv n₁ (by omega) ap ab'
    (by rw [← Int.natAbs_dvd_natAbs]; exact du)
  rw [show 3*(m:Int)*(a*d)-a*c-b*d = 3*(m:Int)*(a*d)-b*d-a*c by omega] at n₂
  obtain ⟨z,w,hz,hw,nz,xz,yw⟩ := splitSide (z := c) (w := d) (by omega) (by omega)
    (by omega) (by omega) (by omega) e inv n₂ (by omega) bp
    (show (B:Int)*A=(m:Int)*m by rw [Int.mul_comm,ab'])
    (by rw [← Int.natAbs_dvd_natAbs]; exact dx)
  refine ⟨A,B,x,y,z,w,ap,bp,ab',hx,hy,hz,hw,nx,nz,?_⟩
  have e₁ : (A:Int)*y+B*z=3*(m:Int)*(a*c)-2*(a*d) := by omega
  have e₂ : (B:Int)*w+A*x=3*(m:Int)*(a*d)-2*(a*c) := by omega
  unfold Aligned
  rw [e₁,e₂,invertCoord (by omega),invertCoord (by omega)]
  exact ⟨by omega,pq,by omega,rfl,rfl,unit⟩

theorem paired_iff_collision {m : Nat} (hm : 2 ≤ m) :
    Paired m ↔ ∃ a b c d, Triple a b m ∧ Triple c d m ∧ ¬(a=c ∧ b=d) := by
  constructor
  · exact fun h => (joint_iff hm).mp (assemble h)
  · rintro ⟨a,b,c,d,l,g,ne⟩
    rcases Nat.lt_trichotomy a c with lt|eq|gt
    · exact toPair hm l g lt
    · subst c; exact False.elim (ne ⟨rfl,sameLeft l g⟩)
    · exact toPair hm g l gt

theorem paired_iff_two_pass {m : Nat} (hm : 2 ≤ m) :
    Paired m ↔ ∃ t u, Pass m t ∧ Pass m u ∧ ¬(m:Int)*m ∣ t-u := by
  rw [paired_iff_collision hm]
  constructor
  · rintro ⟨a,b,c,d,l,g,ne⟩
    obtain ⟨t,rt,st⟩ := to_root hm l
    obtain ⟨u,ru,su⟩ := to_root hm g
    exact ⟨t,u,(pass_iff hm t).mpr ((active_iff hm t).mpr ⟨rt,a,b,st⟩),
      (pass_iff hm u).mpr ((active_iff hm u).mpr ⟨ru,c,d,su⟩),
      fun h => ne ((same_slope_iff rt st ru su).mp h)⟩
  · rintro ⟨t,u,pt,pu,ne⟩
    obtain ⟨rt,a,b,st⟩ := (active_iff hm t).mp ((pass_iff hm t).mp pt)
    obtain ⟨ru,c,d,su⟩ := (active_iff hm u).mp ((pass_iff hm u).mp pu)
    exact ⟨a,b,c,d,of_root rt st,of_root ru su,fun h => ne ((same_slope_iff rt st ru su).mpr h)⟩

end Markov
