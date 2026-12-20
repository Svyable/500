import Reverse

namespace Markov

private theorem products {a b c d m : Int}
    (e : a*a+b*b+m*m=3*m*a*b) (f : c*c+d*d+m*m=3*m*c*d) :
    let U := b*d-a*c
    let V := 3*m*(a*c)-b*c-a*d
    let X := b*c-a*d
    let W := 3*m*(a*d)-a*c-b*d
    V*X=m*m*(c*c-a*a) ∧ U*W=m*m*(d*d-a*a) ∧
    U*X=m*m*(a*b-c*d) ∧ V*W=m*m*(3*m*a*a-a*b-c*d) := by
  dsimp
  refine ⟨?_,?_,?_,?_⟩
  · have := congrArg (fun t => t*(c*c)) e
    have := congrArg (fun t => t*(a*a)) f
    grind
  · have := congrArg (fun t => t*(d*d)) e
    have := congrArg (fun t => t*(a*a)) f
    grind
  · have := congrArg (fun t => t*(c*d)) e
    have := congrArg (fun t => t*(a*b)) f
    grind
  · have := congrArg (fun t => t*(c*d)) e
    have := congrArg (fun t => t*(a*(3*m*a-b))) f
    grind

/-- Mixed products retain both triples, including their relative order. -/
def Mixed (m u v z w : Int) : Prop :=
  ∃ a b c d : Int, 1 ≤ a ∧ a ≤ b ∧ b ≤ m ∧ 1 ≤ c ∧ c ≤ d ∧ d ≤ m ∧
    a*a+b*b+m*m=3*m*a*b ∧ c*c+d*d+m*m=3*m*c*d ∧
    u*z=c*c-a*a ∧ v*w=d*d-a*a ∧
    v*z+u*w=3*m*a*a-2*c*d

private theorem fromAligned {m : Nat} {A B x y z w : Int} (hm : 2 ≤ m)
    (ha : 0 < A) (hb : 0 < B) (ab : A*B=(m:Int)*m)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (f : N m x y=B*B) (g : N m z w=A*A)
    (al : Aligned m (A*x) (A*y) (B*z) (B*w)) : Mixed m y x z w ∧
      ∃ a c r : Int, 1 ≤ a ∧ a < c ∧ c*c ≤ r ∧ 2*(r+x*z) ≤ m ∧
        a*a+y*z=c*c ∧ r*r=(a*a+y*z)*(a*a+x*w) ∧
        m*m+(y+x)*(z+w)=(3*m-2)*(a*a+r) ∧
        m*m+(y-x)*(z-w)=(3*m+2)*(r-a*a) := by
  obtain ⟨p,q,r,s,h,U,V,X,W⟩ := assembleExact ha hb ab hx hz f g al
  obtain ⟨a,b,c,d,⟨pa,ba,bm,e⟩,⟨pc,dc,dm,l⟩,_,rfl,rfl,rfl,rfl⟩ := recover hm h
  have e' := congrArg Int.ofNat e
  have l' := congrArg Int.ofNat l
  simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_mul] at e' l' U V X W
  have eq := products e' l'
  dsimp only at eq
  rw [U,V,X,W] at eq
  obtain ⟨yz,xw,xz,yw⟩ := eq
  have pull : ∀ i j : Int, A*i*(B*j)=(m:Int)*m*(i*j) := by
    intro i j
    rw [← ab]
    grind
  rw [pull] at yz xw xz yw
  have nz : (m:Int)*m ≠ 0 := by have := Int.mul_pos (by omega : (0:Int)<m) (by omega : (0:Int)<m); omega
  replace yz := Int.eq_of_mul_eq_mul_left nz yz
  replace xw := Int.eq_of_mul_eq_mul_left nz xw
  replace xz := Int.eq_of_mul_eq_mul_left nz xz
  replace yw := Int.eq_of_mul_eq_mul_left nz yw
  constructor
  · exact ⟨a,b,c,d,by omega,by omega,by omega,by omega,by omega,by omega,e',l',yz,xw,by grind⟩
  have ac : (a:Int) < c := by
    have := Int.mul_pos hy hz
    apply Int.lt_of_not_ge
    intro le
    have := Int.mul_self_le_mul_self (by omega) le
    omega
  have cap := half (by omega) (by omega) (by omega) (by omega) e'
  refine ⟨a,c,(c:Int)*d,by omega,ac,Int.mul_le_mul_of_nonneg_left (by omega) (by omega),
    by omega,by omega,?_,by grind,by grind⟩
  rw [yz,xw]
  grind

theorem link_mixed {m : Nat} {A B u v z w : Int} (hm : 2 ≤ m)
    (ha : 0 < A) (hb : 0 < B) (ab : A*B=(m:Int)*m)
    (hv : 0 < v) (hw : 0 < w) (hu : 0 < u) (hz : 0 < z)
    (h : N m u v=B*B) (g : N m z w=A*A) (al : Link m A B u v z w) :
    Mixed m u v z w := by
  have flip : ∀ i j : Int, N m i j=N m j i := by intros; unfold N; grind
  rcases al with l|r
  · exact (fromAligned hm ha hb ab hv hu hz ((flip _ _).trans h) g l).1
  · have m' := fromAligned hm hb ha (by rw [Int.mul_comm,ab]) hw hz hu ((flip _ _).trans g) h r
    obtain ⟨a,b,c,d,pa,ba,bm,pc,dc,dm,e,f,i,j,k⟩ := m'.1
    exact ⟨a,b,c,d,pa,ba,bm,pc,dc,dm,e,f,by rw [Int.mul_comm,i],by rw [Int.mul_comm,j],
      by rw [Int.mul_comm v z,Int.mul_comm u w,Int.add_comm,k]⟩

/-- The two companion quotients yield a square and a product. -/
def plusQ (m u v z w : Int) := (m*m+(u+v)*(z+w))/(3*m-2)
def minusQ (m u v z w : Int) := (m*m+(u-v)*(z-w))/(3*m+2)

theorem mixed_quotients {m u v z w : Int} (hm : 2 ≤ m) (h : Mixed m u v z w) :
    ∃ a c d : Int, 1 ≤ a ∧ 1 ≤ c ∧ c ≤ d ∧ 2*(c*d) ≤ m ∧
      m*m+(u+v)*(z+w)=(3*m-2)*(a*a+c*d) ∧
      m*m+(u-v)*(z-w)=(3*m+2)*(c*d-a*a) ∧
      plusQ m u v z w - minusQ m u v z w = 2*(a*a) ∧
      plusQ m u v z w + minusQ m u v z w = 2*(c*d) ∧
      code m u v * code m z w + 4*m*m = delta m*(a*a+c*c) := by
  obtain ⟨a,b,c,d,pa,_,_,pc,dc,dm,_,f,i,j,k⟩ := h
  have plus : m*m+(u+v)*(z+w)=(3*m-2)*(a*a+c*d) := by grind
  have minus : m*m+(u-v)*(z-w)=(3*m+2)*(c*d-a*a) := by grind
  have p : plusQ m u v z w=a*a+c*d := by
    unfold plusQ
    rw [plus,Int.mul_ediv_cancel_left _ (by omega)]
  have q : minusQ m u v z w=c*d-a*a := by
    unfold minusQ
    rw [minus,Int.mul_ediv_cancel_left _ (by omega)]
  refine ⟨a,c,d,pa,pc,dc,half hm pc dc dm f,plus,minus,by omega,by omega,?_⟩
  have := congrArg (fun t => 9*m*m*t) i
  have := congrArg (fun t => 6*m*t) k
  unfold code delta
  grind

private theorem sign {m u v z w : Int} (hm : 2 ≤ m) (h : Mixed m u v z w) :
    3*m+2 ∣ m*m+(u-v)*(z-w) := by
  obtain ⟨a,c,d,_,_,_,_,_,eq,_⟩ := mixed_quotients hm h
  exact ⟨_,eq⟩

/-- For m ≥ 3 even a single companion congruence rules out
one of the two relative orderings, including simultaneous reversal. -/
theorem unique_sign {m u v z w : Int} (hm : 3 ≤ m)
    (ok : 3*m+2 ∣ m*m+(u-v)*(z-w)) :
    ¬ (3*m+2 ∣ m*m+(u-v)*(w-z)) := by
  intro bad
  have total := Int.dvd_add ok bad
  rw [show m*m+(u-v)*(z-w)+(m*m+(u-v)*(w-z))=2*(m*m) by grind] at total
  obtain ⟨k,eq⟩ := total
  have dvd : 3*m+2 ∣ (8:Int) := by
    refine ⟨9*k-2*(3*m-2),?_⟩
    grind
  have := Int.le_of_dvd (by decide) dvd
  omega

theorem crossed_rejected {m u v z w : Int} (hm : 3 ≤ m) (h : Mixed m u v z w) :
    ¬ Mixed m u v w z ∧ ¬ Mixed m v u z w := by
  have no := unique_sign hm (sign (by omega) h)
  refine ⟨fun k => no (sign (by omega) k),?_⟩
  intro k
  apply no
  rw [show (u-v)*(w-z)=(v-u)*(z-w) by grind]
  exact sign (by omega) k

/-- No radius, norm, alignment, inverse or Markov equation occurs here. -/
def Packet (m : Int) : Prop :=
  ∃ u v z w a c r : Int, 0 < u ∧ 0 < v ∧ 0 < z ∧ 0 < w ∧
    1 ≤ a ∧ a < c ∧ c*c ≤ r ∧ 2*(r+v*z) ≤ m ∧
    a*a+u*z=c*c ∧ r*r=(a*a+u*z)*(a*a+v*w) ∧
    m*m+(u+v)*(z+w)=(3*m-2)*(a*a+r) ∧
    m*m+(u-v)*(z-w)=(3*m+2)*(r-a*a)

private theorem liftProduct {a p m : Int} (ha : 1 ≤ a) (lo : a*a ≤ p)
    (hi : 2*p ≤ m) (eq : p*p=(3*m*p-a*a-m*m)*(a*a)) :
    ∃ b : Int, a ≤ b ∧ b ≤ m ∧ a*a+b*b+m*m=3*m*a*b := by
  obtain ⟨b,rfl⟩ := integral (by omega : 0 < a) eq (by rw [Int.sub_self]; exact Int.dvd_zero _)
  have ab := Int.le_of_mul_le_mul_left lo (show 0 < a by omega)
  have := Int.mul_le_mul_of_nonneg_right ha (show 0 ≤ b by omega)
  refine ⟨b,ab,by grind,?_⟩
  have e : b*b=3*m*(a*b)-a*a-m*m := by
    apply Int.eq_of_mul_eq_mul_right (show a*a ≠ 0 by have := Int.mul_pos ha ha; omega)
    rw [← eq]
    grind
  grind

private theorem liftTriple {m : Nat} {a p : Int} (ha : 1 ≤ a) (lo : a*a ≤ p)
    (hi : 2*p ≤ m) (eq : p*p=(3*(m:Int)*p-a*a-m*m)*(a*a)) :
    ∃ b, Triple a.toNat b m := by
  obtain ⟨b,ab,bm,e⟩ := liftProduct ha lo hi eq
  refine ⟨b.toNat,by omega,by omega,by omega,?_⟩
  apply Int.ofNat_inj.mp
  simp only [Int.natCast_add,Int.natCast_mul,Int.toNat_of_nonneg (show 0 ≤ a by omega),
    Int.toNat_of_nonneg (show 0 ≤ b by omega)]
  exact e

theorem packet_iff_collision {m : Nat} (hm : 2 ≤ m) :
    Packet m ↔ ∃ a b c d, Triple a b m ∧ Triple c d m ∧ ¬(a=c ∧ b=d) := by
  constructor
  · rintro ⟨u,v,z,w,a,c,r,_,hv,hz,_,ha,ac,lo,hi,sq,prod,plus,minus⟩
    have sum : v*z+u*w=3*(m:Int)*(a*a)-2*r := by grind
    have diag : u*z+v*w=3*(m:Int)*r-2*(a*a)-m*m := by grind
    have ce : r*r=(3*(m:Int)*r-c*c-m*m)*(c*c) := by
      rw [prod,sq,show 3*(m:Int)*r-c*c-m*m=a*a+v*w by omega,Int.mul_comm]
    have ae : (r+v*z)*(r+v*z)=(3*(m:Int)*(r+v*z)-a*a-m*m)*(a*a) := by
      have := congrArg (fun t => t*(v*z)) sum
      have := congrArg (fun t => t*r) sum
      have := congrArg (fun t => t*(a*a)) diag
      grind
    have := Int.mul_pos hv hz
    have := Int.mul_self_lt_mul_self (by omega) ac
    obtain ⟨b,h⟩ := liftTriple ha (by omega) hi ae
    obtain ⟨d,g⟩ := liftTriple (by omega) lo (by omega) ce
    exact ⟨_,_,_,_,h,g,by omega⟩
  · intro h
    obtain ⟨A,B,x,y,z,w,ha,hb,ab,hx,hy,hz,hw,f,g,al⟩ := (paired_iff_collision hm).mpr h
    obtain ⟨a,c,r,rest⟩ := (fromAligned hm ha hb ab hx hy hz f g al).2
    exact ⟨y,x,z,w,a,c,r,hy,hx,hz,hw,rest⟩

theorem packet_iff_scan {m : Nat} (hm : 2 ≤ m) : Packet m ↔ Scan m :=
  (packet_iff_collision hm).trans (scan_iff_collision hm).symm

private theorem separation {m k l : Int} (hm : 0 < m) (hk : 0 < k) (kl : k ≤ l)
    (sum : 2*m ≤ k+l) (prod : 9*k*l < m*m) : 17*k < m ∧ 17*m < 9*l := by
  have := Int.mul_le_mul_of_nonneg_left (show m ≤ l by omega) (show 0 ≤ 9*k by omega)
  have first : 9*k < m := Int.lt_of_mul_lt_mul_right (by grind) (Int.le_of_lt hm)
  have big : 17*m < 9*l := by omega
  have := Int.mul_lt_mul_of_pos_left big hk
  exact ⟨Int.lt_of_mul_lt_mul_right (by grind) (Int.le_of_lt hm),big⟩

/-- Both cross-products cannot lie in the middle range, regardless of
the common factors or relative sizes of A and B. -/
theorem link_separation {m : Nat} {A B u v z w : Int} (hm : 2 ≤ m)
    (ha : 0 < A) (hb : 0 < B) (ab : A*B=(m:Int)*m)
    (hu : 0 < u) (hv : 0 < v) (hz : 0 < z) (hw : 0 < w)
    (h : N m u v=B*B) (g : N m z w=A*A) (al : Link m A B u v z w) :
    (17*(v*z) < m ∧ 17*(m:Int) < 9*(u*w)) ∨
    (17*(u*w) < m ∧ 17*(m:Int) < 9*(v*z)) := by
  have mp : (0:Int) < m := by omega
  have sum : 2*(m:Int) ≤ v*z+u*w := by
    obtain ⟨a,b,c,d,pa,_,_,pc,dc,dm,_,f,_,_,k⟩ := link_mixed hm ha hb ab hv hw hu hz h g al
    have := half (by omega) pc dc dm f
    have := Int.mul_le_mul_of_nonneg_left (Int.mul_self_le_mul_self (by decide : (0:Int) ≤ 1) pa)
      (Int.le_of_lt mp)
    grind
  have lower : ∀ x y H : Int, 0 < x → 0 < y → N m x y=H*H → 3*(m:Int)*x*y < H*H := by
    intro x y H hx hy eq
    have := Int.mul_pos hx hx
    have := Int.mul_pos hy hy
    unfold N at eq
    omega
  have prod : 9*(v*z)*(u*w) < (m:Int)*m := by
    apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt (Int.mul_pos mp mp))
    have l := Int.mul_lt_mul_of_pos_right (lower u v B hu hv h)
      (show 0 < 3*(m:Int)*z*w by have := Int.mul_pos mp (Int.mul_pos hz hw); grind)
    have r := Int.mul_lt_mul_of_pos_left (lower z w A hz hw g) (Int.mul_pos hb hb)
    rw [show (m:Int)*m*(m*m)=B*B*(A*A) by rw [← ab]; grind]
    grind
  rcases Int.le_total (v*z) (u*w) with le|le
  · exact .inl (separation mp (Int.mul_pos hv hz) le sum prod)
  · exact .inr (separation mp (Int.mul_pos hu hw) le (by omega) (by grind))

end Markov
