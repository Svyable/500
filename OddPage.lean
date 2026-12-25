module
public import ResidueFour

@[expose] public section

namespace Erdos600
namespace OddPage
noncomputable section
variable {V : Type}

/-- Integer second-moment excess above the two nearest degrees h,h+1. -/
def degreeDefect (d h : Nat) : Nat :=
  (d-h)*(d-(h+1)) + (h-d)*(h+1-d)

theorem degree_defect_identity (d h : Nat) :
    d*d+h*(h+1) = (2*h+1)*d+degreeDefect d h := by
  by_cases hd : d ≤ h
  · let u := h-d
    have hu : h=d+u := by omega
    rw [hu]
    have a : d-(d+u)=0 := by omega
    have b : d-(d+u+1)=0 := by omega
    have c : d+u-d=u := by omega
    have e : d+u+1-d=u+1 := by omega
    simp only [degreeDefect,a,b,c,e,Nat.zero_mul,Nat.zero_add,Nat.mul_add,Nat.add_mul,
      Nat.one_mul,Nat.mul_one,Nat.mul_assoc,Nat.mul_comm u d]
    omega
  let u := d-(h+1)
  have hu : d=h+1+u := by omega
  rw [hu]
  have a : h+1+u-h=1+u := by omega
  have b : h+1+u-(h+1)=u := by omega
  have c : h-(h+1+u)=0 := by omega
  have e : h+1-(h+1+u)=0 := by omega
  simp only [degreeDefect,a,b,c,e,Nat.zero_mul,Nat.add_zero,Nat.mul_add,Nat.add_mul,
    Nat.one_mul,Nat.mul_one,Nat.mul_assoc,Nat.mul_comm u h]
  omega

def degreeLoss (G : V → V → Prop) (L : List V) (h : Nat) :=
  (L.map (fun x => degreeDefect (deg G L x) h)).sum

theorem degree_loss_identity (G : V → V → Prop) (L : List V) (h : Nat) :
    (L.map (fun x => deg G L x * deg G L x)).sum + L.length*(h*(h+1)) =
      (2*h+1)*arcs G L+degreeLoss G L h := by
  let d := deg G L
  have aux (l : List V) :
      (l.map (fun x => d x*d x)).sum+l.length*(h*(h+1)) =
        (2*h+1)*(l.map d).sum+(l.map (fun x => degreeDefect (d x) h)).sum := by
    induction l with
    | nil => simp
    | cons x l ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      rw [Nat.add_mul l.length 1 _,Nat.one_mul,Nat.mul_add (2*h+1)]
      have a := degree_defect_identity (d x) h
      omega
  exact aux L

/-- For an odd order one short of 6b, both the integral degree deficit
and page deficit are charged to the same retained triangle budget. -/
theorem odd_degree_four_budget {G : V → V → Prop} {L : List V} {b h : Nat}
    (sym : ∀ {x y}, G x y → G y x) (nd : L.Nodup)
    (old : ∀ x y, G x y → Book G b x y)
    (odd : L.length=2*h+1) (near : L.length+1=6*b) :
    3*b*(L.length*arcs G L) + 6*b*degreeLoss G L h + 3*Lower.loss G L b + 2*Lower.fourSlack G L ≤
      6*b*(L.length*(h*(h+1))) + Lower.mass G L (Lower.pg G L) := by
  let n := L.length
  let A := arcs G L
  let T := Lower.mass G L (Lower.pg G L)
  let Q := (L.map (fun x => deg G L x * deg G L x)).sum
  let D := degreeLoss G L h
  let P := Lower.loss G L b
  have mo := (Lower.retained_with_four_degree (G := G) (L := L) (b := b) sym nd old).1
  change n*T+2*Lower.fourSlack G L+3*P+6*b*Q ≤ 6*b*T+3*b*(n*A) at mo
  have ide := degree_loss_identity G L h
  rw [← odd] at ide
  change Q+n*(h*(h+1)) = n*A+D at ide
  have scaled := congrArg (fun x => (6*b)*x) ide
  change 6*b*(Q+n*(h*(h+1))) = 6*b*(n*A+D) at scaled
  rw [Nat.mul_add (6*b) Q (n*(h*(h+1))),Nat.mul_add (6*b) (n*A) D] at scaled
  have mul : 6*b*T = n*T+T := by
    change n+1=6*b at near
    rw [← near,Nat.add_mul,Nat.one_mul]
  rw [mul] at mo
  have twice : 6*b*(n*A) = 3*b*(n*A)+3*b*(n*A) := by
    rw [show 6*b=3*b+3*b by omega,Nat.add_mul]
  rw [twice] at scaled
  change 3*b*(n*A)+6*b*D+3*P+2*Lower.fourSlack G L ≤ 6*b*(n*(h*(h+1)))+T
  omega

theorem odd_degree_page_budget {G : V → V → Prop} {L : List V} {b h : Nat}
    (sym : ∀ {x y}, G x y → G y x) (nd : L.Nodup)
    (old : ∀ x y, G x y → Book G b x y)
    (odd : L.length=2*h+1) (near : L.length+1=6*b) :
    3*b*(L.length*arcs G L) + 6*b*degreeLoss G L h + 3*Lower.loss G L b ≤
      6*b*(L.length*(h*(h+1))) + Lower.mass G L (Lower.pg G L) := by
  have a := odd_degree_four_budget (G := G) sym nd old odd near
  omega

/-- The exact integer arc envelope implied by the retained budget at n=6b−1. -/
theorem odd_arc_envelope {G : V → V → Prop} {L : List V} {b h : Nat}
    (hb : 0 < b) (sym : ∀ {x y}, G x y → G y x) (nd : L.Nodup)
    (old : ∀ x y, G x y → Book G b x y)
    (odd : L.length=2*h+1) (near : L.length+1=6*b) :
    3*L.length*arcs G L ≤ 6*L.length*(h*(h+1))+arcs G L := by
  let n := L.length
  let A := arcs G L
  let T := Lower.mass G L (Lower.pg G L)
  have mo := odd_degree_page_budget (G := G) sym nd old odd near
  change 3*b*(n*A)+6*b*degreeLoss G L h+3*Lower.loss G L b ≤
    6*b*(n*(h*(h+1)))+T at mo
  have cap := (Lower.retained_with_degree (G := G) (L := L) (b := b) sym nd old).2
  change T ≤ b*A at cap
  have lhs : 3*b*(n*A)=b*(3*n*A) := by ac_rfl
  have rhs : 6*b*(n*(h*(h+1)))=b*(6*n*(h*(h+1))) := by ac_rfl
  rw [lhs,rhs] at mo
  have p : b*(3*n*A) ≤ b*(6*n*(h*(h+1))+A) := by
    rw [Nat.mul_add]
    omega
  exact Nat.le_of_mul_le_mul_left p hb

theorem eleven_cap_two {m : Nat} (gr : Realized 11 3 m) : m ≤ 60 := by
  obtain ⟨V,L,lenG,len,nd,all,irr,sym,old,rfl⟩ := gr
  change ∀ x y, lenG x y → Book lenG 2 x y at old
  have env := odd_arc_envelope (b := 2) (h := 5) (by decide)
    (G := lenG) sym nd old (by omega) (by omega)
  have ev := Lower.arcs_even lenG L irr sym
  rw [len] at env
  omega

theorem five_cap_one {m : Nat} (gr : Realized 5 2 m) : m ≤ 12 := by
  obtain ⟨V,L,lenG,len,nd,all,irr,sym,old,rfl⟩ := gr
  change ∀ x y, lenG x y → Book lenG 1 x y at old
  have env := odd_arc_envelope (b := 1) (h := 2) (by decide)
    (G := lenG) sym nd old (by omega) (by omega)
  rw [len] at env
  omega

/-- The envelope forces exactly the minimum admissible edge count at n=17. -/
theorem seventeen_edges {m : Nat} (gr : Realized 17 4 m) (dense : 289 ≤ 2*m) :
    m = 146 := by
  obtain ⟨V,L,lenG,len,nd,all,irr,sym,old,rfl⟩ := gr
  change ∀ x y, lenG x y → Book lenG 3 x y at old
  have env := odd_arc_envelope (b := 3) (h := 8) (by decide)
    (G := lenG) sym nd old (by omega) (by omega)
  have ev := Lower.arcs_even lenG L irr sym
  rw [len] at env
  omega

/-- The envelope forces exactly the minimum admissible edge count at n=23. -/
theorem twentythree_edges {m : Nat} (gr : Realized 23 5 m) (dense : 529 ≤ 2*m) :
    m = 266 := by
  obtain ⟨V,L,lenG,len,nd,all,irr,sym,old,rfl⟩ := gr
  change ∀ x y, lenG x y → Book lenG 4 x y at old
  have env := odd_arc_envelope (b := 4) (h := 11) (by decide)
    (G := lenG) sym nd old (by omega) (by omega)
  have ev := Lower.arcs_even lenG L irr sym
  rw [len] at env
  omega

theorem seventeen_variance {G : V → V → Prop} {L : List V}
    (len : L.length=17) (sym : ∀ {x y}, G x y → G y x) (nd : L.Nodup)
    (old : ∀ x y, G x y → Book G 3 x y) (edges : arcs G L=146) :
    18*degreeLoss G L 8+3*Lower.loss G L 3 ≤ 132 := by
  have mo := odd_degree_page_budget (G := G) sym nd old
    (h := 8) (by omega) (by omega)
  have cap := (Lower.retained_with_degree (G := G) (L := L) (b := 3) sym nd old).2
  rw [len,edges] at mo
  rw [edges] at cap
  omega


/-- The induced-four-set slack spends the same small n=17 budget. -/
theorem seventeen_four_variance {G : V → V → Prop} {L : List V}
    (len : L.length=17) (sym : ∀ {x y}, G x y → G y x) (nd : L.Nodup)
    (old : ∀ x y, G x y → Book G 3 x y) (edges : arcs G L=146) :
    18*degreeLoss G L 8+3*Lower.loss G L 3+2*Lower.fourSlack G L ≤ 132 := by
  have mo := odd_degree_four_budget (G := G) sym nd old
    (h := 8) (by omega) (by omega)
  have cap := (Lower.retained_with_degree (G := G) (L := L) (b := 3) sym nd old).2
  rw [len,edges] at mo
  rw [edges] at cap
  omega

theorem twentythree_four_variance {G : V → V → Prop} {L : List V}
    (len : L.length=23) (sym : ∀ {x y}, G x y → G y x) (nd : L.Nodup)
    (old : ∀ x y, G x y → Book G 4 x y) (edges : arcs G L=266) :
    24*degreeLoss G L 11+3*Lower.loss G L 4+2*Lower.fourSlack G L ≤ 512 := by
  have mo := odd_degree_four_budget (G := G) sym nd old
    (h := 11) (by omega) (by omega)
  have cap := (Lower.retained_with_degree (G := G) (L := L) (b := 4) sym nd old).2
  rw [len,edges] at mo
  rw [edges] at cap
  omega

end
end OddPage

theorem quarter_five_exact : LeastLevel 1 4 5 3 := by
  obtain ⟨r,h,lo,up,_⟩ := grid_upper 5 (by decide)
  have hr : r=3 := by
    by_cases a : r=2
    · subst r
      have m := OddPage.five_cap_one (maximum_A 2 5).1
      have dense := h.2.1
      omega
    have low := h.1
    omega
  rwa [hr] at h

theorem quarter_eleven_exact : LeastLevel 1 4 11 4 := by
  obtain ⟨r,h,lo,up,_⟩ := grid_upper 11 (by decide)
  have hr : r=4 := by
    by_cases a : r=3
    · subst r
      have m := OddPage.eleven_cap_two (maximum_A 3 11).1
      have dense := h.2.1
      omega
    omega
  rwa [hr] at h

#print axioms OddPage.degree_defect_identity
#print axioms OddPage.odd_degree_four_budget
#print axioms OddPage.odd_degree_page_budget
#print axioms OddPage.odd_arc_envelope
#print axioms OddPage.eleven_cap_two
#print axioms OddPage.five_cap_one
#print axioms OddPage.seventeen_edges
#print axioms OddPage.twentythree_edges
#print axioms OddPage.seventeen_variance
#print axioms OddPage.seventeen_four_variance
#print axioms OddPage.twentythree_four_variance
#print axioms quarter_five_exact
#print axioms quarter_eleven_exact
end Erdos600
