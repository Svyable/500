import Gap

namespace Erdos600

private theorem rise {q x y : Nat} (h : x < y) : q*x + q ≤ q*y := by
  simpa [Nat.mul_add] using Nat.mul_le_mul_left q (show x+1 ≤ y from h)

private theorem triple {P q n d e f : Nat} (hn : 0 < n) (hq : 9*P ≤ 4*q)
    (lo : P*n ≤ q*d) (next : P*n*n + 2*(q*d) ≤ (n+1)*(q*e))
    (last : P*n*n + 2*(q*d) + 2*(q*e) ≤ (n+2)*(q*f)) :
    6*(P*n) + 9*P ≤ 2*(q*d) + 2*(q*e) + 2*(q*f) := by
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm n (q*e)] at next
  rw [Nat.add_mul, Nat.mul_comm n (q*f)] at last
  by_cases low : f ≤ min d e
  · have a := Nat.mul_le_mul_left q (Nat.le_trans low (Nat.min_le_left _ _))
    have b := Nat.mul_le_mul_left q (Nat.le_trans low (Nat.min_le_right _ _))
    have u : P*n ≤ q*f := Nat.le_of_mul_le_mul_right (by omega) hn
    have v : P*n + 2*P ≤ q*f := by
      apply Nat.le_of_mul_le_mul_right _ hn
      rw [Nat.add_mul, Nat.mul_assoc 2 P n]
      omega
    omega
  by_cases up : d < e
  · have a := rise (q := q) up
    have b := rise (q := q) (show d < f by omega)
    omega
  have a := Nat.mul_le_mul_left q (show e ≤ d by omega)
  have b := rise (q := q) (show e < f by omega)
  have u : P*n + P ≤ q*e := by
    apply Nat.le_of_mul_le_mul_right _ hn
    rw [Nat.add_mul]
    omega
  omega

private theorem step_gain {n r q : Nat} (hn : 0 < n) (hr : 2 ≤ r) :
    ∃ d, q*A r n ≤ n*(q*d) ∧ q*A r n + 2*(q*d) ≤ q*A (r+1) (n+1) := by
  obtain ⟨d,a,b⟩ := degree_step hn hr (maximum_A r n).1 (maximum_A _ _)
  refine ⟨d,?_,?_⟩
  · rw [Nat.mul_left_comm n q]
    exact Nat.mul_le_mul_left q a
  rw [Nat.mul_left_comm 2 q, ← Nat.mul_add]
  exact Nat.mul_le_mul_left q b

theorem three_density {p q n r : Nat} (hn : 0 < n) (hr : 2 ≤ r)
    (hq : 9*p ≤ 2*q) (dense : 2*p*n*n ≤ q*A r n) :
    2*p*(n+3)*(n+3) ≤ q*A (r+3) (n+3) := by
  obtain ⟨d,da,db⟩ := step_gain (q := q) hn hr
  obtain ⟨e,ea,eb⟩ := step_gain (q := q) (by omega : 0 < n+1) (by omega : 2 ≤ r+1)
  obtain ⟨f,fa,fb⟩ := step_gain (q := q) (by omega : 0 < n+2) (by omega : 2 ≤ r+2)
  change q*A (r+1) (n+1) + 2*(q*e) ≤ q*A (r+2) (n+2) at eb
  change q*A (r+2) (n+2) + 2*(q*f) ≤ q*A (r+3) (n+3) at fb
  rw [Nat.mul_comm n (q*d)] at da
  have lo := Nat.le_of_mul_le_mul_right (Nat.le_trans dense da) hn
  have g := triple hn (by omega : 9*(2*p) ≤ 4*q) lo
    (show 2*p*n*n + 2*(q*d) ≤ (n+1)*(q*e) by omega)
    (show 2*p*n*n + 2*(q*d) + 2*(q*e) ≤ (n+2)*(q*f) by omega)
  rw [Nat.mul_add (2*p) n 3, Nat.add_mul, Nat.mul_add (2*p*n) n 3,
    Nat.mul_add (2*p*3) n 3, Nat.mul_right_comm (2*p) 3 n]
  omega

theorem offset_density {p q n r : Nat} (hn : 0 < n) (hr : 2 ≤ r)
    (hq : 9*p ≤ 2*q) (dense : 2*p*n*n ≤ q*A r n) (t : Nat) (ht : 2 ≤ t) :
    2*p*(n+t)*(n+t) ≤ q*A (r+t) (n+t) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases small : t < 4
    · rcases (show t = 2 ∨ t = 3 by omega) with rfl | rfl
      · exact two_step_density hn hr (by omega) dense
      exact three_density hn hr hq dense
    have a := ih (t-2) (by omega) (by omega)
    have b := two_step_density (by omega : 0 < n+(t-2)) (by omega : 2 ≤ r+(t-2))
      (by omega : 4*p ≤ q) a
    rwa [show n+(t-2)+2 = n+t by omega, show r+(t-2)+2 = r+t by omega] at b

theorem jump_shadow {p q n r s t j : Nat} (hn : 0 < n) (hq : 9*p ≤ 2*q)
    (a : LeastLevel p q n r) (b : LeastLevel p q (n+1) s)
    (c : LeastLevel p q (n+j) t) (hj : 2 ≤ j) :
    (t : Int) - s ≤ (j : Int) - ((s : Int) - r) := by
  have := b.1
  have h := c.2.2 (r+j) (by omega) (offset_density hn a.1 hq a.2.1 j hj)
  omega


variable {V : Type}

/-- No two adjacent pages of the same edge. -/
def Free (G : V → V → Prop) : Prop :=
  ∀ x y u v, G x y → Page G x y u → Page G x y v → G u v → False

private theorem liftFree {G : V → V → Prop} (h : Free G) (u : V) :
    Free (Clone G u) := fun x y a b => h (x.getD u) (y.getD u) (a.getD u) (b.getD u)

private theorem unchanged {G : V → V → Prop} {x y u : V} {b : Nat}
    (a : Book G b x y) (no : ¬ Page G x y u) (s t : Option V)
    (hs : s.getD u = x) (ht : t.getD u = y) :
    Book (Clone G u) b s t := by
  subst x
  subst y
  obtain ⟨⟨z,hz⟩,L,hl,hp⟩ := a
  refine ⟨⟨some z,hz⟩,L.map some,by simpa using hl,?_⟩
  rintro (_ | w) hw
  · exact (no hw).elim
  exact List.mem_map.mpr ⟨w,hp w hw,rfl⟩

private theorem doubleBook {G : V → V → Prop} {u v : V} {r : Nat}
    (hr : 2 ≤ r) (free : Free G) (edge : G u v)
    (irr : ∀ x, ¬ G x x) (sym : ∀ {x y}, G x y → G y x)
    (old : ∀ x y, G x y → Book G (r-1) x y)
    (x y : Option (Option V)) (h : Clone (Clone G u) (some v) x y) :
    Book (Clone (Clone G u) (some v)) r x y := by
  let a := x.getD (some v)
  let b := y.getD (some v)
  by_cases page : Page (Clone G u) a b (some v)
  · have no : ¬ Page G (a.getD u) (b.getD u) u :=
      fun hu => free _ _ u v h hu page edge
    have one := unchanged (old (a.getD u) (b.getD u) h) no a b rfl rfl
    obtain ⟨⟨z,hz⟩,L,hl,hp⟩ := one
    refine ⟨⟨some z,hz⟩,none :: L.map some,by simp; omega,?_⟩
    rintro (_ | w) hw
    · simp
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨w,hp w hw,rfl⟩)
  exact unchanged ((clone_books u irr sym old hr).2.2 a b h) page x y rfl rfl

private theorem enumStep {L : List V} (nd : L.Nodup) (all : ∀ x, x ∈ L) :
    (none :: L.map some).Nodup ∧ ∀ x, x ∈ (none :: L.map some) := by
  constructor
  · exact List.pairwise_cons.mpr ⟨by simp,List.pairwise_map.mpr
      (List.Pairwise.imp (by simp) nd)⟩
  rintro (_ | y)
  · simp
  exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨y,all y,rfl⟩)

theorem pair_growth {G : V → V → Prop} {u v : V} {r : Nat} {L : List V}
    (hr : 2 ≤ r) (free : Free G) (edge : G u v)
    (nd : L.Nodup) (all : ∀ x, x ∈ L)
    (irr : ∀ x, ¬ G x x) (sym : ∀ {x y}, G x y → G y x)
    (old : ∀ x y, G x y → Book G (r-1) x y) (k : Nat) :
    Realized (L.length+2*k) (r+k)
      (arcs G L + 2*k*(deg G L u + deg G L v + k)) := by
  induction k generalizing V r with
  | zero =>
    simp only [Nat.mul_zero,Nat.zero_mul,Nat.add_zero]
    exact ⟨V,L,G,rfl,nd,all,irr,fun {_ _} => sym,old,rfl⟩
  | succ k ih =>
    obtain ⟨nd₁,all₁⟩ := enumStep nd all
    obtain ⟨nd₂,all₂⟩ := enumStep nd₁ all₁
    obtain ⟨i,s,_⟩ := clone_books u irr sym old hr
    let H := Clone (Clone G u) (some v)
    have a : H (some (some u)) (some (some v)) := edge
    have b := ih (r := r+1) (by omega) (liftFree (liftFree free u) (some v)) a
      nd₂ all₂ (fun x => irr _) (fun {_ _} => sym)
      (by rw [Nat.add_sub_cancel]; exact doubleBook hr free edge irr sym old)
    unfold H at b
    rw [clone_count _ _ _ i (fun {_ _} => s _ _),clone_count _ _ _ irr sym] at b
    simp only [List.length_cons,List.length_map,cloneDegree,Option.getD_some,Clone,
      irr,edge,sym edge,if_true,if_false] at b
    rw [show L.length + 1 + 1 + 2*k = L.length + 2*(k+1) by omega,
      show r+1+k = r+(k+1) by omega] at b
    apply (show ∀ {x y}, Realized (L.length+2*(k+1)) (r+(k+1)) x → x = y → Realized (L.length+2*(k+1)) (r+(k+1)) y from fun h eq => eq ▸ h) b
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
    <;> omega


open Classical

private def total (L : List V) (f : V → Nat) := (L.map f).sum

private theorem plus (L : List V) (f g : V → Nat) :
    total L (fun x => f x + g x) = total L f + total L g := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    simp only [total,List.map_cons,List.sum_cons] at *
    omega

private theorem swap (L T : List V) (f : V → V → Nat) :
    total L (fun x => total T (f x)) = total T (fun y => total L (fun x => f x y)) := by
  induction L with
  | nil =>
    induction T with
    | nil => rfl
    | cons y T ih => simp [total] at * <;> assumption
  | cons x L ih =>
    change total T (f x) + total L (fun a => total T (f a)) =
      total T (fun y => f x y + total L (fun a => f a y))
    rw [plus,ih]

private theorem scale (L : List V) (f : V → Nat) (a : Nat) :
    total L (fun x => a*f x) = a*total L f := by
  induction L with
  | nil => simp [total]
  | cons x L ih =>
    simp only [total,List.map_cons,List.sum_cons,Nat.mul_add] at *
    rw [ih]

private theorem monoTotal {f g : V → Nat} (L : List V) (h : ∀ x, f x ≤ g x) :
    total L f ≤ total L g := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons x L ih => exact Nat.add_le_add (h x) ih

private theorem countWeight (G : V → V → Prop) (x : V) (L : List V) (a : Nat) :
    total L (fun y => if G x y then a else 0) = a * deg G L x := by
  induction L with
  | nil => simp [total,deg]
  | cons y L ih =>
    simp only [total,deg,List.map_cons,List.sum_cons,List.countP_cons,
      decide_eq_true_eq,Nat.mul_add] at *
    by_cases h : G x y <;> simp [h,ih,Nat.add_comm]

private theorem cross (a b : Nat) : a*b + b*a ≤ a*a + b*b := by
  rcases Nat.le_total a b with h | h
  · have s := Nat.mul_le_mul_left (b-a) h
    rw [Nat.sub_mul,Nat.sub_mul] at s
    have := Nat.mul_le_mul_right a h
    have := Nat.mul_le_mul_right b h
    omega
  have s := Nat.mul_le_mul_left (a-b) h
  rw [Nat.sub_mul,Nat.sub_mul] at s
  have := Nat.mul_le_mul_right a h
  have := Nat.mul_le_mul_right b h
  omega

private theorem squares (L : List V) (d : V → Nat) :
    total L d * total L d ≤ L.length * total L (fun x => d x * d x) := by
  let s := fun x => d x*d x
  have c (a : Nat) : total L (fun _ => a) = L.length*a := by
    induction L with
    | nil => simp [total]
    | cons x L ih =>
      simp only [total,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul] at ih ⊢
      omega
  have h := monoTotal (f := fun x => total L (fun y => d x*d y + d y*d x))
    (g := fun x => total L (fun y => s x + s y)) L
    (fun x => monoTotal L (fun y => cross (d x) (d y)))
  have row (x : V) : total L (fun y => d x*d y + d y*d x) =
      total L d * d x + total L d * d x := by
    simp only [Nat.mul_comm (d x)]
    rw [plus]
    have e : total L (fun y => d y*d x) = total L d*d x := by
      simp only [Nat.mul_comm _ (d x)]
      exact scale L d (d x)
    rw [e]
  have row' (x : V) : total L (fun y => s x + s y) = L.length*s x + total L s := by
    rw [plus,c]
  simp only [row,row'] at h
  rw [plus,plus,scale,scale,c] at h
  change total L d * total L d ≤ L.length * total L s
  omega

theorem heavy_edge {G : V → V → Prop} {L : List V}
    (sym : ∀ {x y}, G x y → G y x) (hn : 0 < L.length) (hm : 0 < arcs G L) :
    ∃ u v, G u v ∧ 2*arcs G L ≤ L.length*(deg G L u + deg G L v) := by
  let d := deg G L
  let m := arcs G L
  let M := (2*m-1)/L.length
  apply Classical.byContradiction
  intro bad
  have cap (x y : V) (h : G x y) : d x + d y ≤ M := by
    apply (Nat.le_div_iff_mul_le hn).mpr
    rw [Nat.mul_comm]
    have a : ¬ 2*m ≤ L.length*(d x+d y) := fun z => bad ⟨x,y,h,z⟩
    omega
  let w := fun x y => if G x y then d x else 0
  have row (x : V) : total L (w x) = d x*d x := countWeight G x L (d x)
  have h (x : V) : total L (w x) + total L (fun y => w y x) ≤ M*d x := by
    rw [← plus,← show total L (fun y => if G x y then M else 0) = M*d x from
      countWeight G x L M]
    apply monoTotal
    intro y
    by_cases e : G x y
    · simpa [w,e,sym e] using cap x y e
    have a : ¬ G y x := fun z => e (sym z)
    simp [w,e,a]
  have b := monoTotal L h
  rw [plus,scale,← swap L L w] at b
  simp only [row] at b
  have s := squares L d
  have t := Nat.mul_le_mul_left L.length b
  rw [Nat.mul_add,← Nat.mul_assoc L.length M] at t
  have lim := Nat.mul_div_le (2*m-1) L.length
  change L.length*M ≤ 2*m-1 at lim
  have z := Nat.mul_lt_mul_of_pos_right (show L.length*M < 2*m by omega) hm
  rw [Nat.mul_assoc 2] at z
  change L.length*M*total L d < 2*(total L d * total L d) at z
  omega


theorem half_cost {G : V → V → Prop} {r p q : Nat} {L : List V}
    (hr : 2 ≤ r) (free : Free G) (hn : 0 < L.length) (hm : 0 < arcs G L)
    (nd : L.Nodup) (all : ∀ x, x ∈ L)
    (irr : ∀ x, ¬ G x x) (sym : ∀ {x y}, G x y → G y x)
    (old : ∀ x y, G x y → Book G (r-1) x y)
    (hq : 4*p ≤ q) (dense : 2*p*L.length*L.length ≤ q*arcs G L) (k : Nat) :
    2*p*(L.length+2*k)*(L.length+2*k) ≤ q*A (r+k) (L.length+2*k) := by
  obtain ⟨u,v,e,ds⟩ := heavy_edge (G := G) sym hn hm
  have h := pair_growth hr free e nd all irr sym old k
  apply Nat.le_trans _ (Nat.mul_le_mul_left q ((maximum_A _ _).2 _ h))
  let n := L.length
  let D := deg G L u + deg G L v
  have a := Nat.mul_le_mul_left q ds
  rw [Nat.mul_left_comm q 2, Nat.mul_left_comm q L.length,
    Nat.mul_comm L.length (q*_)] at a
  have b : 2*(2*p*n) ≤ q*D := by
    apply Nat.le_of_mul_le_mul_right _ hn
    rw [Nat.mul_assoc 2 (2*p*n)]
    unfold n D
    omega
  have c : 2*p*(2*k) ≤ q*k := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right k (by omega)
  have f := Nat.mul_le_mul_left (2*k) (Nat.add_le_add b c)
  change 2*p*(n+2*k)*(n+2*k) ≤ q*(arcs G L + 2*k*(D+k))
  rw [Nat.mul_add q, Nat.mul_left_comm q (2*k), Nat.mul_add q D,
    Nat.mul_add (2*p) n, Nat.add_mul, Nat.mul_add (2*p*n),
    Nat.mul_add (2*p*(2*k)), Nat.mul_right_comm (2*p) (2*k) n]
  rw [Nat.mul_add (2*k),Nat.mul_comm (2*k) (2*(2*p*n)),
    Nat.mul_comm (2*k) (2*p*(2*k)), Nat.mul_assoc 2 (2*p*n)] at f
  change 2*p*n*n ≤ q*arcs G L at dense
  omega

#print axioms three_density
#print axioms offset_density
#print axioms jump_shadow
#print axioms pair_growth
#print axioms heavy_edge
#print axioms half_cost
end Erdos600

#check List.finRange
#check List.nodup_finRange
#check List.mem_finRange
#check List.length_finRange
#check List.nodup_append
#check List.Nodup.map
#check List.countP_append
#check List.sum_append
#check List.pairwise_append
#check Nat.sqrt
#check Nat.sqrt_le
#check Nat.lt_succ_sqrt
