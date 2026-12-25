module
public import Gap

@[expose] public section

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
      irr,edge,sym edge,ite_true,ite_false] at b
    rw [show L.length + 1 + 1 + 2*k = L.length + 2*(k+1) by omega,
      show r+1+k = r+(k+1) by omega] at b
    apply (show ∀ {x y}, Realized (L.length+2*(k+1)) (r+(k+1)) x → x = y → Realized (L.length+2*(k+1)) (r+(k+1)) y from fun h eq => eq ▸ h) b
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
    <;> omega


open Classical

def total (L : List V) (f : V → Nat) := (L.map f).sum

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

private theorem cross_le (a b : Nat) : a*b + b*a ≤ a*a + b*b := by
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
    (fun x => monoTotal L (fun y => cross_le (d x) (d y)))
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


namespace Prism
noncomputable section

def U (n : Nat) := Classical.choose (enumeration n)
def elems (n : Nat) : List (U n) := Classical.choose (Classical.choose_spec (enumeration n))
theorem spec (n : Nat) : (elems n).length = n ∧ (elems n).Nodup ∧ ∀ x, x ∈ elems n :=
  Classical.choose_spec (Classical.choose_spec (enumeration n))
theorem size (n : Nat) : (elems n).length = n := (spec n).1
private theorem point {n : Nat} (h : 0 < n) : Nonempty (U n) := by
  obtain ⟨x,_⟩ := List.exists_mem_of_ne_nil (elems n) (by intro e; have := size n; simp [e] at this; omega)
  exact ⟨x⟩
theorem cat (l t : List Nat) : (l++t).sum = l.sum + t.sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih,Nat.add_assoc]

abbrev I := Fin 9
abbrev X (w : I → Nat) := (i : I) × U (w i)

def adj (i j : I) : Bool :=
  i != j && ((i.val % 3 == j.val % 3) ||
    (i.val < 6 && i.val / 3 == j.val / 3))

set_option maxHeartbeats 4000000 in
private theorem checkDesign : ∀ i j : I, adj i j = true →
    i ≠ j ∧ adj j i = true ∧
    ¬ ∀ z : I, ¬ ∀ t : I, (adj i t = true ∧ adj j t = true) ↔ t = z := by
  decide

private theorem design (i j : I) (h : adj i j = true) :
    i ≠ j ∧ adj j i = true ∧
    ∃ z : I, ∀ t : I, (adj i t = true ∧ adj j t = true) ↔ t = z := by
  obtain ⟨a,b,c⟩ := checkDesign i j h
  exact ⟨a,b,Classical.byContradiction (fun no => c (fun z hz => no ⟨z,hz⟩))⟩

def rel {w : I → Nat} (x y : X w) : Prop := adj x.1 y.1 = true

def block (w : I → Nat) (i : I) : List (X w) :=
  (elems (w i)).map (fun x => ⟨i,x⟩)

theorem mem {w : I → Nat} (i : I) (x : X w) : x ∈ block w i ↔ x.1 = i := by
  rcases x with ⟨j,x⟩
  constructor
  · intro h
    obtain ⟨z,_,e⟩ := List.mem_map.mp h
    exact congrArg Sigma.fst e.symm
  intro h
  change j = i at h
  subst j
  exact List.mem_map.mpr ⟨x,(spec _).2.2 x,rfl⟩

private theorem nd (w : I → Nat) (i : I) : (block w i).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp _ (spec _).2.1
  intro a b ne h
  cases h
  exact ne rfl

def verts (w : I → Nat) (l : List I) : List (X w) :=
  l.flatMap (block w)

private theorem has {w : I → Nat} (x : X w) (l : List I) :
    x ∈ verts w l ↔ x.1 ∈ l := by
  simp [verts,mem]

theorem distinct (w : I → Nat) (l : List I) (h : l.Nodup) :
    (verts w l).Nodup := by
  induction l with
  | nil => exact .nil
  | cons i l ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp h
    change (block w i ++ verts w l).Nodup
    apply List.pairwise_append.mpr
    refine ⟨nd w i,ih b,?_⟩
    intro x hx y hy e
    subst y
    exact a ((mem i x).mp hx ▸ (has x l).mp hy)

private theorem books {w : I → Nat} {a : Nat} (pos : ∀ i, 0 < w i)
    (cap : ∀ i, w i ≤ a) (x y : X w) (e : rel x y) : Book rel a x y := by
  obtain ⟨_,_,z,h⟩ := design x.1 y.1 e
  refine ⟨⟨⟨z,Classical.choice (point (pos z))⟩,(h z).mpr rfl⟩,block w z,?_,?_⟩
  · simpa [block,size] using cap z
  exact fun t ht => (mem z t).mpr ((h t.1).mp ht)

def labels : List I := [0,1,2,3,4,5,6,7,8]

def degree (w : I → Nat) (i : I) (l : List I) :=
  (l.map (fun j => if adj i j then w j else 0)).sum

private theorem row {w : I → Nat} (x : X w) (l : List I) :
    deg rel (verts w l) x = degree w x.1 l := by
  have part (i : I) : deg rel (block w i) x = if adj x.1 i then w i else 0 := by
    have aux (t : List (U (w i))) :
        deg rel (t.map (fun z => (⟨i,z⟩ : X w))) x =
          if adj x.1 i then t.length else 0 := by
      induction t with
      | nil => simp [deg]
      | cons z t ih =>
        simp only [deg,List.map_cons,List.countP_cons,decide_eq_true_eq,
          List.length_cons,rel] at ih ⊢
        rw [ih]
        split <;> simp_all
    simpa [block,size] using aux (elems (w i))
  induction l with
  | nil => rfl
  | cons i l ih =>
    change deg rel (block w i ++ verts w l) x =
      (if adj x.1 i then w i else 0) + degree w x.1 l
    rw [← part,← ih]
    exact List.countP_append

private theorem arcsFormula (w : I → Nat) (l : List I) :
    (verts w l |>.map (deg rel (verts w labels))).sum =
      (l.map (fun i => w i * degree w i labels)).sum := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have aux (t : List (U (w i))) :
        ((t.map (fun z => (⟨i,z⟩ : X w))).map (deg rel (verts w labels))).sum =
          t.length * degree w i labels := by
      induction t with
      | nil => simp
      | cons z t h =>
        simp only [List.map_cons,List.sum_cons,row,List.length_cons,Nat.add_mul,Nat.one_mul]
        rw [h,Nat.add_comm]
    simp only [verts,List.flatMap_cons,List.map_append,cat,List.map_cons,
      List.sum_cons] at ih ⊢
    rw [ih]
    simpa [block,size,verts] using congrArg (fun z => z + (l.map (fun j => w j * degree w j labels)).sum)
      (aux (elems (w i)))

def weight (a b h : Nat) (i : I) : Nat :=
  if i.val < 3 then a else if i.val < 6 then b else if i.val = 6 then h+1 else 1

set_option maxHeartbeats 2000000 in
theorem witness {a b h : Nat} (hb : 0 < b) (ba : b ≤ a) (ha : h+1 ≤ a) :
    let w := weight a b h
    let L := verts w labels
    L.length = 3*a+3*b+h+3 ∧ L.Nodup ∧ (∀ x, x ∈ L) ∧
    (∀ x : X w, ¬ rel x x) ∧ (∀ x y : X w, rel x y → rel y x) ∧
    (∀ x y : X w, rel x y → Book rel a x y) ∧
    arcs rel L = 2*(3*(a*a+b*b+a*b)+(h+3)*(a+b)) := by
  try dsimp only
  let w := weight a b h
  have pos : ∀ i, 0 < w i := by intro i; unfold w weight; split <;> first | omega | (split <;> first | omega | (split <;> omega))
  have cap : ∀ i, w i ≤ a := by intro i; unfold w weight; split <;> first | omega | (split <;> first | omega | (split <;> omega))
  refine ⟨?_,distinct w labels (by decide),?_,?_,?_,?_,?_⟩
  · simp only [verts,labels,List.flatMap_cons,List.flatMap_nil,List.length_append,
      block,List.length_map,size,List.length_nil]
    change a+(a+(a+(b+(b+(b+((h+1)+(1+(1+0)))))))) = _
    omega
  · intro x
    exact (has x labels).mpr ((by decide : ∀ i : I, i ∈ labels) x.1)
  · intro x e
    exact (design _ _ e).1 rfl
  · intro x y e
    exact (design _ _ e).2.1
  · exact books pos cap
  unfold arcs
  rw [arcsFormula]
  change (a*(0+(a+(a+(b+(0+(0+((h+1)+(0+(0+0))))))))) + (a*(a+(0+(a+(0+(b+(0+(0+(1+(0+0))))))))) + (a*(a+(a+(0+(0+(0+(b+(0+(0+(1+0))))))))) + (b*(a+(0+(0+(0+(b+(b+((h+1)+(0+(0+0))))))))) + (b*(0+(a+(0+(b+(0+(b+(0+(1+(0+0))))))))) + (b*(0+(0+(a+(b+(b+(0+(0+(0+(1+0))))))))) + ((h+1)*(a+(0+(0+(b+(0+(0+(0+(0+(0+0))))))))) + (1*(0+(a+(0+(0+(b+(0+(0+(0+(0+0))))))))) + (1*(0+(0+(a+(0+(0+(b+(0+(0+(0+0))))))))) + 0))))))))) = _
  simp only [Nat.mul_add,Nat.add_mul,Nat.zero_mul,Nat.mul_zero,Nat.one_mul,Nat.mul_one,
    Nat.mul_comm b a,Nat.mul_comm a h,Nat.mul_comm b h]
  omega


theorem prism_graph {a b h : Nat} (hb : 0 < b) (ba : b ≤ a) (ha : h+1 ≤ a) :
    Realized (3*a+3*b+h+3) (a+1)
      (2*(3*(a*a+b*b+a*b)+(h+3)*(a+b))) := by
  obtain ⟨len,nd,all,i,s,p,m⟩ := witness hb ba ha
  exact ⟨_,_,_,len,nd,all,i,fun {_ _} => s _ _,by rw [Nat.add_sub_cancel]; exact p,m⟩

end
end Prism

private theorem first_square (m : Nat) :
    ∃ s : Nat, m ≤ s*s ∧ ∀ j, j < s → j*j < m := by
  have choose (k : Nat) (ok : m ≤ k*k) :
      ∃ s : Nat, m ≤ s*s ∧ ∀ j, j < s → j*j < m := by
    induction k with
    | zero => exact ⟨0,ok,by omega⟩
    | succ k ih =>
      by_cases h : m ≤ k*k
      · exact ih h
      refine ⟨k+1,ok,fun j hj => ?_⟩
      have a : j ≤ k := by omega
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul a a) (by omega)
  exact choose (m+1) (by rw [Nat.mul_add,Nat.mul_one]; omega)

private theorem room {t : Nat} (ht : 9 ≤ t) :
    ∃ s, 3*t+6 ≤ s*s ∧ s*s ≤ 6*t ∧ s < t := by
  obtain ⟨s,h,prev⟩ := first_square (3*t+6)
  have small : s*s ≤ 6*t := by
    cases s with
    | zero => simp
    | succ x =>
      have p := prev x (by omega)
      rw [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul] at h ⊢
      by_cases a : x ≤ 4
      · have := Nat.mul_le_mul a a
        omega
      have := Nat.mul_le_mul_right x (show 5 ≤ x by omega)
      omega
  refine ⟨s,h,small,?_⟩
  by_cases a : t ≤ s
  · have := Nat.mul_le_mul (Nat.le_trans ht a) a
    omega
  omega

theorem prism_arith {b s h : Nat} (hh : h ≤ 5) (hs : 3*(b+s)+6 ≤ s*s) :
    let a := b+s+s
    (3*a+3*b+h+3)*(3*a+3*b+h+3) ≤ 4*(3*(a*a+b*b+a*b)+(h+3)*(a+b)) := by
  have x := Nat.mul_le_mul_right b hh
  have y := Nat.mul_le_mul_right s hh
  have z := Nat.mul_le_mul hh hh
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm b s,
    Nat.mul_comm b h,Nat.mul_comm s h,Nat.mul_comm b 3,Nat.mul_comm s 3,
    Nat.mul_comm h 3,Nat.mul_left_comm b 3,Nat.mul_left_comm s 3,
    Nat.mul_left_comm h 3] at *
  omega

/-- A fully triangle-covered graph for every order, with square-root overhead. -/
theorem quarter_upper (n : Nat) (hn : 57 ≤ n) :
    ∃ a s m, Realized n (a+1) m ∧ n*n ≤ 2*m ∧ s*s ≤ n ∧ 6*a ≤ n+6*s := by
  let t := (n-3)/6
  let h := (n-3)%6
  have ht : 9 ≤ t := by unfold t; omega
  have hh : h ≤ 5 := by unfold h; omega
  have eq : n = 6*t+h+3 := by unfold t h; omega
  obtain ⟨s,low,high,lt⟩ := room ht
  let b := t-s
  have eb : b+s = t := by unfold b; omega
  let a := b+s+s
  have en : 3*a+3*b+h+3 = n := by unfold a; omega
  have gr := Prism.prism_graph (a := a) (b := b) (h := h)
    (by omega) (by unfold a; omega) (by unfold a; omega)
  rw [en] at gr
  refine ⟨a,s,_,gr,?_,by omega,by unfold a; omega⟩
  have ar := prism_arith hh (show 3*(b+s)+6 ≤ s*s by omega)
  change (3*a+3*b+h+3)*(3*a+3*b+h+3) ≤ 4*(3*(a*a+b*b+a*b)+(h+3)*(a+b)) at ar
  rw [en] at ar
  omega

/- The slack proof of the classical quarter-density book bound. -/
namespace Lower
noncomputable section
open Classical
variable {G : V → V → Prop}

def cnt (L : List V) (p : V → Prop) := L.countP (fun x => decide (p x))

theorem cover {p : V → Prop} (L T : List V) (nd : L.Nodup)
    (sub : ∀ x ∈ L, p x → x ∈ T) : cnt L p ≤ T.length := by
  induction L generalizing T with
  | nil => simp [cnt]
  | cons x L ih =>
    obtain ⟨ne,d⟩ := List.nodup_cons.mp nd
    have a := ih T d (fun y hy => sub y (by simp [hy]))
    by_cases h : p x
    · obtain ⟨s,t,eq⟩ := List.append_of_mem (sub x (by simp) h)
      subst T
      have b := ih (s++t) d (by
        intro y hy py
        have e := sub y (by simp [hy]) py
        have z : y ≠ x := by intro u; subst y; contradiction
        simpa [z] using e)
      simp only [cnt,List.countP_cons,decide_eq_true_eq,h,ite_true,List.length_append,
        List.length_cons] at b ⊢
      omega
    simpa [cnt,List.countP_cons,h] using a

def pg (G : V → V → Prop) (L : List V) (x y : V) := cnt L (Page G x y)
def slack (G : V → V → Prop) (L : List V) (x y : V) :=
  cnt L (fun z => ¬ G x z ∧ ¬ G y z)

private theorem identity (G : V → V → Prop) (L : List V) (x y : V) :
    deg G L x + deg G L y + slack G L x y = L.length + pg G L x y := by
  induction L with
  | nil => rfl
  | cons z L ih =>
    simp only [slack,pg,cnt,deg,Page,List.countP_cons,decide_eq_true_eq,
      List.length_cons] at ih ⊢
    by_cases a : G x z <;> by_cases b : G y z <;> simp [a,b] at ih ⊢ <;> omega

private theorem triangle (G : V → V → Prop) (L : List V) (x y z : V) :
    L.length ≤ slack G L x y + slack G L y z + slack G L z x +
      pg G L x y + pg G L y z + pg G L z x := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons t L ih =>
    simp only [slack,pg,cnt,Page,List.countP_cons,decide_eq_true_eq,
      List.length_cons] at ih ⊢
    by_cases a : G x t <;> by_cases b : G y t <;> by_cases c : G z t <;>
      simp [a,b,c] at ih ⊢ <;> omega

def mass (G : V → V → Prop) (L : List V) (f : V → V → Nat) :=
  total L (fun x => total L (fun y => if G x y then f x y else 0))

private theorem add (G : V → V → Prop) (L : List V) (f g : V → V → Nat) :
    mass G L (fun x y => f x y + g x y) = mass G L f + mass G L g := by
  have a (x y : V) : (if G x y then f x y + g x y else 0) =
      (if G x y then f x y else 0) + (if G x y then g x y else 0) := by
    split <;> simp
  simp only [mass,a,plus]

private theorem bound {f g : V → V → Nat} (L : List V)
    (h : ∀ x y, G x y → f x y ≤ g x y) : mass G L f ≤ mass G L g := by
  apply monoTotal
  intro x
  apply monoTotal
  intro y
  split
  · apply h; assumption
  exact Nat.le_refl _

private theorem factor (G : V → V → Prop) (L : List V) (a : Nat) (f : V → V → Nat) :
    mass G L (fun x y => a*f x y) = a*mass G L f := by
  have h (x y : V) : (if G x y then a*f x y else 0) =
      a*(if G x y then f x y else 0) := by split <;> simp
  simp only [mass,h,scale]

private theorem moment (L : List V) (sym : ∀ {x y}, G x y → G y x)
    : let d := deg G L
      2*total L (fun x => d x*d x) + mass G L (slack G L) ≤
        L.length*total L d + mass G L (pg G L) := by
  let d := deg G L
  have a := bound (G := G) (f := fun x y => d x+d y+slack G L x y)
    (g := fun x y => L.length+pg G L x y) L
    (fun x y _ => Nat.le_of_eq (identity G L x y))
  rw [add,add,add] at a
  have flip : mass G L (fun _ y => d y) = mass G L (fun x _ => d x) := by
    unfold mass
    rw [swap]
    have s (x y : V) : G x y ↔ G y x := ⟨sym,sym⟩
    exact congrArg (total L) (funext (fun x => congrArg (total L)
      (funext (fun y => by rw [s y x]))))
  rw [flip] at a
  have h (f : V → Nat) : mass G L (fun x _ => f x) =
      total L (fun x => f x*d x) := by simp only [mass,countWeight,d]
  rw [h,h,scale] at a
  try dsimp only
  unfold d at a
  omega

private theorem budget (L : List V) (sym : ∀ {x y}, G x y → G y x)
    (dense : L.length*L.length ≤ 2*arcs G L) (hn : 0 < L.length) :
    mass G L (slack G L) ≤ mass G L (pg G L) := by
  let d := deg G L
  have a := moment (G := G) L sym
  change 2*total L (fun x => d x*d x) + mass G L (slack G L) ≤
    L.length*total L d + mass G L (pg G L) at a
  have t := squares L d
  have u := Nat.mul_le_mul_right (total L d) dense
  change L.length*L.length*total L d ≤ 2*total L d*total L d at u
  rw [Nat.mul_assoc,Nat.mul_assoc 2] at u
  have v : L.length*total L d ≤ 2*total L (fun x => d x*d x) := by
    apply Nat.le_of_mul_le_mul_left _ hn
    rw [Nat.mul_left_comm L.length 2]
    omega
  omega

def cube (L : List V) (f : V → V → V → Nat) :=
  total L (fun x => total L (fun y => total L (f x y)))

private theorem rotate (L : List V) (f : V → V → V → Nat) :
    cube L (fun x y z => f y z x) = cube L f := by
  unfold cube
  rw [swap]
  exact congrArg (total L) (funext (fun y => swap L L (fun x z => f y z x)))

def wt (G : V → V → Prop) (f : V → V → Nat) (x y z : V) :=
  if G x y ∧ G y z ∧ G z x then f x y else 0

private theorem weight_eq (L : List V) (sym : ∀ {x y}, G x y → G y x)
    (f : V → V → Nat) :
    cube L (wt G f) = mass G L (fun x y => f x y * pg G L x y) := by
  unfold cube mass
  apply congrArg (total L)
  funext x
  apply congrArg (total L)
  funext y
  by_cases h : G x y
  · rw [ite_eq_left h]
    have a : wt G f x y = fun z => if Page G x y z then f x y else 0 := by
      funext z
      have s : G z x ↔ G x z := ⟨sym,sym⟩
      by_cases a : G x z <;> by_cases b : G y z <;> simp [wt,h,Page,s,a,b]
    rw [a]
    exact countWeight (fun _ z => Page G x y z) x L (f x y)
  rw [ite_eq_right h]
  have zero : wt G f x y = fun _ => 0 := by funext z; simp [wt,h]
  rw [zero]
  clear h
  induction L with
  | nil => rfl
  | cons z L ih => simp [total] at * <;> assumption

private theorem triangle_sum (G : V → V → Prop) (L : List V) (b : Nat)
    (cap : ∀ x y, G x y → pg G L x y ≤ b) :
    cube L (wt G (fun _ _ => L.length)) ≤
      3*cube L (wt G (slack G L)) + 3*cube L (wt G (fun _ _ => b)) := by
  let w := wt G (slack G L)
  let v := wt G (fun _ _ => b)
  let f := fun x y z => w x y z + w y z x + w z x y + v x y z + v y z x + v z x y
  have t : cube L (wt G (fun _ _ => L.length)) ≤ cube L f := by
    apply monoTotal
    intro x
    apply monoTotal
    intro y
    apply monoTotal
    intro z
    unfold wt
    split
    · rename_i h
      obtain ⟨a,c,d⟩ := h
      have := triangle G L x y z
      have := cap x y a
      have := cap y z c
      have := cap z x d
      simp only [f,w,v,wt,a,c,d,and_self,ite_true]
      omega
    exact Nat.zero_le _
  have rot (g : V → V → V → Nat) :
      cube L (fun x y z => g z x y) = cube L g :=
    Eq.trans (rotate L (fun x y z => g y z x)) (rotate L g)
  have sum (g k : V → V → V → Nat) :
      cube L (fun x y z => g x y z + k x y z) = cube L g + cube L k := by
    simp only [cube,plus]
  unfold f at t
  rw [sum,sum,sum,sum,sum,rot w,rotate L w,rot v,rotate L v] at t
  change _ ≤ 3*cube L w + 3*cube L v
  omega

theorem quarter_lower {n b m : Nat} (hn : 0 < n) (gr : Realized n (b+1) m)
    (den : n*n ≤ 2*m) : n ≤ 6*b := by
  obtain ⟨V,L,G,rfl,nd,all,_,sym,old,rfl⟩ := gr
  rw [Nat.add_sub_cancel] at old
  have cap (x y : V) (e : G x y) : pg G L x y ≤ b := by
    obtain ⟨_,T,h,c⟩ := old x y e
    exact Nat.le_trans (cover L T nd (fun z _ => c z)) h
  have pos : 0 < mass G L (pg G L) := by
    have a := bound (G := G) (f := fun _ _ => 1) (g := pg G L) L (by
      intro x y e
      obtain ⟨z,h⟩ := (old x y e).1
      have u : pg G L x y ≠ 0 := by
        intro he
        have no := List.countP_eq_zero.mp (show L.countP (fun t => decide (Page G x y t)) = 0 from he)
        simpa [h] using no z (all z)
      change 1 ≤ pg G L x y
      omega)
    have eq : mass G L (fun _ _ => 1) = arcs G L := by
      simp only [mass,countWeight,Nat.one_mul] <;> rfl
    rw [eq] at a
    have := Nat.mul_pos hn hn
    omega
  have t := triangle_sum G L b cap
  rw [weight_eq (G := G) L sym,weight_eq (G := G) L sym,weight_eq (G := G) L sym,factor,factor] at t
  have h := bound (G := G) (f := fun x y => slack G L x y * pg G L x y)
    (g := fun x y => b * slack G L x y) L
    (fun x y e => by try dsimp only; rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (cap x y e))
  rw [factor] at h
  have lim := Nat.mul_le_mul_left b (budget (G := G) L sym den hn)
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [Nat.mul_assoc 6]
  omega

/-- Ordered triangle incidences with a fourth vertex seeing all three
triangle vertices or none. This is the undivided induced-four-set slack. -/
def uniformBits (G : V → V → Prop) (x y z t : V) : Prop :=
  (G x t ↔ G y t) ∧ (G y t ↔ G z t)

def fourRows (G : V → V → Prop) (L : List V) (x y z : V) :=
  cnt L (uniformBits G x y z)

def fourSlack (G : V → V → Prop) (L : List V) :=
  cube L (fun x y z => if G x y ∧ G y z ∧ G z x then fourRows G L x y z else 0)

theorem triangle_slack_eq (G : V → V → Prop) (L : List V) (x y z : V) :
    L.length+2*fourRows G L x y z =
      slack G L x y + slack G L y z + slack G L z x +
      pg G L x y + pg G L y z + pg G L z x := by
  induction L with
  | nil => rfl
  | cons t L ih =>
    simp only [fourRows,uniformBits,slack,pg,cnt,Page,List.countP_cons,
      decide_eq_true_eq,List.length_cons] at ih ⊢
    by_cases a : G x t <;> by_cases b : G y t <;> by_cases c : G z t <;>
      simp [a,b,c] at ih ⊢ <;> omega

private theorem triangle_four_exact (G : V → V → Prop) (L : List V) :
    cube L (wt G (fun _ _ => L.length)) + 2*fourSlack G L =
      3*cube L (wt G (slack G L)) + 3*cube L (wt G (pg G L)) := by
  let w := wt G (slack G L)
  let v := wt G (pg G L)
  let u := fun x y z => if G x y ∧ G y z ∧ G z x then fourRows G L x y z else 0
  let f := fun x y z => w x y z + w y z x + w z x y + v x y z + v y z x + v z x y
  have t : cube L (fun x y z => wt G (fun _ _ => L.length) x y z + 2*u x y z) =
      cube L f := by
    unfold cube
    apply congrArg (total L)
    funext x
    apply congrArg (total L)
    funext y
    apply congrArg (total L)
    funext z
    have h := triangle_slack_eq G L x y z
    by_cases a : G x y <;> by_cases b : G y z <;> by_cases c : G z x <;>
      simp [f,w,v,u,wt,a,b,c] <;> omega
  have rot (g : V → V → V → Nat) :
      cube L (fun x y z => g z x y) = cube L g :=
    Eq.trans (rotate L (fun x y z => g y z x)) (rotate L g)
  have sum (g k : V → V → V → Nat) :
      cube L (fun x y z => g x y z + k x y z) = cube L g + cube L k := by
    simp only [cube,plus]
  have fac (g : V → V → V → Nat) : cube L (fun x y z => 2*g x y z) = 2*cube L g := by
    simp only [cube,scale]
  rw [sum,fac] at t
  unfold f at t
  rw [sum,sum,sum,sum,sum,rot w,rotate L w,rot v,rotate L v] at t
  change cube L (wt G (fun _ _ => L.length)) + 2*fourSlack G L =
    _ at t
  change cube L (wt G (fun _ _ => L.length)) + 2*fourSlack G L =
      3*cube L w + 3*cube L v
  omega

private theorem triangle_exact (G : V → V → Prop) (L : List V) :
    cube L (wt G (fun _ _ => L.length)) ≤
      3*cube L (wt G (slack G L)) + 3*cube L (wt G (pg G L)) := by
  let w := wt G (slack G L)
  let v := wt G (pg G L)
  let f := fun x y z => w x y z + w y z x + w z x y + v x y z + v y z x + v z x y
  have t : cube L (wt G (fun _ _ => L.length)) ≤ cube L f := by
    apply monoTotal
    intro x
    apply monoTotal
    intro y
    apply monoTotal
    intro z
    unfold wt
    split
    · rename_i h
      obtain ⟨a,c,d⟩ := h
      have := triangle G L x y z
      simp only [f,w,v,wt,a,c,d,and_self,ite_true]
      omega
    exact Nat.zero_le _
  have rot (g : V → V → V → Nat) :
      cube L (fun x y z => g z x y) = cube L g :=
    Eq.trans (rotate L (fun x y z => g y z x)) (rotate L g)
  have sum (g k : V → V → V → Nat) :
      cube L (fun x y z => g x y z + k x y z) = cube L g + cube L k := by
    simp only [cube,plus]
  unfold f at t
  rw [sum,sum,sum,sum,sum,rot w,rotate L w,rot v,rotate L v] at t
  change _ ≤ 3*cube L w + 3*cube L v
  omega


/-- Oriented triangle incidences lost to edges below the book cap. -/
def loss (G : V → V → Prop) (L : List V) (b : Nat) :=
  mass G L (fun x y => (b - pg G L x y)*pg G L x y)

theorem retained {L : List V} {b : Nat} (sym : ∀ {x y}, G x y → G y x)
    (nd : L.Nodup) (hn : 0 < L.length) (den : L.length*L.length ≤ 2*arcs G L)
    (old : ∀ x y, G x y → Book G b x y) :
    L.length*mass G L (pg G L) + 3*loss G L b ≤ 6*b*mass G L (pg G L) := by
  have cap (x y : V) (e : G x y) : pg G L x y ≤ b := by
    obtain ⟨_,T,h,c⟩ := old x y e
    exact Nat.le_trans (cover L T nd (fun z _ => c z)) h
  have t := triangle_exact G L
  rw [weight_eq (G := G) L sym,weight_eq (G := G) L sym,weight_eq (G := G) L sym,factor] at t
  have h := bound (G := G) (f := fun x y => slack G L x y * pg G L x y)
    (g := fun x y => b * slack G L x y) L
    (fun x y e => by try dsimp only; rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (cap x y e))
  rw [factor] at h
  have lim := Nat.mul_le_mul_left b (budget (G := G) L sym den hn)
  have extra := bound (G := G)
    (f := fun x y => pg G L x y * pg G L x y + (b - pg G L x y)*pg G L x y)
    (g := fun x y => b * pg G L x y) L (by
      intro x y e
      try dsimp only
      rw [← Nat.add_mul,Nat.add_sub_of_le (cap x y e)]
      exact Nat.le_refl _)
  rw [add,factor] at extra
  unfold loss
  rw [Nat.mul_assoc 6]
  omega

private theorem part_le {f : V → Nat} {x : V} {l : List V} (h : x ∈ l) : f x ≤ total l f := by
  induction l with
  | nil => contradiction
  | cons y l ih =>
    change f x ≤ f y + total l f
    rcases List.mem_cons.mp h with rfl | a
    · omega
    have := ih a
    omega

/-- Keep the degree-second-moment slack as well as the page deficit.
The earlier retained bound follows by discarding this extra slack. -/
theorem retained_with_four_degree {L : List V} {b : Nat}
    (sym : ∀ {x y}, G x y → G y x) (nd : L.Nodup)
    (old : ∀ x y, G x y → Book G b x y) :
    L.length * mass G L (pg G L) + 2*fourSlack G L + 3*loss G L b +
        6*b*(L.map (fun x => deg G L x * deg G L x)).sum ≤
      6*b*mass G L (pg G L) + 3*b*(L.length*arcs G L) ∧
      mass G L (pg G L) ≤ b*arcs G L := by
  have cap (x y : V) (e : G x y) : pg G L x y ≤ b := by
    obtain ⟨_,T,h,c⟩ := old x y e
    exact Nat.le_trans (cover L T nd (fun z _ => c z)) h
  let n := L.length
  let A := arcs G L
  let T := mass G L (pg G L)
  let Z := mass G L (slack G L)
  let Q := (L.map (fun x => deg G L x * deg G L x)).sum
  let P := loss G L b
  have t := triangle_four_exact G L
  rw [weight_eq (G := G) L sym,weight_eq (G := G) L sym,
    weight_eq (G := G) L sym,factor] at t
  change n*T + 2*fourSlack G L = 3*mass G L (fun x y => slack G L x y*pg G L x y) +
    3*mass G L (fun x y => pg G L x y*pg G L x y) at t
  have h := bound (G := G) (f := fun x y => slack G L x y * pg G L x y)
    (g := fun x y => b * slack G L x y) L
    (fun x y e => by try dsimp only; rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (cap x y e))
  rw [factor] at h
  change mass G L (fun x y => slack G L x y * pg G L x y) ≤ b*Z at h
  have h3 := Nat.mul_le_mul_left 3 h
  rw [← Nat.mul_assoc] at h3
  have extra := bound (G := G)
    (f := fun x y => pg G L x y * pg G L x y + (b-pg G L x y)*pg G L x y)
    (g := fun x y => b * pg G L x y) L (by
      intro x y e
      try dsimp only
      rw [← Nat.add_mul,Nat.add_sub_of_le (cap x y e)]
      exact Nat.le_refl _)
  rw [add,factor] at extra
  change mass G L (fun x y => pg G L x y*pg G L x y) + P ≤ b*T at extra
  have extra3 := Nat.mul_le_mul_left 3 extra
  rw [Nat.mul_add, ← Nat.mul_assoc 3 b T] at extra3
  have mo := moment (G := G) L sym
  change 2*Q+Z ≤ n*A+T at mo
  have mo3 : 6*b*Q + 3*b*Z ≤ 3*b*(n*A)+3*b*T := by
    calc
      _ = (3*b)*(2*Q+Z) := by
        rw [Nat.mul_add,← Nat.mul_assoc,show 3*b*2=6*b by omega]
      _ ≤ (3*b)*(n*A+T) := Nat.mul_le_mul_left _ mo
      _ = _ := Nat.mul_add _ _ _
  have twice : 6*b*T = 3*b*T+3*b*T := by
    rw [show 6*b=3*b+3*b by omega,Nat.add_mul]
  refine ⟨?_,?_⟩
  · change n*T+2*fourSlack G L+3*P+6*b*Q ≤ 6*b*T+3*b*(n*A)
    rw [twice]
    omega
  · have h0 := bound (G := G) (f := pg G L) (g := fun _ _ => b) L cap
    have fac := factor G L b (fun _ _ => 1)
    simp only [Nat.mul_one] at fac
    have one : mass G L (fun _ _ => 1) = arcs G L := by
      simp only [mass,countWeight,Nat.one_mul] <;> rfl
    rw [one] at fac
    rwa [fac] at h0

/-- The degree and page bound alone, obtained by discarding the
nonnegative ordered induced-four-set slack. -/
theorem retained_with_degree {L : List V} {b : Nat}
    (sym : ∀ {x y}, G x y → G y x) (nd : L.Nodup)
    (old : ∀ x y, G x y → Book G b x y) :
    L.length * mass G L (pg G L) + 3*loss G L b +
        6*b*(L.map (fun x => deg G L x * deg G L x)).sum ≤
      6*b*mass G L (pg G L) + 3*b*(L.length*arcs G L) ∧
      mass G L (pg G L) ≤ b*arcs G L := by
  obtain ⟨h,cap⟩ := retained_with_four_degree (G := G) sym nd old
  exact ⟨by omega,cap⟩

/-- A covered edge's missing pages are paid by its page loss. -/
theorem loss_covers_missing {L : List V} {b : Nat}
    (nd : L.Nodup) (all : ∀ x, x ∈ L)
    (old : ∀ x y, G x y → Book G b x y) :
    b*arcs G L ≤ mass G L (pg G L) + loss G L b := by
  have t := bound (G := G) (f := fun _ _ => b)
    (g := fun x y => pg G L x y + (b-pg G L x y)*pg G L x y) L (by
      intro x y e
      obtain ⟨⟨w,hw⟩,T,h,c⟩ := old x y e
      have cap : pg G L x y ≤ b := Nat.le_trans (cover L T nd (fun i _ => c i)) h
      have pos : pg G L x y ≠ 0 := by
        intro he
        have no := List.countP_eq_zero.mp (show L.countP (fun t => decide (Page G x y t)) = 0 from he)
        simpa [hw] using no w (all w)
      have m := Nat.mul_le_mul_left (b-pg G L x y) (show 1 ≤ pg G L x y by omega)
      rw [Nat.mul_one] at m
      change b ≤ pg G L x y + (b-pg G L x y)*pg G L x y
      omega)
  rw [add] at t
  have fac := factor G L b (fun _ _ => 1)
  simp only [Nat.mul_one] at fac
  have one : mass G L (fun _ _ => 1) = arcs G L := by
      simp only [mass,countWeight,Nat.one_mul] <;> rfl
  rw [one] at fac
  rw [fac] at t
  exact t

/-- A triangle has a same-side edge under every binary vertex partition;
retain this incidence instead of discarding its location. -/
theorem triangle_binary_charge (G : V → V → Prop) (L : List V)
    (sym : ∀ {x y}, G x y → G y x) (p : V → Prop) :
    mass G L (pg G L) ≤
      3*mass G L (fun x y => (if p x ↔ p y then 1 else 0)*pg G L x y) := by
  let w := wt G (fun _ _ => 1)
  let f := fun x y => if p x ↔ p y then 1 else 0
  let v := wt G f
  have h : cube L w ≤ cube L (fun x y z => v x y z+v y z x+v z x y) := by
    apply monoTotal
    intro x
    apply monoTotal
    intro y
    apply monoTotal
    intro z
    by_cases g : G x y ∧ G y z ∧ G z x
    · obtain ⟨a,b,c⟩ := g
      by_cases xh : p x <;> by_cases yh : p y <;> by_cases zh : p z <;>
        simp [w,v,wt,f,a,b,c,xh,yh,zh]
    simp [w,wt,g]
  have rot (g : V → V → V → Nat) :
      cube L (fun x y z => g z x y) = cube L g :=
    Eq.trans (rotate L (fun x y z => g y z x)) (rotate L g)
  have sum (g k : V → V → V → Nat) :
      cube L (fun x y z => g x y z + k x y z) = cube L g + cube L k := by
    simp only [cube,plus]
  rw [sum,sum,rotate L v,rot v] at h
  have one : cube L w = mass G L (pg G L) := by
    change cube L (wt G (fun _ _ => 1)) = _
    rw [weight_eq L sym]
    simp only [Nat.one_mul]
  have vv : cube L v = mass G L (fun x y => f x y*pg G L x y) :=
    weight_eq L sym f
  rw [one,vv] at h
  change mass G L (pg G L) ≤ 3*mass G L (fun x y => f x y*pg G L x y)
  omega

theorem uniform_pages {L : List V} {b : Nat} (sym : ∀ {x y}, G x y → G y x)
    (nd : L.Nodup) (all : ∀ x, x ∈ L) (hn : 0 < L.length)
    (den : L.length*L.length ≤ 2*arcs G L) (eq : L.length = 6*b)
    (old : ∀ x y, G x y → Book G b x y) (x y : V) (e : G x y) :
    pg G L x y = b := by
  have t := retained (G := G) sym nd hn den old
  rw [eq] at t
  have z : loss G L b = 0 := by omega
  let f := fun i j => if G i j then (b-pg G L i j)*pg G L i j else 0
  have k := Nat.le_trans (part_le (f := f x) (all y))
    (part_le (f := fun i => total L (f i)) (all x))
  change f x y ≤ mass G L (fun i j => (b-pg G L i j)*pg G L i j) at k
  change f x y ≤ loss G L b at k
  rw [z] at k
  unfold f at k
  rw [ite_eq_left e] at k
  obtain ⟨⟨w,hw⟩,T,h,c⟩ := old x y e
  have cap : pg G L x y ≤ b := Nat.le_trans (cover L T nd (fun i _ => c i)) h
  have pos : pg G L x y ≠ 0 := by
    intro he
    have no := List.countP_eq_zero.mp (show L.countP (fun t => decide (Page G x y t)) = 0 from he)
    simpa [hw] using no w (all w)
  rcases Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero k) with a | a <;> omega


private theorem strictSquare (a b : Nat) (ne : a ≠ b) : 2*(b*a) < a*a + b*b := by
  rcases Nat.lt_or_gt_of_ne ne with h | h
  · have u := Nat.mul_lt_mul_of_pos_left h (show 0 < b-a by omega)
    rw [Nat.sub_mul,Nat.sub_mul,Nat.mul_comm a b] at u
    have v := Nat.mul_le_mul_right a (Nat.le_of_lt h)
    omega
  have u := Nat.mul_lt_mul_of_pos_left h (show 0 < a-b by omega)
  rw [Nat.sub_mul,Nat.sub_mul,Nat.mul_comm a b] at u
  have v := Nat.mul_le_mul_left b (Nat.le_of_lt h)
  omega

private theorem flat (d : V → Nat) (c : Nat) (L : List V)
    (avg : L.length*c ≤ total L d) (sq : total L (fun x => d x*d x) ≤ c*total L d)
    (x : V) (hx : x ∈ L) : d x = c := by
  have aux (l : List V) :
      2*(c*total l d) + (if ∃ y ∈ l, d y ≠ c then 1 else 0) ≤
        total l (fun y => d y*d y) + c*(l.length*c) := by
    induction l with
    | nil => simp [total]
    | cons y l ih =>
      change 2*(c*(d y + total l d)) + _ ≤
        d y*d y + total l (fun z => d z*d z) + c*((l.length+1)*c)
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_add c (d y),Nat.mul_add c (l.length*c)]
      by_cases ne : d y = c
      · have eq : (∃ z ∈ y::l, d z ≠ c) ↔ (∃ z ∈ l, d z ≠ c) := by simp [ne]
        simp only [eq,ne]
        omega
      have := strictSquare (d y) c ne
      split <;> omega
  apply Classical.byContradiction
  intro no
  have a := aux L
  rw [ite_eq_left (show ∃ y ∈ L, d y ≠ c from ⟨x,hx,no⟩)] at a
  have := Nat.mul_le_mul_left c avg
  omega

theorem regular {L : List V} {b : Nat} (sym : ∀ {x y}, G x y → G y x)
    (nd : L.Nodup) (all : ∀ x, x ∈ L) (hn : 0 < L.length)
    (den : L.length*L.length ≤ 2*arcs G L) (eq : L.length = 6*b)
    (old : ∀ x y, G x y → Book G b x y) (x : V) :
    deg G L x = 3*b := by
  have cap (i j : V) (e : G i j) : pg G L i j ≤ b :=
    Nat.le_of_eq (uniform_pages (G := G) sym nd all hn den eq old i j e)
  have t := triangle_sum G L b cap
  rw [weight_eq (G := G) L sym,weight_eq (G := G) L sym,weight_eq (G := G) L sym,
    factor,factor,eq,Nat.mul_assoc 6] at t
  have h := bound (G := G) (f := fun i j => slack G L i j * pg G L i j)
    (g := fun i j => b * slack G L i j) L
    (fun i j e => by try dsimp only; rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (cap i j e))
  rw [factor] at h
  have rev : mass G L (pg G L) ≤ mass G L (slack G L) :=
    Nat.le_of_mul_le_mul_left (by omega : b*mass G L (pg G L) ≤ b*mass G L (slack G L))
      (by omega)
  have a := moment (G := G) L sym
  try dsimp only at a
  have en : L.length = 2*(3*b) := by omega
  rw [en,Nat.mul_assoc 2 (3*b)] at a
  apply flat (deg G L) (3*b) L _ _ x (all x)
  · change L.length*(3*b) ≤ arcs G L
    rw [← show L.length*(2*(3*b)) = L.length*L.length from congrArg (L.length*·) en.symm,
      Nat.mul_left_comm L.length 2] at den
    omega
  omega


private theorem strictTriangle (G : V → V → Prop) (L : List V) (x y z t : V)
    (ht : t ∈ L) (one : G x t ↔ G y t) (two : G y t ↔ G z t) :
    L.length < slack G L x y + slack G L y z + slack G L z x +
      pg G L x y + pg G L y z + pg G L z x := by
  induction L with
  | nil => contradiction
  | cons u L ih =>
    have low := triangle G L x y z
    rcases List.mem_cons.mp ht with same | h
    · subst u
      simp only [slack,pg,cnt,Page,List.countP_cons,decide_eq_true_eq,
        List.length_cons] at low ⊢
      by_cases a : G x t
      · have b := one.mp a
        have c := two.mp b
        simp [a,b,c] at low ⊢ <;> omega
      have b : ¬ G y t := fun p => a (one.mpr p)
      have c : ¬ G z t := fun p => b (two.mpr p)
      simp [a,b,c] at low ⊢ <;> omega
    have prev := ih h
    simp only [slack,pg,cnt,Page,List.countP_cons,decide_eq_true_eq,
      List.length_cons] at prev ⊢
    by_cases a : G x u <;> by_cases b : G y u <;> by_cases c : G z u <;>
      simp [a,b,c] at prev ⊢ <;> omega

private theorem counted (L : List V) (p : V → Prop) :
    ∃ T : List V, T.length = cnt L p ∧ ∀ x ∈ L, p x → x ∈ T := by
  induction L with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons x L ih =>
    obtain ⟨T,e,h⟩ := ih
    by_cases a : p x
    · refine ⟨x::T,by simp [cnt,List.countP_cons,a] at e ⊢; omega,?_⟩
      intro y hy py
      rcases List.mem_cons.mp hy with rfl | b
      · simp
      exact List.mem_cons_of_mem _ (h y b py)
    refine ⟨T,by simpa [cnt,List.countP_cons,a] using e,?_⟩
    intro y hy py
    rcases List.mem_cons.mp hy with rfl | b
    · contradiction
    exact h y b py

/-- Around any triangle only the six nonconstant adjacency patterns occur.
The two equal-bit classes of each of its three pairs have size b. -/
def Balanced (G : V → V → Prop) (L : List V) (b : Nat) : Prop :=
  (∀ x, deg G L x = 3*b) ∧
  (∀ x y, G x y → pg G L x y = b ∧ slack G L x y = b) ∧
  ∀ x y z, G x y → G y z → G z x → ∀ t, (G x t ↔ G y t) → (G y t ↔ G z t) → False

theorem classify {L : List V} {b : Nat} (sym : ∀ {x y}, G x y → G y x)
    (nd : L.Nodup) (all : ∀ x, x ∈ L) (hn : 0 < L.length) (eq : L.length = 6*b) :
    (L.length*L.length ≤ 2*arcs G L ∧ (∀ x y, G x y → Book G b x y)) ↔
      Balanced G L b := by
  constructor
  · rintro ⟨den,old⟩
    have d := regular (G := G) sym nd all hn den eq old
    have pair (x y : V) (e : G x y) : pg G L x y = b ∧ slack G L x y = b := by
      have p := uniform_pages (G := G) sym nd all hn den eq old x y e
      have v := identity G L x y
      rw [d,d,p,eq] at v
      exact ⟨p,by omega⟩
    refine ⟨d,pair,?_⟩
    intro x y z a c e t i j
    have bad := strictTriangle G L x y z t (all t) i j
    rw [(pair x y a).1,(pair x y a).2,(pair y z c).1,(pair y z c).2,
      (pair z x e).1,(pair z x e).2,eq] at bad
    omega
  rintro ⟨d,pair,_⟩
  constructor
  · have h (l : List V) : (l.map (deg G L)).sum = l.length*(3*b) := by
      induction l with
      | nil => simp
      | cons x l ih =>
        rw [List.map_cons,List.sum_cons,ih,d,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]
    unfold arcs
    rw [h]
    have he : L.length*L.length = 2*(L.length*(3*b)) := by
      calc
        _ = L.length*(2*(3*b)) := congrArg (L.length*·) (by omega)
        _ = _ := Nat.mul_left_comm _ _ _
    exact Nat.le_of_eq he
  intro x y e
  have p := (pair x y e).1
  obtain ⟨T,l,c⟩ := counted L (Page G x y)
  change T.length = pg G L x y at l
  refine ⟨?_,T,by omega,fun z => c z (all z)⟩
  apply Classical.byContradiction
  intro bad
  have zero : pg G L x y = 0 := List.countP_eq_zero.mpr (by
    intro z _
    have no : ¬ Page G x y z := fun a => bad ⟨z,a⟩
    simp [no])
  omega


private theorem evenArcs (F : V → V → Prop) (L : List V)
    (irr : ∀ x, ¬ F x x) (sym : ∀ {x y}, F x y → F y x) :
    arcs F L % 2 = 0 := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    have step (y : V) : deg F (x::L) y = deg F L y + if F x y then 1 else 0 := by
      have a : F y x ↔ F x y := ⟨sym,sym⟩
      simp only [deg,List.countP_cons,decide_eq_true_eq,a]
    have row : deg F (x::L) x = deg F L x := by simp [step,irr]
    have e : arcs F (x::L) = deg F (x::L) x + total L (deg F (x::L)) := rfl
    rw [e,row,show deg F (x::L) = fun y => deg F L y + if F x y then 1 else 0
      from funext step,plus,countWeight,Nat.one_mul]
    change total L (deg F L) % 2 = 0 at ih
    omega

/-- An undirected loopless graph has an even oriented edge count. -/
theorem arcs_even (F : V → V → Prop) (L : List V)
    (irr : ∀ x, ¬ F x x) (sym : ∀ {x y}, F x y → F y x) :
    arcs F L % 2 = 0 := evenArcs F L irr sym

/-- At equality the open neighborhood of each vertex is b-regular on 3b vertices. -/
theorem even_cap {L : List V} {b : Nat} (irr : ∀ x, ¬ G x x)
    (sym : ∀ {x y}, G x y → G y x)
    (nd : L.Nodup) (all : ∀ x, x ∈ L) (hn : 0 < L.length)
    (den : L.length*L.length ≤ 2*arcs G L) (eq : L.length = 6*b)
    (old : ∀ x y, G x y → Book G b x y) : b%2 = 0 := by
  obtain ⟨x,_⟩ := List.exists_mem_of_ne_nil L (by intro h; simp [h] at hn)
  let F := fun y z => G x y ∧ G x z ∧ G y z
  have ev := evenArcs F L (fun y e => irr y e.2.2)
    (fun {_ _} e => ⟨e.2.1,e.1,sym e.2.2⟩)
  have d : deg F L = fun y => if G x y then b else 0 := by
    funext y
    by_cases a : G x y
    · rw [ite_eq_left a,← uniform_pages (G := G) sym nd all hn den eq old x y a]
      unfold deg pg cnt
      apply congrArg (fun f : V → Bool => L.countP f)
      funext z
      apply Bool.eq_iff_iff.mpr
      by_cases hx : G x z <;> by_cases hy : G y z <;> simp [F,Page,a,hx,hy]
    rw [ite_eq_right a]
    exact List.countP_eq_zero.mpr (by simp [F,a])
  change total L (deg F L) % 2 = 0 at ev
  rw [d,countWeight,regular (G := G) sym nd all hn den eq old x,
    Nat.mul_mod b,Nat.mul_mod 3 b] at ev
  by_cases h : b%2 = 0
  · exact h
  rw [show b%2 = 1 by omega] at ev
  contradiction

theorem strict_odd {n b m : Nat} (hn : 0 < n) (eq : n = 6*b) (odd : b%2 = 1)
    (gr : Realized n (b+1) m) : 2*m < n*n := by
  obtain ⟨V,L,G,rfl,nd,all,irr,sym,old,rfl⟩ := gr
  rw [Nat.add_sub_cancel] at old
  apply Nat.lt_of_not_ge
  intro den
  have := even_cap (G := G) irr sym nd all hn den eq old
  omega

end
end Lower

theorem least {p q n a : Nat} (ha : 2 ≤ a) (dense : 2*p*n*n ≤ q*A a n) :
    ∃ r, LeastLevel p q n r := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases h : ∀ j, 2 ≤ j → 2*p*n*n ≤ q*A j n → a ≤ j
    · exact ⟨a,ha,dense,h⟩
    apply Classical.byContradiction
    intro bad
    exact h (fun j hj dj => Nat.le_of_not_lt (fun lt => bad (ih j lt hj dj)))

/-- For each d, beyond the explicit cutoff the relative error is at most 1/d. -/
theorem quarter_limit (d n : Nat) (hn : 57 ≤ n) (hd : (6*d)*(6*d) ≤ n) :
    ∃ r, LeastLevel 1 4 n r ∧ n ≤ 6*(r-1) ∧ d*(6*(r-1)-n) ≤ n := by
  obtain ⟨a,s,m,gr,den,ss,up⟩ := quarter_upper n hn
  have low := Lower.quarter_lower (by omega : 0 < n) gr den
  have h := (maximum_A _ _).2 _ gr
  have dense : 2*1*n*n ≤ 4*A (a+1) n := by rw [Nat.mul_assoc (2*1)]; omega
  obtain ⟨r,hr⟩ := least (by omega : 2 ≤ a+1) dense
  have ma := hr.2.2 _ (by omega : 2 ≤ a+1) dense
  have rr := hr.1
  have dr := hr.2.1
  rw [Nat.mul_assoc (2*1)] at dr
  have g : Realized n (r-1+1) (A r n) := by
    rw [show r-1+1 = r by omega]
    exact (maximum_A r n).1
  refine ⟨r,hr,Lower.quarter_lower (by omega) g (by omega),?_⟩
  have ds : 6*d*s ≤ n := by
    rcases Nat.le_total (6*d) s with h₁ | h₁
    · exact Nat.le_trans (Nat.mul_le_mul_right s h₁) ss
    exact Nat.le_trans (Nat.mul_le_mul_left _ h₁) hd
  rw [Nat.mul_comm 6 d,Nat.mul_assoc] at ds
  exact Nat.le_trans (Nat.mul_le_mul_left d (show 6*(r-1)-n ≤ 6*s by omega)) ds

/-- Every feasible graph before a jump of two has very small degree deficit.
The sum of deficits from the maximum degree is strictly less than n/4. -/
theorem jump_deficit {p q r s : Nat} {G : V → V → Prop} {L : List V}
    (hq : 4*p ≤ q) (hn : 0 < L.length)
    (nd : L.Nodup) (all : ∀ x, x ∈ L)
    (irr : ∀ x, ¬ G x x) (sym : ∀ {x y}, G x y → G y x)
    (old : ∀ x y, G x y → Book G (r-1) x y)
    (dense : 2*p*L.length*L.length ≤ q*arcs G L)
    (a : LeastLevel p q L.length r) (b : LeastLevel p q (L.length+1) s)
    (jump : r+2 ≤ s) (x : V) :
    4*(L.length*deg G L x) < 4*arcs G L + L.length := by
  have hr := a.1
  have no : q*A (r+1) (L.length+1) < 2*p*(L.length+1)*(L.length+1) := by
    apply Nat.lt_of_not_ge
    intro h
    have := b.2.2 (r+1) (by omega) h
    omega
  have cl := Nat.mul_le_mul_left q (clone_budget (G := G) hr nd all irr sym old
    (maximum_A (r+1) (L.length+1)) x)
  rw [Nat.mul_add,Nat.mul_left_comm q 2] at cl
  rw [Nat.mul_add (2*p),Nat.mul_one,Nat.mul_add,Nat.mul_one,Nat.add_mul] at no
  have u : 4*(q*deg G L x) < 4*(2*p*L.length) + q := by omega
  have v := Nat.mul_lt_mul_of_pos_right u hn
  rw [Nat.add_mul,Nat.mul_assoc 4,Nat.mul_assoc 4 (2*p*L.length),
    Nat.mul_right_comm q (deg G L x) L.length,Nat.mul_assoc q L.length (deg G L x)] at v
  suffices z : q*(4*(L.length*deg G L x)) < q*(4*arcs G L + L.length) from Nat.lt_of_mul_lt_mul_left z
  rw [Nat.mul_add q,Nat.mul_left_comm q 4,Nat.mul_left_comm q 4 (arcs G L)]
  omega

/- Contracts only. Each proposition is a target, never a proof assumption. -/
namespace Targets

def Cost (p q n t u : Nat) : Prop :=
  ∀ r s, LeastLevel p q n r → LeastLevel p q (n+t) s → s ≤ r+u

def Optimal (k u : Nat) : Prop :=
  (∀ p q n, 0 < p → 4*p ≤ q → 0 < n → Cost p q n (2*k) u) ∧
  ∀ v, v < u → ∃ p q n, 0 < p ∧ 4*p ≤ q ∧ 0 < n ∧ ¬ Cost p q n (2*k) v

def Above (p q : Nat) : Prop :=
  2*p < q ∧ q < 4*p ∧ ∀ n k, 0 < n → Cost p q n (2*k) (2*k)

def Odd (p q k : Nat) : Prop :=
  ∀ n, 0 < n → Cost p q n (2*k+1) (2*k+1)

def Pattern (p q n len : Nat) (inc : Nat → Int) : Prop :=
  ∃ levels : Nat → Nat, (∀ i, i ≤ len → LeastLevel p q (n+i) (levels i)) ∧
    ∀ i, i < len → (levels (i+1) : Int) - levels i = inc i

def Vanish (p q : Nat) : Prop :=
  ∀ d : Nat, ∃ N, ∀ n, N ≤ n → ∃ r, LeastLevel p q n r ∧ d*(r-1) ≤ n

def ExactRow (n : Nat) (row : Nat → Nat) : Prop :=
  ∀ b, 1 ≤ b → b+2 ≤ n → A (b+1) n = 2*row b

def Valid {W : Type} (G : W → W → Prop) (b : Nat) : Prop :=
  (∀ x, ¬ G x x) ∧ (∀ x y, G x y → G y x) ∧ ∀ x y, G x y → Book G b x y

def EditTarget : Prop :=
  ∀ d : Nat, 0 < d → ∃ j N : Nat, 0 < j ∧ ∀ (W : Type) (L : List W)
    (G : W → W → Prop) (b r : Nat), L.Nodup → (∀ x, x ∈ L) → N ≤ L.length →
    LeastLevel 1 4 L.length r → Valid G b → L.length*L.length ≤ 2*arcs G L →
    j*b ≤ j*(r-1)+L.length → ∃ H : W → W → Prop,
      Valid H (r-1) ∧ L.length*L.length ≤ 2*arcs H L ∧
      d*arcs (fun x y => ¬ (G x y ↔ H x y)) L ≤ 2*L.length*L.length

-- Planning interface for #600 only. Both inequalities concern the same order.
def GapPlan (r : Nat) : Prop :=
  ∀ C : Nat, ∃ N, ∀ n, N ≤ n → A r n + 2*C ≤ A (r+1) n

def RatioPlan (r : Nat) : Prop :=
  ∀ d : Nat, ∃ N, ∀ n, N ≤ n →
    d*(A (r+1) n + 2) ≤ (d+1)*(A r n + 2)

end Targets

private theorem one_page {n p q : Nat} (L : List (Fin n)) (G : Fin n → Fin n → Bool)
    (len : L.length = n) (nd : L.Nodup) (all : ∀ x, x ∈ L)
    (ok : ∀ x y, G x y = true → x ≠ y ∧ G y x = true ∧
      ¬ ∀ z, ¬ ∀ t, (G x t = true ∧ G y t = true) ↔ t = z)
    (dense : 2*p*n*n ≤ q*(L.map (fun x => L.countP (G x))).sum) :
    LeastLevel p q n 2 := by
  let H := fun x y => G x y = true
  have gr : Realized n 2 (arcs H L) := by
    refine ⟨Fin n,L,H,len,nd,all,fun x h => (ok x x h).1 rfl,
      fun {x y} h => (ok x y h).2.1,?_,rfl⟩
    intro x y e
    have z : ∃ z, ∀ t, (G x t = true ∧ G y t = true) ↔ t = z :=
      Classical.byContradiction (fun no => (ok x y e).2.2 (fun z h => no ⟨z,h⟩))
    obtain ⟨u,hu⟩ := z
    exact ⟨⟨u,(hu u).mpr rfl⟩,[u],Nat.le_refl 1,fun t ht => by simp [(hu t).mp ht]⟩
  have eq : deg H L = fun x => L.countP (G x) := by
    funext x
    unfold deg
    apply congrArg (fun f : Fin n → Bool => L.countP f)
    funext y
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,H]
  have h := (maximum_A 2 n).2 _ gr
  unfold arcs at h
  rw [eq] at h
  exact ⟨by decide,Nat.le_trans dense (Nat.mul_le_mul_left q h),fun _ hs _ => hs⟩

set_option maxHeartbeats 2000000 in
theorem small_exact :
    LeastLevel 1 3 3 2 ∧ LeastLevel 3 16 4 2 ∧ LeastLevel 6 25 5 2 ∧
    LeastLevel 1 6 6 2 ∧ LeastLevel 5 27 9 2 := by
  refine ⟨one_page [0,1,2] (fun x y => x != y) rfl (by decide) (by decide)
    (by decide) (by decide),?_,?_,?_,?_⟩
  · exact one_page [0,1,2,3] (fun x y => x != y && x.val < 3 && y.val < 3)
      rfl (by decide) (by decide) (by decide) (by decide)
  · exact one_page [0,1,2,3,4] (fun x y => x != y &&
      (x == 0 || y == 0 || (x.val-1)/2 == (y.val-1)/2))
      rfl (by decide) (by decide) (by decide) (by decide)
  · exact one_page [0,1,2,3,4,5] (fun x y => x != y && x.val/3 == y.val/3)
      rfl (by decide) (by decide) (by decide) (by decide)
  have g : Realized 9 2 30 := Prism.prism_graph (a := 1) (b := 1) (h := 0)
    (by decide) (by decide) (by decide)
  have := (maximum_A _ _).2 _ g
  exact ⟨by decide,by omega,fun _ hs _ => hs⟩

#print axioms three_density
#print axioms offset_density
#print axioms jump_shadow
#print axioms pair_growth
#print axioms heavy_edge
#print axioms half_cost
#print axioms Prism.prism_graph
#print axioms quarter_upper
#print axioms Lower.quarter_lower
#print axioms Lower.triangle_slack_eq
#print axioms Lower.retained_with_four_degree
#print axioms Lower.retained_with_degree
#print axioms Lower.arcs_even
#print axioms quarter_limit
#print axioms jump_deficit
#print axioms small_exact
#print axioms Lower.loss_covers_missing
#print axioms Lower.triangle_binary_charge
end Erdos600

