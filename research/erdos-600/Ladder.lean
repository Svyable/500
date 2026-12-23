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
private theorem cat (l t : List Nat) : (l++t).sum = l.sum + t.sum := by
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

private theorem mem {w : I → Nat} (i : I) (x : X w) : x ∈ block w i ↔ x.1 = i := by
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

private theorem distinct (w : I → Nat) (l : List I) (h : l.Nodup) :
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
        split <;> simp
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
    simpa [block,size] using congrArg (fun z => z + (l.map (fun j => w j * degree w j labels)).sum)
      (aux (elems (w i)))

def weight (a b h : Nat) (i : I) : Nat :=
  if i.val < 3 then a else if i.val < 6 then b else if i.val = 6 then h+1 else 1

set_option maxHeartbeats 2000000 in
theorem prism_graph {a b h : Nat} (hb : 0 < b) (ba : b ≤ a) (ha : h+1 ≤ a) :
    Realized (3*a+3*b+h+3) (a+1)
      (2*(3*(a*a+b*b+a*b)+(h+3)*(a+b))) := by
  let w := weight a b h
  have pos : ∀ i, 0 < w i := by intro i; unfold w weight; split <;> first | omega | (split <;> first | omega | (split <;> omega))
  have cap : ∀ i, w i ≤ a := by intro i; unfold w weight; split <;> first | omega | (split <;> first | omega | (split <;> omega))
  refine ⟨X w,verts w labels,rel,?_,distinct w labels (by decide),?_,?_,?_,?_,?_⟩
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
  · rw [Nat.add_sub_cancel]
    exact books pos cap
  unfold arcs
  rw [arcsFormula]
  change (a*(0+(a+(a+(b+(0+(0+((h+1)+(0+(0+0))))))))) + (a*(a+(0+(a+(0+(b+(0+(0+(1+(0+0))))))))) + (a*(a+(a+(0+(0+(0+(b+(0+(0+(1+0))))))))) + (b*(a+(0+(0+(0+(b+(b+((h+1)+(0+(0+0))))))))) + (b*(0+(a+(0+(b+(0+(b+(0+(1+(0+0))))))))) + (b*(0+(0+(a+(b+(b+(0+(0+(0+(1+0))))))))) + ((h+1)*(a+(0+(0+(b+(0+(0+(0+(0+(0+0))))))))) + (1*(0+(a+(0+(0+(b+(0+(0+(0+(0+0))))))))) + (1*(0+(0+(a+(0+(0+(b+(0+(0+(0+0))))))))) + 0))))))))) = _
  simp only [Nat.mul_add,Nat.add_mul,Nat.zero_mul,Nat.mul_zero,Nat.one_mul,Nat.mul_one,
    Nat.mul_comm b a,Nat.mul_comm a h,Nat.mul_comm b h]
  omega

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

private theorem prism_arith {b s h : Nat} (hh : h ≤ 5) (hs : 3*(b+s)+6 ≤ s*s) :
    let a := b+s+s
    (3*a+3*b+h+3)*(3*a+3*b+h+3) ≤ 4*(3*(a*a+b*b+a*b)+(h+3)*(a+b)) := by
  have x := Nat.mul_le_mul_right b hh
  have y := Nat.mul_le_mul_right s hh
  have z := Nat.mul_le_mul hh hh
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm b s,
    Nat.mul_comm b h,Nat.mul_comm s h,Nat.mul_comm b 3,Nat.mul_comm s 3,
    Nat.mul_comm h 3] at *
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

#print axioms three_density
#print axioms offset_density
#print axioms jump_shadow
#print axioms pair_growth
#print axioms heavy_edge
#print axioms half_cost
#print axioms Prism.prism_graph
#print axioms quarter_upper
end Erdos600
