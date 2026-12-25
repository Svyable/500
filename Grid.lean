module
public import Ladder

@[expose] public section

namespace Erdos600.Grid
open Prism
noncomputable section

abbrev I := Fin 12
abbrev X (w : I → Nat) := (i : I) × U (w i)

def adj (i j : I) : Bool := i.val / 4 != j.val / 4 && i.val % 4 != j.val % 4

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

def labels : List I := [0,1,2,3,4,5,6,7,8,9,10,11]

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

def base (r i : I) : Nat :=
  let rows : List (List Nat) := [
    [1,1,1,1,1,1,1,1,1,1,1,1],
    [0,2,1,1,2,1,1,1,1,1,1,1],
    [2,1,1,1,1,2,1,1,1,1,1,1],
    [1,0,0,0,0,1,0,0,0,0,1,0],
    [1,1,0,0,0,0,1,0,0,0,0,1],
    [1,1,0,0,1,0,1,0,0,0,0,1],
    [1,1,1,0,1,1,0,0,0,0,0,1],
    [1,1,1,0,1,1,0,0,0,0,1,1],
    [1,1,1,1,1,1,0,0,0,0,1,1],
    [1,1,1,0,1,1,0,1,1,0,1,1],
    [1,1,1,1,1,1,1,0,1,1,0,1],
    [2,0,1,1,0,1,1,1,1,1,1,1]]
  ((rows[r.val]?).getD [])[i.val]?.getD 0

def order (r : I) := if r.val < 3 then 12+r.val else r.val

def cap (r : I) : Nat :=
  if r.val = 3 then 1 else if r.val = 1 ∨ r.val = 2 ∨ r.val = 11 then 3 else 2

def cells (i j : I) := labels.filter (fun t => adj i t && adj j t)
def amount (w : I → Nat) (l : List I) := (l.map w).sum
def score (w : I → Nat) := (labels.map (fun i => w i * degree w i labels)).sum

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
private theorem checks : ∀ r : I,
    amount (base r) labels = order r ∧
    (order r)*(order r) ≤ 2*score (base r) ∧
    (labels.map (fun i => degree (base r) i labels)).sum = 6*(order r) ∧
    6*cap r ≤ order r+11 ∧
    ∀ i j : I, adj i j = true →
      (0 < base r i → 0 < base r j → 0 < amount (base r) (cells i j)) ∧ amount (base r) (cells i j) ≤ cap r := by
  decide

private theorem shape : ∀ i j : I, adj i j = true →
    i ≠ j ∧ adj j i = true ∧ (cells i j).length = 2 := by decide

private theorem length_eq (w : I → Nat) (l : List I) :
    (verts w l).length = amount w l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change (block w x ++ verts w l).length = w x + amount w l
    rw [List.length_append,ih]
    simp [block,size]

def weights (r : I) (k : Nat) (i : I) := k + base r i

private theorem shifted (r : I) (k : Nat) (l : List I) :
    amount (weights r k) l = l.length*k + amount (base r) l := by
  induction l with
  | nil => simp [amount]
  | cons i l ih =>
    simp only [amount,weights,List.map_cons,List.sum_cons,List.length_cons,
      Nat.add_mul,Nat.one_mul] at ih ⊢
    omega

private theorem valid (r : I) (k : Nat) (x y : X (weights r k)) (e : rel x y) :
    Book rel (2*k+cap r) x y := by
  let l := cells x.1 y.1
  have eq : (verts (weights r k) l).length = 2*k+amount (base r) l := by
    rw [length_eq,shifted,show l.length = 2 from (shape x.1 y.1 e).2.2]
  have mb (z : X (weights r k)) : z ∈ verts (weights r k) l ↔ Page rel x y z := by
    rw [has]
    have a := (by decide : ∀ i : I, i ∈ labels) z.1
    simp [l,cells,a,Page,rel]
  obtain ⟨p,b⟩ := (checks r).2.2.2.2 x.1 y.1 e
  have pos (z : X (weights r k)) : 0 < k+base r z.1 := by
    have v := (spec (weights r k z.1)).2.2 z.2
    have e := size (weights r k z.1)
    change 0 < weights r k z.1
    cases h : elems (weights r k z.1) with
    | nil => rw [h] at v; contradiction
    | cons a t => rw [h,List.length_cons] at e; omega
  have positive : 0 < 2*k+amount (base r) l := by
    by_cases hk : k = 0
    · have px := pos x
      have py := pos y
      have q : 0 < amount (base r) l := p (by omega) (by omega)
      omega
    omega
  change amount (base r) l ≤ cap r at b
  obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil (verts (weights r k) l)
    (by intro h; rw [h,List.length_nil] at eq; omega)
  exact ⟨⟨z,(mb z).mp hz⟩,_,by rw [eq]; omega,fun t => (mb t).mpr⟩

private theorem degree_shift (r : I) (k : Nat) (i : I) :
    degree (weights r k) i labels = 6*k + degree (base r) i labels := by
  have aux (l : List I) : degree (weights r k) i l =
      degree (fun _ => 1) i l*k + degree (base r) i l := by
    induction l with
    | nil => simp [degree]
    | cons j l ih =>
      simp only [degree,List.map_cons,List.sum_cons,Nat.add_mul] at ih ⊢
      by_cases a : adj i j = true <;> simp [a,weights] at ih ⊢ <;> omega
  rw [aux,(by decide : ∀ j : I, degree (fun _ => 1) j labels = 6) i]

private theorem score_shift (r : I) (k : Nat) :
    score (weights r k) = 12*(6*k*k) + 6*k*(order r) +
      k*(6*(order r)) + score (base r) := by
  have aux (l : List I) :
      (l.map (fun i => weights r k i * degree (weights r k) i labels)).sum =
      l.length*(6*k*k) + 6*k*amount (base r) l +
      k*(l.map (fun i => degree (base r) i labels)).sum +
      (l.map (fun i => base r i * degree (base r) i labels)).sum := by
    induction l with
    | nil => simp [amount]
    | cons i l ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,amount] at ih ⊢
      rw [degree_shift,ih,show weights r k i = k + base r i from rfl]
      simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_comm (base r i) (6*k),
        Nat.mul_comm k (6*k)]
      omega
  unfold score
  rw [aux,(checks r).1,(checks r).2.2.1]
  rfl

theorem grid (r : I) (k : Nat) :
    Realized (12*k+(order r)) (2*k+cap r+1) (score (weights r k)) ∧
    (12*k+(order r))*(12*k+(order r)) ≤ 2*score (weights r k) := by
  constructor
  · let w := weights r k
    refine ⟨X w,verts w labels,rel,?_,distinct w labels (by decide),?_,?_,?_,?_,?_⟩
    · rw [length_eq,shifted,(checks r).1]; rfl
    · intro x
      exact (has x labels).mpr ((by decide : ∀ i : I, i ∈ labels) x.1)
    · intro x e
      exact (shape _ _ e).1 rfl
    · intro x y e
      exact (shape _ _ e).2.1
    · rw [Nat.add_sub_cancel]
      exact valid r k
    exact arcsFormula w labels
  rw [score_shift]
  have := (checks r).2.1
  generalize order r = t at *
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_left_comm k 12,
    Nat.mul_left_comm k 6,Nat.mul_left_comm t 12,Nat.mul_comm t k]
  omega

end
end Erdos600.Grid


namespace Erdos600

theorem grid_upper (n : Nat) (hn : 3 ≤ n) :
    ∃ r, LeastLevel 1 4 n r ∧ n ≤ 6*(r-1) ∧ 6*(r-1) ≤ n+11 ∧
    ((n%12 ≤ 3 ∨ (7 ≤ n%12 ∧ n%12 ≤ 10)) → 6*(r-1) ≤ n+5) := by
  let i : Grid.I := ⟨n%12,by omega⟩
  let k := if n%12 < 3 then n/12-1 else n/12
  have en : 12*k+Grid.order i = n := by
    have hi : i.val = n%12 := rfl
    unfold Grid.order k
    split <;> omega
  obtain ⟨g,d⟩ := Grid.grid i k
  rw [en] at g d
  have a := (maximum_A _ _).2 _ g
  have h : 2*1*n*n ≤ 4*A (2*k+Grid.cap i+1) n := by rw [Nat.mul_assoc (2*1)]; omega
  have cap : 2 ≤ 2*k+Grid.cap i+1 := by unfold Grid.cap; split <;> first | omega | (split <;> first | omega | (split <;> omega))
  obtain ⟨r,hr⟩ := least cap h
  have ma := hr.2.2 _ cap h
  have rr := hr.1
  have dr := hr.2.1
  rw [Nat.mul_assoc (2*1)] at dr
  have gr : Realized n (r-1+1) (A r n) := by
    rw [show r-1+1 = r by omega]
    exact (maximum_A r n).1
  have hc : 6*Grid.cap i ≤ Grid.order i+11 := (by decide :
    ∀ t : Grid.I, 6*Grid.cap t ≤ Grid.order t+11) i
  refine ⟨r,hr,Lower.quarter_lower (by omega) gr (by omega),by omega,?_⟩
  intro good
  have hi : i.val = n%12 := rfl
  have last := (by decide : ∀ t : Grid.I, (t.val ≤ 3 ∨ (7 ≤ t.val ∧ t.val ≤ 10)) →
    6*Grid.cap t ≤ Grid.order t+5) i (by omega)
  omega

theorem grid_exact (t : Nat) (ht : 0 < t) : LeastLevel 1 4 (12*t) (2*t+1) := by
  obtain ⟨r,h,lo,_,up⟩ := grid_upper (12*t) (by omega)
  have u := up (by omega)
  rwa [show 2*t+1 = r by omega]

end Erdos600

namespace Erdos600
namespace Lower
open Classical

def Delta {V : Type} (G H : V → V → Prop) (x y : V) := ¬ (G x y ↔ H x y)

private theorem comparePages {V : Type} (G H : V → V → Prop) (L : List V) (x y : V) :
    pg H L x y ≤ pg G L x y + deg (Delta G H) L x + deg (Delta G H) L y := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons z L ih =>
    simp only [pg,cnt,deg,List.countP_cons,decide_eq_true_eq] at ih ⊢
    by_cases a : Page H x y z
    · by_cases c : Delta G H x z
      · simp only [ite_eq_left a,ite_eq_left c]; omega
      by_cases d : Delta G H y z
      · simp only [ite_eq_left a,ite_eq_left d]; omega
      have p : Page G x y z := ⟨(Classical.byContradiction c).mpr a.1,
        (Classical.byContradiction d).mpr a.2⟩
      simp only [ite_eq_left a,ite_eq_left p]; omega
    simp only [ite_eq_right a]; omega

private theorem charge {V : Type} (P : V → Prop) (u : Nat) (d : V → Nat)
    (E : V → Prop) (L : List V) (h : ∀ x, P x → ¬ E x → u ≤ d x) :
    u * cnt L P ≤ (L.map d).sum + u * cnt L E := by
  induction L with
  | nil => simp [cnt]
  | cons x L ih =>
    simp only [cnt,List.countP_cons,decide_eq_true_eq,List.map_cons,List.sum_cons,
      Nat.mul_add] at ih ⊢
    by_cases a : P x
    · by_cases b : E x
      · simp only [ite_eq_left a,ite_eq_left b,Nat.mul_one]; omega
      have := h x a b
      simp only [ite_eq_left a,Nat.mul_one]; omega
    simp only [ite_eq_right a,Nat.mul_zero]; omega

/-- A rectangle of thin edges separates a graph from every uniform-page target. -/
theorem rectangle {V : Type} (G H : V → V → Prop) (L : List V)
    (P Q : V → Prop) (u : Nat) (hp : u ≤ cnt L P) (hq : 2*u ≤ cnt L Q)
    (thin : ∀ x y, P x → Q y → G x y ∧ pg G L x y ≤ 1)
    (thick : ∀ x y, H x y → 2*u ≤ pg H L x y) :
    u*u ≤ arcs (Delta G H) L := by
  let D := Delta G H
  by_cases a : ∀ x, P x → u ≤ deg D L x
  · have h := charge P u (deg D L) (fun _ => False) L (fun x hx _ => a x hx)
    have z : cnt L (fun _ => False) = 0 := List.countP_eq_zero.mpr (by simp)
    rw [z,Nat.mul_zero,Nat.add_zero] at h
    exact Nat.le_trans (Nat.mul_le_mul_left u hp) h
  obtain ⟨x,hx⟩ : ∃ x, ¬ (P x → u ≤ deg D L x) :=
    Classical.byContradiction (fun no => a (fun x => Classical.byContradiction (fun v => no ⟨x,v⟩)))
  have px : P x := Classical.byContradiction (fun h => hx (fun p => (h p).elim))
  have small : deg D L x < u := Nat.lt_of_not_ge (fun h => hx (fun _ => h))
  have h := charge Q u (deg D L) (D x) L (by
    intro y hy ne
    obtain ⟨e,b⟩ := thin x y px hy
    have f : H x y := (Classical.byContradiction ne).mp e
    have t := thick x y f
    have v := comparePages G H L x y
    change pg H L x y ≤ pg G L x y + deg D L x + deg D L y at v
    omega)
  change u*cnt L Q ≤ arcs D L + u*deg D L x at h
  have j := Nat.mul_le_mul_left u hq
  rw [Nat.mul_left_comm u 2] at j
  have := Nat.mul_le_mul_left u (Nat.le_of_lt small)
  change u*u ≤ arcs D L
  omega
end Lower
end Erdos600

namespace Erdos600.Prism
open Lower Classical

private theorem many (w : I → Nat) (i : I) :
    w i ≤ cnt (verts w labels) (fun x => x.1 = i) := by
  have e : cnt (block w i) (fun x => x.1 = i) = w i := by
    have aux (t : List (U (w i))) :
        cnt (t.map (fun z => (⟨i,z⟩ : X w))) (fun x => x.1 = i) = t.length := by
      induction t with
      | nil => rfl
      | cons z t h =>
        simp only [cnt,List.map_cons,List.countP_cons,decide_eq_true_eq,
          ite_true,List.length_cons] at h ⊢
        omega
    simpa [block,size] using aux (elems (w i))
  obtain ⟨s,t,h⟩ := List.append_of_mem ((by decide : ∀ j : I, j ∈ labels) i)
  rw [h]
  simp only [cnt,verts,List.flatMap_append,List.flatMap_cons,List.countP_append] at e ⊢
  omega

theorem far {a b u : Nat} (ha : u ≤ a) (hb : 2*u ≤ b)
    (H : X (weight a b 3) → X (weight a b 3) → Prop)
    (thick : ∀ x y, H x y → 2*u ≤ pg H (verts (weight a b 3) labels) x y) :
    u*u ≤ arcs (Delta rel H) (verts (weight a b 3) labels) := by
  let w := weight a b 3
  let L := verts w labels
  apply rectangle rel H L (fun x => x.1 = 1) (fun x => x.1 = 4) u
    (Nat.le_trans ha (many w 1)) (Nat.le_trans hb (many w 4)) _ thick
  intro x y hx hy
  change x.1 = 1 at hx
  change y.1 = 4 at hy
  have nd := distinct w labels (by decide)
  constructor
  · unfold rel
    rw [hx,hy]
    decide
  apply Nat.le_trans (cover (p := Page rel x y) L (block w 7) nd _)
  · simp only [block,List.length_map,size]
    exact Nat.le_refl 1
  intro z _ hz
  apply (mem 7 z).mpr
  unfold Page rel at hz
  rw [hx,hy] at hz
  exact (by decide : ∀ i : I, adj 1 i = true ∧ adj 4 i = true → i = 7) z.1 hz

end Erdos600.Prism

namespace Erdos600
open Prism Lower

theorem edit_failure : ¬ Targets.EditTarget := by
  intro stability
  obtain ⟨j,N,_,near⟩ := stability 1153 (by decide)
  let x := N+j+4
  let u := x*x
  let s := 4*x
  let b := 4*u-1-s
  let a := b+s+s
  have hx : 4 ≤ x := by unfold x; omega
  have hj : j ≤ x := by unfold x; omega
  have hN : N ≤ x := by unfold x; omega
  have hu : 4*x ≤ u := Nat.mul_le_mul_right x hx
  have bs : b+s+1 = 4*u := by unfold b s; omega
  have hb : 2*u ≤ b := by unfold s at bs; omega
  have ha : u ≤ a := by unfold a; omega
  have na : 3*a+3*b+3+3 = 24*u := by unfold a; omega
  let w := weight a b 3
  let L := verts w labels
  obtain ⟨len,nd,all,irr,sym,books,edges⟩ := witness (a := a) (b := b) (h := 3)
    (by omega) (by unfold a; omega) (by omega)
  change L.length = 3*a+3*b+3+3 at len
  have n : L.length = 24*u := by omega
  have dense : L.length*L.length ≤ 2*arcs rel L := by
    have hs : 3*(b+s)+6 ≤ s*s := by
      have sq : s*s = 16*u := by
        unfold s u
        rw [Nat.mul_assoc,Nat.mul_left_comm x 4,← Nat.mul_assoc]
      omega
    have h := prism_arith (by decide : 3 ≤ 5) hs
    change (3*a+3*b+3+3)*(3*a+3*b+3+3) ≤ 4*(3*(a*a+b*b+a*b)+(3+3)*(a+b)) at h
    rw [len,edges]
    omega
  have exactLevel : LeastLevel 1 4 L.length (4*u+1) := by
    rw [show L.length = 12*(2*u) by omega,show 4*u+1 = 2*(2*u)+1 by omega]
    exact grid_exact _ (by omega)
  have close : j*a ≤ j*(4*u+1-1)+L.length := by
    have h := Nat.mul_le_mul_left j (show a ≤ 4*u+4*x by unfold a; unfold s at bs ⊢; omega)
    rw [Nat.mul_add j (4*u) (4*x),Nat.mul_left_comm j 4 x] at h
    have z : j*x ≤ u := Nat.mul_le_mul_right x hj
    rw [Nat.add_sub_cancel]
    omega
  obtain ⟨H,valid,hd,dist⟩ := near (X w) L rel a (4*u+1) nd all (by omega) exactLevel
    ⟨irr,sym,books⟩ dense close
  obtain ⟨_,sh,ph⟩ := valid
  rw [Nat.add_sub_cancel] at ph
  have faraway := far ha hb H (by
    intro y z e
    have h := uniform_pages (G := H) (L := L) (b := 4*u) (fun {_ _} => sh _ _) nd all (by omega) hd
      (show L.length = 6*(4*u) by omega) ph y z e
    change 2*u ≤ pg H L y z
    rw [h]
    omega)
  change u*u ≤ arcs (Delta rel H) L at faraway
  change 1153*arcs (Delta rel H) L ≤ 2*L.length*L.length at dist
  rw [n,Nat.mul_assoc 2,Nat.mul_assoc 24,Nat.mul_left_comm u 24] at dist
  have := Nat.mul_pos (by omega : 0 < u) (by omega : 0 < u)
  omega

end Erdos600

namespace Erdos600

/-- The unit error over the rounded lower bound occurs infinitely often. -/
theorem sharp_six (t : Nat) :
    LeastLevel 1 4 (12*t+6) (2*t+3) := by
  obtain ⟨r,h,lo,up,_⟩ := grid_upper (12*t+6) (by omega)
  have hr := h.1
  have bad := Lower.strict_odd (n := 12*t+6) (b := 2*t+1) (by omega) (by omega)
    (by omega) (maximum_A (2*t+1+1) (12*t+6)).1
  have dr := h.2.1
  rw [Nat.mul_assoc (2*1)] at dr
  have ne : r ≠ 2*t+1+1 := by
    intro e
    rw [e] at dr
    omega
  rwa [show 2*t+3 = r by omega]

end Erdos600

#print axioms Erdos600.Grid.grid
#print axioms Erdos600.Lower.retained
#print axioms Erdos600.Lower.uniform_pages
#print axioms Erdos600.grid_upper
#print axioms Erdos600.grid_exact
#print axioms Erdos600.Lower.rectangle
#print axioms Erdos600.Prism.far
#print axioms Erdos600.edit_failure
#print axioms Erdos600.Lower.regular
#print axioms Erdos600.Lower.classify
#print axioms Erdos600.Lower.even_cap
#print axioms Erdos600.Lower.strict_odd
#print axioms Erdos600.sharp_six
