import Ladder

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

def base (r i : I) : Nat :=
  let rows : List (List Nat) := [
    [1,1,1,1,1,1,1,1,1,1,1,1],
    [0,2,1,1,2,1,1,1,1,1,1,1],
    [2,1,1,1,1,2,1,1,1,1,1,1],
    [2,1,1,1,1,2,1,1,1,1,2,1],
    [2,2,1,1,2,1,1,1,1,1,2,1],
    [2,2,1,1,2,1,2,1,1,1,1,2],
    [2,2,2,1,2,2,1,1,1,1,1,2],
    [2,2,2,1,2,2,1,1,1,1,2,2],
    [2,2,2,2,2,2,1,1,1,1,2,2],
    [2,2,2,1,2,2,1,2,2,1,2,2],
    [2,2,2,2,2,2,2,1,2,2,1,2],
    [3,1,2,2,1,2,2,2,2,2,2,2]]
  ((rows[r.val]?).getD [])[i.val]?.getD 0

def cap (r : I) : Nat :=
  if r.val = 0 then 2 else if r.val ≤ 3 then 3 else if r.val = 11 then 5 else 4

def cells (i j : I) := labels.filter (fun t => adj i t && adj j t)
def amount (w : I → Nat) (l : List I) := (l.map w).sum
def score (w : I → Nat) := (labels.map (fun i => w i * degree w i labels)).sum

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
private theorem checks : ∀ r : I,
    amount (base r) labels = 12+r.val ∧
    (12+r.val)*(12+r.val) ≤ 2*score (base r) ∧
    (labels.map (fun i => degree (base r) i labels)).sum = 6*(12+r.val) ∧
    6*cap r ≤ 12+r.val+11 ∧
    ∀ i j : I, adj i j = true →
      0 < amount (base r) (cells i j) ∧ amount (base r) (cells i j) ≤ cap r := by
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
  change 0 < amount (base r) l at p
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
    score (weights r k) = 12*(6*k*k) + 6*k*(12+r.val) +
      k*(6*(12+r.val)) + score (base r) := by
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
    Realized (12*k+(12+r.val)) (2*k+cap r+1) (score (weights r k)) ∧
    (12*k+(12+r.val))*(12*k+(12+r.val)) ≤ 2*score (weights r k) := by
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
  generalize 12 + r.val = t at *
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_left_comm k 12,
    Nat.mul_left_comm k 6,Nat.mul_left_comm t 12,Nat.mul_comm t k]
  omega

end
end Erdos600.Grid


#print axioms Erdos600.Grid.grid
#print axioms Erdos600.Lower.retained
#print axioms Erdos600.Lower.uniform_pages
