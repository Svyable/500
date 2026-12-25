module
public import Grid

@[expose] public section

namespace Erdos600
namespace WeightedTemplate
open Prism
noncomputable section
variable {I : Type}

/-- The weighted-vertex count adapter used by the fixed grid, abstracted
to a finite Boolean template so new constructions only supply coefficients. -/
abbrev X (w : I → Nat) := (i : I) × U (w i)

def rel (adj : I → I → Bool) {w : I → Nat} (x y : X w) : Prop :=
  adj x.1 y.1 = true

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

def amount (w : I → Nat) (l : List I) := (l.map w).sum

def degree (adj : I → I → Bool) (w : I → Nat) (i : I) (l : List I) :=
  amount w (l.filter (adj i))

def cells (adj : I → I → Bool) (l : List I) (i j : I) :=
  l.filter (fun t => adj i t && adj j t)

def cross (adj : I → I → Bool) (w v : I → Nat) (l : List I) :=
  (l.map (fun i => w i * degree adj v i l)).sum

def score (adj : I → I → Bool) (w : I → Nat) (l : List I) :=
  cross adj w w l

private theorem length_eq (w : I → Nat) (l : List I) :
    (verts w l).length = amount w l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change (block w x ++ verts w l).length = w x + amount w l
    rw [List.length_append,ih]
    simp [block,size]

private theorem row (adj : I → I → Bool) {w : I → Nat} (x : X w) (l : List I) :
    deg (rel adj) (verts w l) x = degree adj w x.1 l := by
  have part (i : I) :
      deg (rel adj) (block w i) x = if adj x.1 i then w i else 0 := by
    have aux (t : List (U (w i))) :
        deg (rel adj) (t.map (fun z => (⟨i,z⟩ : X w))) x =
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
    change deg (rel adj) (block w i ++ verts w l) x =
      degree adj w x.1 (i::l)
    rw [show deg (rel adj) (block w i ++ verts w l) x =
      deg (rel adj) (block w i) x + deg (rel adj) (verts w l) x from List.countP_append,
      part,ih]
    by_cases a : adj x.1 i = true <;> simp [degree,amount,a]

private theorem arcsFormula (adj : I → I → Bool) (w : I → Nat) (labels l : List I) :
    (verts w l |>.map (deg (rel adj) (verts w labels))).sum =
      (l.map (fun i => w i * degree adj w i labels)).sum := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have aux (t : List (U (w i))) :
        ((t.map (fun z => (⟨i,z⟩ : X w))).map (deg (rel adj) (verts w labels))).sum =
          t.length * degree adj w i labels := by
      induction t with
      | nil => simp
      | cons z t h =>
        simp only [List.map_cons,List.sum_cons,row,List.length_cons,Nat.add_mul,Nat.one_mul]
        rw [h,Nat.add_comm]
    simp only [verts,List.flatMap_cons,List.map_append,cat,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    simpa [block,size,verts] using congrArg
      (fun z => z + (l.map (fun j => w j * degree adj w j labels)).sum) (aux (elems (w i)))

/-- A template with positive and bounded weighted common-neighbor counts
realizes a triangle-covered graph with exactly its calculated edge count. -/
theorem realize (adj : I → I → Bool) (w : I → Nat) (labels : List I) {b : Nat}
    (nodup : labels.Nodup) (all : ∀ i, i ∈ labels)
    (irr : ∀ i, adj i i ≠ true)
    (sym : ∀ i j, adj i j = true → adj j i = true)
    (cap : ∀ i j, adj i j = true →
        0 < amount w (cells adj labels i j) ∧ amount w (cells adj labels i j) ≤ b) :
    Realized (amount w labels) (b+1) (score adj w labels) := by
  refine ⟨X w,verts w labels,rel adj,length_eq w labels,distinct w labels nodup,?_,
    ?_,?_,?_,?_⟩
  · intro x
    exact (has x labels).mpr (all x.1)
  · intro x e
    exact irr x.1 e
  · intro x y e
    exact sym x.1 y.1 e
  · rw [Nat.add_sub_cancel]
    intro x y e
    let l := cells adj labels x.1 y.1
    have mb (z : X w) : z ∈ verts w l ↔ Page (rel adj) x y z := by
      rw [has]
      simp [l,cells,all z.1,Page,rel]
    obtain ⟨pos,top⟩ := cap x.1 y.1 e
    change 0 < amount w l at pos
    change amount w l ≤ b at top
    obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil (verts w l)
      (by intro h; have ln := length_eq w l; rw [h,List.length_nil] at ln; omega)
    exact ⟨⟨z,(mb z).mp hz⟩,verts w l,by rw [length_eq]; exact top,fun t ht => (mb t).mpr ht⟩
  exact arcsFormula adj w labels labels

def affine (a b : I → Nat) (k : Nat) (i : I) : Nat := k*a i+b i

theorem amount_affine (a b : I → Nat) (k : Nat) (l : List I) :
    amount (affine a b k) l = k*amount a l + amount b l := by
  induction l with
  | nil => simp [amount]
  | cons i l ih =>
    simp only [amount,List.map_cons,List.sum_cons,affine] at ih ⊢
    rw [ih,Nat.mul_add]
    omega

private theorem degree_affine (adj : I → I → Bool) (a b : I → Nat)
    (k : Nat) (i : I) (l : List I) :
    degree adj (affine a b k) i l = k*degree adj a i l + degree adj b i l :=
  amount_affine a b k (l.filter (adj i))

theorem score_affine (adj : I → I → Bool) (a b : I → Nat) (k : Nat) (labels : List I) :
    score adj (affine a b k) labels =
      k*k*cross adj a a labels + k*cross adj a b labels +
      k*cross adj b a labels + cross adj b b labels := by
  have aux (l : List I) :
      (l.map (fun i => affine a b k i * degree adj (affine a b k) i labels)).sum =
      k*k*(l.map (fun i => a i * degree adj a i labels)).sum +
      k*(l.map (fun i => a i * degree adj b i labels)).sum +
      k*(l.map (fun i => b i * degree adj a i labels)).sum +
      (l.map (fun i => b i * degree adj b i labels)).sum := by
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons,List.sum_cons] at ih ⊢
      rw [degree_affine,ih]
      unfold affine
      simp only [Nat.add_mul,Nat.mul_add]
      ac_rfl
  exact aux labels

end
end WeightedTemplate

namespace ResidueFour
open WeightedTemplate
abbrev I := Fin 16

def labels : List I := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]

/-- Three-by-four grid plus four six-cycle neighborhoods. -/
def support (i : Nat) (j : Nat) : Bool :=
  if i = 0 then [0,1,2,4,5,6].contains j else
  if i = 1 then [0,1,2,8,9,10].contains j else
  if i = 2 then [0,3,4,7,8,11].contains j else
    [5,6,7,9,10,11].contains j

def extraAdj (i j : Nat) : Bool :=
  ((i == 0) && ((j == 2) || (j == 3))) ||
  ((i == 1) && (j == 3)) ||
  ((i == 2) && ((j == 0) || (j == 3))) ||
  ((i == 3) && ((j == 0) || (j == 1) || (j == 2)))

def adj (i j : I) : Bool :=
  if i.val < 12 then
    if j.val < 12 then i.val/4 != j.val/4 && i.val%4 != j.val%4
    else support (j.val-12) i.val
  else if j.val < 12 then support (i.val-12) j.val
  else extraAdj (i.val-12) (j.val-12)

def core (i : I) : Nat := if i.val < 12 then 1 else 0
def extra (i : I) : Nat := if i.val < 12 then 0 else 1
def weight (k : Nat) : I → Nat := affine core extra k

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem page_coefficients : ∀ i j : I, adj i j = true →
    amount core (cells adj labels i j) = 2 ∧
    amount extra (cells adj labels i j) ≤ 1 := by decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem edge_coefficients :
    amount core labels = 12 ∧ amount extra labels = 4 ∧
    cross adj core core labels = 72 ∧ cross adj core extra labels = 24 ∧
    cross adj extra core labels = 24 ∧ cross adj extra extra labels = 8 := by decide

theorem witness (k : Nat) (hk : 0 < k) :
    Realized (12*k+4) (2*k+2) (72*k*k+48*k+8) := by
  have h := realize adj (weight k) labels (b := 2*k+1)
    (by decide) (by decide) (by decide) (by decide) (by
      intro i j h
      have ⟨a,b⟩ := page_coefficients i j h
      unfold weight
      rw [amount_affine,a]
      omega)
  obtain ⟨an,bn,cc,ce,ec,ee⟩ := edge_coefficients
  unfold weight at h
  rw [amount_affine,an,bn,score_affine,cc,ce,ec,ee] at h
  have z : k*k*72+k*24+k*24+8 = 72*k*k+48*k+8 := by
    rw [Nat.mul_comm (k*k) 72, ← Nat.mul_assoc]
    omega
  rwa [show k*12+4 = 12*k+4 by omega,
    show 2*k+1+1 = 2*k+2 by omega,z] at h

end ResidueFour

/-- The previously unresolved residue 4 is exact at every order 12k+4,
k positive. LeastLevel counts one above the maximum book size. -/
theorem residue_four_exact (k : Nat) (hk : 0 < k) :
    LeastLevel 1 4 (12*k+4) (2*k+2) := by
  let n := 12*k+4
  have gr := ResidueFour.witness k hk
  have d : n*n = 2*(72*k*k+48*k+8) := by
    unfold n
    have h1 : (12*k)*(12*k) = 144*k*k := by
      calc
        _ = (12*12)*k*k := by ac_rfl
        _ = _ := rfl
    have h2 : 12*k*4 = 48*k := by
      calc
        _ = (12*4)*k := by ac_rfl
        _ = _ := rfl
    have h3 : 4*(12*k) = 48*k := by rw [← Nat.mul_assoc]
    rw [Nat.add_mul,Nat.mul_add,Nat.mul_add,h1,h2,h3]
    simp only [Nat.mul_add, ← Nat.mul_assoc]
    change 144*k*k+48*k+(48*k+16) = 144*k*k+96*k+16
    omega
  change LeastLevel 1 4 n (2*k+2)
  have bound := (maximum_A (2*k+2) n).2 _ gr
  refine ⟨by omega,?_,?_⟩
  · rw [Nat.mul_assoc (2*1),d]
    omega
  intro s hs den
  have g : Realized n (s-1+1) (A s n) := by
    rw [show s-1+1=s by omega]
    exact (maximum_A s n).1
  have low := Lower.quarter_lower (by unfold n; omega) g
    (by rw [Nat.mul_assoc (2*1)] at den; omega)
  change n ≤ 6*(s-1) at low
  unfold n at low
  omega

#print axioms WeightedTemplate.realize
#print axioms WeightedTemplate.score_affine
#print axioms ResidueFour.page_coefficients
#print axioms ResidueFour.edge_coefficients
#print axioms ResidueFour.witness
#print axioms residue_four_exact
end Erdos600
