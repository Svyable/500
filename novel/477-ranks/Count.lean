import Repair
namespace Stitch
open List
abbrev Mark := Nat → Nat
def tally {α : Type} (s : List α) (p : α → Nat) := (s.map p).sum
def cap (p : Mark) := ∀ i, p i ≤ 1
def mass (n : Nat) (p : Mark) := tally (range n) p
def vol (T : Tile) (p r : Mark) := mass (T.a+1) p + mass (T.b+1) r
def inner (p r : Mark) (e : Edge) := min (p e.1) (r e.2)
def ends (p r : Mark) (e : Edge) := p e.1+r e.2

theorem permT {α : Type} {s t : List α} (a : s.Perm t) (p : α → Nat) :
    tally s p = tally t p := by
  unfold tally
  induction a with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp;omega
  | trans _ _ h k => exact h.trans k

theorem leT {α : Type} {s : List α} {p r : α → Nat}
    (h : ∀ i ∈ s, p i ≤ r i) : tally s p ≤ tally s r := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons i l ih =>
    exact Nat.add_le_add (h i mem_cons_self) (ih (fun x hx => h x (mem_cons_of_mem i hx)))

theorem eqT {α : Type} {s : List α} {p r : α → Nat}
    (h : ∀ i ∈ s, p i = r i) : tally s p = tally s r := congrArg List.sum (map_congr_left h)

theorem plusT {α : Type} (s : List α) (p r : α → Nat) :
    tally s (fun i => p i+r i)=tally s p+tally s r := by
  unfold tally
  induction s with
  | nil => rfl
  | cons i l ih => simp only [map_cons,sum_cons,ih];omega

theorem constT {α : Type} (s : List α) : tally s (fun _ => 1)=s.length := by
  unfold tally
  induction s <;> simp_all [Nat.add_comm]

theorem memberT {α : Type} {s : List α} {i : α} (h : i∈s) (p : α → Nat) :
    p i ≤ tally s p := by
  induction s with
  | nil => simp at h
  | cons j s ih =>
    change _ ≤ p j+tally s p
    rcases mem_cons.mp h with rfl|u
    · omega
    · have := ih u;omega

theorem zeroT {α : Type} {s : List α} {p : α → Nat} (h : ∀ i ∈ s, p i=0) :
    tally s p=0 := by rw [eqT (r:=fun _ => 0) h];clear h;induction s <;> simp_all [tally]

theorem massAdd (n k) (p : Mark) :
    mass (n+k) p=mass n p+mass k (fun i => p (n+i)) := by
  simp [mass,tally,range_add,Function.comp_def]

theorem massS (n) (p : Mark) : mass (n+1) p=mass n p+p n := by
  simp [mass,tally,range_succ]

theorem pt {n i : Nat} (h : i<n) (p : Mark) : p i ≤ mass n p :=
  memberT (mem_range.mpr h) p

def Forest (T : Tile) := ∀ p r, cap p → cap r →
  let a := vol T p r
  let z := tally T.edges (inner p r)
  z≤a ∧ (0<a → z<a)

theorem pathF (n) : Forest (path n) := by
  intro p r cp cr
  simp only [vol,pa,pb]
  induction n with
  | zero =>
    have := cp 0;have := cr 0
    simp [mass,tally,path,range_succ,inner];omega
  | succ n ih =>
    have l : p n ≤ mass (n+1) p := pt (by omega) _
    have := cp n;have := cp (n+1);have := cr (n+1)
    have e : tally (path (n+1)).edges (inner p r) =
        tally (path n).edges (inner p r)+(min (p n) (r (n+1))+min (p (n+1)) (r (n+1))) := by
      simp [path,tally,inner]
    rw [e,massS (n+1),massS (n+1)]
    omega

theorem joinF {T U i j} (p : Forest T) (r : Forest U) (a : i≤T.a) (b : j≤U.b) :
    Forest (join T U i j) := by
  intro l h cl ch
  let L := fun x => l (T.a+1+x)
  let H := fun x => h (T.b+1+x)
  have d := p l h cl ch
  have e := r L H (fun x => cl _) (fun x => ch _)
  have s : vol (join T U i j) l h=vol T l h + vol U L H := by
    unfold vol
    simp only [join,Nat.add_assoc (T.a+1),Nat.add_assoc (T.b+1)]
    rw [massAdd (T.a+1),massAdd (T.b+1)]
    dsimp [L,H];omega
  have f : tally (join T U i j).edges (inner l h) =
      tally T.edges (inner l h)+(min (l i) (H j)+tally U.edges (inner L H)) := by
    simp [tally,join,Function.comp_def,inner,shift,L,H];rfl
  have v : l i ≤ vol T l h := Nat.le_trans (pt (Nat.lt_succ_of_le a) l) (Nat.le_add_right _ _)
  have w : H j ≤ vol U L H := Nat.le_trans (pt (Nat.lt_succ_of_le b) H) (Nat.le_add_left _ _)
  have := cl i
  rw [s,f]
  omega

theorem mirMass (n) (p : Mark) : mass (n+1) (fun i => p (n-i)) = mass (n+1) p := by
  have e := @reverse_range' 0 (n+1)
  rw [← range_eq_range',Nat.zero_add,Nat.add_sub_cancel] at e
  have a := permT (reverse_perm (range (n+1))) p
  rw [e] at a
  simpa [mass,tally,Function.comp_def] using a

theorem colF (q c) : Forest (column q c) := by
  unfold column;split
  · exact pathF _
  intro p r cp cr
  have h := pathF q (fun i => p (q-i)) (fun i => r (q-i)) (fun _ => cp _) (fun _ => cr _)
  simp only [vol,pa,pb,mirMass] at h
  simp only [vol,flip,pa,pb,tally,map_map]
  exact h

theorem stripF (b q c k) : Forest (strip b q c k) := by
  induction k generalizing c with
  | zero => exact colF _ _
  | succ k ih =>
    rw [strip];apply joinF (colF _ _) (ih _)
    · rw [ca];unfold dir;split <;> unfold endrow <;> split <;> omega
    · rw [(dims _ _ _ _).2];unfold dir endrow;(repeat' split) <;> omega

theorem pathD (n) (p r : Mark) :
    tally (path n).edges (ends p r)+p n+r 0=2*(mass (n+1) p+mass (n+1) r) := by
  induction n with
  | zero => simp [mass,tally,path,range_succ,ends];omega
  | succ n ih =>
    have e : tally (path (n+1)).edges (ends p r) =
        tally (path n).edges (ends p r)+(p n+r (n+1)+(p (n+1)+r (n+1))) := by
      simp [path,tally,ends]
    rw [e,massS (n+1),massS (n+1)];omega

theorem colD (q c) (p r : Mark) (l : p 0=0 ∧ p q=0 ∧ r 0=0 ∧ r q=0) :
    tally (column q c).edges (ends p r)=2*(mass (q+1) p+mass (q+1) r) := by
  unfold column;split
  · have := pathD q p r;omega
  have h := pathD q (fun i => p (q-i)) (fun i => r (q-i))
  simp only [mirMass,Nat.sub_self,Nat.sub_zero,l.1,l.2.2.2,Nat.add_zero] at h
  simp only [flip,pa,pb,tally,map_map]
  exact h

theorem stripD (b q c k) (p r : Mark)
    (z : ∀ i, i≤k → ∀ t, t=0 ∨ t=q → p ((q+1)*i+t)=0 ∧ r ((q+1)*i+t)=0) :
    tally (strip b q c k).edges (ends p r)=2*vol (strip b q c k) p r := by
  induction k generalizing c p r with
  | _ =>
    have zm (u) (l : u=0 ∨ u=q) : p u=0 ∧ r u=0 := by simpa using z 0 (by omega) u l
    have h := colD q c p r ⟨(zm 0 (.inl rfl)).1,(zm q (.inr rfl)).1,
      (zm 0 (.inl rfl)).2,(zm q (.inr rfl)).2⟩
    first
    | simpa [strip,vol] using h
    | rename_i k ih
      let P := fun x => p (q+1+x)
      let R := fun x => r (q+1+x)
      have e := ih (c+1) P R (by
        intro i a t d
        dsimp [P,R]
        rw [show q+1+((q+1)*i+t)=(q+1)*(i+1)+t by rw [Nat.mul_succ];omega]
        exact z _ (by omega) _ d)
      have tip (j) : dir q j (endrow b q c)=0 ∨ dir q j (endrow b q c)=q := by
        unfold dir endrow;(repeat' split) <;> omega
      have a := (zm _ (tip c)).1
      have v := (z 1 (by omega) _ (tip (c+1))).2
      rw [Nat.mul_one] at v
      simp only [strip,join,vol,ca,cb,tally,map_append,map_cons,sum_append,sum_cons,map_map,
        Nat.add_assoc (q+1),massAdd (q+1)]
      change tally (column q c).edges (ends p r)+(p _+r _+tally (strip b q (c+1) k).edges (ends P R)) = _
      rw [h,e,a,v]
      unfold vol P R
      omega
end Stitch
