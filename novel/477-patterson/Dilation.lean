import Pairing
namespace Patterson.Dilation
open Mixed Rofa
set_option maxHeartbeats 4000000

def scale (xs : List Nat) (n : Nat) := xs.map (· * n)

theorem size (xs : List Nat) (n : Nat) : (scale xs n).sum = xs.sum*n := by
  induction xs with
  | nil => simp [scale]
  | cons a xs ih => simp [scale] at *; rw [ih,Nat.add_mul]

private theorem start (xs : List Nat) {n u d : Nat} (hd : d<n) :
    begins (scale xs n) (1+u*n+d)=true ↔ d=0 ∧ begins xs (u+1)=true := by
  induction xs generalizing u with
  | nil => simp [scale,begins]
  | cons a xs ih =>
    change begins (a*n :: scale xs n) _ = true ↔ _
    by_cases h : u<a
    · have := apart (n:=n) h
      simp only [begins,show 1+u*n+d≤a*n by omega,show u+1≤a by omega,
        ↓reduceIte,beq_iff_eq]
      by_cases z : u=0
      · simp [z]
      have := Nat.mul_le_mul_right n (show 1≤u by omega)
      omega
    have := Nat.mul_le_mul_right n (show a≤u by omega)
    simp only [begins,show ¬1+u*n+d≤a*n by omega,show ¬u+1≤a by omega,↓reduceIte]
    rw [show 1+u*n+d-a*n=1+(u-a)*n+d by rw [Nat.sub_mul]; omega,
      show u+1-a=u-a+1 by omega,ih]

-- Reset the orientation at each leg.
private def rev (xs : List Nat) : Nat → Bool
  | 0 => false
  | u+1 => if begins xs (u+2) then false else !(rev xs u)

private theorem initial {xs : List Nat} {u : Nat} (h : begins xs (u+1)=true) :
    rev xs u=false := by
  cases u with
  | zero => rfl
  | succ u => simp [rev,show begins xs (u+2)=true from h]

-- Index the fan by vertex labels inside blocks and edge weights at joins.
private def slot (xs : List Nat) (b : Lab) (pay : Bool) (u : Nat) :=
  (if pay then edge xs b (u+1) else b (u+1))-1

variable {xs : List Nat} {b : Lab}

private theorem rangeSlot (hb : Graceful xs b) (z : b 0=0)
    (pay : Bool) {u : Nat} (hu : u<xs.sum) :
    0 < (if pay then edge xs b (u+1) else b (u+1)) ∧
    (if pay then edge xs b (u+1) else b (u+1)) ≤ xs.sum := by
  let p := if begins xs (u+1) then 0 else u+1-1
  have hp : p≤u := by unfold p; split <;> omega
  have a := hb.1 (u+1) hu
  have c := hb.1 p (by omega)
  have ne : b p ≠ b (u+1) := fun e => by
    have := hb.2.1 p _ (by omega) hu e
    omega
  have nz : b 0 ≠ b (u+1) := fun e => by
    have := hb.2.1 0 _ (by omega) hu e
    omega
  change 0 < (if pay then dist (b p) (b (u+1)) else b (u+1)) ∧
    (if pay then dist (b p) (b (u+1)) else b (u+1)) ≤ xs.sum
  unfold dist
  split <;> omega

private theorem sb (hb : Graceful xs b) (z : b 0=0)
    (pay : Bool) {u : Nat} (hu : u<xs.sum) : slot xs b pay u < xs.sum := by
  have := rangeSlot hb z pay hu
  unfold slot; omega

private theorem si (hb : Graceful xs b) (z : b 0=0)
    (pay : Bool) {u v : Nat} (hu : u<xs.sum) (hv : v<xs.sum)
    (e : slot xs b pay u=slot xs b pay v) : u=v := by
  have a := rangeSlot hb z pay hu
  have c := rangeSlot hb z pay hv
  cases pay <;> simp only [slot,Bool.false_eq_true,↓reduceIte] at a c e
  · have eq : b (u+1)=b (v+1) := by omega
    exact Nat.succ.inj (hb.2.1 _ _ hu hv eq)
  · have eq : edge xs b (u+1)=edge xs b (v+1) := by omega
    exact Nat.succ.inj (hb.2.2 _ _ (by omega) (by omega) hu hv eq)

private theorem joinGap {k i j n d : Nat} {g : Seq}
    (hi : i<k) (hj : j<k) (hd : 0<d) :
    dist (blocks k n 0 0 g i d) (blocks k n 0 0 g j d) =
    dist (i+1) (j+1)*n := by
  simp only [blocks,show d≠0 by omega,↓reduceIte,dist,idx]
  split <;> simp only [Nat.add_mul,Nat.sub_mul,Nat.one_mul]
  · omega
  · have hi' := apart (n:=n) hi
    have := apart (n:=n) hj
    omega

private def label (xs : List Nat) (b : Lab) (n : Nat) (g : Seq) (x : Nat) : Nat :=
  if x=0 then 0 else
    let u := (x-1)/n
    let d := (x-1)%n
    blocks xs.sum n 0 0 g (slot xs b false u) ((if rev xs u then n-1-d else d)+1)

private theorem atBlock {n u d : Nat} {g : Seq} (hd : d<n) :
    label xs b n g (1+u*n+d) =
      blocks xs.sum n 0 0 g (slot xs b false u) ((if rev xs u then n-1-d else d)+1) := by
  have hn : 0<n := by omega
  have e : 1+u*n+d-1=d+n*u := by rw [Nat.mul_comm n u]; omega
  simp only [label,show 1+u*n+d≠0 by omega,↓reduceIte,e]
  rw [Nat.add_mul_div_left _ _ hn,Nat.div_eq_of_lt hd,Nat.zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hd]

private def depth (xs : List Nat) (n u d : Nat) := if rev xs u ∧ d≠0 then n-d else d

private theorem firstLeg (ys : List Nat) (p : 0<ys.sum) : begins ys 1=true := by
  induction ys with
  | nil => simp at p
  | cons a ys ih =>
    cases a with
    | zero => simpa [begins] using ih (by simpa using p)
    | succ a => simp [begins]

private theorem liftEdge (hb : Graceful xs b) (z : b 0=0)
    {n u d : Nat} {g : Seq} (s : 1+g 0=n)
    (hu : u<xs.sum) (hd : d<n) :
    edge (scale xs n) (label xs b n g) (1+u*n+d) =
      wt (blocks xs.sum n 0 0 g (slot xs b (d==0) u)) (depth xs n u d) := by
  have hn : 0<n := by omega
  have link := start xs (u:=u) hd
  cases d with
  | zero =>
    rw [show depth xs n u 0=0 by simp [depth]]
    change _ = wt (blocks xs.sum n 0 0 g (slot xs b true u)) 0
    rw [first (show 0+1+g 0=0+n by omega)]
    have pay : slot xs b true u+1=edge xs b (u+1) := by
      have t := rangeSlot hb z true hu
      simp only [slot,↓reduceIte] at t ⊢
      omega
    rw [pay]
    by_cases h : begins xs (u+1)=true
    · rw [edge,ite_eq_left (link.mpr ⟨rfl,h⟩),atBlock hn,initial h]
      have t := rangeSlot hb z false hu
      simp [label,slot,edge,h,z,blocks,idx,dist,Nat.sub_mul] at t ⊢
      have q := Nat.mul_le_mul_right n (show 1≤b (u+1) by omega)
      omega
    have no : begins (scale xs n) (1+u*n+0) ≠ true := fun t => h (link.mp t).2
    rw [edge,ite_eq_right no,atBlock hn,edge,ite_eq_right h]
    cases u with
    | zero =>
      exact False.elim (h (firstLeg xs hu))
    | succ v =>
      have hv : v<xs.sum := by omega
      rw [show 1+(v+1)*n+0-1=1+v*n+(n-1) by rw [Nat.succ_mul]; omega,
        atBlock (show n-1<n by omega)]
      have J (d : Nat) (pd : 0<d) :=
        joinGap (n:=n) (g:=g) (sb hb z false hv) (sb hb z false hu) pd
      have R : rev xs (v+1)= !(rev xs v) := by
        rw [rev,ite_eq_right h]
      have B (w : Nat) (hw : w<xs.sum) : slot xs b false w+1=b (w+1) := by
        have t := rangeSlot hb z false hw
        simp only [slot,Bool.false_eq_true,↓reduceIte] at t ⊢
        omega
      rw [R, Nat.add_sub_cancel]
      cases rev xs v
      · simp only [Bool.not_false,Bool.false_eq_true,↓reduceIte,Nat.sub_zero,
          show n-1+1=n by omega]
        rw [J n hn,B v hv,B (v+1) hu]
      · simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte,Nat.sub_self]
        rw [J 1 (by omega),B v hv,B (v+1) hu]
  | succ d =>
    have no : begins (scale xs n) (1+u*n+(d+1)) ≠ true :=
      fun e => Nat.succ_ne_zero d (link.mp e).1
    rw [edge,ite_eq_right no,show 1+u*n+(d+1)-1=1+u*n+d by omega,
      atBlock (show d<n by omega),atBlock hd]
    cases r : rev xs u
    · simp [depth,r,wt,dist,gap]
    · simp [depth,r,wt,dist,gap,
        show n-1-d+1=n-(d+1)+1 by omega,show n-1-(d+1)+1=n-(d+1) by omega] <;> omega

/-- Uniformly subdivide every leg, retaining zero at the hub. -/
theorem lift (hb : Graceful xs b) (z : b 0=0) (n : Nat) (hn : 0<n) :
    ∃ f, Graceful (scale xs n) f ∧ f 0=0 := by
  obtain ⟨g,hg,start⟩ := prescribe (n-1) (n-1) (by omega)
  have s : 1+g 0=n := by omega
  have fan := blockFan (k:=xs.sum) (c:=0) (r:=0) hn hg (by simpa using s)
  let f := label xs b n g
  have sz : (scale xs n).sum=xs.sum*n := by
    exact size xs n
  have bounds (u d : Nat) (hu : u<xs.sum) (hd : d<n) :
      0<f (1+u*n+d) ∧ f (1+u*n+d)≤xs.sum*n := by
    dsimp only [f]
    rw [atBlock hd]
    simpa using (blockBound (c:=0) (r:=0) hg (sb hb z false hu)
      (show (if rev xs u then n-1-d else d)<n by split <;> omega))
  have decode' (x : Nat) (hx : x≤xs.sum*n) (px : 0<x) :
      ∃ u d, u<xs.sum ∧ d<n ∧ x=1+u*n+d := by
    simpa using (decode (a:=0) (k:=xs.sum) (x:=x) hn px (by simpa using hx))
  have hub : f 0=0 := by simp [f,label]
  refine ⟨f,?_,hub⟩
  unfold Graceful; rw [sz]
  refine ⟨?_,?_,?_⟩
  · intro x hx
    by_cases z : x=0
    · subst x; simp [hub]
    obtain ⟨u,d,hu,hd,rfl⟩ := decode' x hx (by omega)
    exact (bounds u d hu hd).2
  · intro x y hx hy e
    by_cases p : x=0
    · by_cases q : y=0
      · omega
      obtain ⟨v,j,hv,hj,rfl⟩ := decode' y hy (by omega)
      have := (bounds v j hv hj).1
      rw [p,hub] at e; omega
    obtain ⟨u,d,hu,hd,rfl⟩ := decode' x hx (by omega)
    by_cases q : y=0
    · have := (bounds u d hu hd).1
      rw [q,hub] at e; omega
    obtain ⟨v,j,hv,hj,rfl⟩ := decode' y hy (by omega)
    dsimp only [f] at e
    rw [atBlock hd,atBlock hj] at e
    have h := fan.labels _ _ _ _ (sb hb z false hu) (sb hb z false hv)
      (by split <;> omega) (by split <;> omega) e
    have := si hb z false hu hv h.1
    subst v
    have hh := h.2
    split at hh <;> omega
  · intro x y px py hx hy e
    obtain ⟨u,d,hu,hd,rfl⟩ := decode' x hx px
    obtain ⟨v,j,hv,hj,rfl⟩ := decode' y hy py
    dsimp only [f] at e
    rw [liftEdge hb z s hu hd,liftEdge hb z s hv hj] at e
    have h := fan.diffs _ _ _ _ (sb hb z _ hu) (sb hb z _ hv)
      (by unfold depth; split <;> omega) (by unfold depth; split <;> omega) e
    have align : (d==0) = (j==0) := by
      have hh := h.2
      have same : d=0 ↔ j=0 := by
        unfold depth at hh
        (repeat' split at hh) <;> omega
      cases d <;> cases j <;> first | rfl | omega
    have h₁ := h.1
    rw [align] at h₁
    have := si hb z _ hu hv h₁
    subst v
    have hh := h.2
    cases r : rev xs u <;> simp [depth,r] at hh <;> (repeat' split at hh) <;> omega

def Hub (ys : List Nat) := ∃ f, Graceful ys f ∧ f 0=0

private theorem oldStart (ys : List Nat) (x : Nat) (hx : x≤ys.sum) :
    begins (ys ++ [1]) x = begins ys x := by
  induction ys generalizing x with
  | nil => simp at hx; simp [hx,begins]
  | cons a ys ih =>
    simp only [List.cons_append,begins]
    split
    · rfl
    · exact ih _ (by simp only [List.sum_cons] at hx; omega)

private theorem newStart (ys : List Nat) : begins (ys ++ [1]) (ys.sum+1)=true := by
  induction ys with
  | nil => rfl
  | cons a ys ih =>
    simp only [List.cons_append,List.sum_cons,begins,
      show ¬a+ys.sum+1≤a by omega,↓reduceIte,show a+ys.sum+1-a=ys.sum+1 by omega]
    exact ih

theorem leaf (h : Hub xs) : Hub (xs ++ [1]) := by
  obtain ⟨f,hf,z⟩ := h
  let g := fun x => if x≤xs.sum then f x else x
  have old (x : Nat) (hx : x≤xs.sum) : g x=f x := ite_eq_left hx
  have bound (x : Nat) (hx : x≤xs.sum) : g x≤xs.sum := by
    rw [old x hx]; exact hf.1 x hx
  have top : g (xs.sum+1)=xs.sum+1 := ite_eq_right (by omega)
  have zero : g 0=0 := (old 0 (by omega)).trans z
  have oe (x : Nat) (hx : x≤xs.sum) : edge (xs ++ [1]) g x=edge xs f x := by
    rw [edge,oldStart xs x hx,old x hx,old _ (by split <;> omega)]
    rfl
  have eb (x : Nat) (hx : x≤xs.sum) : edge (xs ++ [1]) g x≤xs.sum := by
    have := bound (if begins (xs ++ [1]) x then 0 else x-1) (by split <;> omega)
    have := bound x hx
    unfold edge dist; omega
  have et : edge (xs ++ [1]) g (xs.sum+1)=xs.sum+1 := by
    simp [edge,newStart,zero,top,dist]
  refine ⟨g,?_,zero⟩
  unfold Graceful
  simp only [List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero]
  refine ⟨?_,?_,?_⟩
  · intro x hx
    rcases Nat.eq_or_lt_of_le hx with rfl | lt
    · exact Nat.le_of_eq top
    · exact Nat.le.step (bound x (by omega))
  · intro x y hx hy e
    rcases Nat.eq_or_lt_of_le hx with rfl | lx <;> rcases Nat.eq_or_lt_of_le hy with rfl | ly
    · rfl
    · have := bound y (by omega); omega
    · have := bound x (by omega); omega
    · rw [old x (by omega),old y (by omega)] at e
      exact hf.2.1 x y (by omega) (by omega) e
  · intro x y px py hx hy e
    rcases Nat.eq_or_lt_of_le hx with rfl | lx <;> rcases Nat.eq_or_lt_of_le hy with rfl | ly
    · rfl
    · have := eb y (by omega); omega
    · have := eb x (by omega); omega
    · rw [oe x (by omega),oe y (by omega)] at e
      exact hf.2.2 x y px py (by omega) (by omega) e

theorem layer (h : Hub xs) (k n : Nat) (hn : 0<n) :
    Hub (scale xs n ++ List.replicate k n) := by
  have units (p : Nat) : Hub (xs ++ List.replicate p 1) := by
    induction p with
    | zero => simpa using h
    | succ p ih =>
      rw [List.replicate_succ',← List.append_assoc]
      exact leaf ih
  obtain ⟨b,hb,z⟩ := units k
  unfold Hub
  simpa [scale] using lift hb z n hn

theorem emptyHub : Hub [] := by
  refine ⟨id,?_,rfl⟩
  simp [Graceful]
  intros; omega

/-- Arbitrary ratios and multiplicities, with the hub prescribed. -/
theorem twoLengths (m n p k : Nat) (hm : 0<m) (hn : 0<n) :
    Hub (List.replicate p (m*n) ++ List.replicate k n) := by
  have h : Hub (List.replicate p m) := by simpa [scale] using layer emptyHub p m hm
  simpa [scale] using layer h k n hn

#print axioms layer
#print axioms twoLengths
#print axioms lift
end Patterson.Dilation

