module

public import Spider.Unequal

@[expose] public section

namespace Patterson
open Mixed Rofa
set_option maxHeartbeats 2000000

/-- A labeled spider on the initial legs leaves a gap of k*n labels.
Its hub need only be close enough to that gap to prescribe a path start. -/
structure Outer (a t k n c : Nat) (p : Lab) : Prop where
  fit : p 0 ≤ c ∧ c < p 0+n
  cut : c≤a+t*n
  range : ∀ x, x≤a+t*n → p x≤c ∨ (c+k*n<p x ∧ p x≤a+t*n+k*n)
  labels : ∀ x y, x≤a+t*n → y≤a+t*n → p x=p y → x=y
  large : ∀ x, 0<x → x≤a+t*n → k*n<weight a n p x
  diffs : ∀ x y, 0<x → 0<y → x≤a+t*n → y≤a+t*n →
    weight a n p x=weight a n p y → x=y

theorem branch {a n i d : Nat} (hd : d<n) :
    parent a n (a+1+i*n+d) = if d=0 then 0 else a+i*n+d := by
  have e : a+1+i*n+d-a-1 = d+n*i := by rw [Nat.mul_comm n i]; omega
  simp only [parent,show ¬a+1+i*n+d≤a by omega,↓reduceIte,e,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hd]
  split <;> omega

theorem insertWithBlocks {a t k n c : Nat} {p : Lab} (hn : 0<n) (o : Outer a t k n c p) :
    ∃ g, c+1+g 0=p 0+n ∧ Grace a (t+k) n (pack (a+t*n) n p (blocks k n c (p 0) g)) := by
  obtain ⟨lr,ur⟩ := o.fit
  obtain ⟨g,hg,e⟩ := prescribe (n-1) (p 0+n-(c+1)) (by omega)
  let b := blocks k n c (p 0) g
  have seam : c+1+g 0=p 0+n := by omega
  have fan : Fan k n (p 0) b := blockFan hn hg seam
  have bv (i d) (hi : i<k) (hd : d<n) : c<b i (d+1) ∧ b i (d+1)≤c+k*n :=
    blockBound hg hi hd
  have bw (i d) (hi : i<k) (hd : d<n) : wt (b i) d≤k*n := by
    cases d with
    | zero => unfold b; rw [first seam]; exact Nat.mul_le_mul_right n hi
    | succ d =>
      have := bv i d hi (by omega); have := bv i (d+1) hi hd
      unfold wt gap; omega
  let A := a+t*n
  let f := pack A n p b
  have total : a+(t+k)*n=A+k*n := by simp [A,Nat.add_mul,Nat.add_assoc]
  have cut : c≤A := o.cut
  have node (x) (hx : x≤A) : f x=p x := by simp [f,pack,hx]
  have ed (x) (hx : x≤A) : weight a n f x=weight a n p x := by
    have hp : parent a n x≤A := by unfold parent; split <;> (try split) <;> omega
    rw [weight,node _ hx,node _ hp]; rfl
  have block (i d) (hi : i<k) (hd : d<n) :
      f (A+1+i*n+d)=b i (d+1) ∧ weight a n f (A+1+i*n+d)=wt (b i) d := by
    have eq : parent a n (A+1+i*n+d)=parent A n (A+1+i*n+d) := by
      have E : A+1+i*n+d=a+1+(t+i)*n+d := by unfold A; rw [Nat.add_mul]; omega
      rw [branch hd,E,branch hd]
      unfold A; rw [Nat.add_mul]; split <;> omega
    refine ⟨atNode hd,?_⟩
    rw [weight,eq]
    exact atEdge hd (fan.root i hi)
  have pv (x) (hx : x≤A) : p x≤c ∨ (c+k*n<p x ∧ p x≤A+k*n) := o.range x hx
  have pw (x) (px : 0<x) (hx : x≤A) := o.large x px hx
  refine ⟨g,seam,?_⟩
  change Grace a (t+k) n f
  constructor
  · intro x hx
    by_cases s : x≤A
    · rw [node x s]; have := pv x s; omega
    obtain ⟨i,d,hi,hd,rfl⟩ := decode (a:=A) (k:=k) (x:=x) hn (by omega) (by omega)
    rw [(block i d hi hd).1]; have := bv i d hi hd; omega
  · intro x y hx hy eq
    by_cases l : x≤A
    · rw [node x l] at eq
      by_cases r : y≤A
      · rw [node y r] at eq; exact o.labels x y l r eq
      obtain ⟨j,e,hj,he,rfl⟩ := decode (a:=A) (k:=k) (x:=y) hn (by omega) (by omega)
      rw [(block j e hj he).1] at eq
      have := pv x l; have := bv j e hj he; omega
    obtain ⟨i,d,hi,hd,rfl⟩ := decode (a:=A) (k:=k) (x:=x) hn (by omega) (by omega)
    rw [(block i d hi hd).1] at eq
    by_cases r : y≤A
    · rw [node y r] at eq; have := pv y r; have := bv i d hi hd; omega
    obtain ⟨j,e,hj,he,rfl⟩ := decode (a:=A) (k:=k) (x:=y) hn (by omega) (by omega)
    rw [(block j e hj he).1] at eq
    obtain ⟨rfl,rfl⟩ := fan.labels i j d e hi hj hd he eq
    rfl
  · intro x y px py hx hy eq
    by_cases l : x≤A
    · rw [ed x l] at eq
      by_cases r : y≤A
      · rw [ed y r] at eq
        exact o.diffs x y px py l r eq
      obtain ⟨j,e,hj,he,rfl⟩ := decode (a:=A) (k:=k) (x:=y) hn (by omega) (by omega)
      rw [(block j e hj he).2] at eq
      have := pw x px l; have := bw j e hj he; omega
    obtain ⟨i,d,hi,hd,rfl⟩ := decode (a:=A) (k:=k) (x:=x) hn (by omega) (by omega)
    rw [(block i d hi hd).2] at eq
    by_cases r : y≤A
    · rw [ed y r] at eq; have := pw y py r; have := bw i d hi hd; omega
    obtain ⟨j,e,hj,he,rfl⟩ := decode (a:=A) (k:=k) (x:=y) hn (by omega) (by omega)
    rw [(block j e hj he).2] at eq
    obtain ⟨rfl,rfl⟩ := fan.diffs i j d e hi hj hd he eq
    rfl

theorem insert {a t k n c : Nat} {p : Lab} (hn : 0<n) (o : Outer a t k n c p) :
    ∃ f, Grace a (t+k) n f ∧ ∀ x, x≤a+t*n → f x=p x := by
  obtain ⟨g,_,h⟩ := insertWithBlocks hn o
  exact ⟨_,h,fun x hx => by simp [pack,hx]⟩
