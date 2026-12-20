module

public import Spider.Model
public import Spider.Blocks

@[expose] public section

namespace Mixed
open Rofa
set_option maxHeartbeats 2000000

def pack (a n : Nat) (p : Seq) (b : Rows) : Lab := fun x =>
  if x≤a then p x else b ((x-a-1)/n) ((x-a-1)%n+1)

theorem decode {a k n x : Nat} (hn : 0<n) (lo : a<x) (hi : x≤a+k*n) :
    ∃ i d, i<k ∧ d<n ∧ x=a+1+i*n+d := by
  exact ⟨(x-a-1)/n,(x-a-1)%n,(Nat.div_lt_iff_lt_mul hn).mpr (by omega),
    Nat.mod_lt _ hn,by have := Nat.div_add_mod' (x-a-1) n; omega⟩

theorem atNode {a n i d : Nat} {p : Seq} {b : Rows} (hd : d<n) :
    pack a n p b (a+1+i*n+d) = b i (d+1) := by
  have e : a+1+i*n+d-a-1 = d+n*i := by rw [Nat.mul_comm n i]; omega
  simp only [pack,show ¬a+1+i*n+d≤a by omega,↓reduceIte,e]
  rw [Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt hd,Nat.zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hd]

theorem atEdge {a n i d : Nat} {p : Seq} {b : Rows} (hd : d<n) (hub : b i 0=p 0) :
    weight a n (pack a n p b) (a+1+i*n+d) = wt (b i) d := by
  have e : a+1+i*n+d-a-1 = d+n*i := by rw [Nat.mul_comm n i]; omega
  have prev : pack a n p b (parent a n (a+1+i*n+d)) = b i d := by
    simp only [parent,show ¬a+1+i*n+d≤a by omega,↓reduceIte,e,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hd]
    cases d with
    | zero => simp [pack,hub]
    | succ d =>
      rw [ite_eq_right (by omega),show a+1+i*n+(d+1)-1=a+1+i*n+d by omega]
      exact atNode (by omega)
  unfold weight
  rw [prev,atNode hd]; rfl

theorem attach {a k n : Nat} {p : Seq} {b : Rows} (hn : 0<n)
    (pv : ∀ x, x≤a → p x≤a/2 ∨ (a/2+k*n<p x ∧ p x≤a+k*n))
    (pi : ∀ x y, x≤a → y≤a → p x=p y → x=y)
    (pw : ∀ x, x<a → k*n<wt p x)
    (pu : ∀ x y, x<a → y<a → wt p x=wt p y → x=y)
    (fan : Fan k n (p 0) b)
    (bv : ∀ i d, i<k → d<n → a/2<b i (d+1) ∧ b i (d+1)≤a/2+k*n)
    (bw : ∀ i d, i<k → d<n → wt (b i) d≤k*n) :
    Grace a k n (pack a n p b) := by
  let f := pack a n p b
  have node (x) (hx : x≤a) : f x=p x := by simp [f,pack,hx]
  have ed (x) (px : 0<x) (hx : x≤a) : weight a n f x=wt p (x-1) := by
    simp only [weight,parent,hx,↓reduceIte,node _ hx,node (x-1) (by omega),wt,
      show x-1+1=x by omega]; rfl
  have block (i d) (hi : i<k) (hd : d<n) :
      f (a+1+i*n+d)=b i (d+1) ∧ weight a n f (a+1+i*n+d)=wt (b i) d :=
    ⟨atNode hd,atEdge hd (fan.root i hi)⟩
  change Grace a k n f
  constructor
  · intro x hx
    by_cases s : x≤a
    · rw [node x s]; have := pv x s; omega
    obtain ⟨i,d,hi,hd,rfl⟩ := decode hn (by omega) hx
    rw [(block i d hi hd).1]; have := bv i d hi hd; omega
  · intro x y hx hy eq
    by_cases l : x≤a
    · rw [node x l] at eq
      by_cases r : y≤a
      · rw [node y r] at eq; exact pi x y l r eq
      obtain ⟨j,e,hj,he,rfl⟩ := decode hn (by omega) hy
      rw [(block j e hj he).1] at eq
      have := pv x l; have := bv j e hj he; omega
    obtain ⟨i,d,hi,hd,rfl⟩ := decode hn (by omega) hx
    rw [(block i d hi hd).1] at eq
    by_cases r : y≤a
    · rw [node y r] at eq; have := pv y r; have := bv i d hi hd; omega
    obtain ⟨j,e,hj,he,rfl⟩ := decode hn (by omega) hy
    rw [(block j e hj he).1] at eq
    obtain ⟨rfl,rfl⟩ := fan.labels i j d e hi hj hd he eq
    rfl
  · intro x y px py hx hy eq
    by_cases l : x≤a
    · rw [ed x px l] at eq
      by_cases r : y≤a
      · rw [ed y py r] at eq
        have := pu (x-1) (y-1) (by omega) (by omega) eq; omega
      obtain ⟨j,e,hj,he,rfl⟩ := decode hn (by omega) hy
      rw [(block j e hj he).2] at eq
      have := pw (x-1) (by omega); have := bw j e hj he; omega
    obtain ⟨i,d,hi,hd,rfl⟩ := decode hn (by omega) hx
    rw [(block i d hi hd).2] at eq
    by_cases r : y≤a
    · rw [ed y py r] at eq; have := pw (y-1) (by omega); have := bw i d hi hd; omega
    obtain ⟨j,e,hj,he,rfl⟩ := decode hn (by omega) hy
    rw [(block j e hj he).2] at eq
    obtain ⟨rfl,rfl⟩ := fan.diffs i j d e hi hj hd he eq
    rfl

theorem offset {a k n d : Nat} {g : Seq} (hn : 0<n) (hd : d≤a)
    (h : Alpha a g) (z : g d=0) (fit : a/2<g 0+n) : Hit a k n d := by
  let N := a+k*n
  have le : a≤N := by unfold N; omega
  let p := expand N g
  have r : p 0=g 0 := by simp [p,expand]
  have cut := h.bound 0 (by omega)
  simp [cap] at cut
  obtain ⟨s,hs,e⟩ := prescribe (n-1) (g 0+n-(a/2+1)) (by omega)
  let b := blocks k n (a/2) (p 0) s
  have seam : a/2+1+s 0=p 0+n := by omega
  have fan : Fan k n (p 0) b := blockFan hn hs seam
  have vb (i x) (hi : i<k) (hx : x<n) : a/2<b i (x+1) ∧ b i (x+1)≤a/2+k*n :=
    blockBound hs hi hx
  have wb (i x) (hi : i<k) (hx : x<n) : wt (b i) x≤k*n := by
    cases x with
    | zero => unfold b; rw [first seam]; exact Nat.mul_le_mul_right n hi
    | succ x =>
      have := vb i x hi (by omega); have := vb i (x+1) hi hx
      unfold wt gap; omega
  have good : Grace a k n (pack a n p b) := by
    apply attach hn _ (separate h le) _ _ fan vb wb
    · intro x hx
      have t := band h le x hx
      change p x ≤ _ ∨ _
      unfold p N at *; omega
    · intro x hx
      have t := cost h le x hx
      have := h.small x hx
      unfold p N at *; omega
    · intro x y hx hy eq
      have := cost h le x hx; have := cost h le y hy
      unfold p at eq
      apply h.diff x y hx hy; omega
  by_cases low : d%2=0
  · exact ⟨_,good,by simp [pack,hd,p,expand,low,z]⟩
  exact ⟨_,good.complement,by simp [pack,hd,p,expand,low,z,N]⟩

theorem unequal (a k n d : Nat) (lt : a<2*n) (hd : d≤a) (ok : a≠4 ∨ d≠2) :
    Hit a k n d := by
  obtain ⟨g,h,z⟩ := position a d hd ok
  exact offset (by omega) hd h z (by omega)
