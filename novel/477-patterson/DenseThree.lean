import AllDoubled

namespace Patterson
namespace Dense3
open Mixed Rofa
set_option maxHeartbeats 3000000

def slot3 (u : Nat) : Nat :=
  if u=0 then 1 else if u=1 then 0 else if u=2 then 5 else if u=3 then 2 else
  if u=4 then 7 else if u=5 then 3 else if u=6 then 4 else if u=7 then 6 else u

theorem slot3Lt {u K : Nat} (h : 8≤K) (hu : u<K) : slot3 u<K := by
  unfold slot3
  repeat' split
  all_goals omega

theorem slot3Inj {u v : Nat} (h : slot3 u=slot3 v) : u=v := by
  unfold slot3 at h
  repeat' split at h
  all_goals omega


-- Reversed vertices count from n-1 down to 0. Reversed edges use 0
-- at the join, followed by n-1 down to 1.
def coord (edgeMode : Bool) (n u d : Nat) :=
  if back 3 u then
    if edgeMode then (if d=0 then 0 else n-d) else n-1-d
  else d

def index (mode : Bool) (a n x : Nat) :=
  let u := (x-a-1)/n
  let d := (x-a-1)%n
  if x≤a then x else a+1+slot3 u*n+coord mode n u d

theorem indexEq {a n u d : Nat} {mode} (hd : d<n) :
    index mode a n (a+1+u*n+d) = a+1+slot3 u*n+coord mode n u d := by
  have e : a+1+u*n+d-a-1=d+n*u := by rw [Nat.mul_comm n u]; omega
  simp only [index,show ¬a+1+u*n+d≤a by omega,↓reduceIte,e]
  rw [Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt hd,Nat.zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hd]

theorem smallCoord {n d : Nat} (u : Nat) (mode) (hd : d<n) :
    coord mode n u d<n := by
  unfold coord; repeat' split
  all_goals omega

theorem indexRange {a n K x : Nat} (mode) (hn : 0<n) (fit : 8≤K)
    (hx : x≤a+K*n) :
    index mode a n x ≤ a+K*n ∧ (0<x → 0<index mode a n x) := by
  by_cases t : x≤a
  · simp [index,t,hx]
  obtain ⟨u,d,hu,hd,rfl⟩ := decode hn (by omega) hx
  rw [indexEq hd]
  have := apart (n:=n) (slot3Lt fit hu)
  have := smallCoord u mode hd
  omega

theorem indexInj {a n K x y : Nat} {mode} (hn : 0<n)
    (hx : x≤a+K*n) (hy : y≤a+K*n) (eq : index mode a n x=index mode a n y) : x=y := by
  by_cases l : x≤a
  · by_cases r : y≤a
    · simpa [index,l,r] using eq
    simp only [index,l,r,↓reduceIte] at eq; omega
  by_cases r : y≤a
  · simp only [index,l,r,↓reduceIte] at eq; omega
  obtain ⟨u,d,hu,hd,rfl⟩ := decode hn (by omega) hx
  obtain ⟨v,e,hv,he,rfl⟩ := decode hn (by omega) hy
  rw [indexEq hd,indexEq he] at eq
  have := smallCoord u mode hd
  have := smallCoord v mode he
  have h := near (n:=n) (i:=slot3 u) (j:=slot3 v) (by omega) (by omega)
  have := slot3Inj h
  subst v
  unfold coord at eq; repeat' split at eq
  all_goals omega

theorem carry {a k n c r : Nat} {g f : Lab} (hn : 0<n) (fit : 2≤k) (root : f 0=r) (s : c+1+g 0=r+n)
    (i) (pi : 0<i) (hi : i≤a+(6+k)*n) :
    let F := pack a n f (blocks (6+k) n c r g)
    edge (Legs a 3 k n) (fun x => F (index false a n x)) i =
      weight a n F (index true a n i) := by
  intro F
  by_cases l : i≤a
  · by_cases t : i=1
    · subst i; simp [edge,Legs,begins,index,weight,parent,l]
    simp [edge,Legs,begins,index,weight,parent,l,t,show i-1≤a by omega]
  obtain ⟨u,d,hu,hd,rfl⟩ := decode hn (by omega) hi
  have link := startsSlot (a:=a) (p:=3) (k:=k) hu hd
  have prev (j) (hj : j+1<n) :
      index false a n (a+1+u*n+(j+1)-1) =
        a+1+slot3 u*n+coord false n u j := by
    rw [show a+1+u*n+(j+1)-1=a+1+u*n+j by omega,indexEq (by omega : j<n)]
  simp only [edge,weight]
  rw [indexEq hd,indexEq hd,branch (smallCoord u true hd)]
  by_cases b : back 3 u
  · rw [ite_eq_right (by simp [link,b])]
    cases d with
    | zero =>
      have pu : 0<u := by unfold back at b; omega
      have last : a+1+u*n+0-1=a+1+(u-1)*n+(n-1) := by
        rw [Nat.sub_mul,Nat.one_mul]; have := Nat.mul_le_mul_right n pu
        rw [Nat.one_mul] at this; omega
      have bf : ¬back 3 (u-1) := by unfold back at *; omega
      have sf : slot3 (u-1)=2*slot3 u+1 := by
        unfold back at b
        have h : u=1 ∨ u=3 ∨ u=5 := by omega
        rcases h with rfl|rfl|rfl <;> decide
      rw [last,indexEq (by omega : n-1<n)]
      simp only [Nat.sub_zero,coord,b,bf,sf,↓reduceIte,Bool.false_eq_true]
      unfold F
      rw [atNode (by omega : n-1<n),atNode (by omega : n-1<n),atNode hn,
        show n-1+1=n by omega]
      have large : 2*slot3 u+1<6+k := by
        rw [← sf]
        exact slot3Lt (by omega) (by omega)
      have h := tips (K:=6+k) s hn (u:=slot3 u+1) (by omega)
        (by omega : 2*(slot3 u+1)-1<6+k)
      have e0 : slot3 u+1-1=slot3 u := by omega
      have e1 : 2*(slot3 u+1)-1=2*slot3 u+1 := by omega
      rw [e0,e1] at h
      unfold wt at h
      simpa [pack,blocks,show n≠0 by omega,dist,gap,root] using h
    | succ j =>
      rw [prev j hd]
      simp only [coord,b,↓reduceIte,Bool.false_eq_true,Nat.succ_ne_zero,
        show n-(j+1)≠0 by omega]
      rw [show a+slot3 u*n+(n-(j+1))=a+1+slot3 u*n+(n-1-(j+1)) by omega,
        show n-1-j=n-(j+1) by omega]
      unfold dist; omega
  · simp only [coord,b,↓reduceIte]
    cases d with
    | zero => rw [ite_eq_left (link.mpr ⟨rfl,b⟩)]; simp [index]
    | succ j =>
      rw [ite_eq_right (by simp [link]),prev j hd]
      simp only [coord,b,↓reduceIte,Nat.succ_ne_zero]
      rw [show a+slot3 u*n+(j+1)=a+1+slot3 u*n+j by omega]

theorem fuse {a k n c r : Nat} {g f : Lab} (hn : 0<n) (fit : 2≤k)
    (root : f 0=r) (s : c+1+g 0=r+n)
    (old : Grace a (6+k) n (pack a n f (blocks (6+k) n c r g))) :
    ∃ l, Graceful (Legs a 3 k n) l ∧ ∀ d, d≤a → l d=f d := by
  let F := pack a n f (blocks (6+k) n c r g)
  have ok : 8≤6+k := by omega
  refine ⟨fun x => F (index false a n x),?_,fun d hd => by simp [F,index,pack,hd]⟩
  unfold Graceful; rw [size]
  refine ⟨fun x hx => old.bound _ (indexRange _ hn ok hx).1,?_,?_⟩
  · intro x y hx hy e
    exact indexInj hn hx hy (old.inj _ _ (indexRange false hn ok hx).1
      (indexRange false hn ok hy).1 e)
  · intro x y px py hx hy e
    have X := indexRange true hn ok hx
    have Y := indexRange true hn ok hy
    have wx := carry hn fit root s x px hx
    have wy := carry hn fit root s y py hy
    exact indexInj hn hx hy (old.diff _ _ (X.2 px) (Y.2 py) X.1 Y.1 (wx.symm.trans (e.trans wy)))

private theorem complement {ns : List Nat} {f : Lab} (g : Graceful ns f) :
    Graceful ns (fun i => ns.sum - f i) := by
  have w (x) (hx : x≤ns.sum) :
      edge ns (fun i => ns.sum-f i) x = edge ns f x := by
    have := g.1 x hx
    have := g.1 (if begins ns x then 0 else x-1) (by split <;> omega)
    simp only [edge,dist]; omega
  refine ⟨fun _ _ => Nat.sub_le _ _,?_,?_⟩
  · intro x y hx hy eq
    have := g.1 x hx; have := g.1 y hy
    dsimp only at eq
    exact g.2.1 x y hx hy (by omega)
  · intro x y px py hx hy e
    rw [w x hx,w y hy] at e
    exact g.2.2 x y px py hx hy e

-- The offset proof with the block witnesses retained for pairing.
theorem fusedOffset {a k n d : Nat} (plenty : 2≤k) {g : Seq} (hn : 0<n) (hd : d≤a)
    (h : Alpha a g) (z : g d=0) (fit : a/2<g 0+n) :
    ∃ f, Graceful (Legs a 3 k n) f ∧ f d=0 := by
  let K := 6+k
  let N := a+K*n
  have le : a≤N := by unfold N; omega
  let p := expand N g
  have r : p 0=g 0 := by simp [p,expand]
  have cut := h.bound 0 (by omega)
  simp [cap] at cut
  obtain ⟨s,hs,e⟩ := prescribe (n-1) (g 0+n-(a/2+1)) (by omega)
  let b := blocks K n (a/2) (p 0) s
  have seam : a/2+1+s 0=p 0+n := by omega
  have fan : Fan K n (p 0) b := blockFan hn hs seam
  have vb (i x) (hi : i<K) (hx : x<n) : a/2<b i (x+1) ∧ b i (x+1)≤a/2+K*n :=
    blockBound hs hi hx
  have wb (i x) (hi : i<K) (hx : x<n) : wt (b i) x≤K*n := by
    cases x with
    | zero => unfold b; rw [first seam]; exact Nat.mul_le_mul_right n hi
    | succ x =>
      have := vb i x hi (by omega); have := vb i (x+1) hi hx
      unfold wt gap; omega
  have good : Grace a K n (pack a n p b) := by
    apply Mixed.attach hn _ (separate h le) _ _ fan vb wb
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
  obtain ⟨l,gl,hv⟩ := fuse hn plenty r seam good
  by_cases low : d%2=0
  · exact ⟨_,gl,by simp [hv d hd,p,expand,low,z]⟩
  exact ⟨_,complement gl,by simp [hv d hd,p,expand,low,z,size,N,K]⟩

end Dense3
end Patterson
namespace Patterson
open Mixed Rofa
/-- All positive base lengths, including the two length-four midpoint cases. -/
theorem allDoubledThree (n k : Nat) (hn : 0<n) (hk : 3≤k) :
    ZeroRotatable (List.replicate 3 (2*n) ++ List.replicate k n) := by
  apply assemble hn (by decide : 1≤3) (by omega)
  · intro d pd hd
    by_cases big : 3≤n
    · exact longSeedHit big (by omega) pd hd
    rw [show k=k-1+1 by omega]
    exact placeShort hn hd (tinyLong hn (by omega) (by omega) pd hd)
  intro d hd
  by_cases center : n=4 ∧ d=2
  · obtain ⟨rfl,rfl⟩ := center
    unfold Legs
    rw [List.replicate_succ,List.cons_append]
    change ∃ f, Graceful ([4] ++ 8 :: (List.replicate 2 8 ++ List.replicate (k-1) 4)) f ∧ f 2=0
    apply moveTo (by simp)
      (by intro t ht; simp only [List.mem_append,List.mem_replicate] at ht; omega) (by decide)
    exact fourRescue (by omega)
  obtain ⟨g,h,z⟩ := position n d hd (by omega)
  exact Dense3.fusedOffset (by omega) hn hd h z (by omega)

#print axioms Patterson.allDoubledThree

end Patterson

