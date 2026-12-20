import Pairing
namespace Patterson
open Mixed Rofa
set_option maxHeartbeats 3000000

-- Reversed vertices count from n-1 down to 0. Reversed edges use 0
-- at the join, followed by n-1 down to 1.
def coord (edgeMode : Bool) (p n u d : Nat) :=
  if back p u then
    if edgeMode then (if d=0 then 0 else n-d) else n-1-d
  else d

def port (mode : Bool) (p u d : Nat) :=
  if mode=true ∧ d=0 then socket p u else slot p u

theorem portLt {p K u} (mode d) (h : 2*p≤K) (hu : u<K) : port mode p u d<K := by
  unfold port; split
  · exact socketLt h hu
  exact slotLt h hu

def index (mode : Bool) (a p n x : Nat) :=
  let u := (x-a-1)/n
  let d := (x-a-1)%n
  if x≤a then x else a+1+port mode p u d*n+coord mode p n u d

theorem indexEq {a p n u d : Nat} {mode} (hd : d<n) :
    index mode a p n (a+1+u*n+d) = a+1+port mode p u d*n+coord mode p n u d := by
  have e : a+1+u*n+d-a-1=d+n*u := by rw [Nat.mul_comm n u]; omega
  simp only [index,show ¬a+1+u*n+d≤a by omega,↓reduceIte,e]
  rw [Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt hd,Nat.zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hd]

theorem smallCoord {n d : Nat} (p u : Nat) (mode) (hd : d<n) :
    coord mode p n u d<n := by
  unfold coord; repeat' split
  all_goals omega

theorem indexRange {a p n K x : Nat} (mode) (hn : 0<n) (fit : 2*p≤K)
    (hx : x≤a+K*n) :
    index mode a p n x ≤ a+K*n ∧ (0<x → 0<index mode a p n x) := by
  by_cases t : x≤a
  · simp [index,t,hx]
  obtain ⟨u,d,hu,hd,rfl⟩ := decode hn (by omega) hx
  rw [indexEq hd]
  have := apart (n:=n) (portLt mode d fit hu)
  have := smallCoord p u mode hd
  omega

theorem indexInj {a p n K x y : Nat} {mode} (hn : 0<n)
    (hx : x≤a+K*n) (hy : y≤a+K*n) (eq : index mode a p n x=index mode a p n y) : x=y := by
  by_cases l : x≤a
  · by_cases r : y≤a
    · simpa [index,l,r] using eq
    simp only [index,l,r,↓reduceIte] at eq; omega
  by_cases r : y≤a
  · simp only [index,l,r,↓reduceIte] at eq; omega
  obtain ⟨u,d,hu,hd,rfl⟩ := decode hn (by omega) hx
  obtain ⟨v,e,hv,he,rfl⟩ := decode hn (by omega) hy
  rw [indexEq hd,indexEq he] at eq
  have := smallCoord p u mode hd
  have := smallCoord p v mode he
  have h := near (n:=n) (i:=port mode p u d) (j:=port mode p v e) (by omega) (by omega)
  have same : coord mode p n u d=coord mode p n v e := by rw [h] at eq; omega
  have flags : (mode=true ∧ d=0) ↔ (mode=true ∧ e=0) := by
    cases mode
    · simp
    simp only [true_and]
    simp only [coord,↓reduceIte] at same
    repeat' split at same
    all_goals omega
  have sameSlot : u=v := by
    unfold port at h
    simp only [flags] at h
    split at h
    · exact socketInj h
    exact slotInj h
  subst v
  unfold coord at same; repeat' split at same
  all_goals omega

theorem carry {a p k n c r : Nat} {g f : Lab} (hn : 0<n) (root : f 0=r) (s : c+1+g 0=r+n)
    (i) (pi : 0<i) (hi : i≤a+(2*p+k)*n) :
    let F := pack a n f (blocks (2*p+k) n c r g)
    edge (Legs a p k n) (fun x => F (index false a p n x)) i =
      weight a n F (index true a p n i) := by
  intro F
  by_cases l : i≤a
  · by_cases t : i=1
    · subst i; simp [edge,Legs,begins,index,weight,parent,l]
    simp [edge,Legs,begins,index,weight,parent,l,t,show i-1≤a by omega]
  obtain ⟨u,d,hu,hd,rfl⟩ := decode hn (by omega) hi
  have link := startsSlot (a:=a) (p:=p) (k:=k) hu hd
  have prev (j) (hj : j+1<n) :
      index false a p n (a+1+u*n+(j+1)-1) =
        a+1+port false p u j*n+coord false p n u j := by
    rw [show a+1+u*n+(j+1)-1=a+1+u*n+j by omega,indexEq (by omega : j<n)]
  simp only [edge,weight]
  rw [indexEq hd,indexEq hd,branch (smallCoord p u true hd)]
  by_cases b : back p u
  · rw [ite_eq_right (by simp [link,b])]
    cases d with
    | zero =>
      have pu : 0<u := by unfold back at b; omega
      have last : a+1+u*n+0-1=a+1+(u-1)*n+(n-1) := by
        rw [Nat.sub_mul,Nat.one_mul]; have := Nat.mul_le_mul_right n pu
        rw [Nat.one_mul] at this; omega
      have bf : ¬back p (u-1) := by unfold back at *; omega
      have sf : slot p (u-1)=2*p-u := by
        unfold back at b; unfold slot; repeat' split
        all_goals omega
      have sb : slot p u=u-1 := by unfold back at b; simp [slot,b.1,b.2]
      rw [last,indexEq (by omega : n-1<n)]
      simp only [Nat.sub_zero,coord,port,socket,b,bf,sf,sb,↓reduceIte,Bool.false_eq_true,false_and,true_and]
      unfold F
      rw [atNode (by omega : n-1<n),atNode (by omega : n-1<n),atNode hn,
        show n-1+1=n by omega]
      have h := tips (K:=2*p+k) s hn b (by omega)
      -- The root label is supplied by the outer path.
      unfold wt at h
      simpa [pack,blocks,show n≠0 by omega,dist,gap,root] using h
    | succ j =>
      rw [prev j hd]
      simp only [coord,port,b,↓reduceIte,Bool.false_eq_true,Nat.succ_ne_zero,and_false,false_and,
        show n-(j+1)≠0 by omega]
      rw [show a+slot p u*n+(n-(j+1))=a+1+slot p u*n+(n-1-(j+1)) by omega,
        show n-1-j=n-(j+1) by omega]
      unfold dist; omega
  · simp only [coord,b,↓reduceIte]
    cases d with
    | zero => rw [ite_eq_left (link.mpr ⟨rfl,b⟩)]; simp [index,port,socket,b]
    | succ j =>
      rw [ite_eq_right (by simp [link]),prev j hd]
      simp only [coord,b,port,↓reduceIte,Nat.succ_ne_zero,Bool.false_eq_true,and_false,false_and]
      rw [show a+slot p u*n+(j+1)=a+1+slot p u*n+j by omega]

theorem fuse {a p k n c r : Nat} {g f : Lab} (hn : 0<n)
    (root : f 0=r) (s : c+1+g 0=r+n)
    (old : Grace a (2*p+k) n (pack a n f (blocks (2*p+k) n c r g))) :
    ∃ l, Graceful (Legs a p k n) l ∧ ∀ d, d≤a → l d=f d := by
  let F := pack a n f (blocks (2*p+k) n c r g)
  have ok : 2*p≤2*p+k := by omega
  refine ⟨fun x => F (index false a p n x),?_,fun d hd => by simp [F,index,pack,hd]⟩
  unfold Graceful; rw [size]
  refine ⟨fun x hx => old.bound _ (indexRange _ hn ok hx).1,?_,?_⟩
  · intro x y hx hy e
    exact indexInj hn hx hy (old.inj _ _ (indexRange false hn ok hx).1
      (indexRange false hn ok hy).1 e)
  · intro x y px py hx hy e
    have X := indexRange true hn ok hx
    have Y := indexRange true hn ok hy
    have wx := carry hn root s x px hx
    have wy := carry hn root s y py hy
    exact indexInj hn hx hy (old.diff _ _ (X.2 px) (Y.2 py) X.1 Y.1 (wx.symm.trans (e.trans wy)))

theorem complement {ns : List Nat} {f : Lab} (g : Graceful ns f) :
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
theorem fusedOffset {a k n d pairs : Nat} {g : Seq} (hn : 0<n) (hd : d≤a)
    (h : Alpha a g) (z : g d=0) (fit : a/2<g 0+n) :
    ∃ f, Graceful (Legs a pairs k n) f ∧ f d=0 := by
  let K := 2*pairs+k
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
  obtain ⟨l,gl,hv⟩ := fuse hn r seam good
  by_cases low : d%2=0
  · exact ⟨_,gl,by simp [hv d hd,p,expand,low,z]⟩
  exact ⟨_,complement gl,by simp [hv d hd,p,expand,low,z,size,N,K]⟩
