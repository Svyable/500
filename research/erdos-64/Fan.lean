import Slots
namespace Eight
variable {n : Nat} {G : Graph n} {x y z a b u v : V n} {p q : Nat → V n}

def Fan (G : Graph n) (y x b u : V n) :=
  ∃ p q, Walk G p 8 ∧ Walk G q 8 ∧ p 0 = y ∧ q 0 = y ∧
    p 1 = b ∧ q 1 = b ∧ p 2 = u ∧ q 2 = u ∧ p 8 = x ∧ q 8 = x ∧ p 7 ≠ q 7

theorem Rich.fan (g : GirthTen G) (h : Rich G y x) (i : Fin 2) :
    ∃ b u, Fan G y x b u ∧ ∃ p, Walk G p 8 ∧ p 0 = y ∧ p 1 = b ∧ p 2 = u ∧
      p 8 = x ∧ bit G p 0 = i := by
  have pick : ∃ k, k < 4 ∧ k % 2 = i.val ∧ Has G y x k ∧ Has G y x (k+4) := by
    by_cases r : Has G y x i.val
    · by_cases s : Has G y x (i.val+4)
      · exact ⟨_,by omega,by omega,r,s⟩
      exact ⟨i.val+2,by omega,by omega,
        (h.2 _ _ (by omega) (by omega) (by omega)).resolve_left s,
        (h.2 _ _ (by omega) (by omega) (by omega)).resolve_left s⟩
    exact ⟨i.val+2,by omega,by omega,
      (h.2 _ _ (by omega) (by omega) (by omega)).resolve_left r,
      (h.2 _ _ (by omega) (by omega) (by omega)).resolve_left r⟩
  obtain ⟨k,hk,par,⟨p,w,s,e,t⟩,q,m,r,f,l⟩ := pick
  unfold tag at t l
  have lead := h.1 p q w m s r e f
  have step (j : Nat) (hj : j < 7) (d : bit G p j = bit G q j)
      (a : p j = q j) (b : p (j+1) = q (j+1)) : p (j+2) = q (j+2) := by
    rw [← readBit w j hj, ← readBit m j hj, d, a, b]
  have two := step 0 (by decide) (by omega) (s.trans r.symm) lead
  have three := step 1 (by decide) (by omega) lead two
  refine ⟨_,_,⟨p,q,w,m,s,r,rfl,lead.symm,rfl,two.symm,e,f,?_⟩,p,w,s,rfl,rfl,e,by omega⟩
  intro last
  have four : p 4 = q 4 := (g (w.shift 3 4 (by decide)) (m.shift 3 4 (by decide))
    three last (by decide)).2 1 (by decide)
  have d : bit G p 2 = bit G q 2 := by unfold bit; rw [two,three,four]
  omega

theorem Rich.fans (g : GirthTen G) (h : Rich G y x) (ya : G.E y a) (xa : G.E x a) :
    ∃ b u v, G.E y b ∧ b ≠ a ∧ G.E b u ∧ G.E b v ∧ y ≠ u ∧ y ≠ v ∧ u ≠ v ∧
      Fan G y x b u ∧ Fan G y x b v := by
  obtain ⟨b,u,f,p,w,s,l,t,e,i⟩ := h.fan g 0
  obtain ⟨d,v,k,q,m,r,j,o,z,hj⟩ := h.fan g 1
  have eq := h.1 p q w m s r e z
  have bd := l.symm.trans (eq.trans j)
  rw [← bd] at j k
  have ne : u ≠ v := by
    intro uv
    have same : bit G p 0 = bit G q 0 := by unfold bit; rw [s,r,eq,t,o,uv]
    omega
  refine ⟨b,u,v,?_,?_,?_,?_,?_,?_,ne,f,k⟩
  · rw [← s,← l]; exact w.edge 0 (by decide)
  · rw [← l]; exact off g w (by rwa [s]) (by rwa [e])
  · rw [← l,← t]; exact w.edge 1 (by decide)
  · rw [← j,← o]; exact m.edge 1 (by decide)
  · rw [← s,← t]; exact w.skip 0 (by decide)
  · rw [← r,← o]; exact m.skip 0 (by decide)

def replaceStart (v : V n) (p : Nat → V n) (i : Nat) := if i = 0 then v else p i

theorem replaceWalk (w : Walk G p 8) (e : G.E v (p 1)) (d : v ≠ p 2) :
    Walk G (replaceStart v p) 8 := by
  constructor
  · intro i hi
    cases i with
    | zero => exact e
    | succ i => exact w.edge _ hi
  · intro i hi
    cases i with
    | zero => exact d
    | succ i => exact w.skip _ hi

def short (x a y b v : V n) (i : Nat) : V n := match i with
  | 0 => x
  | 1 => a
  | 2 => y
  | 3 => b
  | _ => v

theorem shortWalk (xa : G.E x a) (ya : G.E y a) (yb : G.E y b) (bv : G.E b v)
    (xy : x ≠ y) (ba : b ≠ a) (yv : y ≠ v) : Walk G (short x a y b v) 4 := by
  constructor
  · intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl|rfl|rfl|rfl
    · exact xa
    · exact G.symm ya
    · exact yb
    · exact bv
  · intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl|rfl|rfl
    · exact xy
    · exact ba.symm
    · exact yv

theorem Fan.loss (g : GirthTen G) (c : ¬ Cycle G 16) (f : Fan G y x b u)
    (xa : G.E x a) (ya : G.E y a) (yb : G.E y b) (bv : G.E b v)
    (xy : x ≠ y) (ba : b ≠ a) (yv : y ≠ v) (uv : u ≠ v) : Loss G x v 4 := by
  obtain ⟨p,q,w,m,s,r,l,j,t,o,e,z,d⟩ := f
  have P := replaceWalk w (v:=v) (by rw [l]; exact G.symm bv) (by rwa [t,ne_eq,eq_comm])
  have Q := replaceWalk m (v:=v) (by rw [j]; exact G.symm bv) (by rwa [o,ne_eq,eq_comm])
  have no : ¬ uniform G x v := fun h => d (h _ _ P.reverse Q.reverse e z rfl rfl)
  have back := (orient g c v x).resolve_right no
  have ne : v ≠ x := fun h => simple g P 0 8 (by decide) (by decide) (h.trans e.symm)
  have same : v.1 = x.1 := (side P).symm.trans (congrArg Prod.fst e)
  obtain ⟨i,hi⟩ := G.cover (G.symm bv) (G.symm yb) yv.symm
  have gap (k : Nat) (hk : k < 8) (par : k % 2 = i.val) : Gap G x (v,k) := by
    refine ⟨ne,same,hk,?_⟩
    intro h W start last eq
    change h 8 = v at last
    change label G h = k at eq
    unfold label at eq
    rw [start,last,ite_eq_right no] at eq
    unfold tag at eq
    have bitEq : bit G (rev h) 0 = i := by omega
    have b1 : rev h 1 = b := (back _ _ W.reverse P last rfl start e).trans l
    have two : h 6 = y := by
      have turn := readBit W.reverse 0 (by decide)
      rw [bitEq,b1,show rev h 0 = v from last,hi] at turn
      exact turn.symm
    have := (g (W.cut 6 (by decide))
      ((shortWalk xa ya yb bv xy ba yv).cut 2 (by decide)) start two (by decide)).1
    contradiction
  refine ⟨[(v,i.val),(v,i.val+2),(v,i.val+4),(v,i.val+6)],by simp,rfl,?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro _ (rfl|rfl|rfl|rfl) <;> exact ⟨gap _ (by omega) (by omega),rfl⟩

theorem Loss.two (h : Loss G x y 4) : Loss G x y 2 := by
  obtain ⟨L,d,k,m⟩ := h
  match L with
  | [] => contradiction
  | [_] => simp at k
  | i::j::l =>
    simp only [List.nodup_cons,List.mem_cons,not_or] at d
    refine ⟨[i,j],by simp [d.1.1],rfl,?_⟩
    intro t ht
    exact m t (by simp at ht; simp; grind)

theorem exclude (g : GirthTen G) (c : ¬ Cycle G 16) (sm : n ≤ 50)
    (xa : G.E x a) (ya : G.E y a) (xy : x ≠ y) (h : Rich G y x) : False := by
  obtain ⟨b,u,v,yb,ba,bu,bv,yu,yv,uv,F,H⟩ := h.fans g ya xa
  have U := H.loss g c xa ya yb bu xy ba yu uv.symm
  have V' := F.loss g c xa ya yb bv xy ba yv uv
  obtain ⟨z,az,zx,zy⟩ := third (G.symm xa) y
  have za := G.symm az
  have sw := shortWalk xa ya yb bu xy ba yu
  have sv := shortWalk xa ya yb bv xy ba yv
  have wz : Walk G (short x a z b u) 2 := by
    constructor
    · intro i hi
      rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
      · exact xa
      · exact az
    · intro i hi
      rw [show i=0 by omega]
      exact zx.symm
  have uz : u ≠ z := fun eq => absurd (g sw wz rfl eq (by decide)).1 (by decide)
  have vz : v ≠ z := fun eq => absurd (g sv wz rfl eq (by decide)).1 (by decide)
  have noZ : ¬ Rich G z x := by
    intro r
    obtain ⟨d,i,j,zd,da,di,dj,zi,zj,ij,A,B⟩ := r.fans g za xa
    have I := B.loss g c xa za zd di zx.symm da zi ij.symm
    have si := shortWalk xa za zd di zx.symm da zi
    have ui : u ≠ i := fun eq => zy.symm ((g sw si rfl eq (by decide)).2 2 (by decide))
    have vi : v ≠ i := fun eq => zy.symm ((g sv si rfl eq (by decide)).2 2 (by decide))
    exact threeLoss g c sm uv ui vi U V' I.two
  have noX : ¬ Rich G x z := by
    intro r
    obtain ⟨d,i,j,xd,da,di,dj,xi,xj,ij,A,B⟩ := r.fans g xa za
    obtain ⟨p,q,w,m,s,t,l,k,o,e,f,hq,last⟩ := F
    have useD (p : Nat → V n) (w : Walk G p 8) (s : p 0 = y) (f : p 8 = x) :
        p 7 ≠ d := by
      intro eq
      obtain ⟨r,_,R,_,rs,_,rl,_,ro,_,rf,_⟩ := A
      obtain ⟨t,_,T,_,ts,_,tl,_,to',_,tf,_⟩ := B
      have W := swung g w.reverse (a:=a) (by exact show G.E (p 8) a by rwa [f]) (by exact show G.E (p 0) a by rwa [s])
      have R' := swung g R (a:=a) (by rwa [rs]) (by rwa [rf])
      have T' := swung g T (a:=a) (by rwa [ts]) (by rwa [tf])
      have I : r 2 = rev p 2 := fork g c R' W rfl (rl.trans eq.symm)
        (show r 8 ≠ p 0 by rw [rf,s]; exact zy)
      have J : t 2 = rev p 2 := fork g c T' W rfl (tl.trans eq.symm)
        (show t 8 ≠ p 0 by rw [tf,s]; exact zy)
      exact ij (ro.symm.trans (I.trans (J.symm.trans to')))
    have other (p : Nat → V n) (w : Walk G p 8) (s : p 0 = y) (f : p 8 = x) :
        ∃ k, G.turn a x k = p 7 ∧ G.turn a x k ≠ d := by
      have ne : p 7 ≠ a := off g w.reverse (a:=a) (show G.E (p 8) a by rwa [f]) (show G.E (p 0) a by rwa [s])
      obtain ⟨k,hk⟩ := G.cover (G.symm xa) (show G.E x (p 7) by rw [← f]; exact w.reverse.edge 0 (by decide)) ne.symm
      exact ⟨k,hk,by rw [hk];exact useD p w s f⟩
    obtain ⟨i,hi,ni⟩ := other p w s f
    obtain ⟨j,hj,nj⟩ := other q m t hq
    obtain ⟨k,hk⟩ := G.cover (G.symm xa) xd da.symm
    have ik : i ≠ k := fun e => ni (e.symm ▸ hk)
    have jk : j ≠ k := fun e => nj (e.symm ▸ hk)
    exact last (hi.symm.trans ((show i = j by omega).symm ▸ hj))
  exact threeLoss g c sm uv uz vz U V' (poor g c zx
    ((G.side az).trans (G.side (G.symm xa)).symm) noX noZ)

theorem order102 (G : Graph n) (hn : 0 < n) (g : GirthTen G) (c : ¬ Cycle G 16) :
    102 ≤ 2*n := by
  apply Classical.byContradiction
  intro bad
  have sm : n ≤ 50 := by omega
  obtain ⟨_,_,_,xa,ya,xy,h⟩ := findRich G hn g c sm
  exact exclude g c sm xa ya xy h

theorem reduction102 (G : Graph n) (hn : 0 < n) (small : 2*n < 102)
    (h4 : ¬ Cycle G 4) (h8 : ¬ Cycle G 8) (h16 : ¬ Cycle G 16) : Root G :=
  roots h4 (Classical.byContradiction fun h6 =>
    Nat.not_le_of_lt small (order102 G hn (girth h4 h6 h8) h16))

end Eight
#print axioms Eight.order102
#print axioms Eight.reduction102
