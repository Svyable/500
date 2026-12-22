import Blocks
namespace Blocks
open Eight
variable {n : Nat} {G : Graph n} {b : Board} {P Q : Nat → V n} {x y z : Nat}

def floorAt (b : Board) (x : Nat) := if x = b.pivot then b.low else 0

structure Move (G : Graph n) (b : Board) (x y z : Nat) (P Q : Nat → V n) (a : V n) : Prop where
  model : Model G b P Q
  clear : Clear G b P Q x
  xx : x < b.m
  free : New b Q a
  xy : x ≠ y
  xz : x ≠ z
  yz : y < z
  zn : z < n
  ex : G.E (P x) a
  ey : G.E (P y) a
  ez : G.E (P z) a

def Can (G : Graph n) (b : Board) (x y z : Nat) :=
  ∃ P Q a, Move G b x y z P Q a

def Best (G : Graph n) (b : Board) (x y z : Nat) :=
  ∀ i j, Can G b x i j → y < i ∨ (y=i ∧ z ≤ j)

theorem least (A : Nat → Prop) (k) (h : A k) : ∃ i, A i ∧ ∀ j, A j → i ≤ j := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases t : ∃ j, A j ∧ j < k
    · obtain ⟨j,a,d⟩ := t
      exact ih j d a
    exact ⟨k,h,fun j a => Nat.le_of_not_lt fun d => t ⟨j,a,d⟩⟩

theorem optimal (h : Can G b x y z) :
    ∃ i j, Can G b x i j ∧ Best G b x i j := by
  obtain ⟨i,⟨j,hj⟩,t⟩ := least (fun i => ∃ j, Can G b x i j) y ⟨z,h⟩
  obtain ⟨k,u,v⟩ := least (Can G b x i) j hj
  refine ⟨i,k,u,?_⟩
  intro a d w
  have := t a ⟨d,w⟩
  by_cases r : i = a
  · subst a;exact .inr ⟨rfl,v _ w⟩
  omega

theorem candidate (r : Model G b P Q) (clear : Clear G b P Q x) (xx : x < b.m)
    {a : V n} (new : New b Q a) (e : G.E (P x) a)
    (i) (hi : i < n) (ne : i ≠ x) (f : G.E (P i) a) :
    ∃ j k, j ≤ i ∧ Can G b x j k := by
  obtain ⟨v,h,d,t⟩ := third (G.symm e) (P i)
  obtain ⟨l,hl,u⟩ := r.onto i hi v ((G.side h).trans (G.side (G.symm f)).symm)
  have lx : l ≠ x := by grind
  have li : l ≠ i := by grind
  have g := G.symm h
  rw [← u] at g
  by_cases q : i < l
  · exact ⟨i,l,by omega,P,Q,a,r,clear,xx,new,ne.symm,lx.symm,q,hl,e,f,g⟩
  exact ⟨l,i,by omega,P,Q,a,r,clear,xx,new,lx.symm,ne.symm,by omega,hi,e,g,f⟩

theorem start (r : Model G b P Q) (clear : Clear G b P Q x) (xx : x < b.m)
    (j k : Nat) (few : col b x = 2^j ||| 2^k) : ∃ y z, Can G b x y z ∧ Best G b x y z := by
  have h : ∃ a, G.E (P x) a ∧ a ≠ Q j ∧ a ≠ Q k := by
    let t := G.start (P x) 0
    by_cases e : t = Q j
    · exact third (show G.E (P x) (Q j) by rw [← e];exact G.adj _ _) _
    by_cases f : t = Q k
    · obtain ⟨a,h,u,v⟩ := third (G.adj (P x) 0) (Q j)
      exact ⟨a,h,v,fun d => u (d.trans f.symm)⟩
    exact ⟨t,G.adj _ _,e,f⟩
  obtain ⟨a,e,u,v⟩ := h
  have xm := Nat.lt_of_lt_of_le xx r.pts
  have free : New b Q a := by
    intro i hi eq
    have t := (r.exactEdge x i xm hi).mp (eq ▸ e)
    rw [← col_cell (by have := r.dep;have := r.cap;omega),few] at t
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at t
    grind
  obtain ⟨w,f,d,_⟩ := third (G.symm e) (P x)
  obtain ⟨i,hi,o⟩ := r.onto x xm w ((G.side f).trans (G.side (G.symm e)).symm)
  obtain ⟨_,_,_,ok⟩ := candidate r clear xx free e i hi (by grind) (by rw [o]; exact G.symm f)
  exact optimal ok

def exch (i j l : Nat) := if l=i then j else if l=j then i else l

theorem inv (i j l) : exch i j (exch i j l) = l := by unfold exch;grind

theorem swap (r : Model G b P Q) (cl : Clear G b P Q x) {i j}
    (h : i < j) (hj : j < n) (a : x ≠ i) (d : x ≠ j) (floor : floorAt b x ≤ i)
    (fi : b.full.testBit i = false) (fj : b.full.testBit j = false)
    (same : ∀ k, k < b.d → (G.E (P i) (Q k) ↔ G.E (P j) (Q k))) :
    Model G b (P ∘ exch i j) Q ∧ Clear G b (P ∘ exch i j) Q x := by
  have lt (l) (hl : l < n) : exch i j l < n := by unfold exch;grind
  have eq (l k) (hk : k < b.d) : G.E (P (exch i j l)) (Q k) ↔ G.E (P l) (Q k) := by
    have := same k hk
    unfold exch;grind
  have iffNew (l) (hl : l < n) (v) (nv : New b Q v) (ev : G.E (P (exch i j l)) v)
      (full : b.full.testBit l = true) : False := by
    have e : exch i j l = l := by unfold exch;grind
    rw [e] at ev
    exact r.sat _ hl full v nv ev
  constructor
  · refine ⟨r.cap,r.pts,r.dep,?_,?_,?_,r.distinct,?_,r.blank,?_,?_,?_,?_,?_⟩
    · intro u v hu hv e
      simpa only [inv] using congrArg (exch i j) (r.inj _ _ (lt u hu) (lt v hv) e)
    · intro l hl v hv
      obtain ⟨k,hk,t⟩ := r.onto _ (lt _ hl) v hv
      exact ⟨_,lt _ hk,by simp [inv,t]⟩
    · exact fun _ _ u v => r.color _ _ (lt _ u) (lt _ v)
    · exact fun _ _ u v => r.side _ _ (lt _ u) v
    · exact fun l k u v => (eq l k v).trans (r.exactEdge _ _ u v)
    · exact fun l k u v w e => r.fresh l k u v w ((eq l k w).mp e)
    · intro l hl u
      obtain ⟨k,hk,e⟩ := r.one _ hl u
      exact ⟨k,hk,(eq _ _ hk).2 e⟩
    · intro l hl u
      obtain ⟨k,o,hk,ho,t,e,f⟩ := r.two _ hl u
      exact ⟨k,o,hk,ho,t,(eq _ _ hk).2 e,(eq _ _ ho).2 f⟩
    · exact fun l hl full v nv ev => iffNew l hl v nv ev full
  intro f v nv ev l hl ne e
  have fix : exch i j x = x := by simp [exch,a,d]
  simp only [Function.comp_apply,fix] at ev
  have t := cl f v nv ev (exch i j l) (lt _ hl) (by
    intro u;have := congrArg (exch i j) u;rw [inv,fix] at this;contradiction) e
  unfold floorAt at floor
  rw [ite_eq_left f] at floor
  unfold exch at t;grind

variable {a : V n}
theorem Move.low (r : Move G b x y z P Q a) : floorAt b x ≤ y := by
  unfold floorAt;split
  next f => exact r.clear f a r.free r.ex y (by have := r.yz;have := r.zn;omega) r.xy.symm r.ey
  omega

theorem Move.openY (r : Move G b x y z P Q a) : b.full.testBit y = false := by
  exact Bool.eq_false_iff.mpr (fun h => r.model.sat _ (Nat.lt_trans r.yz r.zn) h a r.free r.ey)
theorem Move.openZ (r : Move G b x y z P Q a) : b.full.testBit z = false := by
  exact Bool.eq_false_iff.mpr (fun h => r.model.sat _ r.zn h a r.free r.ez)

theorem canonical (r : Move G b x y z P Q a) (best : Best G b x y z) {i j}
    (hj : j=y ∨ j=z) (h : i<j) (xi : x ≠ i) (d : i ≠ y) (floor : floorAt b x ≤ i)
    (fi : b.full.testBit i = false)
    (same : ∀ k, k < b.d → (G.E (P i) (Q k) ↔ G.E (P j) (Q k))) : False := by
  have yz := r.yz
  have zn := r.zn
  have hi : i < n := by omega
  have nj : x ≠ j := by have := r.xy;have := r.xz;omega
  have fj : b.full.testBit j = false := by
    rcases hj with rfl|rfl
    · exact r.openY
    · exact r.openZ
  obtain ⟨t,c⟩ := swap r.model r.clear h (by omega) xi nj floor fi fj same
  have ex : G.E ((P ∘ exch i j) x) a := by simpa [exch,xi,nj] using r.ex
  have ei : G.E ((P ∘ exch i j) i) a := by
    simp [exch]
    rcases hj with rfl|rfl
    · exact r.ey
    · exact r.ez
  by_cases u : i < y
  · obtain ⟨j,k,v,w⟩ := candidate t c r.xx r.free ex i hi xi.symm ei
    have := best _ _ w
    omega
  have ey : G.E ((P ∘ exch i j) y) a := by
    simpa [exch,show y ≠ i by omega,show y ≠ j by omega] using r.ey
  have := best y i ⟨_,_,a,t,c,r.xx,r.free,r.xy,xi,by omega,hi,ex,ey,ei⟩
  omega

theorem Move.bounds (r : Move G b x y z P Q a) (best : Best G b x y z)
    (floor : floorAt b x ≤ b.m) : y ≤ b.m ∧ z ≤ max b.m (y+1) := by
  have yz := r.yz
  have zn := r.zn
  have xx := r.xx
  have no (i j) (m : b.m ≤ i) (d : j=y ∨ j=z) (t : i < j) (f : i ≠ y) : False := by
    have ni : i < n := by omega
    have nj : j < n := by omega
    have hf : b.full.testBit i = false := by
      apply Bool.eq_false_iff.mpr
      intro w
      have e := G.adj (P i) 0
      apply r.model.sat i ni w _ _ e
      exact fun k hk eq => r.model.fresh _ _ m ni hk (eq ▸ e)
    apply canonical r best d t (by omega) f (by omega) hf
    intro k hk
    simp [r.model.fresh i k m ni hk,r.model.fresh j k (by omega) nj hk]
  exact ⟨Nat.le_of_not_lt fun h => no _ _ (Nat.le_refl b.m) (.inl rfl) h (by omega),
    Nat.le_of_not_lt fun h => no _ _ (Nat.le_max_left _ _) (.inr rfl) h (by omega)⟩

theorem Move.next (r : Move G b x y z P Q a) (best : Best G b x y z)
    (no : ¬ Cycle G 4) :
    Model G (put b x y z) P (set Q b.d a) ∧ Clear G (put b x y z) P (set Q b.d a) x := by
  refine ⟨r.model.insert r.free r.xx r.xy r.xz r.yz r.zn r.ex r.ey r.ez,?_⟩
  intro _ v nv ex i hi ne e
  have new : New b Q v := by
    intro j hj
    have u := nv j (show j < b.d+1 by omega)
    simpa [set,show j ≠ b.d by omega] using u
  obtain ⟨l,k,t,h⟩ := candidate r.model r.clear r.xx new ex i hi ne e
  have f := best _ _ h
  have yi : y ≠ i := by
    intro u
    subst i
    have va : v ≠ a := by
      have := nv b.d (Nat.lt_succ_self _)
      simpa [set] using this
    have eq := linear no va ex r.ex e r.ey
    exact r.xy (r.model.inj _ _ (Nat.lt_of_lt_of_le r.xx r.model.pts) hi eq)
  change y+1 ≤ i
  omega
