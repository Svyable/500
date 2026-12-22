import Roots

namespace Eight
variable {n : Nat} {G : Graph n} {x y z a : V n} {p q : Nat → V n}

-- Equality in the endpoint count would fill every tag at every other vertex.
theorem full (g : GirthTen G) (c : ¬ Cycle G 16) (small : n ≤ 49)
    (xy : x ≠ y) (same : x.1 = y.1) (k : Nat) (hk : k < 8) :
    ∃ p, Walk G p 8 ∧ p 0 = x ∧ p 8 = y ∧ label G p = k := by
  let f := route G x
  let rank := fun i : Nat => if i < x.2.val then i else i-1
  have ri {i j : Fin n} (a : i ≠ x.2) (b : j ≠ x.2) (e : rank i.val = rank j.val) :
      i = j := by unfold rank at e; split at e <;> split at e <;> omega
  have bound (i : Fin n) (a : i ≠ x.2) : rank i.val < n-1 := by
    unfold rank; split <;> omega
  have away (w) : (f w 8).2 ≠ x.2 := fun e =>
    simple g (valid x w) 0 8 (by decide) (by decide) (Prod.ext (side (valid x w)).symm e.symm)
  have yx : y.2 ≠ x.2 := fun e => xy (Prod.ext same e.symm)
  let code := fun w => 8 * rank (f w 8).2.val + label G (f w)
  have inj {u v} (e : code u = code v) : u = v := by
    have d := label_lt (G:=G) (p:=f u)
    have h := label_lt (G:=G) (p:=f v)
    unfold code at e
    apply uniqueCode (G:=G) (x:=x)
    exact decode g c (valid x u) (valid x v) rfl
      (Prod.ext ((side (valid x u)).trans (side (valid x v)).symm)
        (ri (away u) (away v) (show rank (f u 8).2.val = rank (f v 8).2.val by omega)))
      (show label G (f u) = label G (f v) by omega)
  let L := (List.finRange 384).map code
  have nd : L.Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp (R := fun a b => a ≠ b)
      (fun h e => h (inj e)) (List.nodup_finRange 384))
  let t := 8 * rank y.2.val + k
  have mem : t ∈ L := by
    apply Classical.byContradiction
    intro h
    have d := List.nodup_cons.mpr (And.intro h nd)
    have sub : t :: L ⊆ List.range 384 := by
      intro i hi
      apply List.mem_range.mpr
      rcases List.mem_cons.mp hi with rfl|m
      · have := bound y.2 yx
        unfold t; omega
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp m
      have := bound _ (away w)
      have := label_lt (G:=G) (p:=f w)
      unfold code; omega
    have := d.length_le_of_subset sub
    simp [L] at this
  obtain ⟨w,_,e⟩ := List.mem_map.mp mem
  have := label_lt (G:=G) (p:=f w)
  unfold code t at e
  exact ⟨f w, valid x w, rfl, Prod.ext ((side (valid x w)).trans same)
    (ri (away w) yx (by omega)), by omega⟩

theorem off (g : GirthTen G) (w : Walk G p 8)
    (_u : G.E (p 0) a) (v : G.E (p 8) a) : p 1 ≠ a := by
  intro e
  subst a
  have h : Walk G (fun i => if i = 0 then p 1 else p 8) 1 := by
    constructor
    · intro i hi; rw [show i = 0 by omega]; exact G.symm v
    · intro i hi; omega
  have := (g (w.shift 1 7 (by decide)) h rfl rfl (by decide)).1
  contradiction

-- Rotate the closing two-edge path across the initial edge.
def swing (a : V n) (p : Nat → V n) (i : Nat) := if i = 0 then a else p (9-i)

theorem swung (g : GirthTen G) (w : Walk G p 8)
    (u : G.E (p 0) a) (v : G.E (p 8) a) : Walk G (swing a p) 8 := by
  constructor
  · intro i hi
    cases i with
    | zero => exact G.symm v
    | succ i =>
      simp only [swing, Nat.succ_ne_zero, ↓reduceIte]
      rw [show 9-(i+1) = 9-(i+1+1)+1 by omega]
      exact G.symm (w.edge _ (by omega))
  · intro i hi
    cases i with
    | zero => exact Ne.symm (off g w.reverse v u)
    | succ i =>
      simp only [swing, Nat.succ_ne_zero, ↓reduceIte]
      rw [show 9-(i+1) = 9-(i+1+2)+2 by omega]
      exact Ne.symm (w.skip _ (by omega))

theorem spread (g : GirthTen G) (c : ¬ Cycle G 16) (small : n ≤ 49)
    (xy : x ≠ y) (xa : G.E x a) (ya : G.E y a) (h : uniform G x y) :
    ¬ uniform G y x ∧
    ∃ p q, Walk G p 8 ∧ Walk G q 8 ∧ p 0 = x ∧ q 0 = x ∧
      p 8 = y ∧ q 8 = y ∧ p 2 ≠ q 2 := by
  have fresh (k : Nat) (hk : k < 8) :
      ∃ p, Walk G p 8 ∧ p 0 = x ∧ p 8 = y ∧ tag G p = k := by
    have same := (G.side (G.symm xa)).trans (G.side (G.symm ya)).symm
    obtain ⟨p,w,s,e,t⟩ := full g c small xy same k hk
    unfold label at t
    rw [s,e,ite_eq_left h] at t
    exact ⟨p,w,s,e,t⟩
  obtain ⟨p,w,s,e,t⟩ := fresh 0 (by decide)
  unfold tag at t
  constructor
  · intro back
    obtain ⟨q,v,r,f,u⟩ := fresh 4 (by decide)
    unfold tag at u
    have l := h p q w v s r e f
    have last : p 7 = q 7 := back _ _ w.reverse v.reverse e f s r
    have step (i : Nat) (hi : i < 7) (b : bit G p i = bit G q i)
        (d : p i = q i) (j : p (i+1) = q (i+1)) : p (i+2) = q (i+2) := by
      rw [← readBit w i hi, ← readBit v i hi, b, d, j]
    have d := step 0 (by decide) (by omega) (s.trans r.symm) l
    have j := step 1 (by decide) (by omega) l d
    have m : p 4 = q 4 := (g (w.shift 3 4 (by decide)) (v.shift 3 4 (by decide))
      j last (by decide)).2 1 (by decide)
    have k : bit G p 2 = bit G q 2 := by unfold bit; rw [d,j,m]
    omega
  · obtain ⟨q,v,r,f,u⟩ := fresh 1 (by decide)
    unfold tag at u
    refine ⟨p,q,w,v,s,r,e,f,?_⟩
    intro m
    have l := h p q w v s r e f
    have k : bit G p 0 = bit G q 0 := by unfold bit; rw [s,r,l,m]
    omega

theorem propagate (g : GirthTen G) (c : ¬ Cycle G 16) (small : n ≤ 49)
    (xy : x ≠ y) (yz : y ≠ z) (xa : G.E x a) (ya : G.E y a) (za : G.E z a)
    (h : uniform G x y) : uniform G x z := by
  obtain ⟨p,q,w,v,s,r,e,f,d⟩ := (spread g c small xy xa ya h).2
  have l := h p q w v s r e f
  have u : G.E (p 0) a := s.symm ▸ xa
  have b : G.E (p 8) a := e.symm ▸ ya
  have j : G.E (q 0) a := r.symm ▸ xa
  have k : G.E (q 8) a := f.symm ▸ ya
  have avoid (t) (m : Walk G t 8) (i : t 0 = x) (o : t 8 = z) : t 1 ≠ p 1 := by
    intro eq
    have A := swung g m (a:=a) (by rwa [i]) (by rwa [o])
    have ne : y ≠ t 8 := o.symm ▸ yz
    have B : p 2 = t 2 := fork g c (swung g w u b) A rfl eq.symm (show p 8 ≠ t 8 by rwa [e])
    have C : q 2 = t 2 := fork g c (swung g v j k) A rfl (eq.trans l).symm
      (show q 8 ≠ t 8 by rwa [f])
    exact d (B.trans C.symm)
  obtain ⟨i,hi⟩ := G.cover (G.symm xa) (show G.E x (p 1) by rw [← s]; exact w.edge 0 (by decide))
    (off g w u b).symm
  have other (t) (m : Walk G t 8) (j : t 0 = x) (o : t 8 = z) :
      t 1 = G.turn a x ⟨1-i.val,by omega⟩ := by
    obtain ⟨k,hk⟩ := G.cover (G.symm xa) (show G.E x (t 1) by rw [← j]; exact m.edge 0 (by decide))
      (off g m (a:=a) (by rwa [j]) (by rwa [o])).symm
    have ne : k ≠ i := fun eq => avoid t m j o (hk.symm.trans (eq.symm ▸ hi))
    rw [← hk, show k = (⟨1-i.val,by omega⟩ : Fin 2) by apply Fin.ext; simp; omega]
  exact fun t t' m m' i i' o o' => (other t m i o).trans (other t' m' i' o').symm

theorem orient (g : GirthTen G) (c : ¬ Cycle G 16) (x y : V n) :
    uniform G x y ∨ uniform G y x := by
  apply Classical.or_iff_not_imp_left.mpr
  intro h
  unfold uniform at h
  simp only [Classical.not_forall] at h
  obtain ⟨p,q,w,v,s,r,e,f,d⟩ := h
  have l := fork g c w v (s.trans r.symm) (e.trans f.symm) d
  have last (t) (m : Walk G t 8) (i : t 0 = y) (o : t 8 = x) : t 1 = p 7 := by
    by_cases a : t 7 = p 1
    · exact (fork g c m.reverse v (o.trans r.symm) (i.trans f.symm)
        (show t 7 ≠ q 1 by rwa [a])).trans l.symm
    exact fork g c m.reverse w (o.trans s.symm) (i.trans e.symm) a
  exact fun t t' m m' i i' o o' => (last t m i o).trans (last t' m' i' o').symm

theorem order100 (G : Graph n) (hn : 0 < n) (g : GirthTen G) (c : ¬ Cycle G 16) :
    100 ≤ 2*n := by
  apply Classical.byContradiction
  intro bad
  have small : n ≤ 49 := by omega
  let a : V n := (false,⟨0,hn⟩)
  have impossible {x y : V n} (xy : x ≠ y) (xa : G.E x a) (ya : G.E y a)
      (h : uniform G x y) : False := by
    obtain ⟨z,az,zx,zy⟩ := third (G.symm xa) y
    have za := G.symm az
    have xz := propagate g c small xy zy.symm xa ya za h
    rcases orient g c y z with yz|zyh
    · exact (spread g c small xy xa ya h).1 (propagate g c small zy.symm zx ya za xa yz)
    · exact (spread g c small zx.symm xa za xz).1 (propagate g c small zy xy.symm za ya xa zyh)
  have ne : G.start a 0 ≠ G.start a 1 := fun e => absurd (G.inj a 0 1 e) (by decide)
  have u := G.symm (G.adj a 0)
  have v := G.symm (G.adj a 1)
  exact (orient g c _ _).elim (impossible ne u v) (impossible ne.symm v u)

theorem reduction100 (G : Graph n) (hn : 0 < n) (small : 2*n < 100)
    (h4 : ¬ Cycle G 4) (h8 : ¬ Cycle G 8) (h16 : ¬ Cycle G 16) : Root G :=
  roots h4 (Classical.byContradiction fun h6 =>
    Nat.not_le_of_lt small (order100 G hn (girth h4 h6 h8) h16))

end Eight
#print axioms Eight.order100
#print axioms Eight.reduction100
