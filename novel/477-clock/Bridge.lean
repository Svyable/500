import Target
namespace Clock
open List
def Fit (k : Nat) (xs ys : List E) :=
  ∃ common drop extra : List E, xs.Perm (common ++ drop) ∧ ys.Perm (common ++ extra) ∧ drop.length ≤ k

theorem Fit.move {k xs ys us vs} (h : Fit k xs ys) (a : xs.Perm us) (b : ys.Perm vs) :
    Fit k us vs := by
  obtain ⟨c,d,e,p,q,r⟩ := h
  exact ⟨c,d,e,a.symm.trans p,b.symm.trans q,r⟩

theorem Fit.pop {k xs ys a} (h : Fit k xs (a::ys)) :
    Fit (k+1) xs ys ∧ (a ∉ xs → Fit k xs ys) := by
  obtain ⟨c,d,e,p,q,r⟩ := h
  have mem := q.mem_iff.mp mem_cons_self
  rcases mem_append.mp mem with u|u
  · have v := perm_cons_erase u
    have z : a ∈ xs := p.mem_iff.mpr (mem_append_left _ u)
    exact ⟨⟨_,a::d,e,(p.trans (v.append_right d)).trans perm_middle.symm,
      (q.trans (v.append_right e)).cons_inv, by simp; omega⟩,fun f => False.elim (f z)⟩
  · have s := (q.trans ((perm_cons_erase u).append_left c)).trans perm_middle
    exact ⟨⟨c,d,_,p,s.cons_inv,by omega⟩,fun _ => ⟨c,d,_,p,s.cons_inv,r⟩⟩

theorem Fit.trim {k xs ys a} (h : Fit k (a::xs) ys) : Fit k xs ys := by
  obtain ⟨c,d,e,p,q,r⟩ := h
  rcases mem_append.mp (p.mem_iff.mp mem_cons_self) with u|u
  · have v := perm_cons_erase u
    exact ⟨_,d,a::e,(p.trans (v.append_right d)).cons_inv,
      (q.trans (v.append_right e)).trans perm_middle.symm,r⟩
  · have s := (p.trans ((perm_cons_erase u).append_left c)).trans perm_middle
    have l := (perm_cons_erase u).length_eq
    rw [length_cons] at l
    exact ⟨c,_,e,s.cons_inv,q,by omega⟩

theorem Fit.cut {k xs ys ds} (h : Fit k (xs ++ ds) ys) : Fit k xs ys := by
  have u := h.move perm_append_comm (Perm.refl _)
  clear h
  induction ds with
  | nil => exact u
  | cons a ds ih => exact ih u.trim

theorem Fit.pad {k xs ys ds} (h : Fit k xs ys) (l : List.length ds ≤ 1) :
    Fit (k+1) (xs ++ ds) ys := by
  obtain ⟨c,d,e,p,q,r⟩ := h
  exact ⟨c,d++ds,e,by simpa using p.append_right ds,q,by simp;omega⟩

theorem cutPath (u v : List Nat) (a : Nat) :
    ∃ keep ds add : List E, (chain (u ++ a::v)).Perm (keep++ds) ∧
      (chain (u++v)).Perm (keep++add) ∧ add.length ≤ 1 := by
  induction u with
  | nil =>
    cases v with
    | nil => exact ⟨[],[],[],by simp [chain]⟩
    | cons b v => exact ⟨chain (b::v),[edge a b],[],perm_append_comm (l₁ := [edge a b]) (l₂ := chain (b::v)),by simp⟩
  | cons b u ih =>
    cases u with
    | nil =>
      cases v with
      | nil => exact ⟨[],[edge b a],[],by simp [chain]⟩
      | cons d v =>
        refine ⟨chain (d::v),[edge b a,edge a d],[edge b d],?_,?_,by simp⟩
        · rw [cons_append,nil_append,chain,chain];exact perm_append_comm (l₁ := [edge b a,edge a d])
        · simp only [cons_append,nil_append,chain];exact perm_append_comm (l₁ := [edge b d])
    | cons d u =>
      obtain ⟨k,l,r,h,g,z⟩ := ih
      refine ⟨edge b d::k,l,r,?_,?_,z⟩
      · rw [cons_append,cons_append,chain];exact h.cons _
      · rw [cons_append,cons_append,chain];exact g.cons _

theorem boundChain {p : List Nat} {m : Nat} (h : ∀ i ∈ p, i ≤ m) :
    ∀ e ∈ chain p, e.2 ≤ m := by
  induction p with
  | nil => simp [chain]
  | cons x xs ih =>
    cases xs with
    | nil => simp [chain]
    | cons y ys =>
      rw [chain]
      intro e he
      rcases mem_cons.mp he with rfl|t
      · have := h x (by simp)
        have := h y (by simp)
        simp only [edge];omega
      · exact ih (fun i hi => h i (mem_cons_of_mem _ hi)) _ t

theorem back {m s es rest out a b} (p : ((0,m+1)::es : List E).Perm (a::rest))
    (w : (b::rest).Perm out) (h : Near (m+1) s out) : Near m (s+1) es := by
  obtain ⟨path,c,d,e,hp,u,v,l⟩ := h
  have r : path.Perm ((m+1)::range (m+1)) :=
    hp.trans (by rw [range_succ];exact perm_append_comm)
  obtain ⟨i,j,rfl⟩ := mem_iff_append.mp (r.mem_iff.mpr mem_cons_self)
  have t : (i++j).Perm (range (m+1)) := (perm_middle.symm.trans r).cons_inv
  obtain ⟨k,ds,add,g,f,z⟩ := cutPath i j (m+1)
  have fit : Fit (2*s) (chain (i++(m+1)::j)) (b::rest) := ⟨c,d,e,u,w.trans v,l⟩
  have a1 := (fit.move g (Perm.refl _)).cut.pop.1
  obtain ⟨cc,dd,ee,pp,qq,ll⟩ := a1
  have a2 : Fit (2*s+1) k ((0,m+1)::es) :=
    ⟨cc,dd,a::ee,pp,p.trans ((qq.cons a).trans perm_middle.symm),ll⟩
  have no : (0,m+1) ∉ k := by
    intro he
    have ht := boundChain (m := m) (p := i++j)
      (fun x hx => Nat.le_of_lt_succ (mem_range.mp (t.mem_iff.mp hx)))
      _ (f.mem_iff.mpr (mem_append_left add he))
    exact Nat.not_succ_le_self _ ht
  obtain ⟨x,y,z',a',b',l'⟩ := (a2.pop.2 no).pad z
  exact ⟨_,x,y,z',t,f.trans a',b',by omega⟩

theorem mirrorRange (m : Nat) :
    ((range (m+1)).map (fun i => m-i)).Perm (range (m+1)) := by
  induction m with
  | zero => simp [range_succ]
  | succ n ih =>
    conv => lhs; arg 2; rw [range_succ_eq_map]
    rw [map_cons,map_map]
    conv => rhs; rw [range_succ]
    simp only [Function.comp_def,Nat.succ_sub_succ_eq_sub,Nat.sub_zero]
    change ((n+1)::(range (n+1)).map (fun i => n-i)).Perm _
    exact (ih.cons _).trans (perm_append_comm (l₁ := [n+1]))

theorem mirrorChain (m : Nat) (p : List Nat) :
    chain (p.map (fun i => m-i)) = (chain p).map (flip m) := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      have z : edge (m-x) (m-y) = flip m (edge x y) := by
        apply Prod.ext <;> simp only [edge,flip] <;> omega
      rw [map_cons,map_cons,chain,chain,map_cons,z]
      rw [map_cons] at ih
      rw [ih]

theorem unflip {m s} {es : List E} (bd : ∀ e ∈ es, e.1 ≤ e.2 ∧ e.2 ≤ m)
    (h : Near m s (es.map (flip m))) : Near m s es := by
  obtain ⟨p,c,d,e,r,u,v,l⟩ := h
  have twice : (es.map (flip m)).map (flip m) = es := by
    clear v
    induction es with
    | nil => rfl
    | cons a es ih =>
      have := bd a (by simp)
      have f : flip m (flip m a) = a := by apply Prod.ext <;> simp only [flip] <;> omega
      rw [map_cons,map_cons,f,ih (fun i hi => bd i (mem_cons_of_mem _ hi))]
  refine ⟨_,c.map (flip m),d.map (flip m),e.map (flip m),(r.map (fun i => m-i)).trans (mirrorRange m),?_,?_,?_⟩
  · rw [mirrorChain];simpa only [map_append] using u.map (flip m)
  · have z := v.map (flip m)
    rw [twice,map_append] at z
    exact z
  · simpa using l

def Good (m : Nat) (es : List E) :=
  es.length = m ∧ (∀ e ∈ es, e.1 ≤ e.2 ∧ e.2 ≤ m) ∧ 2*(es.map wt).sum = m*(m+1)

theorem total {xs ys : List E} (p : xs.Perm ys) : (xs.map wt).sum = (ys.map wt).sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [map_cons,sum_cons]; omega
  | trans _ _ a b => exact a.trans b

theorem good {c m es} (g : History c m es) : Good m es := by
  induction g with
  | start => simp [Good]
  | @step c n es rest out a b _ p u v w z ih =>
    obtain ⟨l,d,t⟩ := ih
    have j := p.length_eq
    have k := total p
    have y := total z
    have r : wt (0,n+1) = n+1 := by simp [wt]
    simp only [length_cons,map_cons,sum_cons,r,w] at j k y
    have alg : (n+1)*(n+1+1) = n*(n+1)+2*(n+1) := by
      rw [Nat.mul_succ (n+1), Nat.succ_mul n (n+1)]; omega
    refine ⟨by rw [← z.length_eq,length_cons];omega,?_,by omega⟩
    intro e he
    rcases mem_cons.mp (z.mem_iff.mpr he) with rfl|h
    · exact ⟨u,v⟩
    rcases mem_cons.mp (p.mem_iff.mpr (mem_cons_of_mem a h)) with rfl|hs
    · simp
    have := d e hs
    omega
  | @reflect c n es hist ih =>
    obtain ⟨l,d,t⟩ := ih
    refine ⟨by simp [l],?_,?_⟩
    · intro e he
      obtain ⟨a,h,rfl⟩ := mem_map.mp he
      have := d a h
      simp only [flip];omega
    · have h : (es.map (flip n)).map wt = es.map wt := by
        clear l t hist
        induction es with
        | nil => rfl
        | cons a es ih =>
          have := d a (by simp)
          have f : wt (flip n a) = wt a := by simp only [wt,flip];omega
          rw [map_cons,map_cons,map_cons,f,ih (fun i hi => d i (mem_cons_of_mem _ hi))]
      rw [h,t]

theorem carry {c m es} (g : History c m es) :
    ∃ q xs, es.Perm xs ∧ Tail q m xs ∧
    ∀ t ys s, m ≤ t → Tail q t ys → Near t s ys → Near m (s+(t-m)) es → Blocks c t s := by
  induction g with
  | start =>
    exact ⟨0,[],Perm.refl _,Tail.start rfl (by simp) (by simp),
      fun _ _ _ _ a b _ => Blocks.base a b⟩
  | @step c n es rest out a b _ p u v w z ih =>
    obtain ⟨q,xs,r,h,k⟩ := ih
    refine ⟨q,b::rest,z.symm,Tail.step h ((r.symm.cons _).trans p) u v w,?_⟩
    intro t ys s mt tail near old
    apply k t ys s (by omega) tail near
    rw [show s+(t-n) = s+(t-(n+1))+1 by omega]
    exact back p z old
  | @reflect c n es h ih =>
    obtain ⟨q,xs,r,t,k⟩ := ih
    obtain ⟨l,d,w⟩ := good (History.reflect h)
    refine ⟨n,_,Perm.refl _,Tail.start l d w,?_⟩
    intro m ys s nm a b old
    have prior := unflip (good h).2.1 old
    apply Blocks.more nm a b
    apply k n xs _ (Nat.le_refl _) t
    · obtain ⟨p,i,j,f,hp,hc,he,hd⟩ := prior
      exact ⟨p,i,j,f,hp,hc,r.symm.trans he,hd⟩
    · simpa using prior

theorem transport {c m es s} (g : History c m es) (near : Near m s es) : Blocks c m s := by
  obtain ⟨q,xs,r,t,k⟩ := carry g
  apply k m xs _ (Nat.le_refl _) t
  · obtain ⟨p,i,j,f,hp,hc,he,hd⟩ := near
    exact ⟨p,i,j,f,hp,hc,r.symm.trans he,hd⟩
  · simpa using near
end Clock
