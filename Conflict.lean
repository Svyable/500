module

public import Geometry

@[expose] public section

/-! A twin excludes any fourth direction at the other two masks in its fiber.
Only the displayed contact triples are needed. No search over codes is used. -/
set_option autoImplicit false
namespace Contact399
variable {n : ℕ} {C : Finset (W n)} {q r x y z A D B E X Y : W n}
  {a b c i j k : Fin n}

def Core (a b c : Fin n) (x y z : W n) : Prop :=
  Rainbow (x a) (y a) (z a) ∨ Rainbow (x b) (y b) (z b) ∨ Rainbow (x c) (y c) (z c)

theorem localize (h : Trifferent C) (mx : x ∈ C) (my : y ∈ C) (mz : z ∈ C)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (hout : ∀ i, Outside a b c i → ¬ Rainbow (x i) (y i) (z i)) : Core a b c x y z := by
  obtain ⟨i,hi⟩ := h x mx y my z mz xy xz yz
  by_cases e : Outside a b c i
  · exact False.elim (hout i e hi)
  unfold Outside at e
  unfold Core
  grind only

theorem separate (h : Trifferent C) (mx : x ∈ C) (my : y ∈ C) (xy : x ≠ y)
    (hx : Avoid a b c q x) (hy : Avoid a b c q y) (hj : Outside a b c j)
    (hz : Touch C q j z) : Core a b c x y z ∨ x j ≠ y j := by
  by_cases e : x j = y j
  · left
    apply localize h mx my hz.mem (a := a) (b := b) (c := c) xy
      (fun he => hx _ hj (he.symm ▸ hz.hit)) (fun he => hy _ hj (he.symm ▸ hz.hit))
    intro i hi
    by_cases ij : i = j
    · subst i; exact fun hr => hr.1 e
    exact three _ _ _ _ (hx _ hi) (hy _ hi) (hz.miss _ ij)
  exact .inr e

theorem across (h : Trifferent C) (mx : x ∈ C) (hx : Avoid a b c q x)
    (hj : Outside a b c j) (hk : Outside a b c k) (jk : j ≠ k)
    (hy : Touch C q j y) (hz : Touch C r k z) (o : Same a b c q r) :
    Core a b c x y z ∨ x j ≠ z j ∨ x k ≠ y k := by
  have hzk := hz.hit.trans (o _ hk).symm
  have hzy : y ≠ z := fun he => hy.miss _ jk.symm (he.symm ▸ hzk)
  by_contra! hn
  apply hn.1
  apply localize h mx hy.mem hz.mem (fun he => hx _ hj (he.symm ▸ hy.hit))
    (fun he => hx _ hk (he.symm ▸ hzk)) hzy
  intro i hi
  by_cases e : i = j
  · subst i; exact fun hr => hr.2.1 hn.2.1
  by_cases f : i = k
  · subst i; exact fun hr => hr.1 hn.2.2
  exact three _ _ _ _ (hx _ hi) (hy.miss _ e) (by rw [o _ hi]; exact hz.miss _ f)

set_option maxHeartbeats 1600000 in
theorem Frame.no_extension (s : Frame C q a b c A D B E X Y) (h : Trifferent C)
    (o : Other q r a b c A X Y) (t : Twin C q a b c) (u : ∃ k, Outside a b c k ∧ PairAt C r k) : False := by
  obtain ⟨rb,rx,rd,ry,ra,re⟩ := s.regroup o
  obtain ⟨j,hj,pj,tj⟩ := t
  obtain ⟨k,hk,pk⟩ := u
  obtain ⟨P,hp,pa,pb⟩ := tj X s.tx
  obtain ⟨Q,hq,qa,qb⟩ := tj Y s.ty
  have ae' := s.ta.ne s.te s.ab
  have pr : PairAt C r a := ⟨B,X,rb,rx,s.tb.ne s.tx s.bc⟩
  obtain ⟨R,S,hr,hs,rs',ua,wa⟩ := orient h pk pr hk.1
    (ra.miss _ s.ac) (re.miss _ s.ac) (opposite h ra re ae' pr s.ac.symm)
  have pb' : PairAt C r b := ⟨D,Y,rd,ry,s.td.ne s.ty s.ac⟩
  have rsb := opposite h hr hs rs' pb' hk.2.1
  have aeb := opposite h ra re ae' pb' s.bc.symm
  have opts : (R b = A b ∧ S b = E b) ∨ (R b = E b ∧ S b = A b) := by
    have := hr.miss b hk.2.1.symm
    have := hs.miss b hk.2.1.symm
    have := ra.miss b s.bc
    have := re.miss b s.bc
    omega
  obtain ⟨va,vd,vb,ve,vx,vy⟩ := s.rows
  have vr {w : W n} (v : Avoid a b c q w) : Avoid a b c r w := by
    intro i hi
    rw [← o.1 _ hi]
    exact v i hi
  have ad := opposite h s.ta s.td (fun e => s.ca (e ▸ rfl)) pj hj.1.symm
  have be := opposite h s.tb s.te (by have := s.xa; have := s.ba; have := s.ea; grind only)
    pj hj.2.1.symm
  have xy := opposite h s.tx s.ty (by have := s.xa; grind only) pj hj.2.2.symm
  have bx := opposite h rb rx (s.tb.ne s.tx s.bc) pk hk.1.symm
  have dy := opposite h rd ry (s.td.ne s.ty s.ac) pk hk.2.1.symm
  have ae := opposite h ra re (s.ta.ne s.te s.ab) pk hk.2.2.symm
  have xy' : X ≠ Y := by have := s.xa; grind only
  have pq := opposite h hp hq (by have := s.xa; grind only)
    ⟨X,Y,s.tx,s.ty,xy'⟩ hj.2.2
  have rs := opposite h hr hs (by have := s.ta.hit; have := s.te.miss a s.ab; grind only)
    ⟨A,E,ra,re,ae'⟩ hk.2.2
  have pp := two _ _ _ _ (hp.miss _ hj.2.2.symm) (s.ta.miss _ s.ac.symm) (s.td.miss _ s.ac.symm)
  have qq := two _ _ _ _ (hq.miss _ hj.2.2.symm) (s.ta.miss _ s.ac.symm) (s.td.miss _ s.ac.symm)
  have rr := two _ _ _ _ (hr.miss _ hk.2.2.symm) (rx.miss _ s.ac.symm) (rd.miss _ s.bc.symm)
  have ss := two _ _ _ _ (hs.miss _ hk.2.2.symm) (rx.miss _ s.ac.symm) (rd.miss _ s.bc.symm)
  have a0 := s.ta.hit
  have d0 := s.td.hit
  have b0 := s.tb.hit
  have e0 := s.te.hit
  have x0 := s.tx.hit
  have y0 := s.ty.hit
  have := s.td.miss c s.ac.symm
  have := s.ca
  have eqba := s.ba
  have eqea := s.ea
  have eqax := s.ax
  have eqdy := s.dy
  have eqae := s.ae
  have eqdb := s.db
  have abp := separate h s.ta.mem s.tb.mem (s.ta.ne s.tb s.ab) va vb hj hp
  have dxp := separate h s.td.mem s.tx.mem (s.td.ne s.tx s.ac) vd vx hj hp
  have axp := separate h s.ta.mem s.tx.mem (s.ta.ne s.tx s.ac) va vx hj hp
  have dxr := separate h s.td.mem s.tx.mem (s.td.ne s.tx s.ac) (vr vd) (vr vx) hk hr
  have dbr := separate h s.td.mem s.tb.mem (s.td.ne s.tb s.ab) (vr vd) (vr vb) hk hr
  have axr := separate h s.ta.mem s.tx.mem (s.ta.ne s.tx s.ac) (vr va) (vr vx) hk hr
  have abr := separate h s.ta.mem s.tb.mem (s.ta.ne s.tb s.ab) (vr va) (vr vb) hk hr
  have cover {w : W n} (v : Avoid a b c q w) : w j = A j ∨ w j = D j := by
    have := two _ _ _ _ (v j hj) (va j hj) (vd j hj)
    grind only
  have cover' {w : W n} (v : Avoid a b c q w) : w k = A k ∨ w k = E k := by
    have := two _ _ _ _ (v k hk) (va k hk) (ve k hk)
    grind only
  have := cover vb
  have := cover ve
  have := cover vx
  have := cover vy
  have := cover' vb
  have := cover' vd
  have := cover' vx
  have := cover' vy
  have ab : A j ≠ B j := by unfold Core Rainbow at abp; grind only
  have jk : j ≠ k := by grind only
  have := two _ _ _ _ (hp.miss k jk.symm) (va k hk) (ve k hk)
  have := two _ _ _ _ (hq.miss k jk.symm) (va k hk) (ve k hk)
  have := two _ _ _ _ (hr.miss j jk) (vr va j hj) (vr vd j hj)
  have := two _ _ _ _ (hs.miss j jk) (vr va j hj) (vr vd j hj)
  have poss : (P c = A c ∧ Q c = D c) ∨ (P c = D c ∧ Q c = A c) := by grind only
  have poss' : (R c = X c ∧ S c = D c) ∨ (R c = D c ∧ S c = X c) := by grind only
  have aPR := across h s.ta.mem va hj hk jk hp hr o.1
  have dPR := across h s.td.mem vd hj hk jk hp hr o.1
  have bPR := across h s.tb.mem vb hj hk jk hp hr o.1
  have ePR := across h s.te.mem ve hj hk jk hp hr o.1
  have xPR := across h s.tx.mem vx hj hk jk hp hr o.1
  have yPR := across h s.ty.mem vy hj hk jk hp hr o.1
  have aPS := across h s.ta.mem va hj hk jk hp hs o.1
  have dPS := across h s.td.mem vd hj hk jk hp hs o.1
  have bPS := across h s.tb.mem vb hj hk jk hp hs o.1
  have ePS := across h s.te.mem ve hj hk jk hp hs o.1
  have xPS := across h s.tx.mem vx hj hk jk hp hs o.1
  have yPS := across h s.ty.mem vy hj hk jk hp hs o.1
  have aQR := across h s.ta.mem va hj hk jk hq hr o.1
  have dQR := across h s.td.mem vd hj hk jk hq hr o.1
  have bQR := across h s.tb.mem vb hj hk jk hq hr o.1
  have eQR := across h s.te.mem ve hj hk jk hq hr o.1
  have xQR := across h s.tx.mem vx hj hk jk hq hr o.1
  have yQR := across h s.ty.mem vy hj hk jk hq hr o.1
  have aQS := across h s.ta.mem va hj hk jk hq hs o.1
  have dQS := across h s.td.mem vd hj hk jk hq hs o.1
  have bQS := across h s.tb.mem vb hj hk jk hq hs o.1
  have eQS := across h s.te.mem ve hj hk jk hq hs o.1
  have xQS := across h s.tx.mem vx hj hk jk hq hs o.1
  have yQS := across h s.ty.mem vy hj hk jk hq hs o.1
  rcases opts with ⟨ub,wb⟩|⟨ub,wb⟩ <;> rcases poss with ⟨pc,qc⟩|⟨pc,qc⟩ <;> rcases poss' with ⟨rc,sc⟩|⟨rc,sc⟩
  all_goals
    simp only [Core, Rainbow, pa, pb, qa, qb, ua, ub, wa, wb, pc, qc, rc, sc,
        eqba, eqea, eqax, eqdy, eqae.symm, eqdb.symm, a0, d0, b0, e0, x0, y0,
        ne_eq, not_true_eq_false, false_and, and_false, false_or] at aPR dPR bPR ePR xPR yPR aPS dPS bPS ePS xPS yPS aQR dQR bQR eQR xQR yQR aQS dQS bQS eQS xQS yQS dxp axp axr abr dbr dxr
    grind -lia -linarith -ring (splits := 16) only

end Contact399
