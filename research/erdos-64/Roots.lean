import Eight

namespace Eight
variable {n : Nat} {G : Graph n} {x y z a b : V n}

theorem linear (h4 : ¬ Cycle G 4) (ab : a ≠ b) (xa : G.E x a) (xb : G.E x b)
    (ya : G.E y a) (yb : G.E y b) : x = y := by
  apply Classical.byContradiction
  intro ne
  apply h4
  let f : Nat → V n := fun i => match i with
    | 0 => x
    | 1 => a
    | 2 => y
    | 3 => b
    | _ => x
  have diff {u v} (e : G.E u v) : u ≠ v := by
    intro h
    subst v
    have t := G.side e
    cases r : u.1 <;> simp [r] at t
  refine ⟨f, rfl, ?_, ?_⟩
  · intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl|rfl|rfl|rfl
    · exact xa
    · exact G.symm ya
    · exact yb
    · exact G.symm xb
  · intro i j ij hj
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    have u : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with rfl|rfl|rfl <;> rcases u with rfl|rfl|rfl <;>
      first | omega | exact ne | exact ab | exact diff xa | exact diff xb |
        exact diff (G.symm ya) | exact diff yb

theorem third (e : G.E x a) (b : V n) : ∃ c, G.E x c ∧ c ≠ a ∧ c ≠ b := by
  have t := G.symm e
  by_cases h : G.turn a x 0 = b
  · exact ⟨_, (G.exit t 1).1, (G.exit t 1).2.symm, fun eq =>
      absurd (G.distinct t 1 0 (eq.trans h.symm)) (by decide)⟩
  exact ⟨_, (G.exit t 0).1, (G.exit t 0).2.symm, h⟩

/-- The four blocks 013, 124, 025, and either 046 or 067.
The point on the opposite edge of the hexagon can be reused once. -/
def Root (G : Graph n) : Prop :=
  ∃ x y z p q r s t a b c d : V n,
    [a,b,c,d].Nodup ∧ [x,y,z,p,q,r,s].Nodup ∧
    (t = q ∨ t ∉ [x,y,z,p,q,r,s]) ∧
    G.E x a ∧ G.E y a ∧ G.E p a ∧
    G.E y b ∧ G.E z b ∧ G.E q b ∧
    G.E x c ∧ G.E z c ∧ G.E r c ∧
    G.E x d ∧ G.E s d ∧ G.E t d

theorem roots (h4 : ¬ Cycle G 4) (h : Cycle G 6) : Root G := by
  obtain ⟨f, close, e, nd⟩ := h
  let x := f 0
  let y := f 2
  let z := f 4
  let a := f 1
  let b := f 3
  let c := f 5
  have xy : x ≠ y := nd 0 2 (by decide) (by decide)
  have xz : x ≠ z := nd 0 4 (by decide) (by decide)
  have yz : y ≠ z := nd 2 4 (by decide) (by decide)
  have ab : a ≠ b := nd 1 3 (by decide) (by decide)
  have ac : a ≠ c := nd 1 5 (by decide) (by decide)
  have bc : b ≠ c := nd 3 5 (by decide) (by decide)
  have xa : G.E x a := e 0 (by decide)
  have ya : G.E y a := G.symm (e 1 (by decide))
  have yb : G.E y b := e 2 (by decide)
  have zb : G.E z b := G.symm (e 3 (by decide))
  have zc : G.E z c := e 4 (by decide)
  have xc : G.E x c := by unfold x; rw [close]; exact G.symm (e 5 (by decide))
  obtain ⟨p, ap, px, py⟩ := third (G.symm xa) y
  obtain ⟨q, bq, qy, qz⟩ := third (G.symm yb) z
  obtain ⟨r, cr, rx, rz⟩ := third (G.symm xc) z
  have pa := G.symm ap
  have qb := G.symm bq
  have rc := G.symm cr
  have xb : ¬ G.E x b := fun u => xy (linear h4 ab xa u ya yb)
  have za : ¬ G.E z a := fun u => yz (linear h4 ab ya yb u zb)
  have yc : ¬ G.E y c := fun u => xy (linear h4 ac xa xc ya u)
  have pb : ¬ G.E p b := fun u => py (linear h4 ab pa u ya yb)
  have pc : ¬ G.E p c := fun u => px (linear h4 ac pa u xa xc)
  have qc : ¬ G.E q c := fun u => qz (linear h4 bc qb u zb zc)
  obtain ⟨d, xd, da, dc⟩ := third xa c
  have db : d ≠ b := by intro eq; subst d; contradiction
  have fresh (w : V n) (wd : G.E w d) (wx : w ≠ x) :
      w ≠ y ∧ w ≠ z ∧ w ≠ p ∧ w ≠ r := by
    have wa : ¬ G.E w a := fun u => wx (linear h4 da wd u xd xa)
    have wc : ¬ G.E w c := fun u => wx (linear h4 dc wd u xd xc)
    grind only
  obtain ⟨u, du, ux, _⟩ := third (G.symm xd) x
  obtain ⟨v, dv, vx, vu⟩ := third (G.symm xd) u
  have ud := G.symm du
  have vd := G.symm dv
  have fu := fresh u ud ux
  have fv := fresh v vd vx
  have lead : [a,b,c,d].Nodup := by simp only [List.nodup_cons,List.mem_cons]; grind
  by_cases eq : u = q
  · refine ⟨x,y,z,p,q,r,v,u,a,b,c,d,lead,?_,Or.inl eq,xa,ya,pa,yb,zb,qb,xc,zc,rc,xd,vd,ud⟩
    simp only [List.nodup_cons,List.mem_cons]
    grind
  refine ⟨x,y,z,p,q,r,u,v,a,b,c,d,lead,?_,?_,xa,ya,pa,yb,zb,qb,xc,zc,rc,xd,ud,vd⟩
  · simp only [List.nodup_cons,List.mem_cons]
    grind
  · simp only [List.mem_cons]
    grind

theorem reduction (G : Graph n) (hn : 0 < n) (small : 2*n < 98)
    (h4 : ¬ Cycle G 4) (h8 : ¬ Cycle G 8) (h16 : ¬ Cycle G 16) : Root G :=
  roots h4 (hexagon G hn small h4 h8 h16)

end Eight
#print axioms Eight.reduction
