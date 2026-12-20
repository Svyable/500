module

public import Spider.Model

@[expose] public section

namespace Mixed
set_option maxHeartbeats 3000000

/-- Coordinates of the hub, second vertex and tip when depth one carries zero. -/
def Shape (q h b c : Nat) :=
  h=q ∧ ((3*c=q ∧ b=2*c) ∨ (2*b=q ∧ 4*c=3*q))

theorem shape {m f} (hm : 2≤m) (g : Grace 3 m 1 f) (z : f 1=0) :
    Shape (3+m) (f 0) (f 2) (f 3) := by
  let q := 3+m
  have top : 3+m*1=q := by simp [q]
  have big : 5≤q := by omega
  have h := g.bound 0 (by omega)
  have b := g.bound 2 (by omega)
  have c := g.bound 3 (by omega)
  have nh : f 0 ≠ 0 := fun e => by have := g.inj 0 1 (by omega) (by omega) (by omega); omega
  have nb : f 2 ≠ 0 := fun e => by have := g.inj 2 1 (by omega) (by omega) (by omega); omega
  have nc : f 3 ≠ 0 := fun e => by have := g.inj 3 1 (by omega) (by omega) (by omega); omega
  have hb : f 0 ≠ f 2 := fun e => by have := g.inj 0 2 (by omega) (by omega) e; omega
  have hc : f 0 ≠ f 3 := fun e => by have := g.inj 0 3 (by omega) (by omega) e; omega
  have bc : f 2 ≠ f 3 := fun e => by have := g.inj 2 3 (by omega) (by omega) e; omega
  have leaf (y) (hy : 0<y) (ty : y≤q) (a : y≠f 0) (d : y≠f 2) (e : y≠f 3) :
      ∃ i, 3<i ∧ i≤q ∧ f i=y := by
    obtain ⟨i,hi,t⟩ := g.full.1 y (by omega)
    refine ⟨i,?_,by omega,t⟩
    by_cases l : 3<i
    · exact l
    have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> omega
  have wt (i) (hi : 3<i) : weight 3 1 f i = dist (f 0) (f i) := by
    simp [weight,parent,show ¬i≤3 by omega,show (i-3-1)%1=0 by omega]
  have w1 : weight 3 1 f 1=f 0 := by simp [weight,parent,dist,z]
  have w2 : weight 3 1 f 2=f 2 := by simp [weight,parent,dist,z]
  have w3 : weight 3 1 f 3=dist (f 2) (f 3) := rfl
  have casesW (x) (px : 0<x) (tx : x≤q) :
      x=f 0 ∨ x=f 2 ∨ x=dist (f 2) (f 3) ∨
        ∃ y, 0<y ∧ y≤q ∧ y≠f 2 ∧ y≠f 3 ∧ x=dist (f 0) y := by
    obtain ⟨i,pi,ti,t⟩ := g.full.2 x px (by omega)
    by_cases l : 3<i
    · have u (j) (hj : j≤3) : f i ≠ f j := fun e => by
        have := g.inj i j ti (by omega) e; omega
      have := u 1 (by omega)
      exact .inr (.inr (.inr ⟨f i,by omega,by have := g.bound i ti; omega,
        u 2 (by omega),u 3 (by omega),t.symm.trans (wt i l)⟩))
    have : i=1 ∨ i=2 ∨ i=3 := by omega
    rcases this with rfl|rfl|rfl <;> omega
  have max : f 0=q ∨ f 2=q := by
    rcases casesW q (by omega) (by omega) with t|t|t|⟨y,p,u,_,_,t⟩ <;>
      (try unfold dist at t) <;> omega
  have hub : f 0=q := by
    by_cases l : f 0=q
    · exact l
    have mid : f 2=q := by omega
    by_cases s : f 0=q-1
    · rcases casesW (f 0-f 3) (by omega) (by omega) with t|t|t|⟨y,p,u,v,w,t⟩ <;>
        (try unfold dist at t) <;> omega
    have tip : f 3=1 := by
      rcases casesW (q-1) (by omega) (by omega) with t|t|t|⟨y,p,u,v,w,t⟩ <;>
        (try unfold dist at t) <;> omega
    by_cases a : f 0=2
    · obtain ⟨i,pi,ti,e⟩ := leaf 4 (by omega) (by omega) (by omega) (by omega) (by omega)
      have := g.diff i 1 (by omega) (by omega) (by omega) (by omega)
        (by rw [wt i pi,w1]; unfold dist; omega)
      omega
    obtain ⟨i,pi,ti,e⟩ := leaf (f 0-1) (by omega) (by omega) (by omega) (by omega) (by omega)
    obtain ⟨j,pj,tj,u⟩ := leaf (f 0+1) (by omega) (by omega) (by omega) (by omega) (by omega)
    have ij := g.diff i j (by omega) (by omega) (by omega) (by omega)
      (by rw [wt i pi,wt j pj]; unfold dist; omega)
    subst j; omega
  have hole (y) (t : y=f 2 ∨ y=f 3) : q-y=f 2 ∨ q-y=dist (f 2) (f 3) := by
    rcases casesW (q-y) (by omega) (by omega) with u|u|u|⟨x,p,v,w,s,u⟩ <;>
      simp only [dist] at * <;> omega
  have x := hole (f 2) (.inl rfl)
  have y := hole (f 3) (.inr rfl)
  unfold dist at x y
  unfold Shape
  omega

theorem necessary {m} (hm : 2≤m) (h : Hit 3 m 1 1) : 3 ∣ 3+m ∨ 4 ∣ 3+m := by
  obtain ⟨f,g,z⟩ := h
  have := shape hm g z
  unfold Shape at this
  omega

theorem smallestWitness : ¬ Hit 3 2 1 1 := by
  intro h
  have := necessary (m:=2) (by decide) h
  omega

theorem counterexample : ¬ AllMixed :=
  fun h => smallestWitness (h 3 2 1 (by decide) (by decide) (by decide) (by decide) 1 (by decide))
