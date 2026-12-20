module

public import Spider.Transfer
public import Spider.LongSeed

@[expose] public section

namespace Patterson
open Mixed Rofa
set_option maxHeartbeats 2000000

/-- The two zero deficits in an alpha path must be adjacent. -/
theorem adjacent {L : Nat} {g : Seq} (h : Alpha L g) (posL : 0<L)
    {x y : Nat} (hx : x≤L) (hy : y≤L) (gx : g x=0) (gy : g y=0) :
    x≤y+1 ∧ y≤x+1 := by
  obtain ⟨j,hj,e⟩ := Mixed.onto (q:=L-1) (f:=sum g)
    (fun i hi => by have := h.small i (by omega); omega)
    (fun i k hi hk eq => h.diff i k (by omega) (by omega) eq) 0 (by omega)
  unfold sum at e
  have pair (z) (hz : z≤L) (gz : g z=0) : z=j ∨ z=j+1 := by
    by_cases p : z%2=j%2
    · exact .inl (h.inj z j hz (by omega) p (by omega))
    · exact .inr (h.inj z (j+1) hz (by omega) (by omega) (by omega))
  have := pair x hx gx; have := pair y hy gy; omega

theorem away {a k n x : Nat} (hn : 2≤n) (l : a=n+1) (hx : x≤a+n)
    (far : pos a x+1<a ∨ a+1<pos a x) : Hit a (1+k) n x := by
  have u : pos a x≤a+n := by unfold pos; split <;> omega
  obtain ⟨g,h,z⟩ := position (a+n) (pos a x) u (by omega)
  have nz : 0<g a := by
    by_cases t : g a=0
    · have := adjacent h (by omega) u (by omega : a≤a+n) z t; omega
    omega
  exact fromPath (by omega) hx h z (.inr ⟨by omega,nz⟩)

theorem nextDoor {a k n : Nat} (hn : 2≤n) (l : a=n+1) (ne : n≠3) :
    Hit a (1+k) n (a+1) := by
  have s := start (a+n-(n-1)-1) ((n-1)/2) (by omega) (by omega)
  obtain ⟨g,h,_,z,y⟩ := reverseBlock (n:=a+n) (m:=n-1) (by omega) s
  have e : a+n-pos a (a+1)=n-1 := by unfold pos; split <;> omega
  have u : 0<rev (a+n) g a := by
    by_cases t : g n=0
    · have := h.inj n (n-1-1) (by omega) (by omega) (by omega) (t.trans y.symm)
      omega
    simp [rev]; omega
  exact fromPath (by omega) (by omega) h.revPath (by unfold rev; rw [e,z]) (.inr ⟨by omega,u⟩)

theorem longer (k n : Nat) (hn : 2≤n) (hk : 2≤k) : Rotates (n+1) k n := by
  have seed (x : Nat) (hx : x≤n+1+n) : Hit (n+1) k n x := by
    by_cases t : x≤n+1 ∧ (n+1≠4 ∨ x≠2)
    · exact unequal _ _ _ _ (by omega) t.1 t.2
    by_cases j : x=n+1+1
    · subst x
      by_cases e : n=3
      · subst n
        rw [show k=2+(k-2) by omega]
        exact exception _
      rw [show k=1+(k-1) by omega]
      exact nextDoor hn rfl e
    rw [show k=1+(k-1) by omega]
    exact away hn rfl hx (by unfold pos; split <;> omega)
  intro x hx
  by_cases s : x≤n+1
  · exact seed x (by omega)
  obtain ⟨i,d,hi,hd,rfl⟩ := decode (by omega) (by omega) hx
  exact move hi hd (seed _ (by omega))
