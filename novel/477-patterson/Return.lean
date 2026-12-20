import Seam
namespace Patterson
open Rofa Mixed
set_option maxHeartbeats 3000000

/-- Three reversed blocks of 2t+1 vertices. The central join puts
the zero immediately before the hub. -/
theorem returnPath (t : Nat) (ht : 2 ≤ t) :
    ∃ f, Alpha (8*t+(4*t+2)) f ∧ f (4*t+1)=0 ∧ f (4*t+2)=2*t := by
  let b := rev (2*t) wale
  have hb : Alpha (2*t) b := (simple _).revPath
  have h := join hb hb (by unfold b rev wale; omega)
  rw [show 2*t+1+2*t=4*t+1 by omega] at h
  let c := splice (2*t+1) b b
  change Alpha (4*t+1) c at h
  have c0 : c 0=t := by simp [c,splice,b,rev,wale]
  have ce : c (4*t+1)=t := by
    unfold c splice b rev wale
    split <;> omega
  have cz : c (2*t)=0 := by simp [c,splice,b,rev,wale]
  have ch : c (2*t+1)=2*t := by simp [c,splice,b,rev,wale]; omega
  have j := join h.revPath hb (by simp only [rev,Nat.sub_self,c0,b,wale]; omega)
  rw [show 4*t+1+1+2*t=6*t+2 by omega] at j
  let d := rev (6*t+2) (splice (4*t+1+1) (rev (4*t+1) c) b)
  have hd : Alpha (6*t+2) d := j.revPath
  have back (i : Nat) (lo : 2*t+1≤i) (hi : i≤6*t+2) :
      d i = c (i-(2*t+1)) := by
    unfold d rev splice
    rw [ite_eq_left (by omega)]
    exact congrArg c (show 4*t+1-(6*t+2-i)=i-(2*t+1) by omega)
  obtain ⟨g,hg,e⟩ := start (6*t-1) (2*t+1) (by omega) (by omega)
  have y := join hd hg (by rw [back _ (by omega) (by omega),
    show 6*t+2-(2*t+1)=4*t+1 by omega,ce,e]; omega)
  rw [show 6*t+2+1+(6*t-1)=8*t+(4*t+2) by omega] at y
  refine ⟨_,y,?_,?_⟩
  · unfold splice
    rw [ite_eq_left (by omega),back _ (by omega) (by omega),show 4*t+1-(2*t+1)=2*t by omega,cz]
  · unfold splice
    rw [ite_eq_left (by omega),back _ (by omega) (by omega),show 4*t+2-(2*t+1)=2*t+1 by omega,ch]

theorem returnHit (t k : Nat) (ht : 1≤t) :
    Hit (8*t) (1+k) (4*t+2) (8*t+1) := by
  by_cases small : t=1
  · subst t
    have h := cert (n:=14) (f:=fun i => [1,2,3,1,0,0,2,4,5,3,4,6,7,5,6][i]!)
      (by decide +kernel)
    exact fromPathFit (by decide) (by decide) h.revPath (by decide) (by decide)
  obtain ⟨f,h,z,u⟩ := returnPath t (by omega)
  apply fromPathFit (by omega) (by omega) h.revPath
  · unfold rev pos
    rw [ite_eq_right (by omega),show 8*t+(4*t+2)-(8*t+1)=4*t+1 by omega,z]
  · simp only [rev,Nat.add_sub_cancel_left,u,cap]; omega

private theorem shortHit (n k : Nat) (hs : n=5 ∨ n=7) :
    Hit (4*((n-1)/2)) (1+k) n (4*((n-1)/2)+1) := by
  rcases hs with rfl | rfl
  · have h := cert (n:=13) (f:=fun i => [4,1,1,0,0,3,3,4,5,5,6,6,2,2][i]!)
      (by decide +kernel)
    exact fromPathFit (by decide) (by decide) h.revPath (by decide) (by decide)
  · have h := cert (n:=19) (f:=fun i => [2,2,4,1,1,0,0,3,5,5,6,6,3,4,9,9,8,8,7,7][i]!)
      (by decide +kernel)
    exact fromPathFit (by decide) (by decide) h.revPath (by decide) (by decide)

/-- All unequal positive outliers below double in these repeated lengths. -/
theorem belowDoubleReturn (a k n : Nat) (ha : 0<a) (hk : 2≤k) (ne : a≠n)
    (lt : a<2*n) (hn : n%4=2 ∨ n≤7) : ZeroRotatable (a :: List.replicate k n) := by
  by_cases easy : a≤n+1
  · exact oneOutlier a k n ha (by omega) hk ne easy
  by_cases ex : a=4*((n-1)/2)
  · have large : n+2≤a := by omega
    apply toList
    intro x hx
    by_cases s : x≤a
    · exact unequal _ _ _ _ lt s (by omega)
    obtain ⟨i,d,hi,hd,rfl⟩ := decode (by omega) (by omega) hx
    apply move hi hd
    rw [show k=1+(k-1) by omega]
    by_cases zero : d=0
    · rw [zero,Nat.add_zero]
      by_cases sm : n=5 ∨ n=7
      · rw [ex]
        exact shortHit n (k-1) sm
      have r := returnHit (n/4) (k-1) (by omega)
      rw [show 8*(n/4)=a by omega,show 4*(n/4)+2=n by omega] at r
      exact r
    rw [show a+1+d=a+(n-(n-1-d)) by omega]
    exact repeated (by omega) large lt (by omega) (by omega)
  exact belowDouble a k n ha hk ne lt ex
end Patterson
