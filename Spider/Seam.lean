module

public import Spider.Main

@[expose] public section

namespace Patterson
open Rofa Mixed
set_option maxHeartbeats 3000000

/-- A path read from the repeated leaf. Leave the hub in the second piece. -/
theorem shifted {a n k j m : Nat} {f : Seq} (hn : 0<n) (lt : a<2*n)
    (lo : m+2≥n) (hi : m<n) (target : j≤m)
    (h : Alpha m f) (z : f j=0)
    (b : Starts (a+n-m-1) (m/2-f m)) :
    Hit a (1+k) n (a+(n-j)) := by
  obtain ⟨g,hg,e⟩ := b
  have t := h.bound m (by omega)
  unfold cap at t
  have y := join h hg (by omega)
  rw [show m+1+(a+n-m-1)=a+n by omega] at y
  let w := splice (m+1) f g
  have big : n/2 ≤ w n := by
    unfold w splice
    rw [ite_eq_right (by omega)]
    omega
  have hit : rev (a+n) w (pos a (a+(n-j)))=0 := by
    have eq : a+n-pos a (a+(n-j))=j := by unfold pos; split <;> omega
    simp only [rev,eq,w,splice,show j<m+1 by omega,↓reduceIte,z]
  apply fromPathFit hn (by omega) y.revPath hit
  change cap (a+n) a < rev (a+n) w a + n
  simp only [cap,rev,Nat.add_sub_cancel_left]
  omega

theorem early {a n k j : Nat} (hn : 3≤n) (l : n+2≤a) (u : a<2*n)
    (hj : j+2≤n) (ok : n≠6 ∨ j≠2) (odd : a%4≠3) :
    Hit a (1+k) n (a+(n-j)) := by
  obtain ⟨f,h,z⟩ := position (n-2) j (by omega) (by omega)
  apply shifted (by omega) u (by omega) (by omega) (by omega) h z
  exact start _ _ (by omega) (by omega)

theorem regularCut {a n k j : Nat} (hn : 3≤n) (l : n+2≤a) (u : a<2*n)
    (hj : j<n) (ok : n≠5 ∨ j≠2) (good : a%4≠0 ∨ n=6 ∧ j=2) :
    Hit a (1+k) n (a+(n-j)) := by
  obtain ⟨f,h,z⟩ := position (n-1) j (by omega) (by omega)
  apply shifted (by omega) u (by omega) (by omega) (by omega) h z
  apply start _ _ (by omega)
  by_cases e : f (n-1)=0
  · have y := adjacent h (by omega) (by omega : j≤n-1) (by omega : n-1≤n-1) z e
    omega
  omega

theorem repeated {a n k j : Nat} (hn : 3≤n) (l : n+2≤a) (u : a<2*n)
    (hj : j<n) (ok : j+1=n → a≠4*((n-1)/2)) :
    Hit a (1+k) n (a+(n-j)) := by
  by_cases last : j+1=n
  · have : j=n-1 := by omega
    subst j
    apply shifted (by omega) u (by omega) (by omega) (by omega)
      (simple (n-1)).revPath (by simp [rev,wale])
    simp only [rev,Nat.sub_self,wale,Nat.zero_div,Nat.sub_zero]
    exact start _ _ (by omega) (by omega)
  by_cases bad : n=5 ∧ j=2
  · obtain ⟨rfl,rfl⟩ := bad
    obtain ⟨f,h,z⟩ := position 3 2 (by decide) (by decide)
    apply shifted (by omega) u (by omega) (by omega) (by omega) h z
    exact start _ _ (by omega) (by omega)
  by_cases t : a%4=0 ∧ ¬(n=6 ∧ j=2)
  · exact early hn l u (by omega) (by omega) (by omega)
  exact regularCut hn l u hj (by omega) (by omega)

theorem belowDouble (a k n : Nat) (ha : 0<a) (hk : 2≤k) (ne : a≠n)
    (lt : a<2*n) (exceptional : a≠4*((n-1)/2)) :
    ZeroRotatable (a :: List.replicate k n) := by
  by_cases s : a≤n+1
  · exact oneOutlier a k n ha (by omega) hk ne s
  apply toList
  intro x hx
  by_cases t : x≤a
  · exact unequal _ _ _ _ lt t (by omega)
  obtain ⟨i,d,hi,hd,rfl⟩ := decode (by omega) (by omega) hx
  apply move hi hd
  rw [show k=1+(k-1) by omega,show a+1+d=a+(n-(n-1-d)) by omega]
  exact repeated (by omega) (by omega) lt (by omega) (fun _ => exceptional)
