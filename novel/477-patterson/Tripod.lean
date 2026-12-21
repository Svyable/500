import Seam
import Relocate
namespace Patterson
open Rofa Mixed
set_option maxHeartbeats 4000000

/-- Join the first two legs as a path and put the third into its label gap.
The third leg can have an independent length. -/
theorem tripodFit {a b c d : Nat} {g : Seq} (hc : 0<c) (hl : 0<a+b) (hd : d≤a+b)
    (h : Alpha (a+b) g) (z : g (pos a d)=0)
    (fit : cap (a+b) a < g a+c) :
    ∃ f, Graceful [a,b,c] f ∧ f d=0 := by
  let L := a+b
  let N := L+c
  have le : L≤N := by unfold N; omega
  have bound (i) (hi : i≤L) : pos a i≤L := by unfold L pos; split <;> omega
  change Alpha L g at h
  let p := fun i => expand N g (pos a i)
  let u := fun i => if p 0≤L/2 then p i else N-p i
  let r := if p 0≤L/2 then L/2 else L-L/2-1
  have bands (i) (hi : i≤L) : p i≤L/2 ∨ L/2+c<p i ∧ p i≤N := by
    have := band h le _ (bound i hi)
    unfold p N at *; omega
  have safe : u 0≤r ∧ r<u 0+c ∧ r≤L := by
    have root := bands 0 (by omega)
    have e : pos a 0=a := by simp [pos]
    have v := h.bound a (by unfold L; omega)
    unfold cap at v fit
    change (L-a%2)/2<g a+c at fit
    unfold u r
    simp only [p,e,expand]
    unfold N
    (repeat' split) <;> omega
  obtain ⟨q,hq,eq⟩ := prescribe (c-1) (u 0+c-(r+1)) (by omega)
  let f := fun i => if i≤L then u i else r+1+q (i-L-1)
  have left (i) (hi : i≤L) : f i=u i := ite_eq_left hi
  have right (i) (hi : L<i) : f i=r+1+q (i-L-1) := ite_eq_right (by omega)
  have outer (i) (hi : i≤L) : f i≤r ∨ r+c<f i ∧ f i≤N := by
    rw [left i hi]
    have := bands i hi
    have positive : 0<L := hl
    unfold u r
    split <;> omega
  have inner (i) (lo : L<i) (hi : i≤N) : r<f i ∧ f i≤r+c := by
    rw [right i lo]
    have := hq.bound (i-L-1) (by unfold N at hi; omega)
    omega
  have high (i) (pi : 0<i) (hi : i≤L) :
      edge [a,b,c] f i + sum g (step a i) = N := by
    have s : step a i<L := by unfold L step; split <;> omega
    have y := cost h le _ s
    rw [← bridge (expand N g) i pi hi] at y
    change weight a b p i + _ = N at y
    have hp : parent a b i≤L := by unfold parent; (repeat' split) <;> omega
    have e : (if begins [a,b,c] i then 0 else i-1) = parent a b i := by
      unfold L at hi
      by_cases t : i≤a
      · simp only [begins,parent,t,↓reduceIte,beq_iff_eq]; split <;> omega
      simp only [begins,parent,t,show i-a≤b by omega,↓reduceIte,beq_iff_eq,
        Nat.mod_eq_of_lt (show i-a-1<b by omega)]
      (repeat' split) <;> omega
    rw [edge,e,left i hi,left _ hp]
    have := bands i hi
    have := bands _ hp
    unfold weight at y
    unfold dist at y ⊢
    unfold u; split <;> omega
  have big (i) (pi : 0<i) (hi : i≤L) : c<edge [a,b,c] f i := by
    have := high i pi hi
    have := h.small (step a i) (by unfold L step; split <;> omega)
    unfold N at *; omega
  have low (i) (lo : L+1<i) (hi : i≤N) :
      edge [a,b,c] f i = wt q (i-L-2) := by
    have e : begins [a,b,c] i=false := by
      unfold N at hi
      unfold L at lo hi
      simp [begins,show ¬i≤a by omega,show ¬i-a≤b by omega,
        show i-a-b≤c by omega,show i-a-b≠1 by omega]
    simp only [edge,e,Bool.false_eq_true,↓reduceIte,right i (by omega),
      right (i-1) (by omega),wt,dist,gap,show i-1-L-1=i-L-2 by omega,
      show i-L-2+1=i-L-1 by omega]
    omega
  have firstEdge : edge [a,b,c] f (L+1)=c := by
    have e : begins [a,b,c] (L+1)=true := by
      unfold L
      simp [begins,show ¬a+b+1≤a by omega,show a+b+1-a=b+1 by omega]
      split <;> omega
    simp only [edge,e,↓reduceIte,left 0 (by omega),right (L+1) (by omega),
      show L+1-L-1=0 by omega,eq,dist]
    omega
  have small (i) (lo : L+1<i) (hi : i≤N) : edge [a,b,c] f i<c := by
    rw [low i lo hi]
    unfold N at hi
    have := hq.bound (i-L-2) (by omega)
    have := hq.bound (i-L-2+1) (by omega)
    unfold wt gap; omega
  have sz : [a,b,c].sum=N := by simp [N,L,Nat.add_assoc]
  have ok : Graceful [a,b,c] f := by
    unfold Graceful; rw [sz]
    refine ⟨?_,?_,?_⟩
    · intro i hi
      by_cases t : i≤L
      · have := outer i t; omega
      have := inner i (by omega) hi; omega
    · intro i j hi hj e
      by_cases s : i≤L <;> by_cases t : j≤L
      · rw [left i s,left j t] at e
        have := bands i s; have := bands j t
        have eqp : p i=p j := by unfold u at e; split at e <;> omega
        have y := separate h le _ _ (bound i s) (bound j t) eqp
        unfold pos at y; (repeat' split at y) <;> omega
      · have := outer i s; have := inner j (by omega) hj; omega
      · have := outer j t; have := inner i (by omega) hi; omega
      rw [right i (by omega),right j (by omega)] at e
      unfold N at hi hj
      have := hq.inj (i-L-1) (j-L-1) (by omega) (by omega) (by omega)
      omega
    · intro i j pi pj hi hj e
      by_cases s : i≤L <;> by_cases t : j≤L
      · have := high i pi s; have := high j pj t
        have y := h.diff (step a i) (step a j) (by unfold step; split <;> omega)
          (by unfold step; split <;> omega) (by omega)
        unfold step at y; (repeat' split at y) <;> omega
      · have := big i pi s
        by_cases v : j=L+1
        · rw [v,firstEdge] at e; omega
        have := small j (by omega) hj; omega
      · have := big j pj t
        by_cases v : i=L+1
        · rw [v,firstEdge] at e; omega
        have := small i (by omega) hi; omega
      by_cases v : i=L+1
      · by_cases w : j=L+1
        · omega
        rw [v,firstEdge] at e
        have := small j (by omega) hj; omega
      by_cases w : j=L+1
      · rw [w,firstEdge] at e
        have := small i (by omega) hi; omega
      rw [low i (by omega) hi,low j (by omega) hj] at e
      unfold N at hi hj
      have := hq.diff _ _ (by omega) (by omega) e
      omega
  have extreme : p d=0 ∨ p d=N := by unfold p expand; split <;> omega
  have : f d=0 ∨ f d=N := by rw [left d hd]; unfold u; split <;> omega
  rcases this with e|e
  · exact ⟨_,ok,e⟩
  exact ⟨_,complement ok,by simp [sz,e]⟩

private theorem across {a b c d : Nat} (hd : d≤a+b) (size : 5≤a+b)
    (room : cap (a+b) a<c) : ∃ f, Graceful [a,b,c] f ∧ f d=0 := by
  have hp : pos a d≤a+b := by unfold pos; split <;> omega
  obtain ⟨g,h,z⟩ := position (a+b) _ hp (by omega)
  exact tripodFit (by omega) (by omega) hd h z (by omega)

private theorem cycleLeg {a b c d : Nat} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (h : ∃ f, Graceful [c,a,b] f ∧ f (shift c (a+b) d)=0) :
    ∃ f, Graceful [a,b,c] f ∧ f d=0 := by
  apply moveTo (xs:=[a,b]) (ys:=[]) (a:=c) (by simp [ha,hb]) (by simp) hc
  simpa using h

/-- The shortest leg can be arbitrary. For three distinct lengths the
longer gap between successive lengths may occur on the short side. -/
theorem tripod (a b c : Nat) (hc : 0<c) (cb : c≤b) (ba : b<a)
    (size : 5≤b+c) (room : a+c<2*b ∨ a+c=2*b ∧ c%2=1) :
    ZeroRotatable [a,b,c] := by
  intro d hd
  simp only [List.sum_cons,List.sum_nil] at hd
  apply cycleLeg (by omega) (by omega) hc
  by_cases t : d≤a
  · apply across _ (by omega) (by unfold cap; omega)
    unfold shift; (repeat' split) <;> omega
  apply cycleLeg hc (by omega) (by omega)
  apply across _ size (by unfold cap; omega)
  unfold shift; (repeat' split) <;> omega

private theorem singleHit {a k n d : Nat} (h : Hit a k n d) :
    ∃ f, Graceful (a :: List.replicate k n) f ∧ f d=0 := by
  have q : (a :: List.replicate k n).sum = a+k*n := by simp [List.sum_replicate_nat]
  obtain ⟨f,g,z⟩ := h
  have wtEq (i) (pi : 0<i) (hi : i≤a+k*n) :
      edge (a :: List.replicate k n) f i = weight a n f i := by
    unfold edge weight parent
    rw [begins]
    by_cases t : i≤a
    · by_cases s : i=1
      · subst i; simp [t]
      simp [t,s]
    · simp only [t,↓reduceIte,periodic k n (i-a) (by omega) (by omega)]
  refine ⟨f,?_,z⟩
  unfold Graceful; rw [q]
  refine ⟨g.bound,g.inj,?_⟩
  intro i j pi pj hi hj eq
  rw [wtEq i pi hi,wtEq j pj hj] at eq
  exact g.diff i j pi pj hi hj eq


/-- On the first odd length past doubling, all positive depths on
the outlier work for every multiplicity. -/
theorem beyondLong (k n d : Nat) (hn : 4≤n) (pd : 0<d) (hd : d≤2*n+1) :
    Hit (2*n+1) k n d := by
  by_cases e : d=1
  · subst d
    obtain ⟨g,h,u,_,z⟩ := reverseBlock (n:=2*n+1) (m:=2) (by omega)
      (start _ _ (by omega) (by omega))
    exact offset (by omega) hd h z (by omega)
  obtain ⟨g,h,z⟩ := position _ _ hd (by omega)
  apply offset (by omega) hd h z
  by_cases t : g 0=0
  · have := adjacent h (by omega) hd (by omega : 0≤2*n+1) z t
    omega
  omega

/-- Place zero on the long leg using its own path, and at the hub or
on either short leg by spanning the two short legs instead. -/
theorem beyondDouble (n : Nat) (hn : 4≤n) :
    ZeroRotatable [2*n+1,n,n] := by
  intro d hd
  simp only [List.sum_cons,List.sum_nil] at hd
  by_cases t : 0<d ∧ d≤2*n+1
  · exact singleHit (beyondLong 2 n d hn t.1 t.2)
  apply cycleLeg (by omega) (by omega) (by omega)
  apply cycleLeg (by omega) (by omega) (by omega)
  apply across _ (by omega) (by unfold cap; omega)
  unfold shift; (repeat' split) <;> omega


/-- An alpha path with zero initial deficit has no choices. The next
unused edge sum must meet the current endpoint. -/
theorem forcedWale {m : Nat} {f : Seq} (h : Alpha m f) (z : f 0=0)
    (i : Nat) (hi : i≤m) : f i=i/2 := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    cases i with
    | zero => exact z
    | succ i =>
      obtain ⟨j,hj,e⟩ := Mixed.onto (q:=m-1) (f:=sum f)
        (fun x hx => by have := h.small x (by omega); omega)
        (fun x y hx hy eq => h.diff x y (by omega) (by omega) eq) i (by omega)
      unfold sum at e
      have unused (x : Nat) (hx : i<x) (ux : x≤m) : i<2*f x+x%2 := by
        by_cases t : 2*f x+x%2≤i
        · have u := ih (2*f x+x%2) (by omega) (by omega)
          have := h.inj x (2*f x+x%2) ux (by omega) (by omega) (by omega)
          omega
        omega
      by_cases lt : j<i
      · have := ih j (by omega) (by omega)
        have := ih (j+1) (by omega) (by omega)
        omega
      by_cases gt : i<j
      · have := unused j gt (by omega)
        have := unused (j+1) (by omega) (by omega)
        omega
      rw [show j=i by omega] at e
      have := ih i (by omega) (by omega)
      omega

/-- At the opposite endpoint, maximal deficit also forces the Walecki path. -/
theorem endSlack {m : Nat} {f : Seq} (h : Alpha m f) (p : 0<f 0) : f m<m/2 := by
  have b := h.bound m (by omega)
  unfold cap at b
  by_cases t : f m<m/2
  · exact t
  have w := forcedWale h.mir.revPath (by simp only [rev,mirror,cap,Nat.sub_zero]; omega) m (by omega)
  simp only [rev,mirror,Nat.sub_self,cap] at w
  have := h.bound 0 (by omega)
  unfold cap at this
  omega

/-- Every nonleaf on a repeated arm can receive zero beyond doubling.
The cut at the hub has only one unit of slack to spare. -/
theorem beyondInner (n k j : Nat) (hn : 9≤n) (pj : 0<j) (hj : j<n) :
    Hit (2*n+1) (1+k) n (2*n+1+(n-j)) := by
  have seed : ∃ f, Alpha (n-1) f ∧ f j=0 ∧ 0<f 0 := by
    by_cases one : j=1
    · subst j
      obtain ⟨f,h,u,_,z⟩ := reverseBlock (n:=n-1) (m:=2) (by omega)
        (start _ _ (by omega) (by omega))
      exact ⟨f,h,z,by omega⟩
    obtain ⟨f,h,z⟩ := position (n-1) j (by omega) (by omega)
    refine ⟨f,h,z,?_⟩
    by_cases e : f 0=0
    · have := adjacent h (by omega) (by omega : j≤n-1) (by omega : 0≤n-1) z e
      omega
    omega
  obtain ⟨f,h,z,p⟩ := seed
  have t := endSlack h p
  obtain ⟨g,hg,e⟩ := start (2*n+1) ((n-1)/2-f (n-1)) (by omega) (by omega)
  have y := join h hg (by omega)
  rw [show n-1+1+(2*n+1)=2*n+1+n by omega,show n-1+1=n by omega] at y
  apply fromPathFit (by omega) (by omega) y.revPath
  · have eq : 2*n+1+n-pos (2*n+1) (2*n+1+(n-j))=j := by
      unfold pos; split <;> omega
    simp only [rev,eq,splice,hj,↓reduceIte,z]
  · simp only [cap,rev,Nat.add_sub_cancel_left,splice,Nat.lt_irrefl,↓reduceIte,
      Nat.sub_self,e]
    omega

end Patterson
