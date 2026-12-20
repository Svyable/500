import Pairing
namespace Patterson
open Rofa Mixed
set_option maxHeartbeats 4000000

-- Forward block 3, reverse block 1, forward block 2 (one-based).
private def tripleSlot (pay : Bool) (u : Nat) :=
  if u=0 then 2 else if u=1 then if pay then 1 else 0
  else if u=2 then if pay then 0 else 1 else u

private theorem slotBound (pay : Bool) {u k : Nat} (h : u<3+k) :
    tripleSlot pay u < 3+k := by
  unfold tripleSlot
  repeat' split
  all_goals omega

private theorem slotInjective (pay : Bool) {u v : Nat}
    (e : tripleSlot pay u=tripleSlot pay v) : u=v := by
  cases pay <;> simp only [tripleSlot, Bool.false_eq_true, ↓reduceIte] at e
  all_goals (repeat' split at e) <;> omega

/-- Both joins of a tripled leg charge distinct deleted hub weights.
The tip-to-tip join charges block 2 and the first-to-first join charges
block 1; neither charge is tied to the joined block's own deleted edge. -/
theorem tripleSeam {k n c r : Nat} {g : Seq}
    (hn : 0<n) (s : c+1+g 0=r+n) :
    gap (blocks (3+k) n c r g 2 n) (blocks (3+k) n c r g 0 n) =
      wt (blocks (3+k) n c r g 1) 0 ∧
    gap (blocks (3+k) n c r g 0 1) (blocks (3+k) n c r g 1 1) =
      wt (blocks (3+k) n c r g 0) 0 := by
  rw [first s, first s]
  simp only [blocks,show n≠0 by omega,Nat.one_ne_zero,↓reduceIte,idx,
    Nat.sub_self,Nat.zero_mod, Nat.zero_mul,Nat.one_mul]
  constructor
  · unfold gap
    have an : (3+k-1-2)*n=k*n := by rw [show 3+k-1-2=k by omega]
    have bn : (3+k-1-0)*n=k*n+2*n := by
      rw [show 3+k-1-0=k+2 by omega,Nat.add_mul]
    split <;> omega
  · unfold gap; omega

private def triLabel (k n : Nat) (g : Seq) (x : Nat) : Nat :=
  if x=0 then 0 else
    let u := (x-1)/n
    let d := (x-1)%n
    blocks (3+k) n 0 0 g (tripleSlot false u) ((if u=1 then n-1-d else d)+1)

private theorem triAt {k n u d : Nat} {g : Seq} (hd : d<n) :
    triLabel k n g (1+u*n+d) =
      blocks (3+k) n 0 0 g (tripleSlot false u) ((if u=1 then n-1-d else d)+1) := by
  have hn : 0<n := by omega
  have e : 1+u*n+d-1=d+n*u := by rw [Nat.mul_comm n u]; omega
  simp only [triLabel,show 1+u*n+d≠0 by omega,↓reduceIte,e]
  rw [Nat.add_mul_div_left _ _ hn,Nat.div_eq_of_lt hd,Nat.zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hd]

private theorem triBegins {n k u d : Nat} (hu : u<3+k) (hd : d<n) :
    begins (3*n :: List.replicate k n) (1+u*n+d)=true ↔ d=0 ∧ (u=0 ∨ 3≤u) := by
  by_cases h : u<3
  · have ub := apart (n:=n) h
    simp only [begins,show 1+u*n+d≤3*n by omega,↓reduceIte,beq_iff_eq]
    by_cases z : u=0
    · simp [z]
    have lb := Nat.mul_le_mul_right n (show 1≤u by omega)
    simp only [show 1+u*n+d≠1 by omega, false_iff]
    omega
  · have lb := Nat.mul_le_mul_right n (show 3≤u by omega)
    have ub := apart (n:=n) hu
    simp only [begins,show ¬1+u*n+d≤3*n by omega,↓reduceIte]
    rw [← List.append_nil (List.replicate k n),starts (by omega) (by rw [Nat.add_mul] at ub; omega)]
    have e : 1+u*n+d-3*n-1=d+n*(u-3) := by rw [Nat.mul_comm n,Nat.sub_mul]; omega
    rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hd]
    simp [show 3≤u by omega]

private def triDepth (n u d : Nat) := if u=1 ∧ d≠0 then n-d else d

private theorem triEdge {n k u d : Nat} {g : Seq} (s : 1+g 0=n)
    (hu : u<3+k) (hd : d<n) :
    edge (3*n :: List.replicate k n) (triLabel k n g) (1+u*n+d) =
      wt (blocks (3+k) n 0 0 g (tripleSlot (d==0) u)) (triDepth n u d) := by
  have hn : 0<n := by omega
  have link := triBegins hu hd
  have seams := tripleSeam (k:=k) (c:=0) (r:=0) (g:=g) hn (by simpa using s)
  have prev (j : Nat) (hj : j+1<n) :
      triLabel k n g (1+u*n+(j+1)-1) =
        blocks (3+k) n 0 0 g (tripleSlot false u) ((if u=1 then n-1-j else j)+1) := by
    rw [show 1+u*n+(j+1)-1=1+u*n+j by omega,triAt (by omega : j<n)]
  cases d with
  | zero =>
    by_cases l : u=1
    · subst u
      have no : begins (3*n :: List.replicate k n) (1+1*n+0) ≠ true :=
        fun h => by have t := link.mp h; omega
      rw [edge,if_neg no,show 1+1*n+0-1=1+0*n+(n-1) by omega,triAt (by omega : n-1<n),triAt hn]
      simpa only [tripleSlot,triDepth,↓reduceIte,Nat.sub_zero,
        show n-1+1=n by omega,dist,gap] using seams.1
    by_cases l₂ : u=2
    · subst u
      have no : begins (3*n :: List.replicate k n) (1+2*n+0) ≠ true :=
        fun h => by have t := link.mp h; omega
      rw [edge,if_neg no,show 1+2*n+0-1=1+1*n+(n-1) by omega,triAt (by omega : n-1<n),triAt hn]
      simpa only [tripleSlot,triDepth,↓reduceIte,show n-1-(n-1)+1=1 by omega,dist,gap]
        using seams.2
    have h : u=0 ∨ 3≤u := by omega
    rw [edge,if_pos (link.mpr ⟨rfl,h⟩),triAt hn]
    simp [triLabel,tripleSlot,l,l₂,triDepth,wt,blocks,dist,gap,idx]
  | succ d =>
    have no : begins (3*n :: List.replicate k n) (1+u*n+(d+1)) ≠ true :=
      fun e => Nat.succ_ne_zero d (link.mp e).1
    rw [edge,if_neg no,prev d hd,triAt hd]
    by_cases l : u=1
    · subst u
      simp only [tripleSlot,triDepth,show (d+1==0)=false by simp,Nat.succ_ne_zero,not_false_eq_true,true_and,↓reduceIte]
      unfold wt dist gap
      rw [show n-1-d+1=n-(d+1)+1 by omega,show n-1-(d+1)+1=n-(d+1) by omega]
      omega
    simp [tripleSlot,triDepth,l,Nat.succ_ne_zero,wt,dist,gap]

/-- Any number of short legs: the hub can be labeled zero when the only
outlying leg has length three times the common positive length. -/
theorem tripledHub (n k : Nat) (hn : 0<n) :
    ∃ f, Graceful (3*n :: List.replicate k n) f ∧ f 0=0 := by
  obtain ⟨g,hg,start⟩ := prescribe (n-1) (n-1) (by omega)
  have s : 1+g 0=n := by omega
  have fan := blockFan (k:=3+k) (c:=0) (r:=0) hn hg (by simpa using s)
  let f := triLabel k n g
  have sz : (3*n :: List.replicate k n).sum=(3+k)*n := by
    simp [List.sum_replicate_nat,Nat.add_mul]
  have bounds (u d : Nat) (hu : u<3+k) (hd : d<n) :
      0<f (1+u*n+d) ∧ f (1+u*n+d)≤(3+k)*n := by
    dsimp only [f]
    rw [triAt hd]
    simpa using (blockBound (c:=0) (r:=0) hg (slotBound false hu)
      (show (if u=1 then n-1-d else d)<n by split <;> omega))
  have decode' (x : Nat) (hx : x≤(3+k)*n) (px : 0<x) :
      ∃ u d, u<3+k ∧ d<n ∧ x=1+u*n+d := by
    simpa using (decode (a:=0) (k:=3+k) (x:=x) hn px (by simpa using hx))
  have hub : f 0=0 := by simp [f,triLabel]
  refine ⟨f,?_,hub⟩
  unfold Graceful; rw [sz]
  refine ⟨?_,?_,?_⟩
  · intro x hx
    by_cases z : x=0
    · subst x; simp [hub]
    obtain ⟨u,d,hu,hd,rfl⟩ := decode' x hx (by omega)
    exact (bounds u d hu hd).2
  · intro x y hx hy e
    by_cases p : x=0
    · by_cases q : y=0
      · omega
      obtain ⟨v,j,hv,hj,rfl⟩ := decode' y hy (by omega)
      have := (bounds v j hv hj).1
      rw [p,hub] at e; omega
    obtain ⟨u,d,hu,hd,rfl⟩ := decode' x hx (by omega)
    by_cases q : y=0
    · have := (bounds u d hu hd).1
      rw [q,hub] at e; omega
    obtain ⟨v,j,hv,hj,rfl⟩ := decode' y hy (by omega)
    dsimp only [f] at e
    rw [triAt hd,triAt hj] at e
    have h := fan.labels _ _ _ _ (slotBound false hu) (slotBound false hv)
      (by split <;> omega) (by split <;> omega) e
    have := slotInjective false h.1
    subst v
    have hh := h.2
    split at hh <;> omega
  · intro x y px py hx hy e
    obtain ⟨u,d,hu,hd,rfl⟩ := decode' x hx px
    obtain ⟨v,j,hv,hj,rfl⟩ := decode' y hy py
    dsimp only [f] at e
    rw [triEdge s hu hd,triEdge s hv hj] at e
    have h := fan.diffs _ _ _ _ (slotBound _ hu) (slotBound _ hv)
      (by unfold triDepth; split <;> omega) (by unfold triDepth; split <;> omega) e
    have align : (d==0) = (j==0) := by
      have hh := h.2
      have same : d=0 ↔ j=0 := by
        unfold triDepth at hh
        (repeat' split at hh) <;> omega
      by_cases dz : d=0
      · simp [dz,same.mp dz]
      · have jz : j≠0 := fun z => dz (same.mpr z)
        simp [dz,jz]
    have h₁ := h.1
    rw [align] at h₁
    have := slotInjective _ h₁
    subst v
    have hh := h.2
    unfold triDepth at hh
    (repeat' split at hh) <;> omega

#print axioms tripleSeam
#print axioms tripledHub
end Patterson
