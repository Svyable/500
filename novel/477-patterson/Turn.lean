import Return
namespace Patterson
open Rofa Mixed
set_option maxHeartbeats 8000000

private theorem endsOne (m : Nat) (hm : 5≤m) :
    ∃ g, Alpha m g ∧ g 0=1 ∧ g m=m/2-1 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : m≤8
    · have : m=5 ∨ m=6 ∨ m=7 ∨ m=8 := by omega
      rcases this with rfl|rfl|rfl|rfl
      · exact ⟨_,cert (f:=fun i => [1,0,0,2,2,1][i]!) (by decide +kernel),rfl,rfl⟩
      · exact ⟨_,cert (f:=fun i => [1,0,0,2,3,1,2][i]!) (by decide +kernel),rfl,rfl⟩
      · exact ⟨_,cert (f:=fun i => [1,1,0,0,3,3,2,2][i]!) (by decide +kernel),rfl,rfl⟩
      · exact ⟨_,cert (f:=fun i => [1,0,0,2,2,1,4,3,3][i]!) (by decide +kernel),rfl,rfl⟩
    obtain ⟨g,hg,e,z⟩ := ih (m-4) (by omega) (by omega)
    have a := join (simple 3).revPath hg (by rw [e]; decide)
    rw [show 3+1+(m-4)=m by omega] at a
    refine ⟨_,a,rfl,?_⟩
    change splice 4 (rev 3 wale) g m = _
    unfold splice
    rw [ite_eq_right (by omega),z]
    omega

-- Adapt the omitted odd-strand entry of Svyable/500#266.
-- The middle segment now permits a nonzero initial deficit.
private def turn (n x L : Nat) (g : Seq) : Seq := fun i =>
  if i<n then
    if i%2=1 ∧ x≤(n-1-i)/2 then (n-1-i)/2+1 else (n-1-i)/2
  else if i=L then x else g (i-n)+(n+1+i%2)/2

private theorem turnAlpha {n x L m : Nat} {g : Seq}
    (hn : 9≤n) (hx : x=n/4+1) (hl : L=n+m+1) (hp : m%2=n%2) (hm : 1≤m)
    (hg : Alpha m g) (first : g 0+(n+1+n%2)/2=2*x-1+n%2)
    (last : g m+(n+1)/2+x=n) :
    Alpha L (turn n x L g) := by
  have sums (i : Nat) (hi : i<L) :
      sum (turn n x L g) i =
        if i<n-1 then (if i+2*x+n%2<n then n-1-i else n-2-i)
        else if i=n-1 then 2*x-1+n%2
        else if i=L-1 then n else n+1+sum g (i-n) := by
    by_cases a : i<n-1
    · simp only [sum,turn,a,show i<n by omega,show i+1<n by omega,↓reduceIte]
      (repeat' split) <;> omega
    by_cases b : i=n-1
    · subst i
      simp only [sum,turn,show n-1+1=n by omega,show n-1<n by omega,
        Nat.lt_irrefl,Nat.sub_self,show n≠L by omega,↓reduceIte]
      (repeat' split) <;> omega
    by_cases c : i=L-1
    · have u : i-n=m := by omega
      rw [ite_eq_right a,ite_eq_right b,ite_eq_left c]
      simp only [sum,turn,show ¬i<n by omega,show i+1=L by omega,
        show ¬L<n by omega,show i≠L by omega,u,↓reduceIte]
      omega
    simp only [sum,turn,a,b,c,show ¬i<n by omega,show ¬i+1<n by omega,
      show i≠L by omega,show i+1≠L by omega,show i+1-n=i-n+1 by omega,↓reduceIte]
    omega
  have bound (i : Nat) (hi : i≤L) (e : i≠L) : g (i-n) ≤ (m-(i-n)%2)/2 :=
    hg.bound _ (by omega)
  constructor
  · intro i hi
    unfold turn cap
    by_cases e : i=L
    · (repeat' split) <;> omega
    have := bound i hi e
    have pn : n%2=0 ∨ n%2=1 := by omega
    have pi : i%2=0 ∨ i%2=1 := by omega
    rcases pn with pn|pn <;> rcases pi with pi|pi <;> (repeat' split) <;> omega
  · intro i j hi hj parity eq
    unfold turn at eq
    (repeat' split at eq) <;> try omega
    have := hg.inj (i-n) (j-n) (by omega) (by omega) (by omega) (by omega)
    omega
  · intro i hi
    rw [sums i hi]
    (repeat' split) <;> try omega
    have := hg.small (i-n) (by omega)
    omega
  · intro i j hi hj eq
    rw [sums i hi,sums j hj] at eq
    (repeat' split at eq) <;> try omega
    have := hg.diff (i-n) (j-n) (by omega) (by omega) (by omega)
    omega

private theorem turnHit (a n k : Nat) (hn : 9≤n) (ha : a=4*((n-1)/2)) :
    Hit a (1+k) n (a+1) := by
  let m := 2*(n/4)+n%2
  let x := n/4+1
  let L := n+m+1
  have hm : m=2*(n/4)+n%2 := rfl
  have hx : x=n/4+1 := rfl
  have hl : L=n+m+1 := rfl
  obtain ⟨g,hg,b,e⟩ : ∃ g, Alpha m g ∧ g 0+(n+1+n%2)/2=2*x-1+n%2 ∧
      g m+(n+1)/2+x=n := by
    by_cases r : n%4<2
    · obtain ⟨g,hg,b,e⟩ := endsOne m (by omega)
      exact ⟨g,hg,by omega,by omega⟩
    exact ⟨wale,simple m,by unfold wale; omega,by unfold wale; omega⟩
  have h := turnAlpha hn hx hl (by omega) (by omega) hg b e
  obtain ⟨f,hf,z⟩ := start (a+n-L-1) (L/2-x) (by omega) (by omega)
  have last : turn n x L g L=x := by simp [turn,show ¬L<n by omega]
  have y := join h hf (by rw [last,z]; omega)
  rw [show L+1+(a+n-L-1)=a+n by omega] at y
  apply fromPathFit (by omega) (by omega) y.revPath
  · have eq : a+n-pos a (a+1)=n-1 := by unfold pos; split <;> omega
    simp only [rev,eq,splice,show n-1<L+1 by omega,↓reduceIte,turn,
      show n-1<n by omega,Nat.sub_self,Nat.zero_div]
    split <;> omega
  · simp only [cap,rev,Nat.add_sub_cancel_left,splice,show n<L+1 by omega,
      ↓reduceIte,turn,Nat.lt_irrefl,show n≠L by omega,Nat.sub_self]
    omega

private theorem eightHit (k : Nat) : Hit 12 (1+k) 8 13 := by
  have h := cert (n:=20)
    (f:=fun i => [2,2,6,4,1,1,0,0,3,3,4,5,7,6,5,9,10,8,9,7,8][i]!) (by decide +kernel)
  exact fromPathFit (by decide) (by decide) h.revPath (by decide) (by decide)

/-- Patterson's conjecture for every positive unequal outlier below twice
the repeated length, with arbitrary repeated multiplicity at least two. -/
theorem allBelowDouble (a k n : Nat) (ha : 0<a) (hk : 2≤k) (ne : a≠n)
    (lt : a<2*n) : ZeroRotatable (a :: List.replicate k n) := by
  by_cases small : n≤7
  · exact belowDoubleReturn a k n ha hk ne lt (.inr small)
  by_cases ex : a=4*((n-1)/2)
  · apply toList
    intro x hx
    by_cases s : x≤a
    · exact unequal _ _ _ _ lt s (by omega)
    obtain ⟨i,d,hi,hd,rfl⟩ := decode (by omega) (by omega) hx
    apply move hi hd
    rw [show k=1+(k-1) by omega]
    by_cases zero : d=0
    · rw [zero,Nat.add_zero]
      by_cases eight : n=8
      · subst n
        subst a
        exact eightHit _
      exact turnHit a n _ (by omega) ex
    rw [show a+1+d=a+(n-(n-1-d)) by omega]
    exact repeated (by omega) (by omega) lt (by omega) (by omega)
  exact belowDouble a k n ha hk ne lt ex
end Patterson
