module

public import Spider.Doubled

@[expose] public section

namespace Patterson
open Mixed Rofa
set_option maxHeartbeats 3000000

def reserved (a t p k n : Nat) :=
  a :: (List.replicate t n ++ (List.replicate p (2*n) ++ List.replicate k n))

theorem reserveSize (a t p k n : Nat) :
    (reserved a t p k n).sum=a+t*n+(2*p+k)*n := by
  simp only [reserved,List.sum_cons,List.sum_append,List.sum_replicate_nat,Nat.add_mul]
  rw [← Nat.mul_assoc,Nat.mul_comm p]; omega

/-- Reserve any number of initial legs before pairing the rest. -/
theorem reserve {a t p k n c : Nat} {f : Lab} (hn : 0<n) (fit : p≤capacity (2*p+k))
    (o : Outer a t (2*p+k) n c f) :
    ∃ l, Graceful (reserved a t p k n) l ∧ ∀ d, d≤a+t*n → l d=f d := by
  obtain ⟨g,s,old⟩ := insertWithBlocks hn o
  let A := a+t*n
  let K := 2*p+k
  let F := pack A n f (blocks K n c (f 0) g)
  let L := fun x => F (index false A p n x)
  have ok : p≤capacity K := fit
  have total : a+(t+K)*n=A+K*n := by simp [A,Nat.add_mul,Nat.add_assoc]
  have align (i) (pi : 0<i) (hi : i≤A+K*n) :
      edge (reserved a t p k n) L i=weight a n F (index true A p n i) := by
    by_cases h : i≤A
    · have b : (begins (reserved a t p k n) i=true) ↔
          (if i≤a then i=1 else (i-a-1)%n=0) := by
        simp only [reserved,begins]
        split
        · simp
        · exact starts (by omega) (by unfold A at h; omega)
      have e : (if begins (reserved a t p k n) i then 0 else i-1)=parent a n i := by
        simp only [b]; unfold parent; repeat' split
        all_goals omega
      have hp : parent a n i≤A := by
        unfold parent; repeat' split
        all_goals omega
      simp only [edge,e,L,index,h,hp,↓reduceIte,weight]
    have b : begins (reserved a t p k n) i=begins (Legs A p k n) i := by
      unfold A at h
      simp only [reserved,Legs,begins,A,show ¬i≤a by omega,h,↓reduceIte]
      rw [past (by omega),show i-a-t*n=i-(a+t*n) by omega]
    have e : parent a n (index true A p n i)=parent A n (index true A p n i) := by
      obtain ⟨u,d,_,hd,rfl⟩ := decode hn (by omega) hi
      rw [indexEq hd,branch (smallCoord p u true hd)]
      have E : A+1+denseSlot p u*n+coord true p n u d =
          a+1+(t+denseSlot p u)*n+coord true p n u d := by unfold A; rw [Nat.add_mul]; omega
      rw [E,branch (smallCoord p u true hd)]
      unfold A; rw [Nat.add_mul]; split <;> omega
    have w := carry (a:=A) hn fit rfl s i pi hi
    unfold edge weight at w ⊢
    rw [b,e]; exact w
  refine ⟨L,?_,fun d hd => by simp [L,F,index,pack,A,hd]⟩
  unfold Graceful; rw [reserveSize]
  change Grace a (t+K) n F at old
  have b := old.bound
  have u := old.inj
  have w := old.diff
  rw [total] at b u w
  refine ⟨fun i hi => b _ (indexRange false hn ok hi).1,?_,?_⟩
  · intro x y hx hy e
    exact indexInj hn hx hy (u _ _ (indexRange false hn ok hx).1
      (indexRange false hn ok hy).1 e)
  · intro x y px py hx hy e
    have X := indexRange true hn ok hx
    have Y := indexRange true hn ok hy
    rw [align x px hx,align y py hy] at e
    exact indexInj hn hx hy (w _ _ (X.2 px) (Y.2 py) X.1 Y.1 e)

theorem pairPath {a p k n x : Nat} {g : Seq} (hn : 0<n) (fit : p≤capacity (2*p+k))
    (hx : x≤a+n) (h : Alpha (a+n) g) (z : g (pos a x)=0)
    (cut : cap (a+n) a < g a+n) :
    ∃ f, Graceful (a::Legs n p k n) f ∧ f x=0 := by
  obtain ⟨c,f,o,t⟩ := pathSeed (k:=2*p+k) hn hx h z cut
  obtain ⟨l,b,v⟩ := reserve hn fit o
  have e := v x (by simpa using hx)
  rcases t with t|t
  · exact ⟨l,b,e.trans t⟩
  refine ⟨_,complement b,?_⟩
  change (reserved a 1 p k n).sum-l x=0
  rw [reserveSize,e,t,Nat.add_mul 1]; omega
