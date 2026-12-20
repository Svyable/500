module
public import Spider.AllDoubled
@[expose] public section

namespace Patterson
open Mixed
set_option maxHeartbeats 3000000

/-- One-based block numbers. Each of p pairs uses j and 2j once. -/
def HasPairs (p K : Nat) : Prop :=
  ∃ f : Nat → Nat, (∀ i, i<p → 0<f i ∧ 2*f i≤K) ∧
    (∀ i j, i<p → j<p → f i=f j → i=j) ∧
    (∀ i j, i<p → j<p → f i≠2*f j)

/-- Charge each admissible edge to a vertex of a common cover.
Edges entirely in the first quarter use the recursive cover. Every
other edge meets the interval (K/4,K/2] in one endpoint. -/
private theorem cover (K : Nat) : ∃ c : Nat → Nat,
    (∀ i, 0<i → 2*i≤K → c i<capacity K) ∧
    ∀ i j, 0<i → 2*i≤K → 0<j → 2*j≤K → c i=c j → i=j ∨ i=2*j ∨ j=2*i := by
  induction K using Nat.strongRecOn with
  | ind K ih =>
    by_cases z : K=0
    · exact ⟨id, by intros; omega, by intros; omega⟩
    obtain ⟨c,b,h⟩ := ih (K/4) (by omega)
    let a := capacity (K/4)
    let r := fun i => if 2*i≤K/4 then c i else
      a + (if i≤K/4 then 2*i else i) - K/4 - 1
    refine ⟨r,?_,?_⟩
    · intro i pi hi
      rw [capRec K]
      dsimp only [r,a]
      split
      · have := b i pi (by omega); omega
      split <;> omega
    · intro i j pi hi pj hj eq
      by_cases l : 2*i≤K/4
      · have := b i pi l
        by_cases t : 2*j≤K/4
        · exact h i j pi l pj t (by simpa [r,l,t] using eq)
        simp only [r,a,l,t,↓reduceIte] at eq
        split at eq <;> omega
      by_cases t : 2*j≤K/4
      · have := b j pj t
        simp only [r,a,l,t,↓reduceIte] at eq
        split at eq <;> omega
      simp only [r,a,l,t,↓reduceIte] at eq
      repeat' split at eq
      all_goals omega

/-- Exact maximum for the doubling construction, independent of graceful
labelings obtainable by other operations. -/
theorem hasPairs_iff (p K : Nat) : HasPairs p K ↔ p≤capacity K := by
  constructor
  · rintro ⟨f,b,inj,dis⟩
    obtain ⟨c,bound,hit⟩ := cover K
    apply Nat.le_of_not_gt
    intro bad
    have small (i) (hi : i≤capacity K) : c (f i)<capacity K :=
      bound _ (b i (by omega)).1 (b i (by omega)).2
    have u (i j) (hi : i≤capacity K) (hj : j≤capacity K) (e : c (f i)=c (f j)) : i=j := by
      obtain ⟨pi,bi⟩ := b i (by omega)
      obtain ⟨pj,bj⟩ := b j (by omega)
      rcases hit _ _ pi bi pj bj e with q|q|q
      · exact inj i j (by omega) (by omega) q
      · exact False.elim (dis i j (by omega) (by omega) q)
      · exact False.elim (dis j i (by omega) (by omega) q)
    obtain ⟨i,hi,e⟩ := Mixed.onto (q:=capacity K) (f:=fun i => c (f i))
      (fun i hi => Nat.le_of_lt (small i hi)) u (capacity K) (Nat.le_refl _)
    exact (Nat.ne_of_lt (small i hi)) e
  intro fit
  have := capBound K
  have pair (i : Nat) (hi : i<p) : denseSlot p (2*i)=2*denseSlot p (2*i+1)+1 := by
    exact densePair (u:=2*i+1) (by omega) (by omega)
  refine ⟨fun i => denseSlot p (2*i+1)+1,?_,?_,?_⟩
  · intro i hi
    have := denseLt fit (show 2*i<K by omega)
    rw [pair i hi] at this
    change 0 < denseSlot p (2*i+1)+1 ∧ 2*(denseSlot p (2*i+1)+1) ≤ K
    omega
  · intro i j _ _ e
    have := denseInj (Nat.add_right_cancel e)
    omega
  · intro i j _ hj e
    change denseSlot p (2*i+1)+1 = 2*(denseSlot p (2*j+1)+1) at e
    have := denseInj (show denseSlot p (2*i+1)=denseSlot p (2*j) by rw [pair j hj]; omega)
    omega

theorem capacityUpper (d K : Nat) (h : K<4^d) : 3*capacity K≤K+d := by
  induction d generalizing K with
  | zero =>
    simp only [Nat.pow_zero] at h
    rw [show K=0 by omega]
    decide +kernel
  | succ d ih =>
    rw [Nat.pow_succ] at h
    have := ih (K/4) (by omega)
    rw [capRec K]
    omega

/-- In a fan of fewer than 4^d available blocks, no disjoint doubling
scheme can have d more doubled legs than short legs. -/
theorem surplusBound (d p k : Nat) (hk : 0<k) (h : 2*p+(k-1)<4^d)
    (pairs : HasPairs p (2*p+(k-1))) : p+1≤k+d := by
  have := (hasPairs_iff _ _).mp pairs
  have := capacityUpper _ _ h
  omega

/-- Short leg counts 1, 3, 13, 55, ... . The long count exceeds it by t. -/
def shorts : Nat → Nat
  | 0 => 1
  | t+1 => 4*shorts t+2*t-1

theorem surplusFit (t : Nat) :
    0<shorts t ∧ 2*(shorts t+t)+(shorts t-1)<4^(t+1) ∧
    capacity (2*(shorts t+t)+(shorts t-1))=shorts t+t := by
  induction t with
  | zero => decide +kernel
  | succ t ih =>
    rw [shorts, Nat.pow_succ _ (t+1)]
    let K := 2*(shorts t+t)+(shorts t-1)
    have step : capacity (4*K+2)=K+1+capacity K := by
      rw [capRec (4*K+2),show (4*K+2)/4=K by omega]
      omega
    unfold K at step
    rw [show 2*(4*shorts t+2*t-1+(t+1))+(4*shorts t+2*t-1-1) =
        4*(2*(shorts t+t)+(shorts t-1))+2 by omega,step]
    omega

/-- Arbitrarily large excess of doubled legs, attaining the digit bound. -/
theorem allDoubledSurplus (n t : Nat) (hn : 0<n) :
    ZeroRotatable (List.replicate (shorts t+t) (2*n) ++ List.replicate (shorts t) n) := by
  obtain ⟨pos,_,fit⟩ := surplusFit t
  exact allDoubledCapacity n _ _ hn (by omega) pos (Nat.le_of_eq fit.symm)

end Patterson
