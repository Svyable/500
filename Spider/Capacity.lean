module

public import Init

@[expose] public section


namespace Patterson

/-- Pair j with 2j for K/4 < j ≤ K/2, then recurse on the untouched prefix.
Blocks are numbered from one in this description and from zero in the code. -/
def capacity (K : Nat) : Nat :=
  if K = 0 then 0 else K/2 - K/4 + capacity (K/4)
termination_by K

theorem capRec (K : Nat) : capacity K = K/2 - K/4 + capacity (K/4) := by
  conv => lhs; rw [capacity]
  split
  · subst K; simp [capacity]
  · rfl

theorem capStep (K : Nat) : capacity K ≤ capacity (K+1) ∧
    capacity (K+1) ≤ capacity K + 1 := by
  induction K using Nat.strongRecOn with
  | ind K ih =>
    rw [capRec K, capRec (K+1)]
    by_cases e : (K+1)/4 = K/4
    · rw [e]; omega
    rw [show (K+1)/4 = K/4+1 by omega]
    have := ih (K/4) (by omega)
    omega

theorem capTwo (K : Nat) : capacity (K+2) ≤ capacity K + 1 := by
  rw [capRec K, capRec (K+2)]
  by_cases e : (K+2)/4 = K/4
  · rw [e]; omega
  rw [show (K+2)/4 = K/4+1 by omega]
  have := capStep (K/4)
  omega

theorem capMono {a b : Nat} (h : a ≤ b) : capacity a ≤ capacity b := by
  induction b with
  | zero => simp [show a=0 by omega]
  | succ b ih =>
    by_cases e : a=b+1
    · rw [e]; exact Nat.le_refl _
    exact Nat.le_trans (ih (by omega)) (capStep b).1

theorem capOld {p K : Nat} (h : 4*p ≤ K+2) : p ≤ capacity K := by
  rw [capRec]; omega

private def Good (p K : Nat) (f : Nat → Nat) : Prop :=
  (∀ i, i<2*p → f i<K) ∧
  (∀ i j, i<2*p → j<2*p → f i=f j → i=j) ∧
  (∀ u, u<2*p → u%2=1 → f (u-1)=2*f u+1)

private theorem matching (K : Nat) : ∃ f, Good (capacity K) K f := by
  induction K using Nat.strongRecOn with
  | ind K ih =>
    by_cases z : K=0
    · subst K; refine ⟨id, ?_⟩; simp [Good,capacity]
    obtain ⟨f,b,inj,pair⟩ := ih (K/4) (by omega)
    let m := 2*capacity (K/4)
    let g := fun i => if i<m then f i else
      if i%2=0 then 2*(K/4+(i-m)/2)+1 else K/4+(i-m)/2
    rw [capRec K]
    refine ⟨g,?_,?_,?_⟩
    · intro i hi
      unfold g m; split
      · have := b i (by omega); omega
      split <;> omega
    · intro i j hi hj e
      unfold g m at e
      by_cases l : i<2*capacity (K/4)
      · have := b i l
        by_cases r : j<2*capacity (K/4)
        · exact inj i j l r (by simpa [l,r] using e)
        simp only [l,r,↓reduceIte] at e
        split at e <;> omega
      by_cases r : j<2*capacity (K/4)
      · have := b j r
        simp only [l,r,↓reduceIte] at e
        split at e <;> omega
      simp only [l,r,↓reduceIte] at e
      repeat' split at e
      all_goals omega
    · intro u hu odd
      unfold g m
      by_cases l : u<2*capacity (K/4)
      · simp only [l,show u-1<2*capacity (K/4) by omega,↓reduceIte]
        exact pair u l odd
      repeat' split
      all_goals omega

-- Extend a partial injection by swapping its next target into position.
private theorem extend (K : Nat) (f : Nat → Nat) (m : Nat)
    (bound : m≤K)
    (b : ∀ i, i<m → f i<K)
    (inj : ∀ i j, i<m → j<m → f i=f j → i=j) :
    ∃ s : Nat → Nat, (∀ i j, s i=s j → i=j) ∧
      (∀ i, i<K → s i<K) ∧ ∀ i, i<m → s i=f i := by
  induction m with
  | zero => exact ⟨id,fun _ _ e => e,fun _ h => h,by simp⟩
  | succ m ih =>
    obtain ⟨s,h,r,e⟩ := ih (by omega) (fun i hi => b i (by omega))
      (fun i j hi hj => inj i j (by omega) (by omega))
    have mk : m<K := by omega
    let t := fun x => if x=s m then f m else if x=f m then s m else x
    refine ⟨fun i => t (s i),?_,?_,?_⟩
    · intro i j eq
      apply h
      dsimp only [t] at eq; repeat' split at eq
      all_goals omega
    · intro i hi
      have := r i hi
      have := r m mk
      have := b m (by omega)
      dsimp only [t]; repeat' split
      all_goals omega
    · intro i hi
      by_cases same : i=m
      · subst i; simp [t]
      have a : s i ≠ s m := fun q => same (h i m q)
      have c : s i ≠ f m := fun q => same (inj i m hi (by omega)
        ((e i (by omega)).symm.trans q))
      simp only [t,a,c,↓reduceIte]; exact e i (by omega)

theorem capBound (K : Nat) : 2*capacity K ≤ K := by
  induction K using Nat.strongRecOn with
  | ind K ih =>
    by_cases z : K=0
    · subst K; simp [capacity]
    rw [capRec]
    have := ih (K/4) (by omega)
    omega

private theorem leastFit (p : Nat) : ∃ K, p≤capacity K ∧ ∀ L, p≤capacity L → K≤L := by
  suffices ∀ n, p≤capacity n → ∃ K, p≤capacity K ∧ ∀ L, p≤capacity L → K≤L from
    this (4*p) (capOld (by omega))
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro h
    by_cases e : ∃ L, L<n ∧ p≤capacity L
    · obtain ⟨L,l,b⟩ := e; exact ih L l b
    exact ⟨n,h,fun L b => Nat.le_of_not_gt (fun l => e ⟨L,l,b⟩)⟩

theorem denseExists (p : Nat) : ∃ s : Nat → Nat, (∀ i j, s i=s j → i=j) ∧
    (∀ K i, p≤capacity K → i<K → s i<K) ∧
    (∀ u, u<2*p → u%2=1 → s (u-1)=2*s u+1) := by
  obtain ⟨K,h,minimal⟩ := leastFit p
  obtain ⟨f,b,inj,pair⟩ := matching K
  have := capBound K
  obtain ⟨s,i,r,e⟩ := extend K f (2*p) (by omega)
    (fun j hj => b j (by omega)) (fun j k hj hk => inj j k (by omega) (by omega))
  refine ⟨fun x => if x<K then s x else x,?_,?_,?_⟩
  · intro x y eq
    dsimp only at eq
    split at eq <;> split at eq
    · exact i x y eq
    · have := r x (by omega); omega
    · have := r y (by omega); omega
    · exact eq
  · intro L x hl hx
    have := minimal L hl
    dsimp only
    split
    · have := r x (by omega); omega
    · exact hx
  · intro u hu odd
    simp only [show u-1<K by omega,show u<K by omega,↓reduceIte,e (u-1) (by omega),e u hu]
    exact pair u (by omega) odd

noncomputable def denseSlot (p : Nat) := Classical.choose (denseExists p)

theorem denseLt {p K u : Nat} (h : p≤capacity K) (hu : u<K) : denseSlot p u<K :=
  (Classical.choose_spec (denseExists p)).2.1 K u h hu

theorem denseInj {p u v : Nat} (e : denseSlot p u=denseSlot p v) : u=v :=
  (Classical.choose_spec (denseExists p)).1 u v e

theorem densePair {p u : Nat} (h : u<2*p) (odd : u%2=1) :
    denseSlot p (u-1)=2*denseSlot p u+1 :=
  (Classical.choose_spec (denseExists p)).2.2 u h odd

/-- Each base-four digit loses at most one unit in the tripled count. -/
theorem capacityDigits (d K : Nat) (h : K < 4^d) : K ≤ 3*capacity K+d := by
  induction d generalizing K with
  | zero =>
    simp only [Nat.pow_zero] at h
    omega
  | succ d ih =>
    rw [Nat.pow_succ] at h
    have := ih (K/4) (by omega)
    rw [capRec K]
    omega

/-- Balanced multiplicities 1, 3, 11, 43, ... . -/
def balanced : Nat → Nat
  | 0 => 1
  | t+1 => 4*balanced t-1

theorem balancedFit (t : Nat) :
    t+1 ≤ balanced t ∧ balanced t ≤ capacity (3*balanced t-1) := by
  induction t with
  | zero => decide +kernel
  | succ t ih =>
    rw [balanced]
    have e : (3*(4*balanced t-1)-1)/4 = 3*balanced t-1 := by omega
    rw [capRec (3*(4*balanced t-1)-1),e]
    omega

end Patterson
