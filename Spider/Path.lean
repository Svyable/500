module

public import Spider.Positions

@[expose] public section

namespace Rofa
set_option maxHeartbeats 2000000

def gap (x y : Nat) := x-y+(y-x)
def wt (f : Seq) (i : Nat) := gap (f i) (f (i+1))
structure Path (n : Nat) (f : Seq) : Prop where
  bound : ∀ i, i ≤ n → f i ≤ n
  inj : ∀ i j, i ≤ n → j ≤ n → f i = f j → i = j
  diff : ∀ i j, i < n → j < n → wt f i = wt f j → i = j

def expand (N : Nat) (f : Seq) : Seq := fun i => if i%2 = 0 then f i else N-f i

theorem band {n f} (a : Alpha n f) {N : Nat} (le : n ≤ N) (i) (hi : i ≤ n) :
    expand N f i ≤ n/2 ∨ (N-n+n/2 < expand N f i ∧ expand N f i ≤ N) := by
  have := a.bound i hi
  unfold cap at this
  unfold expand; split <;> omega

theorem separate {n f} (a : Alpha n f) {N : Nat} (le : n ≤ N)
    (i j) (hi : i ≤ n) (hj : j ≤ n) (q : expand N f i = expand N f j) : i=j := by
  have x := a.bound i hi
  have y := a.bound j hj
  unfold cap at x y
  unfold expand at q
  apply a.inj i j hi hj <;> split at q <;> split at q <;> omega

theorem cost {n f} (a : Alpha n f) {N : Nat} (le : n ≤ N) (i) (hi : i < n) :
    wt (expand N f) i + sum f i = N := by
  have := a.small i hi
  unfold sum at *
  unfold wt gap expand
  split <;> split <;> omega

theorem Alpha.path {n f} (a : Alpha n f) : Path n (expand n f) := by
  refine ⟨fun i hi => ?_,separate a (Nat.le_refl n),?_⟩
  · have := band a (Nat.le_refl n) i hi; omega
  · intro i j hi hj e
    have x := cost a (Nat.le_refl n) i hi
    have y := cost a (Nat.le_refl n) j hj
    apply a.diff i j hi hj; omega

-- When n=4b the central starting rank cannot be obtained by the alpha recursion.
-- Use a reversed Walecki segment followed by an ordinary translated path.
theorem central (b : Nat) (pos : 0 < b) : ∃ f, Path (4*b) f ∧ f 0 = b := by
  obtain ⟨g,hg,e⟩ := start (2*b-1) (b-1) (by omega) (.inl (by omega))
  let a := rev (2*b) wale
  have ha : Alpha (2*b) a := (simple _).revPath
  let f := fun i => if i ≤ 2*b then expand (4*b) a i else b+1+expand (2*b-1) g (i-(2*b+1))
  have out (i) (hi : i ≤ 2*b) : f i ≤ b ∨ 3*b < f i ∧ f i ≤ 4*b := by
    simp only [f,hi,↓reduceIte]
    have := band ha (N:=4*b) (by omega) i hi
    omega
  have inn (i) (hi : 2*b < i) (top : i ≤ 4*b) : b < f i ∧ f i ≤ 3*b := by
    have := hg.path.bound (i-(2*b+1)) (by omega)
    unfold f; split <;> omega
  have first (i) (hi : i < 2*b) : wt f i + sum a i = 4*b := by
    simp only [wt,f,show i≤2*b by omega,show i+1≤2*b by omega,↓reduceIte]
    exact cost ha (by omega) i hi
  have edge : wt f (2*b) = 2*b := by
    simp [wt,f,expand,a,rev,wale,gap,e]; split <;> omega
  have last (i) (hi : 2*b < i) (top : i < 4*b) : wt f i + sum g (i-(2*b+1)) = 2*b-1 := by
    have t := cost hg (Nat.le_refl _) (i-(2*b+1)) (by omega)
    unfold wt gap at t ⊢
    simp only [f,show ¬i≤2*b by omega,show ¬i+1≤2*b by omega,↓reduceIte,
      show i+1-(2*b+1)=i-(2*b+1)+1 by omega]
    omega
  have cut (i) (hi : i < 4*b) :
      (i<2*b ∧ 2*b<wt f i) ∨ (i=2*b ∧ wt f i=2*b) ∨ (2*b<i ∧ wt f i<2*b) := by
    by_cases t : i < 2*b
    · have := first i t; have := ha.small i t; omega
    by_cases s : i=2*b
    · subst i; omega
    have := last i (by omega) hi
    omega
  refine ⟨f,⟨?_,?_,?_⟩,by simp [f,expand,a,rev,wale]⟩
  · intro i hi
    by_cases t : i≤2*b
    · have := out i t; omega
    · have := inn i (by omega) hi; omega
  · intro i j hi hj q
    by_cases x : i≤2*b
    · by_cases y : j≤2*b
      · simp only [f,x,y,↓reduceIte] at q; exact separate ha (by omega) i j x y q
      have := out i x; have := inn j (by omega) hj; omega
    by_cases y : j≤2*b
    · have := out j y; have := inn i (by omega) hi; omega
    simp only [f,x,y,↓reduceIte] at q
    have := hg.path.inj (i-(2*b+1)) (j-(2*b+1)) (by omega) (by omega) (by omega)
    omega
  · intro i j hi hj q
    have x := cut i hi
    have y := cut j hj
    by_cases l : i<2*b
    · have := first i l; have := first j (by omega)
      exact ha.diff i j l (by omega) (by omega)
    by_cases r : 2*b<i
    · have := last i r hi; have := last j (by omega) hj
      have := hg.diff (i-(2*b+1)) (j-(2*b+1)) (by omega) (by omega) (by omega)
      omega
    omega

theorem prescribe (n x : Nat) (le : x ≤ n) : ∃ f, Path n f ∧ f 0 = x := by
  have low (b : Nat) (h : 2*b ≤ n) : ∃ f, Path n f ∧ f 0 = b := by
    by_cases t : n ≠ 4*b ∨ b=0
    · obtain ⟨g,hg,e⟩ := start n b h t
      exact ⟨_,hg.path,by simp [expand,e]⟩
    rw [show n=4*b by omega]
    exact central b (by omega)
  by_cases t : 2*x ≤ n
  · exact low x t
  obtain ⟨f,h,e⟩ := low (n-x) (by omega)
  have w (i) (hi : i<n) : wt (fun j => n-f j) i = wt f i := by
    have := h.bound i (by omega); have := h.bound (i+1) hi
    unfold wt gap; dsimp only; omega
  refine ⟨fun j => n-f j,⟨by intros; omega,?_,?_⟩,by dsimp only; omega⟩
  · intro i j hi hj q
    have := h.bound i hi; have := h.bound j hj
    exact h.inj i j hi hj (by omega)
  · intro i j hi hj q
    rw [w i hi,w j hj] at q
    exact h.diff i j hi hj q
