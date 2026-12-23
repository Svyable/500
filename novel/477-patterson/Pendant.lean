import Init

/-! Graceful completions with prescribed pendant components.
A forest on [0,n) is given in parent-first order, roots fixed by p.
The host uses the identity labeling on [0,m], one edge per positive
child. Strict rank descent towards zero certifies the tree condition. -/
namespace Pendant

def weight (u : Nat → Nat) (x : Nat) := x - u x + (u x - x)

def Host (m : Nat) (u : Nat → Nat) : Prop :=
  u 0 = 0 ∧
  (∃ rank : Nat → Nat, ∀ x, 0 < x → x ≤ m → u x ≤ m ∧ rank (u x) < rank x) ∧
  ∀ x, 0 < x → x ≤ m → 0 < weight u x ∧ weight u x ≤ m ∧
    weight u (weight u x) = x

def Completion (n m : Nat) (p f u : Nat → Nat) : Prop :=
  Host m u ∧
  (∀ i, i < n → 0 < f i ∧ f i ≤ m ∧
    u (f i) = if p i = i then 0 else f (p i)) ∧
  (∀ i j, i < j → j < n → f i < f j) ∧
  (∀ x, x ≤ m → (∀ i, i < n → x ≠ f i) →
    u (u x) = 0 ∧ ∀ i, i < n → u x ≠ f i)

/-- Each nonroot receives exactly one auxiliary two-edge arm.
Its leaf is the weight of the original edge. All remaining outside
vertices are spokes, including the distinct middles of those arms. -/
def Arms (n m : Nat) (p f u : Nat → Nat) : Prop :=
  (∀ i, i<n → p i<i →
    let d := f i - f (p i)
    0 < d ∧ d ≤ m ∧ (∀ j, j<n → d ≠ f j) ∧ u d = f i+d ∧ u (u d)=0) ∧
  (∀ i j, i<j → j<n → p i<i → p j<j →
    f i - f (p i) ≠ f j - f (p j) ∧ u (f i - f (p i)) ≠ u (f j - f (p j))) ∧
  ∀ x, x≤m → (∀ i, i<n → x ≠ f i) → u x ≠ 0 →
    ∃ i, i<n ∧ p i<i ∧ x=f i - f (p i)

-- Target for every n, p with p i ≤ i below n and every m ≥ 6*n*n:
-- ∃ f u, Completion n m p f u ∧ Arms n m p f u.
private def gap (p f : Nat → Nat) (i : Nat) := f i - f (p i)

private structure Good (b n : Nat) (p f : Nat → Nat) : Prop where
  box : ∀ i, i < n → b+2*(i*i) ≤ f i ∧ f i < b+2*((i+1)*(i+1))
  unique : ∀ i j, i < j → j < n → p j < j → gap p f i ≠ gap p f j
  clear : ∀ i j, i < n → j < n → p i < i → f i + gap p f i ≠ f j

  apart : ∀ i j, i < j → j < n → p j < j →
    f i + gap p f i ≠ f j + gap p f j

private theorem fresh (b : Nat) (l : List Nat) :
    ∃ x, b ≤ x ∧ x ≤ b+l.length ∧ x ∉ l := by
  apply Classical.byContradiction
  intro h
  let s := (List.range (l.length+1)).map (b+·)
  have nd : s.Nodup := List.pairwise_map.mpr
    (List.nodup_range.imp (fun ne e => ne (Nat.add_left_cancel e)))
  have sub : s ⊆ l := by
    intro y hy
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
    have := List.mem_range.mp ha
    exact Classical.byContradiction fun e => h ⟨_,by omega,by omega,e⟩
  have := nd.length_le_of_subset sub
  simp [s] at this
  omega

private theorem build (b n : Nat) (p : Nat → Nat) (hp : ∀ i, i < n → p i ≤ i) :
    ∃ f, Good b n p f := by
  induction n with
  | zero => exact ⟨id, ⟨by intros; omega, by intros; omega, by intros; omega, by intros; omega⟩⟩
  | succ n ih =>
    obtain ⟨f,h⟩ := ih (fun i hi => hp i (by omega))
    let l := List.range n
    obtain ⟨x,lo,hi,avoid⟩ := fresh (b+2*(n*n))
      ((l.map fun i => f (p n) + gap p f i) ++ ((l.map fun i => f i + gap p f i) ++
        (l.map fun i => (f i + gap p f i + f (p n))/2)))
    simp only [List.length_append,List.length_map,l,List.length_range] at hi
    let g := fun i => if i = n then x else f i
    have old (i) (a : i<n) : g i = f i := ite_eq_right (by omega)
    have same (i) (a : i<n) : gap p g i = gap p f i := by
      have := hp i (by omega)
      unfold gap
      rw [old i a,old (p i) (by omega)]
    have lt (i) (a : i<n) : g i < x := by
      rw [old i a]
      have := (h.box i a).2
      have := Nat.mul_self_le_mul_self (show i+1 ≤ n by omega)
      omega
    have gn : g n = x := ite_eq_left rfl
    have pos (a : p n < n) : 0 < gap p g n := by
      have := lt (p n) a
      unfold gap
      omega
    refine ⟨g,?_,?_,?_,?_⟩
    · intro i a
      by_cases e : i=n
      · subst i
        rw [gn,Nat.succ_mul n (n+1),Nat.mul_succ n n]
        omega
      rw [old i (by omega)]
      exact h.box _ (by omega)
    · intro i j a c d
      rw [same i (by omega)]
      by_cases e : j=n
      · subst j
        intro eq
        apply avoid
        apply List.mem_append.mpr
        left
        refine List.mem_map.mpr ⟨i,List.mem_range.mpr a,?_⟩
        have := pos d
        unfold gap at eq this
        rw [old (p n) d] at eq this
        unfold gap
        omega
      rw [same j (by omega)]
      exact h.unique i j a (by omega) d
    · intro i j a c d
      by_cases e : i=n
      · subst i
        have := pos d
        by_cases t : j=n
        · subst j; omega
        have := lt j (by omega)
        omega
      rw [same i (by omega),old i (by omega)]
      by_cases t : j=n
      · subst j
        rw [gn]
        intro eq
        exact avoid (List.mem_append.mpr (.inr (List.mem_append.mpr (.inl
          (List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),eq⟩)))))
      rw [old j (by omega)]
      exact h.clear i j (by omega) (by omega) d

    · intro i j a c d
      rw [same i (by omega),old i (by omega)]
      by_cases e : j=n
      · subst j
        intro eq
        apply avoid
        refine List.mem_append.mpr (.inr (List.mem_append.mpr (.inr
          (List.mem_map.mpr ⟨i,List.mem_range.mpr a,?_⟩))))
        have := lt (p n) d
        rw [old (p n) d] at this
        unfold gap at eq ⊢
        rw [gn,old (p n) d] at eq
        omega
      rw [same j (by omega),old j (by omega)]
      exact h.apart i j a (by omega) d

private theorem flip (R : Nat → Nat → Prop)
    (functional : ∀ x y z, R x y → R x z → y=z)
    (sym : ∀ x y, R x y → R y x) :
    ∃ w : Nat → Nat, (∀ x y, R x y → w x = y) ∧
      (∀ x, w x = x ∨ R x (w x)) ∧ ∀ x, w (w x) = x := by
  classical
  let w := fun x => if h : ∃ y, R x y then h.choose else x
  have act (x y) (h : R x y) : w x = y := by
    have ex : ∃ z, R x z := ⟨y,h⟩
    exact (dite_eq_left ex).trans (functional _ _ _ ex.choose_spec h)
  have spec (x) : w x = x ∨ R x (w x) := by
    by_cases e : ∃ y, R x y
    · exact .inr ((act _ _ e.choose_spec).symm ▸ e.choose_spec)
    exact .inl (dite_eq_right e)
  refine ⟨w,act,spec,fun x => ?_⟩
  rcases spec x with e|e
  · rw [e,e]
  exact act _ _ (sym _ _ e)

set_option maxHeartbeats 3000000 in
theorem pendantCompletion (n m : Nat) (p : Nat → Nat)
    (hp : ∀ i, i < n → p i ≤ i) (hm : 6*(n*n) ≤ m) :
    ∃ f u, Completion n m p f u ∧ Arms n m p f u := by
  let b := 2*(n*n)
  obtain ⟨f,h⟩ := build b n p hp
  have bound (i) (a : i<n) : 0 < b ∧ b ≤ f i ∧ f i < 2*b := by
    have := h.box i a
    have := Nat.mul_self_le_mul_self (show i+1 ≤ n by omega)
    unfold b at *
    omega
  have inc (i j) (a : i<j) (c : j<n) : f i < f j := by
    have := h.box i (by omega)
    have := h.box j c
    have := Nat.mul_self_le_mul_self (show i+1 ≤ j from a)
    omega
  have small (i) (a : i<n) (c : p i<i) : 0 < gap p f i ∧ gap p f i < b := by
    have := inc _ _ c a
    have := bound i a
    have := bound (p i) (by omega)
    unfold gap
    omega
  let R := fun x y => ∃ i, i<n ∧ p i<i ∧ x=f i ∧ y=gap p f i
  have sep (x y) (e : R x y) :
      0<y ∧ y<b ∧ b≤x ∧ x<2*b ∧ ∀ j, j<n → x+y ≠ f j := by
    obtain ⟨i,a,c,rfl,rfl⟩ := e
    exact ⟨(small i a c).1,(small i a c).2,(bound i a).2.1,(bound i a).2.2,
      fun j d => h.clear i j a d c⟩
  have fn : ∀ x y z, (R x y ∨ R y x) → (R x z ∨ R z x) → y=z := by
    intro x y z e t
    rcases e with e|e <;> rcases t with t|t
    · obtain ⟨i,a,_,rfl,rfl⟩ := e
      obtain ⟨j,c,_,eq,rfl⟩ := t
      by_cases ij : i<j
      · have := inc i j ij c; omega
      by_cases ji : j<i
      · have := inc j i ji a; omega
      rw [show i=j by omega]
    · have := sep _ _ e; have := sep _ _ t; omega
    · have := sep _ _ e; have := sep _ _ t; omega
    · obtain ⟨i,a,d,rfl,rfl⟩ := e
      obtain ⟨j,c,s,rfl,eq⟩ := t
      by_cases ij : i<j
      · exact False.elim (h.unique i j ij c s eq)
      by_cases ji : j<i
      · exact False.elim (h.unique j i ji a d eq.symm)
      rw [show i=j by omega]
  obtain ⟨w,act,spec,inv⟩ := flip (fun x y => R x y ∨ R y x) fn (fun _ _ => Or.symm)
  let u := fun x => if x < w x then x+w x else x-w x
  have fixed (x) (a : b≤x) (c : ∀ i, i<n → x ≠ f i) : u x=0 := by
    rcases spec x with e|e|e
    · simp [u,e]
    · obtain ⟨i,t,_,eq,_⟩ := e
      exact False.elim (c i t eq)
    have := sep _ _ e
    omega
  have zero : u 0=0 := by
    rcases spec 0 with e|e|e
    · simp [u,e]
    · have := sep _ _ e; omega
    have := sep _ _ e; omega
  have wt (x) : weight u x = w x := by
    unfold weight u
    split <;> omega
  have cap : 3*b ≤ m := by unfold b; omega
  have arm (i) (a : i<n) (c : p i<i) : u (gap p f i) = f i + gap p f i := by
    have e := act (gap p f i) (f i) (.inr ⟨i,a,c,rfl,rfl⟩)
    have := small i a c
    have := bound i a
    unfold u
    rw [e]
    split <;> omega
  refine ⟨f,u,⟨⟨zero,?_,?_⟩,?_,inc,?_⟩,?_,?_,?_⟩
  · let r := fun x => if 0<x ∧ x<b then m+1 else x
    refine ⟨r,fun x a c => ?_⟩
    rcases spec x with e|e|e
    · simp only [r,u,e]
      (repeat' split) <;> omega
    · obtain ⟨i,t,d,rfl,eq⟩ := e
      have := bound (p i) (by omega)
      have := inc _ _ d t
      have := bound i t
      unfold gap at eq
      simp only [r,u]
      (repeat' split) <;> omega
    have := sep _ _ e
    simp only [r,u]
    (repeat' split) <;> omega
  · intro x a c
    rw [wt,wt,inv]
    rcases spec x with e|e|e
    · omega
    · have := sep _ _ e; omega
    have := sep _ _ e; omega
  · intro i a
    have := bound i a
    refine ⟨by omega,by omega,?_⟩
    split
    next root =>
      rcases spec (f i) with e|e|e
      · simp [u,e]
      · obtain ⟨j,t,d,eq,_⟩ := e
        by_cases ij : i<j
        · have := inc i j ij t; omega
        by_cases ji : j<i
        · have := inc j i ji a; omega
        rw [show i=j by omega] at root
        omega
      have := sep _ _ e; omega
    next ne =>
      have d := hp i a
      have e := act (f i) (gap p f i) (.inl ⟨i,a,by omega,rfl,rfl⟩)
      have := inc (p i) i (by omega) a
      unfold u
      rw [e]
      unfold gap
      split <;> omega
  · intro x _ out
    rcases spec x with e|e|e
    · have ux : u x=0 := by simp [u,e]
      rw [ux,zero]
      exact ⟨rfl,fun i a => by have := bound i a; omega⟩
    · obtain ⟨i,t,_,eq,_⟩ := e
      exact False.elim (out i t eq)
    obtain ⟨_,a,c,_,d⟩ := sep _ _ e
    have ux : u x=w x+x := by unfold u; split <;> omega
    rw [ux]
    exact ⟨fixed _ (by omega) d,d⟩

  · intro i a c
    have := small i a c
    change 0 < gap p f i ∧ gap p f i ≤ m ∧ (∀ j, j<n → gap p f i ≠ f j) ∧
      u (gap p f i) = f i+gap p f i ∧ u (u (gap p f i))=0
    rw [arm i a c]
    have := bound i a
    exact ⟨by omega,by omega,fun j t => by have := bound j t; omega,rfl,
      fixed _ (by omega) (fun j t => h.clear i j a t c)⟩
  · intro i j a t c d
    refine ⟨h.unique i j a t d,?_⟩
    change u (gap p f i) ≠ u (gap p f j)
    rw [arm i (by omega) c,arm j t d]
    exact h.apart i j a t d
  · intro x _ out ne
    rcases spec x with e|e|e
    · exact False.elim (ne (by simp [u,e]))
    · obtain ⟨i,t,_,eq,_⟩ := e
      exact False.elim (out i t eq)
    obtain ⟨i,t,d,_,eq⟩ := e
    exact ⟨i,t,d,eq⟩

/-- In every such completion, internal edges inject into outside
nonspokes. This lower bound uses both monotonicity and involutivity. -/
theorem necessary {n m : Nat} {p f u : Nat → Nat}
    (hp : ∀ i, i < n → p i ≤ i) (h : Completion n m p f u) :
    ∃ g : Nat → Nat,
      (∀ i, i<n → p i<i → 0<g i ∧ g i≤m ∧ u (g i) ≠ 0 ∧
        ∀ j, j<n → g i ≠ f j) ∧
      ∀ i j, i<j → j<n → g i ≠ g j := by
  obtain ⟨⟨_,_,w⟩,labels,inc,_⟩ := h
  have le (j) (a : j<n) : u (f j) ≤ f j := by
    rw [(labels j a).2.2]
    split
    · omega
    have := hp j a
    exact Nat.le_of_lt (inc _ _ (by omega) a)
  have data (i) (a : i<n) := w (f i) (labels i a).1 (labels i a).2.1
  refine ⟨fun i => weight u (f i),?_,?_⟩
  · intro i a d
    obtain ⟨l,r,e⟩ := data i a
    have lt : weight u (f i) < f i := by
      unfold weight
      rw [(labels i a).2.2,ite_eq_right (show p i ≠ i by omega)]
      have := (labels (p i) (by omega)).1
      have := inc _ _ d a
      omega
    refine ⟨l,r,?_,?_⟩
    · intro eq
      have fix : weight u (weight u (f i)) = weight u (f i) := by
        unfold weight at eq
        simp [weight,eq]
      omega
    intro j t eq
    dsimp only at eq
    rw [eq] at e lt
    have := le j t
    unfold weight at e
    omega
  · intro i j a t eq
    dsimp only at eq
    have e := (data i (by omega)).2.2
    rw [eq,(data j t).2.2] at e
    have := inc i j a t
    omega

#print axioms pendantCompletion
#print axioms necessary
end Pendant
