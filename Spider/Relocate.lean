module

public import Spider.Fusion

@[expose] public section

namespace Patterson
open Mixed Rofa
set_option maxHeartbeats 3000000

theorem before (xs ys : List Nat) (i) (h : i≤xs.sum) (p : 0<i) :
    begins (xs++ys) i=begins xs i := by
  induction xs generalizing i with
  | nil => simp at h; omega
  | cons x xs ih =>
    simp only [List.cons_append,begins]
    split
    · rfl
    simp only [List.sum_cons] at h
    exact ih _ (by omega) (by omega)

theorem after (xs ys : List Nat) (i) (h : xs.sum<i) :
    begins (xs++ys) i=begins ys (i-xs.sum) := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons] at h
    simp only [List.cons_append,begins,List.sum_cons]
    rw [ite_eq_right (by omega),ih (i-x) (by omega),show i-x-xs.sum=i-(x+xs.sum) by omega]

def shift (a b x : Nat) :=
  if x=0 then 0 else if x≤b then a+x else if x≤b+a then x-b else x

def predV (xs : List Nat) (i : Nat) := if begins xs i then 0 else i-1

theorem shiftEdge (xs ys : List Nat) (a i : Nat) (ha : 0<a) (pi : 0<i)
    (start : ∀ t, t ∈ xs → 0<t) (tail : ∀ t, t ∈ ys → 0<t)
    (hi : i≤(xs++a::ys).sum) :
    shift a xs.sum (predV (xs++a::ys) i) = predV (a::(xs++ys)) (shift a xs.sum i) := by
  have init (l : List Nat) (pos : ∀ t, t ∈ l → 0<t) (e : 0<l.sum) :
      begins l 1=true := by
    cases l with
    | nil => simp at e
    | cons t ts =>
      have := pos t (by simp)
      simp [begins,show 1≤t by omega]
  unfold predV
  simp only [List.sum_append,List.sum_cons] at hi
  by_cases l : i≤xs.sum
  · have t : shift a xs.sum i=a+i := by simp [shift,show i≠0 by omega,l]
    have B : begins (a::(xs++ys)) (a+i) = begins xs i := by
      rw [begins,ite_eq_right (by omega),Nat.add_sub_cancel_left,before xs ys i l pi]
    rw [t,before xs (a::ys) i l pi,B]
    split
    · simp [shift]
    · have u : i≠1 := by
        intro eq; subst i
        exact absurd (init xs start (by omega)) (by assumption)
      unfold shift; repeat' split
      all_goals omega
  rw [after xs _ i (by omega),begins]
  by_cases m : i≤xs.sum+a
  · have t : shift a xs.sum i=i-xs.sum := by
      unfold shift; repeat' split
      all_goals omega
    simp only [t,begins,show i-xs.sum ≤ a by omega,↓reduceIte,beq_iff_eq]
    split
    · simp [shift]
    · unfold shift; repeat' split
      all_goals omega
  have t : shift a xs.sum i=i := by
    unfold shift; repeat' split
    all_goals omega
  simp only [t,begins,show ¬i-xs.sum≤a by omega,show ¬i≤a by omega,↓reduceIte,
    after xs ys (i-a) (by omega),show i-xs.sum-a=i-a-xs.sum by omega]
  split
  · simp [shift]
  · have u : i≠xs.sum+a+1 := by
      intro eq
      have v := init ys tail (by omega)
      rw [← show i-a-xs.sum=1 by omega] at v
      contradiction
    unfold shift; repeat' split
    all_goals omega

theorem moveTo {xs ys : List Nat} {a d : Nat}
    (start : ∀ t, t ∈ xs → 0<t) (tail : ∀ t, t ∈ ys → 0<t)
    (pa : 0<a) (h : ∃ f, Graceful (a::(xs++ys)) f ∧ f (shift a xs.sum d)=0) :
    ∃ f, Graceful (xs++a::ys) f ∧ f d=0 := by
  obtain ⟨f,⟨b,u,w⟩,z⟩ := h
  let P := shift a xs.sum
  have eq : (xs++a::ys).sum=(a::(xs++ys)).sum := by
    simp only [List.sum_append,List.sum_cons]; omega
  have le (i) (hi : i≤(xs++a::ys).sum) :
      P i≤(a::(xs++ys)).sum ∧ (0<i → 0<P i) := by
    simp only [List.sum_append,List.sum_cons] at *
    unfold P shift; repeat' split
    all_goals omega
  have inj (i j) (t : P i=P j) : i=j := by
    unfold P shift at t
    repeat' split at t
    all_goals omega
  have wt (i) (pi : 0<i) (hi : i≤(xs++a::ys).sum) :
      edge (xs++a::ys) (fun j => f (P j)) i=edge (a::(xs++ys)) f (P i) := by
    change dist (f (P (predV _ i))) _ = dist (f (predV _ (P i))) _
    rw [show P (predV (xs++a::ys) i)=predV (a::(xs++ys)) (P i) from
      shiftEdge xs ys a i (by omega) pi start tail hi]
  refine ⟨fun i => f (P i),⟨fun i hi => Nat.le_trans (b _ (le i hi).1) (Nat.le_of_eq eq.symm),?_,?_⟩,?_⟩
  · intro i j hi hj e
    exact inj i j (u _ _ (le i hi).1 (le j hj).1 e)
  · intro i j pi pj hi hj e
    rw [wt i pi hi,wt j pj hj] at e
    exact inj i j (w _ _ ((le i hi).2 pi) ((le j hj).2 pj) (le i hi).1 (le j hj).1 e)
  · exact z

theorem relocate {xs ys : List Nat} {a d : Nat}
    (start : ∀ t, t ∈ xs → 0<t) (tail : ∀ t, t ∈ ys → 0<t)
    (pa : 0<a) (hd : d≤a) (h : ∃ f, Graceful (a::(xs++ys)) f ∧ f d=0) :
    ∃ f, Graceful (xs++a::ys) f ∧ f (if d=0 then 0 else xs.sum+d)=0 := by
  apply moveTo start tail pa
  rw [show shift a xs.sum (if d=0 then 0 else xs.sum+d)=d by
    unfold shift; repeat' split
    all_goals omega]
  exact h
