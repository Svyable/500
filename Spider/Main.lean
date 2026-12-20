module

public import Spider.Longer
public import Spider.Arbitrary

@[expose] public section

namespace Patterson
open Mixed Rofa

def Exceptional (ns : List Nat) := ns.filter (· != 1) = [3]

def Conjecture544 := ∀ ns : List Nat, 3≤ns.length → (∀ x ∈ ns, 0<x) →
  ¬Exceptional ns → ZeroRotatable ns

theorem periodic (k n i : Nat) (pi : 0<i) (hi : i≤k*n) :
    begins (List.replicate k n) i = true ↔ (i-1)%n=0 := by
  induction k generalizing i with
  | zero => simp at hi; omega
  | succ k ih =>
    rw [List.replicate_succ,begins]
    split
    · rw [Nat.mod_eq_of_lt (by omega)]
      simp; omega
    · rw [Nat.succ_mul] at hi
      rw [ih (i-n) (by omega) (by omega),Nat.mod_eq_sub_mod (show i-1≥n by omega),
        show i-n-1=i-1-n by omega]

theorem toList {a k n} (h : Rotates a k n) : ZeroRotatable (a :: List.replicate k n) := by
  have q : (a :: List.replicate k n).sum = a+k*n := by simp [List.sum_replicate_nat]
  intro d hd
  rw [q] at hd
  obtain ⟨f,g,z⟩ := h d hd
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

theorem unit (k : Nat) (hk : 2≤k) : Rotates 2 k 1 := by
  let f : Lab := fun x => if x=1 then 2 else if x=2 then 1 else if x≤2 then x else k+5-x
  have w (x) : weight 2 1 f x=f x := by
    by_cases h : x≤2
    · have : x=0 ∨ x=1 ∨ x=2 := by omega
      rcases this with rfl|rfl|rfl <;> rfl
    · simp [weight,parent,h,show (x-2-1)%1=0 by omega,show f 0=0 by rfl,dist]
  have u (x y) (hx : x≤2+k*1) (hy : y≤2+k*1) (e : f x=f y) : x=y := by
    unfold f at e; repeat' split at e
    all_goals omega
  have g : Grace 2 k 1 f := by
    refine ⟨?_,fun _ _ a b e => u _ _ a b e,?_⟩
    · intro x hx; unfold f; repeat' split
      all_goals omega
    · intro i j _ _ a b e
      rw [w,w] at e; exact u _ _ a b e
  intro x hx
  by_cases t : x=0
  · subst x; exact ⟨_,g,rfl⟩
  by_cases l : x≤2
  · apply offset (g:=rev 2 wale) (by decide) l (simple 2).revPath
    · unfold rev wale; omega
    · decide
  have base : Hit 2 k 1 (2+1+0) := by
    exact ⟨_,g.complement,by simp [f]; omega⟩
  obtain ⟨i,d,hi,hd,rfl⟩ := decode (by decide) (by omega) hx
  exact move hi hd (by rw [show d=0 by omega]; exact base)

theorem oneOutlier (a k n : Nat) (ha : 0<a) (hn : 0<n) (hk : 2≤k)
    (ne : a≠n) (le : a≤n+1) : ZeroRotatable (a :: List.replicate k n) := by
  apply toList
  by_cases u : a<n
  · exact shorter a k n ha u hk
  rw [show a=n+1 by omega]
  by_cases t : n=1
  · subst n; exact unit k hk
  exact longer k n (by omega) hk

