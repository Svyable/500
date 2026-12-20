import Obstruction
namespace Mixed
set_option maxHeartbeats 4000000

def row (h a b c : Nat) (l : Lab) : Lab := fun i =>
  if i=0 then h else if i=1 then a else if i=2 then b else if i=3 then c else l i

theorem check {m h a b c l}
    (v : h≤3+m ∧ a≤3+m ∧ b≤3+m ∧ c≤3+m ∧ h≠a ∧ h≠b ∧ h≠c ∧ a≠b ∧ a≠c ∧ b≠c)
    (w : dist h a ≠ dist a b ∧ dist h a ≠ dist b c ∧ dist a b ≠ dist b c)
    (s : ∀ i, 3<i → i≤3+m → l i≤3+m ∧ l i≠h ∧ l i≠a ∧ l i≠b ∧ l i≠c ∧
      dist h (l i) ≠ dist h a ∧ dist h (l i) ≠ dist a b ∧ dist h (l i) ≠ dist b c)
    (inj : ∀ i j, 3<i → 3<j → i≤3+m → j≤3+m →
      (l i=l j ∨ dist h (l i)=dist h (l j)) → i=j) :
    Grace 3 m 1 (row h a b c l) := by
  let f := row h a b c l
  have r (i) (hi : 3<i) : f i=l i := by simp [f,row,show i≠0 by omega,
      show i≠1 by omega,show i≠2 by omega,show i≠3 by omega]
  have t (i) (hi : 3<i) : weight 3 1 f i=dist h (l i) := by
    simp [weight,parent,show ¬i≤3 by omega,show (i-3-1)%1=0 by omega,r i hi]; rfl
  have low (i) (pi : 0<i) (hi : i≤3) :
      (i=1 ∧ weight 3 1 f i=dist h a) ∨ (i=2 ∧ weight 3 1 f i=dist a b) ∨
      (i=3 ∧ weight 3 1 f i=dist b c) := by
    have : i=1 ∨ i=2 ∨ i=3 := by omega
    rcases this with rfl|rfl|rfl <;> simp [weight,parent,f,row]
  change Grace 3 m 1 f
  constructor
  · intro i hi
    by_cases x : 3<i
    · rw [r i x]; have := s i x (by omega); omega
    unfold f row; repeat' split
    all_goals omega
  · intro i j hi hj eq
    by_cases x : 3<i
    · rw [r i x] at eq
      by_cases y : 3<j
      · rw [r j y] at eq; exact inj i j x y (by omega) (by omega) (.inl eq)
      have := s i x (by omega)
      unfold f row at eq; repeat' split at eq
      all_goals omega
    by_cases y : 3<j
    · rw [r j y] at eq; have := s j y (by omega)
      unfold f row at eq; repeat' split at eq
      all_goals omega
    unfold f row at eq; repeat' split at eq
    all_goals omega
  · intro i j pi pj hi hj eq
    by_cases x : 3<i
    · rw [t i x] at eq
      by_cases y : 3<j
      · rw [t j y] at eq; exact inj i j x y (by omega) (by omega) (.inr eq)
      have := s i x (by omega); have := low j pj (by omega); omega
    have := low i pi (by omega)
    by_cases y : 3<j
    · rw [t j y] at eq; have := s j y (by omega); omega
    have := low j pj (by omega); omega

def skip (x i : Nat) := if i<x then i else i+1

theorem centered {m b c} (hm : 2≤m) (sh : Shape (3+m) (3+m) b c) :
    ∃ f, Grace 3 m 1 f ∧ f 0=3+m ∧ f 1=0 ∧ f 2=b ∧ f 3=c := by
  let u := min b c
  let v := max b c
  let l := fun i => skip v (skip u (i-3))
  unfold Shape at sh
  have leg (i) (hi : 3<i) (ti : i≤3+m) : 0<l i ∧ l i<3+m ∧ l i≠b ∧ l i≠c := by
    unfold l skip u v
    repeat' split
    all_goals omega
  have mono (i j) (x : Nat) (h : skip x i=skip x j) : i=j := by
    unfold skip at h
    split at h <;> split at h <;> omega
  refine ⟨row (3+m) 0 b c l,check ?_ ?_ ?_ ?_,rfl,rfl,rfl,rfl⟩
  · omega
  · unfold dist; omega
  · intro i hi ti
    have := leg i hi ti
    unfold dist; omega
  · intro i j hi hj ti tj eq
    have := leg i hi ti; have := leg j hj tj
    unfold dist at eq
    have e : l i=l j := by omega
    have := mono _ _ u (mono _ _ v e); omega

theorem tip (m : Nat) :
    Grace 3 m 1 (row (m+2) 1 (m+3) 0 (fun i => i-2)) := by
  apply check
  · omega
  · unfold dist; omega
  · intro i hi ti; simp only [dist]; omega
  · intro i j hi hj ti tj eq; simp only [dist] at eq; omega

theorem hubLeaf (m d : Nat) (hd : 3<d) (td : d≤3+m) :
    ∃ f, Grace 3 m 1 f ∧ f 0=0 ∧ f d=3+m := by
  let l := fun i => if i=d then 3+m else if i=3+m then d else i
  refine ⟨row 0 3 1 2 l,check ?_ ?_ ?_ ?_,rfl,?_⟩
  · omega
  · unfold dist; omega
  · intro i hi ti; unfold l dist; repeat' split
    all_goals omega
  · intro i j hi hj ti tj eq; unfold l dist at eq; repeat' split at eq
    all_goals omega
  · simp [row,l,show d≠0 by omega,show d≠1 by omega,show d≠2 by omega,show d≠3 by omega]

theorem other {m d : Nat} (hm : 2≤m) (hd : d≤3+m) (ne : d≠1) : Hit 3 m 1 d := by
  by_cases h : 3<d
  · obtain ⟨f,g,_,e⟩ := hubLeaf m d h hd
    exact ⟨_,g.complement,by simp [e]⟩
  have : d=0 ∨ d=2 ∨ d=3 := by omega
  rcases this with rfl|rfl|rfl
  · obtain ⟨f,g,e,_⟩ := hubLeaf m 4 (by omega) (by omega)
    exact ⟨f,g,e⟩
  · exact ⟨_,(tip m).complement,by simp [row]; omega⟩
  · exact ⟨_,tip m,rfl⟩

theorem classification (m : Nat) (hm : 2≤m) :
    Rotates 3 m 1 ↔ 3 ∣ 3+m ∨ 4 ∣ 3+m := by
  constructor
  · intro h; exact necessary hm (h 1 (by omega))
  intro ok d hd
  by_cases t : d=1
  · subst d
    rcases ok with h|h
    · obtain ⟨f,g,_,z,_⟩ := centered (b:=2*((3+m)/3)) (c:=(3+m)/3) hm (by unfold Shape; omega)
      exact ⟨f,g,z⟩
    · obtain ⟨f,g,_,z,_⟩ := centered (b:=(3+m)/2) (c:=3*((3+m)/4)) hm (by unfold Shape; omega)
      exact ⟨f,g,z⟩
  exact other hm (by omega) t

theorem infiniteFailures (t : Nat) : ¬ Rotates 3 (12*t+2) 1 := by
  rw [classification _ (by omega)]
  omega
