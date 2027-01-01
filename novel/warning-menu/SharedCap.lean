import Witness

/-!
A shared outage budget changes the witness size for live comparison.
A strike is a site and an option. Spending a strike at each of K different
sites can cost K+1 to simulate, even when two strikes are allowed locally.
-/

namespace Warning.SharedCap
open Warning.Witness

variable {I A B P : Type} {d K p : Nat}

/-- Only the sites under consideration consume the global budget. -/
def cost (s : List I) (x : Out I A d) : Nat :=
  (s.map fun i => (x i).val.length).sum

abbrev Limited (d K : Nat) (s : List I) (A : Type) :=
  {x : Out I A d // cost s x ≤ K}

/-- All downward-closed specifications accepting every undamaged plan
are tested, with the same local and global budgets on both menus. -/
def Fails (d K : Nat) (s : List I) (f : P → I → A) (g : P → I → B) : Prop :=
  ¬ ∀ R, Down R → (∀ p, R p (fun _ => False)) →
    Works (fun y : Limited d K s B => restricted d s g y.val) R →
    Works (fun x : Limited d K s A => restricted d s f x.val) R

theorem failure_iff (s : List I) (f : P → I → A) (g : P → I → B) :
    Fails d K s f g ↔ ∃ x : Out I A d, cost s x ≤ K ∧
      (∀ p, ∃ i ∈ s, f p i ∈ (x i).val) ∧
      ¬ ∃ y : Out I B d, cost s y ≤ K ∧
        ∀ p i, i ∈ s → f p i ∈ (x i).val → g p i ∈ (y i).val := by
  unfold Fails
  rw [liveComparison]
  constructor
  · intro bad
    apply Classical.byContradiction
    intro no
    apply bad
    intro x hit
    have h := Classical.byContradiction (fun hn => no ⟨x.val,x.property,hit,hn⟩)
    obtain ⟨y,hy,sub⟩ := h
    exact ⟨⟨y,hy⟩,fun q i hi => ⟨hi.1,sub q i hi.1 hi.2⟩⟩
  · rintro ⟨x,hx,hit,no⟩ sim
    obtain ⟨y,sub⟩ := sim ⟨x,hx⟩ hit
    exact no ⟨y.val,y.property,fun q i hi h => (sub q i ⟨hi,h⟩).2⟩

theorem cost_cons (i : I) (s : List I) (x : Out I A d) :
    cost (i::s) x = (x i).val.length + cost s x := by
  simp [cost]

theorem cost_mono (s : List I) (x : Out I A d) (y : Out I B d)
    (h : ∀ i ∈ s, (x i).val.length ≤ (y i).val.length) :
    cost s x ≤ cost s y := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons i s ih =>
    rw [cost_cons,cost_cons]
    exact Nat.add_le_add (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

theorem cost_le (s : List I) (x : Out I A d) : cost s x ≤ s.length*d := by
  induction s with
  | nil => simp [cost]
  | cons i s ih =>
    rw [cost_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (x i).property

private def active (x : Out I A d) (i : I) : Bool := decide (0 < (x i).val.length)

private theorem support (s : List I) (x : Out I A d) :
    (s.filter (active x)).length ≤ cost s x ∧ cost (s.filter (active x)) x = cost s x := by
  induction s with
  | nil => simp [cost]
  | cons i s ih =>
    rw [cost_cons,List.filter_cons]
    by_cases h : 0 < (x i).val.length
    · rw [ite_eq_left (show active x i = true from decide_eq_true h),List.length_cons,cost_cons]
      omega
    · have hi : active x i ≠ true := fun e => h (of_decide_eq_true e)
      rw [ite_eq_right hi]
      omega

private def mask (x : Out I A d) (y : Out I B d) : Out I B d :=
  fun i => if active x i then y i else ⟨[],Nat.zero_le _⟩

private theorem mask_cost (s : List I) (x : Out I A d) (y : Out I B d) :
    cost s (mask x y) = cost (s.filter (active x)) y := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    rw [cost_cons,List.filter_cons,ih]
    by_cases h : active x i = true <;> simp [mask,h,cost_cons]

/-- A failed comparison survives on the support of the attacking outage. -/
theorem upper (s : List I) (nd : s.Nodup) (f : P → I → A) (g : P → I → B)
    (bad : Fails d K s f g) :
    ∃ t : List I, t ⊆ s ∧ t.Nodup ∧ t.length ≤ K ∧ Fails d K t f g := by
  obtain ⟨x,hx,hit,no⟩ := (failure_iff _ _ _).mp bad
  obtain ⟨small,eq⟩ := support s x
  refine ⟨s.filter (active x),fun _ h => (List.mem_filter.mp h).1,nd.filter _,Nat.le_trans small hx,?_⟩
  have onSite (q : P) (i : I) (h : f q i ∈ (x i).val) : active x i = true :=
    decide_eq_true (List.length_pos_of_mem h)
  apply (failure_iff _ _ _).mpr
  refine ⟨x,eq ▸ hx,?_,?_⟩
  · intro q
    obtain ⟨i,hi,h⟩ := hit q
    exact ⟨i,List.mem_filter.mpr ⟨hi,onSite q i h⟩,h⟩
  · rintro ⟨y,hy,sub⟩
    apply no
    refine ⟨mask x y,by rwa [mask_cost],?_⟩
    intro q i hi h
    have a := onSite q i h
    simpa [mask,a] using sub q i (List.mem_filter.mpr ⟨hi,a⟩) h

/-- The new menu uses one option everywhere. The old menu separates
plan zero at site zero and uses one option elsewhere. -/
def uniform (_ : Fin p) (_ : Nat) : Nat := 0

def split (q : Fin p) (i : Nat) : Nat := if i = 0 ∧ q.val = 0 then 1 else 0

private def cover (hd : 2 ≤ d) : Out Nat Nat d :=
  fun i => if i = 0 then ⟨[0,1],hd⟩ else ⟨[0],by simp; omega⟩

private theorem covers (hd : 2 ≤ d) (q : Fin p) (i : Nat) :
    split q i ∈ (cover hd i).val := by
  by_cases h : i = 0 <;> simp [cover,split,h] <;> omega

theorem localCover (hd : 2 ≤ d) (i : Nat) :
    Local d (fun q : Fin p => uniform q i) (fun q => split q i) :=
  fun _ _ => ⟨(cover hd i).val,(cover hd i).property,fun q _ => covers hd q i⟩

private theorem cover_cost (hd : 2 ≤ d) (s : List Nat) (nd : s.Nodup) :
    cost s (cover hd) = s.length + (if 0 ∈ s then 1 else 0) := by
  induction s with
  | nil => simp [cost]
  | cons i s ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    rw [cost_cons,ih rest]
    by_cases h : i = 0
    · subst i
      simp [cover,fresh,Nat.add_comm]
      omega
    · simp [cover,h,Ne.symm h]
      omega

private theorem least_cover (hd : 2 ≤ d) (hp : 2 ≤ p) (s : List Nat) (y : Out Nat Nat d)
    (all : ∀ q : Fin p, ∀ i ∈ s, split q i ∈ (y i).val) :
    cost s (cover hd) ≤ cost s y := by
  apply cost_mono
  intro i hi
  have z : 0 ∈ (y i).val := by simpa [split] using all ⟨1,by omega⟩ i hi
  by_cases h : i = 0
  · subst i
    have o : 1 ∈ (y 0).val := by simpa [split] using all ⟨0,by omega⟩ 0 hi
    have sub : [0,1] ⊆ (y 0).val := by
      intro b hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
      rcases hb with rfl|rfl <;> assumption
    exact (show ([0,1] : List Nat).Nodup by decide).length_le_of_subset sub
  · have pos := List.length_pos_of_mem z
    simp [cover,h]
    omega

private theorem one_each (hd : 2 ≤ d) (s : List Nat) :
    cost s (fun _ => (⟨[0],Nat.le_trans (by decide : 1 ≤ 2) hd⟩ :
      {l : List Nat // l.length ≤ d})) = s.length := by
  induction s with
  | nil => rfl
  | cons i s ih => rw [cost_cons,ih]; simp [Nat.add_comm]

/-- On the split example every restriction of at most K sites has
an exact test. A failure needs K sites including the exceptional site. -/
theorem split_iff (hd : 2 ≤ d) (hp : 2 ≤ p) (s : List Nat) (nd : s.Nodup)
    (room : s.length ≤ K) :
    Fails d K s (uniform (p := p)) split ↔ s.length = K ∧ 0 ∈ s := by
  rw [failure_iff]
  have eq := cover_cost hd s nd
  constructor
  · rintro ⟨x,_,_,no⟩
    have h : ¬ cost s (cover hd) ≤ K := fun le =>
      no ⟨cover hd,le,fun q i _ _ => covers hd q i⟩
    split at eq
    · exact ⟨by omega,by assumption⟩
    · omega
  · rintro ⟨rfl,h⟩
    let x : Out Nat Nat d := fun _ => ⟨[0],by simp; omega⟩
    refine ⟨x,Nat.le_of_eq (one_each hd s),fun _ => ⟨0,h,by simp [x,uniform]⟩,?_⟩
    rintro ⟨y,hy,sub⟩
    have low := least_cover hd hp s y (fun q i hi => sub q i hi (by simp [x,uniform]))
    rw [ite_eq_left h] at eq
    omega

/-- The support bound is best possible for every positive shared budget,
every local cap at least two and every roster of at least two labels. -/
theorem sharp (hd : 2 ≤ d) (hp : 2 ≤ p) (hK : 0 < K) :
    Fails d K (List.range K) (uniform (p := p)) split ∧
    (∀ t : List Nat, t.Nodup → t.length < K → ¬ Fails d K t (uniform (p := p)) split) ∧
    ∀ i, Local d (fun q : Fin p => uniform q i) (fun q => split q i) := by
  refine ⟨?_,?_,localCover hd⟩
  · exact (split_iff hd hp _ List.nodup_range (by simp)).mpr
      ⟨List.length_range,List.mem_range.mpr hK⟩
  · intro t nd small bad
    exact Nat.ne_of_lt small ((split_iff hd hp t nd (Nat.le_of_lt small)).mp bad).1

end Warning.SharedCap
