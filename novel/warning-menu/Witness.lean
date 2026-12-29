import Warning

namespace Warning.Witness
variable {I A B P : Type} {d : Nat}

abbrev Out (I A : Type) (d : Nat) := Attack (fun _ : I => d) A

def restricted (d : Nat) (s : List I) (f : P → I → A)
    (x : Out I A d) : Damage P I := fun p i => i ∈ s ∧ f p i ∈ (x i).val

/-- A failed comparison over rules accepting every undamaged plan. -/
def Fails (d : Nat) (s : List I) (f : P → I → A) (g : P → I → B) : Prop :=
  ¬ ∀ R, Down R → (∀ p, R p (fun _ => False)) →
    Works (restricted d s g) R → Works (restricted d s f) R

def Critical (d : Nat) (f : P → I → A) (g : P → I → B)
    (i : I) (l : List A) : Prop :=
  ¬ ∃ r : List B, r.length ≤ d ∧ ∀ p, f p i ∈ l → g p i ∈ r

theorem failure_iff (s : List I) (f : P → I → A) (g : P → I → B) :
    Fails d s f g ↔ ∃ x : Out I A d,
      (∀ p, ∃ i ∈ s, f p i ∈ (x i).val) ∧ ∃ i ∈ s, Critical d f g i (x i).val := by
  classical
  unfold Fails
  rw [liveComparison]
  constructor
  · intro bad
    apply Classical.byContradiction
    intro no
    apply bad
    intro x hit
    have choice (i : I) : ∃ r : {l : List B // l.length ≤ d},
        ∀ p, restricted d s f x p i → i ∈ s ∧ g p i ∈ r.val := by
      by_cases hi : i ∈ s
      · have hn : ¬ Critical d f g i (x i).val := fun h => no ⟨x,hit,i,hi,h⟩
        obtain ⟨r,hr,sub⟩ := Classical.byContradiction hn
        exact ⟨⟨r,hr⟩,fun p hp => ⟨hi,sub p hp.2⟩⟩
      · exact ⟨⟨[],Nat.zero_le _⟩,fun _ hp => False.elim (hi hp.1)⟩
    exact ⟨fun i => Classical.choose (choice i),fun p i => Classical.choose_spec (choice i) p⟩
  · rintro ⟨x,hit,i,hi,crit⟩ h
    obtain ⟨y,sub⟩ := h x hit
    exact crit ⟨(y i).val,(y i).property,fun p hp => (sub p i ⟨hi,hp⟩).2⟩

private theorem assign (d : Nat) (f : P → I → A) (s : List I) (nd : s.Nodup)
    (plans : List P) (cap : plans.length ≤ s.length * d) :
    ∃ x : Out I A d, ∀ p ∈ plans, ∃ i ∈ s, f p i ∈ (x i).val := by
  classical
  induction s generalizing plans with
  | nil =>
    have h : plans = [] := List.eq_nil_of_length_eq_zero (by simpa using cap)
    exact ⟨fun _ => ⟨[],Nat.zero_le _⟩,by simp [h]⟩
  | cons i t ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    rw [List.length_cons,Nat.succ_mul] at cap
    obtain ⟨x,hx⟩ := ih rest (plans.drop d) (by rw [List.length_drop]; omega)
    let r := (plans.take d).map (fun p => f p i)
    have hr : r.length ≤ d := by simp [r]; omega
    refine ⟨fun j => if j = i then ⟨r,hr⟩ else x j, ?_⟩
    intro p hp
    rw [← List.take_append_drop d plans] at hp
    rcases List.mem_append.mp hp with left|right
    · exact ⟨i,by simp,by simp only [ite_true]; exact List.mem_map.mpr ⟨p,left,rfl⟩⟩
    · obtain ⟨j,hj,m⟩ := hx p right
      have ne : j ≠ i := fun e => fresh (e ▸ hj)
      exact ⟨j,List.mem_cons.mpr (.inr hj),by simpa [ne] using m⟩

private theorem splitCount (l : List P) (u : P → Bool) :
    (l.filter u).length + (l.filter (fun p => !(u p))).length = l.length := by
  induction l with
  | nil => rfl
  | cons p t ih => cases h : u p <;> simp [h] <;> omega


/-- One locally impossible attack hits at least d+1 labels. The remaining
labels fit in n additional sites. -/
theorem extend {p n : Nat} (s : List I) (nd : s.Nodup) (room : n+1 ≤ s.length)
    (f : Fin p → I → A) (g : Fin p → I → B) (i : I) (hi : i ∈ s)
    (l : List A) (hl : l.length ≤ d) (crit : Critical d f g i l)
    (cap : p ≤ (n+1)*d+1) :
    ∃ t : List I, t ⊆ s ∧ t.Nodup ∧ t.length = n+1 ∧ Fails d t f g := by
  classical
  let u := fun q => decide (f q i ∈ l)
  let all := List.finRange p
  let marked := all.filter u
  let rest := all.filter (fun q => !(u q))
  have many : d < marked.length := by
    apply Nat.lt_of_not_ge
    intro small
    apply crit
    refine ⟨marked.map (fun q => g q i),by simpa using small,?_⟩
    intro q hq
    exact List.mem_map.mpr ⟨q,List.mem_filter.mpr ⟨List.mem_finRange q,decide_eq_true hq⟩,rfl⟩
  have totalLen : marked.length + rest.length = p := by
    rw [show marked.length + rest.length = all.length from splitCount all u]
    exact List.length_finRange
  rw [Nat.succ_mul] at cap
  let other := (s.erase i).take n
  have sl : other.Sublist (s.erase i) := List.take_sublist _ _
  have fresh : i ∉ other := fun h => nd.not_mem_erase (sl.subset h)
  have sub : other.Sublist s := sl.trans List.erase_sublist
  have size : other.length = n := by
    unfold other
    rw [List.length_take,List.length_erase]
    simp only [hi,ite_true]
    omega
  have dn := nd.sublist sub
  obtain ⟨x,hx⟩ := assign d f other dn rest (by rw [size]; omega)
  refine ⟨i::other,?_,List.nodup_cons.mpr ⟨fresh,dn⟩,by simp [size],?_⟩
  · intro j hj
    exact (List.mem_cons.mp hj).elim (fun h => h.symm ▸ hi) (fun h => sub.subset h)
  · apply (failure_iff _ _ _).mpr
    let y : Out I A d := fun j => if j = i then ⟨l,hl⟩ else x j
    refine ⟨y,?_,i,by simp,by simpa [y] using crit⟩
    intro q
    by_cases hq : f q i ∈ l
    · exact ⟨i,by simp,by simpa [y] using hq⟩
    · have mem : q ∈ rest := List.mem_filter.mpr ⟨List.mem_finRange q,by simp [u,hq]⟩
      obtain ⟨j,hj,h⟩ := hx q mem
      have ne : j ≠ i := fun e => fresh (e ▸ hj)
      exact ⟨j,List.mem_cons.mpr (.inr hj),by simpa [y,ne] using h⟩

def bound (p d : Nat) := (p+d-2)/d

theorem bound_le {p n : Nat} (hd : 0 < d) (hp : 2 ≤ p) :
    bound p d ≤ n ↔ p ≤ n*d+1 := by
  unfold bound
  rw [Nat.div_le_iff_le_mul hd]
  omega

theorem upper {p : Nat} (hd : 0 < d) (hp : d < p) (s : List I) (nd : s.Nodup)
    (f : Fin p → I → A) (g : Fin p → I → B) (bad : Fails d s f g) :
    ∃ t : List I, t ⊆ s ∧ t.Nodup ∧ t.length ≤ bound p d ∧ Fails d t f g := by
  by_cases small : s.length ≤ bound p d
  · exact ⟨s,fun _ h => h,nd,small,bad⟩
  obtain ⟨x,_,i,hi,crit⟩ := (failure_iff _ _ _).mp bad
  have cap := (bound_le (p := p) hd (by omega)).mp (Nat.le_refl _)
  cases e : bound p d with
  | zero => rw [e,Nat.zero_mul] at cap; omega
  | succ n =>
    rw [e] at cap
    obtain ⟨t,sub,dt,len,h⟩ := extend s nd (by omega : n+1 ≤ s.length) f g i hi
      (x i).val (x i).property crit cap
    exact ⟨t,sub,dt,by omega,h⟩

def merged (q : Fin p) (_ : I) : Nat := q.val - 1
def distinct (q : Fin p) (_ : I) : Nat := q.val

private theorem unionBound (s : List I) (x : Out I Nat d) :
    (s.flatMap (fun i => (x i).val)).length ≤ s.length*d := by
  induction s with
  | nil => simp
  | cons i s ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have h : (x i).val.length ≤ d := (x i).property
    omega

/-- With the same pair merged at every site, an attack covering all
plans must cover each of p−1 distinct option identifiers. -/
theorem necessary {p : Nat} (hd : 0 < d) (hp : d < p) (s : List I)
    (bad : Fails d s (merged (p := p)) distinct) : bound p d ≤ s.length := by
  obtain ⟨x,hit,_⟩ := (failure_iff _ _ _).mp bad
  have sub : List.range (p-1) ⊆ s.flatMap (fun i => (x i).val) := by
    intro a ha
    have h := List.mem_range.mp ha
    obtain ⟨i,hi,mem⟩ := hit ⟨a+1,by omega⟩
    exact List.mem_flatMap.mpr ⟨i,hi,by simpa [merged] using mem⟩
  have lo := List.nodup_range.length_le_of_subset sub
  rw [List.length_range] at lo
  have up := unionBound s x
  apply (bound_le hd (by omega)).mpr
  omega

theorem sharp {p : Nat} (hd : 0 < d) (hp : d < p) :
    let s := List.range (bound p d)
    Fails d s (merged (p := p)) distinct ∧
    ∀ t : List Nat, t.length < bound p d → ¬ Fails d t (merged (p := p)) distinct := by
  refine ⟨?_,fun t ht h => Nat.not_le_of_lt ht (necessary hd hp t h)⟩
  have cap := (bound_le (p := p) hd (by omega)).mp (Nat.le_refl _)
  have crit : Critical d (merged (p := p)) distinct (0 : Nat) (List.range d) := by
    rintro ⟨r,hr,sub⟩
    have small : List.range (d+1) ⊆ r := by
      intro a ha
      have h := List.mem_range.mp ha
      exact sub ⟨a,by omega⟩ (List.mem_range.mpr (by simp [merged]; omega))
    have := List.nodup_range.length_le_of_subset small
    rw [List.length_range] at this
    omega
  cases e : bound p d with
  | zero => rw [e,Nat.zero_mul] at cap; omega
  | succ n =>
    rw [e] at cap
    obtain ⟨t,sub,_,_,h⟩ := extend (List.range (n+1)) List.nodup_range
      (by simp : n+1 ≤ (List.range (n+1)).length) _ _ 0 (by simp)
      (List.range d) (by simp) crit cap
    obtain ⟨x,hit,i,hi,cr⟩ := (failure_iff _ _ _).mp h
    apply (failure_iff _ _ _).mpr
    refine ⟨x,?_,i,sub hi,cr⟩
    intro q
    obtain ⟨j,hj,hh⟩ := hit q
    exact ⟨j,sub hj,hh⟩
end Warning.Witness
