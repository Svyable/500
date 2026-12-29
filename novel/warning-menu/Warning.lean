import Std

/-!
A warning selects one plan after the outage is known. Each plan has a
downward-closed family of acceptable sets of failed sites. Disabled plans
are allowed. The comparison quantifies over all such specifications.
-/
namespace Warning
variable {P I A B X Y : Type}

abbrev Damage (P I : Type) := P → I → Prop
abbrev Rule (P I : Type) := P → (I → Prop) → Prop

def Down (R : Rule P I) : Prop :=
  ∀ p s t, (∀ i, s i → t i) → R p t → R p s

def Works (F : X → Damage P I) (R : Rule P I) : Prop :=
  ∀ x, ∃ p, R p (F x p)

def Better (F : X → Damage P I) (G : Y → Damage P I) : Prop :=
  ∀ R, Down R → Works G R → Works F R

/-- A single obstruction test detects a missing simulation, even for correlated outages. -/
theorem comparison (F : X → Damage P I) (G : Y → Damage P I) :
    Better F G ↔ ∀ x, ∃ y, ∀ p i, F x p i → G y p i := by
  constructor
  · intro h x
    apply Classical.byContradiction
    intro bad
    let R : Rule P I := fun p s => ¬ ∀ i, F x p i → s i
    have down : Down R := fun _ _ _ sub ok all => ok fun i hi => sub i (all i hi)
    have good : Works G R := by
      intro y
      apply Classical.byContradiction
      intro no
      exact bad ⟨y, fun p => Classical.byContradiction fun hn => no ⟨p, hn⟩⟩
    obtain ⟨p,hp⟩ := h R down good x
    exact hp fun _ hi => hi
  · intro sim R down good x
    obtain ⟨y,hy⟩ := sim x
    obtain ⟨p,hp⟩ := good y
    exact ⟨p, down p _ _ (hy p) hp⟩

abbrev Attack (d : I → Nat) (A : Type) := (i : I) → {l : List A // l.length ≤ d i}

def damage (d : I → Nat) (f : P → I → A) (x : Attack d A) : Damage P I :=
  fun p i => f p i ∈ (x i).val

def Saturated (d : Nat) (g : P → B) : Prop :=
  ∃ l : List B, l.length ≤ d ∧ ∀ p, g p ∈ l

def Refines (f : P → A) (g : P → B) : Prop :=
  ∀ p q, f p = f q → g p = g q

def Local (d : Nat) (f : P → A) (g : P → B) : Prop :=
  ∀ l : List A, l.length ≤ d → ∃ r : List B, r.length ≤ d ∧ ∀ p, f p ∈ l → g p ∈ r

private theorem translate (f : P → A) (g : P → B) (h : Refines f g)
    (l : List A) : ∃ r : List B, r.length ≤ l.length ∧ ∀ p, f p ∈ l → g p ∈ r := by
  induction l with
  | nil => exact ⟨[], Nat.le_refl _, by simp⟩
  | cons a l ih =>
    obtain ⟨r,hr,sub⟩ := ih
    by_cases hit : ∃ q, f q = a
    · obtain ⟨q,hq⟩ := hit
      refine ⟨g q :: r, Nat.succ_le_succ hr, fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with he|he
      · exact List.mem_cons.mpr (.inl (h p q (he.trans hq.symm)))
      · exact List.mem_cons.mpr (.inr (sub p he))
    · refine ⟨r, Nat.le.step hr, fun p hp => sub p ?_⟩
      exact (List.mem_cons.mp hp).resolve_left fun e => hit ⟨p,e⟩

-- A collision buys the attacker one extra distinct old option.
private theorem grow {d : Nat} {f : P → A} {g : P → B}
    (ns : ¬ Saturated d g) (n : Nat) (hn : n ≤ d)
    (l : List A) (r : List B) (sz : r.length = l.length + 1)
    (fit : r.length + n = d+1) (nd : r.Nodup)
    (hit : ∀ b ∈ r, ∃ p, g p = b ∧ f p ∈ l) :
    ∃ s : List A, ∃ t : List B, s.length = d ∧ t.length = d+1 ∧ t.Nodup ∧
      ∀ b ∈ t, ∃ p, g p = b ∧ f p ∈ s := by
  induction n generalizing l r with
  | zero => exact ⟨l,r,by omega,by omega,nd,hit⟩
  | succ n ih =>
    have hx : ∃ p, g p ∉ r := by
      apply Classical.byContradiction
      intro no
      exact ns ⟨r,by omega,fun p => Classical.byContradiction fun hn' => no ⟨p,hn'⟩⟩
    obtain ⟨p,hp⟩ := hx
    apply ih (by omega) (f p :: l) (g p :: r) (by simp; omega) (by simp; omega)
      (List.nodup_cons.mpr ⟨hp,nd⟩)
    intro b hb
    rcases List.mem_cons.mp hb with e|e
    · exact ⟨p,e.symm,by simp⟩
    · obtain ⟨q,hq,hq'⟩ := hit b e
      exact ⟨q,hq,List.mem_cons.mpr (.inr hq')⟩

theorem localCriterion (d : Nat) (f : P → A) (g : P → B) :
    Local d f g ↔ d = 0 ∨ Saturated d g ∨ Refines f g := by
  constructor
  · intro sim
    by_cases hz : d = 0
    · exact .inl hz
    by_cases hs : Saturated d g
    · exact .inr (.inl hs)
    refine .inr (.inr ?_)
    intro p q eq
    apply Classical.byContradiction
    intro ne
    have seed : ∀ b ∈ [g p,g q], ∃ u, g u = b ∧ f u ∈ [f p] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro b (rfl|rfl)
      · exact ⟨p,rfl,rfl⟩
      · exact ⟨q,rfl,eq.symm⟩
    obtain ⟨s,t,ls,lt,nd,h⟩ := grow hs (d-1) (by omega) [f p] [g p,g q]
      rfl (by simp; omega) (by simp [ne]) seed
    obtain ⟨r,hr,sub⟩ := sim s (by omega)
    have hle := nd.length_le_of_subset (l₂ := r) (by
      intro b hb
      obtain ⟨u,rfl,hu⟩ := h b hb
      exact sub u hu)
    omega
  · rintro (rfl|⟨r,h,all⟩|refine') l hl
    · have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
      exact ⟨[],by simp,by simp [this]⟩
    · exact ⟨r,h,fun p _ => all p⟩
    · obtain ⟨r,hr,sub⟩ := translate f g refine' l
      exact ⟨r,Nat.le_trans hr hl,sub⟩

/-- Exact replacement test for independent outages with heterogeneous budgets. -/
theorem replacement (d : I → Nat) (f : P → I → A) (g : P → I → B) :
    Better (damage d f) (damage d g) ↔ ∀ i, d i = 0 ∨
      Saturated (d i) (fun p => g p i) ∨ Refines (fun p => f p i) (fun p => g p i) := by
  rw [comparison]
  constructor
  · intro sim i
    apply (localCriterion _ _ _).mp
    intro l hl
    let x : Attack d A := fun j =>
      if h : l.length ≤ d j then ⟨l,h⟩ else ⟨[],Nat.zero_le _⟩
    obtain ⟨y,hy⟩ := sim x
    refine ⟨(y i).val,(y i).property,fun p hp => hy p i ?_⟩
    simpa [damage,x,hl] using hp
  · intro h x
    have hx (i : I) : ∃ r : {l : List B // l.length ≤ d i},
        ∀ p, damage d f x p i → g p i ∈ r.val := by
      obtain ⟨l,hl,sub⟩ := (localCriterion _ _ _).mpr (h i) (x i).val (x i).property
      exact ⟨⟨l,hl⟩,sub⟩
    exact ⟨fun i => Classical.choose (hx i), fun p i => Classical.choose_spec (hx i) p⟩

/-- With one outage per site, distinct options reduce all safety specifications
to partitioning sites among plan labels. -/
theorem partitionTest [Nonempty P] (f : P → I → A)
    (inj : ∀ i, Function.Injective (fun p => f p i))
    (R : Rule P I) (down : Down R) :
    Works (damage (fun _ => 1) f) R ↔ ∀ a : I → P, ∃ p, R p (fun i => a i = p) := by
  constructor
  · intro h a
    obtain ⟨p,hp⟩ := h (fun i => ⟨[f (a i) i],Nat.le_refl 1⟩)
    exact ⟨p,down p _ _ (by intro i hi; simp [damage,hi]) hp⟩
  · intro h x
    have hx (i : I) : ∃ q, ∀ p, damage (fun _ => 1) f x p i → q = p := by
      by_cases hit : ∃ q, f q i ∈ (x i).val
      · obtain ⟨q,hq⟩ := hit
        refine ⟨q,fun p hp => inj i ?_⟩
        change f q i = f p i
        change f p i ∈ (x i).val at hp
        have hl : (x i).val.length ≤ 1 := (x i).property
        generalize (x i).val = l at hq hp hl
        cases l with
        | nil => simp at hp
        | cons a l =>
          have he : l = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
          simp [he] at hp hq
          exact hq.trans hp.symm
      · exact ⟨Classical.choice (inferInstance : Nonempty P),fun p hp => False.elim (hit ⟨p,hp⟩)⟩
    obtain ⟨p,hp⟩ := h (fun i => Classical.choose (hx i))
    exact ⟨p,down p _ _ (fun i => Classical.choose_spec (hx i) p) hp⟩

/-- When every plan is acceptable undamaged, only attacks hitting every
plan need to be simulated. -/
theorem liveComparison (F : X → Damage P I) (G : Y → Damage P I) :
    (∀ R, Down R → (∀ p, R p (fun _ => False)) → Works G R → Works F R) ↔
    ∀ x, (∀ p, ∃ i, F x p i) → ∃ y, ∀ p i, F x p i → G y p i := by
  constructor
  · intro h x hit
    apply Classical.byContradiction
    intro bad
    let R : Rule P I := fun p s => ¬ ∀ i, F x p i → s i
    have down : Down R := fun _ _ _ sub ok all => ok fun i hi => sub i (all i hi)
    have live : ∀ p, R p (fun _ => False) := by
      intro p all
      obtain ⟨i,hi⟩ := hit p
      exact all i hi
    have good : Works G R := by
      intro y
      apply Classical.byContradiction
      intro no
      exact bad ⟨y, fun p => Classical.byContradiction fun hn => no ⟨p, hn⟩⟩
    obtain ⟨p,hp⟩ := h R down live good x
    exact hp fun _ hi => hi
  · intro sim R down live good x
    by_cases hit : ∀ p, ∃ i, F x p i
    · obtain ⟨y,hy⟩ := sim x hit
      obtain ⟨p,hp⟩ := good y
      exact ⟨p,down p _ _ (hy p) hp⟩
    · apply Classical.byContradiction
      intro no
      exact hit fun p => Classical.byContradiction fun hn =>
        no ⟨p,down p _ _ (fun i hi => hn ⟨i,hi⟩) (live p)⟩

/-- The controller observes the outage, then selects a plan.
Both a policy bound and a matching adversarial witness are required. -/
def Sharp (loss : X → P → Nat) (b : Nat) : Prop :=
  (∀ x, ∃ p, loss x p ≤ b) ∧ (∃ x, ∀ p, b ≤ loss x p)

theorem budget {loss : X → P → Nat} {b : Nat} (h : Sharp loss b) (c : Nat) :
    (∀ x, ∃ p, loss x p ≤ c) ↔ b ≤ c := by
  constructor
  · intro ok
    obtain ⟨x,hx⟩ := h.2
    obtain ⟨p,hp⟩ := ok x
    exact Nat.le_trans (hx p) hp
  · intro le x
    obtain ⟨p,hp⟩ := h.1 x
    exact ⟨p,Nat.le_trans hp le⟩

def total (loss : X → P → Nat) (xs : Fin n → X) (ps : Fin n → P) : Nat :=
  ((List.finRange n).map fun i => loss (xs i) (ps i)).sum

private theorem sumBound {α : Type} (s : List α) (f g : α → Nat) (le : ∀ i, f i ≤ g i) :
    (s.map f).sum ≤ (s.map g).sum := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons i l ih => simp only [List.map_cons,List.sum_cons]; exact Nat.add_le_add (le i) ih

private theorem constantSum {α : Type} (s : List α) (b : Nat) :
    (s.map fun _ => b).sum = s.length*b := by
  induction s with
  | nil => simp
  | cons i l ih => simp [ih,Nat.succ_mul,Nat.add_comm]

theorem repeatSharp {loss : X → P → Nat} {b : Nat} (h : Sharp loss b) (n : Nat) :
    Sharp (total (n := n) loss) (n*b) := by
  have hc := constantSum (List.finRange n) b
  rw [List.length_finRange] at hc
  constructor
  · intro xs
    let ps := fun i => Classical.choose (h.1 (xs i))
    exact ⟨ps, Nat.le_trans (sumBound _ _ (fun _ => b)
      (fun i => Classical.choose_spec (h.1 (xs i)))) (Nat.le_of_eq hc)⟩
  · obtain ⟨x,hx⟩ := h.2
    exact ⟨fun _ => x, fun ps => Nat.le_trans (Nat.le_of_eq hc.symm)
      (sumBound _ _ _ (fun i => hx (ps i)))⟩

end Warning
