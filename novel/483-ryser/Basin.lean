import Detour

namespace Ryser.Exchange
variable {n : Nat} {L : Square n} {p t q : Order n}

/-- A set of nonterminal states closed under every legal move that
    does not increase distance to t. No such move reduces distance. -/
structure Basin (L : Square n) (t : Order n) (S : Order n → Prop) : Prop where
  valid : ∀ p, S p → Valid p
  live : ∀ p, S p → (holes L p).length ≠ 0
  cap : ∀ p, S p → (holes L p).length ≤ 2
  block : ∀ p, S p → Blocked L p t
  closed : ∀ p, S p → ∀ i j, (holes L (swap p i j)).length ≤ 2 →
    (diff (swap p i j) t).length ≤ (diff p t).length → S (swap p i j)

def Locked (L : Square n) (p t : Order n) : Prop :=
  ∃ S, Basin L t S ∧ S p

theorem Locked.block (h : Locked L p t) : Blocked L p t := by
  obtain ⟨_,b,e⟩ := h
  exact b.block _ e

theorem Locked.next (h : Locked L p t) (i j : Fin n)
    (cap : (holes L (swap p i j)).length ≤ 2)
    (le : (diff (swap p i j) t).length ≤ (diff p t).length) :
    Locked L (swap p i j) t := by
  obtain ⟨S,b,e⟩ := h
  exact ⟨S,b,b.closed _ e i j cap le⟩

theorem Locked.size (h : Locked L p t) (tr : Transversal L (cols t)) :
    (holes L p).length = 2 ∧ 6 ≤ (diff p t).length := by
  obtain ⟨_,b,e⟩ := h
  exact minimum_distance (b.valid _ e) tr (b.cap _ e) (b.live _ e) (b.block _ e)

end Ryser.Exchange

namespace Ryser.Exchange
variable {n : Nat} {L : Square n} {p t : Order n}

/-- A terminating repair respecting both the hole ceiling and
    nonincreasing distance to a fixed target. -/
inductive Descent (L : Square n) (t : Order n) : Order n → Prop
  | done {p : Order n} (tr : Transversal L (cols p)) : Descent L t p
  | step {p : Order n} (v : Valid p) (cap : (holes L p).length ≤ 2)
      (i j : Fin n) (ne : i ≠ j)
      (le : (diff (swap p i j) t).length ≤ (diff p t).length)
      (tail : Descent L t (swap p i j)) : Descent L t p

theorem Descent.repair (h : Descent L t p) : ∃ d, Repair L p d := by
  induction h with
  | done tr => exact ⟨0,.done tr⟩
  | step v cap i j ne _ _ ih =>
    obtain ⟨d,r⟩ := ih
    exact ⟨d+1,.step v cap i j ne r⟩

theorem Locked.no_descent (lock : Locked L p t) : ¬ Descent L t p := by
  intro path
  induction path with
  | done tr =>
    obtain ⟨_,b,e⟩ := lock
    exact b.live _ e (clear tr)
  | @step q _ _ i j _ le tail ih =>
    have cap : (holes L (swap q i j)).length ≤ 2 := by
      cases tail with
      | done tr => rw [clear tr]; decide
      | step _ c _ _ _ _ _ => exact c
    exact ih (lock.next i j cap le)

theorem basin_criterion (L : Square n) (t : Order n) :
    (∀ p, Valid p → (holes L p).length ≤ 2 → Descent L t p) ↔
    ∀ p, ¬ Locked L p t := by
  constructor
  · rintro allP p ⟨S,b,h⟩
    exact Locked.no_descent (p := p) (t := t) (L := L) ⟨S,b,h⟩ (allP p (b.valid p h) (b.cap p h))
  intro no p v cap
  generalize hd : (diff p t).length = d
  induction d using Nat.strongRecOn generalizing p with
  | ind d ih =>
    apply Classical.byContradiction
    intro fail
    let S := fun q => Valid q ∧ (holes L q).length ≤ 2 ∧
      (diff q t).length = d ∧ ¬ Descent L t q
    have move (q) (h : S q) (i j) (le : (diff (swap q i j) t).length ≤ (diff q t).length) :
        ¬ Descent L t (swap q i j) := by
      intro tail
      by_cases e : i = j
      · subst j
        have same : swap q i i = q := by
          funext a; by_cases ai : a = i <;> simp [swap,ai]
        rw [same] at tail
        exact h.2.2.2 tail
      exact h.2.2.2 (.step h.1 h.2.1 i j e le tail)
    have block (q) (h : S q) : Blocked L q t := by
      intro i j ok
      apply Nat.le_of_not_lt
      intro lt
      exact move q h i j (Nat.le_of_lt lt)
        (ih (diff (swap q i j) t).length (by have := h.2.2.1; omega) _ (swap_valid h.1 i j) ok rfl)
    apply no p
    refine ⟨S,⟨fun _ h => h.1,fun _ h zero => h.2.2.2 (.done (all_hit h.1 zero)),
      fun _ h => h.2.1,block,?_⟩,v,cap,hd,fail⟩
    intro q h i j ok le
    exact ⟨swap_valid h.1 i j,ok,(Nat.le_antisymm le (block q h i j ok)).trans h.2.2.1,
      move q h i j le⟩
end Ryser.Exchange
