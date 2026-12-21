import Init

namespace Trifference.Binary
set_option maxHeartbeats 1000000

def Apart {α : Type} (x y z : α) := x ≠ y ∧ x ≠ z ∧ y ≠ z

/-- Index all distinct words by Fin k, allowing unused alphabet symbols. -/
def Realizes (n q k : Nat) : Prop :=
  ∃ (a : Fin k → Fin 2) (b : Fin k → Fin n) (c : Fin k → Fin q),
    (∀ i j, a i = a j → b i = b j → c i = c j → i = j) ∧
    ∀ i j l, Apart i j l → Apart (a i) (a j) (a l) ∨
      Apart (b i) (b j) (b l) ∨ Apart (c i) (c j) (c l)

private def skip (p x : Nat) := if x < p then x else x - 1

private theorem cap {k n : Nat} (f : Fin k → Nat) (bd : ∀ i, f i < n)
    (inj : ∀ i j, f i = f j → i = j) : k ≤ n := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    have h := bd (Fin.last k)
    have aux (i : Fin k) : f i.castSucc ≠ f (Fin.last k) := by
      intro e
      have := inj _ _ e
      have hh : i.val = k := congrArg Fin.val this
      omega
    have t := ih (n := n-1) (fun i => skip (f (Fin.last k)) (f i.castSucc))
      (by intro i; have := aux i; have := bd i.castSucc; unfold skip; split <;> omega)
      (by
        intro i j eq
        have := aux i
        have := aux j
        have same : f i.castSucc = f j.castSucc := by unfold skip at eq; split at eq <;> split at eq <;> omega
        have := inj _ _ same
        exact Fin.ext (congrArg (fun z : Fin (k+1) => z.val) this))
    omega

private def UniqueAt {k n : Nat} (b : Fin k → Fin n) (i : Fin k) :=
  ∀ j, b i = b j → i = j

private theorem reserve {k n : Nat} {b : Fin k → Fin n}
    (h : ¬ ∀ i, UniqueAt b i) :
    ∃ p : Fin n, ∀ i, UniqueAt b i → b i ≠ p := by
  apply Classical.byContradiction
  intro bad
  apply h
  intro i j eq
  apply Classical.byContradiction
  intro ne
  apply bad
  refine ⟨b i, fun l u e => ?_⟩
  exact ne ((u i e).symm.trans (u j (e.trans eq)))

theorem upper {n q k : Nat} (hn : 2 ≤ n) (hq : 2 ≤ q) (h : Realizes n q k) :
    k ≤ n+q-2 := by
  classical
  obtain ⟨a,b,c,_,sep⟩ := h
  by_cases small : k ≤ 2
  · omega
  have pair (i j : Fin k) (ne : i ≠ j) : b i ≠ b j ∨ c i ≠ c j := by
    have other : ∃ l : Fin k, i ≠ l ∧ j ≠ l := by
      by_cases t : i.val ≠ 0 ∧ j.val ≠ 0
      · exact ⟨⟨0,by omega⟩,by simp [Fin.ext_iff]; omega⟩
      by_cases u : i.val ≠ 1 ∧ j.val ≠ 1
      · exact ⟨⟨1,by omega⟩,by simp [Fin.ext_iff]; omega⟩
      exact ⟨⟨2,by omega⟩,by simp [Fin.ext_iff]; omega⟩
    obtain ⟨l,s,t⟩ := other
    rcases sep i j l ⟨ne,s,t⟩ with d|d|d
    · unfold Apart at d; omega
    · exact .inl d.1
    · exact .inr d.1
  have unique (i : Fin k) (u : ¬ UniqueAt b i) : UniqueAt c i := by
    intro j eq
    apply Classical.byContradiction
    intro ne
    have diff := (pair i j ne).resolve_right (fun e => e eq)
    apply u
    intro l same
    apply Classical.byContradiction
    intro il
    have jl : j ≠ l := fun e => diff (e.symm ▸ same)
    rcases sep i j l ⟨ne,il,jl⟩ with d|d|d
    · unfold Apart at d; omega
    · exact d.2.1 same
    · exact d.1 eq
  by_cases ub : ∀ i, UniqueAt b i
  · have := cap (n := n) (fun i => (b i).val) (fun i => (b i).isLt)
      (fun i j e => ub i j (Fin.ext e))
    omega
  by_cases uc : ∀ i, UniqueAt c i
  · have := cap (n := q) (fun i => (c i).val) (fun i => (c i).isLt)
      (fun i j e => uc i j (Fin.ext e))
    omega
  obtain ⟨p,hp⟩ := reserve ub
  obtain ⟨r,hr⟩ := reserve uc
  let f (i : Fin k) := if UniqueAt b i then skip p.val (b i).val
    else n-1 + skip r.val (c i).val
  apply cap f
  · intro i
    unfold f skip
    split
    · rename_i u; have := hp i u; split <;> omega
    · rename_i u; have := hr i (unique i u); split <;> omega
  · intro i j e
    unfold f skip at e
    split at e <;> rename_i u <;> split at e
    all_goals grind [UniqueAt, Fin.ext]

private def row (n : Nat) (i : Nat) := if i < n-1 then i+1 else 0
private def col (n : Nat) (i : Nat) := if i < n-1 then 0 else i-(n-1)+1

theorem attain (n q : Nat) (hn : 2 ≤ n) (hq : 2 ≤ q) : Realizes n q (n+q-2) := by
  refine ⟨fun _ => 0, fun i => ⟨row n i.val, by unfold row; split <;> omega⟩,
    fun i => ⟨col n i.val, by unfold col; split <;> omega⟩, ?_, ?_⟩
  · intro i j _ e f
    simp only [Fin.mk.injEq, row, col] at e f
    grind [Fin.ext]
  · intro i j l h
    right
    simp only [Apart, ne_eq, Fin.mk.injEq, row, col] at *
    split <;> split <;> split <;> simp_all <;> omega

theorem exact_maximum (n q : Nat) (hn : 2 ≤ n) (hq : 2 ≤ q) :
    Realizes n q (n+q-2) ∧ ∀ k, Realizes n q k → k ≤ n+q-2 :=
  ⟨attain n q hn hq, fun _ => upper hn hq⟩

#print axioms exact_maximum
end Trifference.Binary
