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

private theorem fills {k : Nat} (f : Fin k → Nat) (bd : ∀ i, f i < k)
    (inj : ∀ i j, f i = f j → i = j) (t : Nat) (ht : t < k) :
    ∃ i, f i = t := by
  apply Classical.byContradiction
  intro h
  have miss (i : Fin k) : f i ≠ t := fun e => h ⟨i,e⟩
  have := cap (n := k-1) (fun i => skip t (f i))
    (by intro i; have := miss i; have := bd i; unfold skip; split <;> omega)
    (by
      intro i j e
      apply inj
      have := miss i
      have := miss j
      unfold skip at e
      split at e <;> split at e <;> omega)
  omega

private theorem third {k : Nat} (hk : 3 ≤ k) (i j : Fin k) :
    ∃ l : Fin k, i ≠ l ∧ j ≠ l := by
  by_cases t : i.val ≠ 0 ∧ j.val ≠ 0
  · exact ⟨⟨0,by omega⟩,by simp [Fin.ext_iff]; omega⟩
  by_cases u : i.val ≠ 1 ∧ j.val ≠ 1
  · exact ⟨⟨1,by omega⟩,by simp [Fin.ext_iff]; omega⟩
  exact ⟨⟨2,by omega⟩,by simp [Fin.ext_iff]; omega⟩

private theorem charge {n q k : Nat} (hn : 2 ≤ n) (hq : 2 ≤ q)
    (a : Fin k → Fin 2) (b : Fin k → Fin n) (c : Fin k → Fin q)
    (sep : ∀ i j l, Apart i j l → Apart (a i) (a j) (a l) ∨
      Apart (b i) (b j) (b l) ∨ Apart (c i) (c j) (c l)) :
    k ≤ n ∨ k ≤ q ∨ (k ≤ n+q-2 ∧ (k = n+q-2 →
      (∀ i j, b i = b j → c i = c j → i = j) ∧
      ∃ p r, ∀ x y, (∃ i, b i = x ∧ c i = y) ↔
        (x ≠ p ∧ y = r) ∨ (x = p ∧ y ≠ r))) := by
  classical
  by_cases small : k ≤ 2
  · exact .inl (by omega)
  have pair (i j : Fin k) (ne : i ≠ j) : b i ≠ b j ∨ c i ≠ c j := by
    obtain ⟨l,s,t⟩ := third (by omega) i j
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
    exact .inl this
  by_cases uc : ∀ i, UniqueAt c i
  · have := cap (n := q) (fun i => (c i).val) (fun i => (c i).isLt)
      (fun i j e => uc i j (Fin.ext e))
    exact .inr (.inl this)
  obtain ⟨p,hp⟩ := reserve ub
  obtain ⟨r,hr⟩ := reserve uc
  let f (i : Fin k) := if UniqueAt b i then skip p.val (b i).val
    else n-1 + skip r.val (c i).val
  have bd (i : Fin k) : f i < n+q-2 := by
    unfold f skip
    split
    · rename_i u; have := hp i u; split <;> omega
    · rename_i u; have := hr i (unique i u); split <;> omega
  have inj (i j : Fin k) (e : f i = f j) : i = j := by
    unfold f skip at e
    split at e <;> rename_i u <;> split at e
    all_goals grind [UniqueAt, Fin.ext]
  refine .inr (.inr ⟨cap f bd inj, ?_⟩)
  intro size
  have hit := fills f (fun i => by have := bd i; omega) inj
  have rows (x : Fin n) (hx : x ≠ p) : ∃ i, UniqueAt b i ∧ b i = x := by
    obtain ⟨i,e⟩ := hit (skip p.val x.val) (by unfold skip; split <;> omega)
    unfold f skip at e
    split at e
    · rename_i u
      have := hp i u
      exact ⟨i,u,by split at e <;> split at e <;> omega⟩
    · split at e <;> split at e <;> omega
  have cols (y : Fin q) (hy : y ≠ r) :
      ∃ i, ¬ UniqueAt b i ∧ UniqueAt c i ∧ c i = y := by
    obtain ⟨i,e⟩ := hit (n-1 + skip r.val y.val) (by unfold skip; split <;> omega)
    unfold f skip at e
    split at e
    · rename_i u
      have := hp i u
      split at e <;> split at e <;> omega
    · rename_i u
      have := hr i (unique i u)
      exact ⟨i,u,unique i u,by split at e <;> split at e <;> omega⟩
  have left (i : Fin k) (u : UniqueAt b i) : c i = r := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨j,v,w,e⟩ := cols _ ne
    exact v ((w i e).symm ▸ u)
  have right (i : Fin k) (u : ¬ UniqueAt b i) : b i = p := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨j,v,e⟩ := rows _ ne
    exact u (show UniqueAt b i from (v i e) ▸ v)
  refine ⟨?_,p,r,?_⟩
  · intro i j e d
    by_cases h : i = j
    · exact h
    exact False.elim (((pair i j h).resolve_left (fun t => t e)) d)
  intro x y
  constructor
  · rintro ⟨i,rfl,rfl⟩
    by_cases u : UniqueAt b i
    · exact .inl ⟨hp i u,left i u⟩
    · exact .inr ⟨right i u,hr i (unique i u)⟩
  · rintro (⟨hx,rfl⟩|⟨rfl,hy⟩)
    · obtain ⟨i,u,e⟩ := rows _ hx
      exact ⟨i,e,left i u⟩
    · obtain ⟨i,u,_,e⟩ := cols _ hy
      exact ⟨i,right i u,e⟩

theorem upper {n q k : Nat} (hn : 2 ≤ n) (hq : 2 ≤ q) (h : Realizes n q k) :
    k ≤ n+q-2 := by
  obtain ⟨a,b,c,_,sep⟩ := h
  rcases charge hn hq a b c sep with h|h|h
  · omega
  · omega
  · exact h.1

/-- A maximum code is exactly a punctured cross, with arbitrary bits. -/
theorem maximum_iff_cross {n q k : Nat} (hn : 3 ≤ n) (hq : 3 ≤ q)
    (size : k = n+q-2) (a : Fin k → Fin 2) (b : Fin k → Fin n) (c : Fin k → Fin q) :
    (∀ i j l, Apart i j l → Apart (a i) (a j) (a l) ∨
      Apart (b i) (b j) (b l) ∨ Apart (c i) (c j) (c l)) ↔
    ((∀ i j, b i = b j → c i = c j → i = j) ∧
      ∃ p r, ∀ x y, (∃ i, b i = x ∧ c i = y) ↔
        (x ≠ p ∧ y = r) ∨ (x = p ∧ y ≠ r)) := by
  constructor
  · intro sep
    rcases charge (by omega) (by omega) a b c sep with h|h|h
    · omega
    · omega
    · exact h.2 size
  · rintro ⟨inj,p,r,cover⟩ i j l h
    have axis (t : Fin k) := (cover (b t) (c t)).mp ⟨t,rfl,rfl⟩
    right
    have ij := inj i j
    have il := inj i l
    have jl := inj j l
    have hi := axis i
    have hj := axis j
    have hl := axis l
    unfold Apart at h ⊢
    grind

#print axioms maximum_iff_cross

/-- With two binary coordinates only the last coordinate can separate a triple.
At size two the entire condition is vacuous on distinct words. -/
theorem two_binary_iff {q : Nat} (hq : 2 ≤ q)
    (a b : Fin q → Fin 2) (c : Fin q → Fin q) :
    (∀ i j l, Apart i j l → Apart (a i) (a j) (a l) ∨
      Apart (b i) (b j) (b l) ∨ Apart (c i) (c j) (c l)) ↔
    (q = 2 ∨ ∀ i j, c i = c j → i = j) := by
  constructor
  · intro sep
    by_cases h : q = 2
    · exact .inl h
    right
    intro i j e
    apply Classical.byContradiction
    intro ne
    obtain ⟨l,s,t⟩ := third (by omega) i j
    rcases sep i j l ⟨ne,s,t⟩ with d|d|d
    · unfold Apart at d; omega
    · unfold Apart at d; omega
    · exact d.1 e
  · rintro (small|inj) i j l ⟨ij,il,jl⟩
    · omega
    · exact .inr (.inr ⟨fun e => ij (inj i j e), fun e => il (inj i l e),
        fun e => jl (inj j l e)⟩)

#print axioms two_binary_iff

/-- At n = 2 a full row is optimal and is not a punctured cross. -/
theorem boundary_row :
    (∀ i j l : Fin 3, Apart i j l → Apart (0 : Fin 2) 0 0 ∨
      Apart (0 : Fin 2) 0 0 ∨ Apart i j l) ∧
    ¬ ∃ (p : Fin 2) (r : Fin 3), ∀ (x : Fin 2) (y : Fin 3),
      (∃ i : Fin 3, (0 : Fin 2) = x ∧ i = y) ↔
        (x ≠ p ∧ y = r) ∨ (x = p ∧ y ≠ r) := by
  refine ⟨fun _ _ _ h => .inr (.inr h), ?_⟩
  rintro ⟨p,r,h⟩
  have h₀ := (h 0 0).mp ⟨0,rfl,rfl⟩
  have h₁ := (h 0 1).mp ⟨1,rfl,rfl⟩
  have hr := (h 0 r).mp ⟨r,rfl,rfl⟩
  omega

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
