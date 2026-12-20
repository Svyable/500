import PropertyB5

namespace ProofAtlas500.PropertyB

abbrev Family (n : Nat) := List (List (Fin n))
variable {n : Nat}

/-- The two parts are the list indices. Adjacency forbids every cross equality. -/
def ListColouring (A B : Family n) : Prop :=
  ∃ (l : Fin A.length → Fin n) (r : Fin B.length → Fin n),
    (∀ i, l i ∈ A.get i) ∧ (∀ j, r j ∈ B.get j) ∧ ∀ i j, l i ≠ r j

def HasTriple (A : Family n) (χ : Fin n → Bool) (c : Bool) : Prop :=
  ∃ T ∈ A, ∀ x ∈ T, χ x = c

/-- A left choice is blue and a right choice red. Unused colours are free. -/
theorem listColouring_iff (A B : Family n) :
    ListColouring A B ↔ ∃ χ, ¬ HasTriple A χ true ∧ ¬ HasTriple B χ false := by
  classical
  constructor
  · rintro ⟨l, r, hl, hr, disj⟩
    let χ := fun x => decide (∃ j, r j = x)
    refine ⟨χ, ?_, ?_⟩
    · rintro ⟨T, hT, ht⟩
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hT
      have hx : decide (∃ j, r j = l i) = true := ht _ (hl i)
      obtain ⟨j, hj⟩ := of_decide_eq_true hx
      exact disj i j hj.symm
    · rintro ⟨T, hT, ht⟩
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hT
      have hx : χ (r j) = true := decide_eq_true (show ∃ k, r k = r j from ⟨j, rfl⟩)
      exact Bool.noConfusion (hx.symm.trans (ht _ (hr j)))
  · rintro ⟨χ, hl, hr⟩
    have pick (C : Family n) (c : Bool) (h : ¬ HasTriple C χ c) (i : Fin C.length) :
        ∃ x, x ∈ C.get i ∧ χ x ≠ c := by
      have hn : ¬ ∀ x ∈ C.get i, χ x = c :=
        fun hm => h ⟨_, List.get_mem C i, hm⟩
      obtain ⟨x, hx⟩ := Classical.not_forall.mp hn
      exact ⟨x, Classical.not_imp.mp hx⟩
    let l := fun i => Classical.choose (pick A true hl i)
    let r := fun j => Classical.choose (pick B false hr j)
    refine ⟨l, r, fun i => (Classical.choose_spec (pick A true hl i)).1,
      fun j => (Classical.choose_spec (pick B false hr j)).1, ?_⟩
    intro i j e
    have a : χ (l i) ≠ true := (Classical.choose_spec (pick A true hl i)).2
    have b : χ (r j) ≠ false := (Classical.choose_spec (pick B false hr j)).2
    rw [e] at a
    cases he : χ (r j)
    · exact b he
    · exact a he

/-- The core and block have disjoint vertex sets, so their colourings vary independently.
The second disjunct is exactly a monochromatic edge obtained by adjoining uᵢ and vᵢ. -/
def TemplateBad (S : Fin 5 → Family n) : Prop :=
  ∀ (χ : Fin n → Bool) (f : Fin 10 → Bool),
    (∃ e ∈ parity, IsMonochromatic f e) ∨
    ∃ i, f (u i) = f (v i) ∧ HasTriple (S i) χ (f (u i))

/-- Every pair of parts must obstruct list colouring, and this suffices. -/
theorem template_iff (S : Fin 5 → Family n) :
    TemplateBad S ↔ ∀ i j, i ≠ j → ¬ ListColouring (S i) (S j) := by
  classical
  constructor
  · intro h i j ne hc
    obtain ⟨χ, hi, hj⟩ := (listColouring_iff _ _).mp hc
    obtain ⟨safe, rr, bb⟩ := witness_facts i j ne
    rcases h χ (witness i j) with ⟨e, he, hm⟩ | ⟨k, same, mono⟩
    · exact safe e he hm
    · cases hk : witness i j (u k) with
      | false =>
        rw [hk] at mono
        have eq : k = j := Classical.byContradiction fun hn =>
          bb k hn ⟨hk, same.symm.trans hk⟩
        exact hj (eq ▸ mono)
      | true =>
        rw [hk] at mono
        have eq : k = i := Classical.byContradiction fun hn =>
          rr k hn ⟨hk, same.symm.trans hk⟩
        exact hi (eq ▸ mono)
  · intro h χ f
    by_cases hb : ∃ e ∈ parity, IsMonochromatic f e
    · exact Or.inl hb
    right
    apply Classical.byContradiction
    intro hn
    obtain ⟨r, _, hr⟩ := exists_code 5 (fun i => decide (HasTriple (S i) χ true))
    obtain ⟨b, _, hbl⟩ := exists_code 5 (fun i => decide (HasTriple (S i) χ false))
    have allowed : Allowed r b f := by
      intro i
      constructor
      · intro flag hh
        rw [hr i] at flag
        exact hn ⟨i, hh.1.trans hh.2.symm, by rw [hh.1]; exact of_decide_eq_true flag⟩
      · intro flag hh
        rw [hbl i] at flag
        exact hn ⟨i, hh.1.trans hh.2.symm, by rw [hh.1]; exact of_decide_eq_true flag⟩
    have shape : Shape r b := by
      by_cases allr : ∀ i : Fin 5, r.testBit i.val = true
      · exact Or.inl allr
      by_cases allb : ∀ i : Fin 5, b.testBit i.val = true
      · exact Or.inr (Or.inl allb)
      obtain ⟨i, hi⟩ := Classical.not_forall.mp allr
      obtain ⟨j, hj⟩ := Classical.not_forall.mp allb
      have pair (x y : Fin 5) (rx : r.testBit x.val ≠ true)
          (by' : b.testBit y.val ≠ true) : x = y := by
        rw [hr x] at rx
        rw [hbl y] at by'
        exact Classical.byContradiction fun neq => h x y neq ((listColouring_iff _ _).mpr
          ⟨χ, fun m => rx (decide_eq_true m), fun m => by' (decide_eq_true m)⟩)
      have ij := pair i j hi hj
      refine Or.inr (Or.inr ⟨i, fun k hk => ⟨?_, ?_⟩⟩)
      · exact Classical.byContradiction fun hnr => hk ((pair k j hnr hj).trans ij.symm)
      · exact Classical.byContradiction fun hnb => hk (pair i k hi hnb).symm
    exact hb ((forcesMono_iff r b).mpr shape f allowed)

def Triples (A : Family n) : Prop := ∀ T ∈ A, T.length = 3 ∧ T.Nodup

/-- The classical list-colouring theorem, in the exact form required here. -/
def Choosable13 : Prop :=
  ∀ {k : Nat} (A B : Family k), Triples A → Triples B →
    A.length + B.length ≤ 13 → ListColouring A B

def extensions (S : Fin 5 → Family n) : Nat :=
  (S 0).length + (S 1).length + (S 2).length + (S 3).length + (S 4).length

theorem template_bound (donor : Choosable13) (S : Fin 5 → Family n)
    (trip : ∀ i, Triples (S i)) (bad : TemplateBad S) :
    35 ≤ extensions S ∧ (extensions S = 35 → ∀ i, (S i).length = 7) := by
  have p (i j : Fin 5) (ne : i ≠ j) : 14 ≤ (S i).length + (S j).length :=
    Classical.byContradiction fun hn =>
      (template_iff S).mp bad i j ne (donor _ _ (trip i) (trip j) (by omega))
  have h01 := p 0 1 (by decide)
  have h02 := p 0 2 (by decide)
  have h03 := p 0 3 (by decide)
  have h04 := p 0 4 (by decide)
  have h12 := p 1 2 (by decide)
  have h13 := p 1 3 (by decide)
  have h14 := p 1 4 (by decide)
  have h23 := p 2 3 (by decide)
  have h24 := p 2 4 (by decide)
  have h34 := p 3 4 (by decide)
  unfold extensions
  constructor
  · omega
  intro eq i
  have cases5 : ∀ k : Fin 5, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by decide
  rcases cases5 i with rfl | rfl | rfl | rfl | rfl <;> omega

end ProofAtlas500.PropertyB

#print axioms ProofAtlas500.PropertyB.listColouring_iff
#print axioms ProofAtlas500.PropertyB.template_iff
#print axioms ProofAtlas500.PropertyB.template_bound
