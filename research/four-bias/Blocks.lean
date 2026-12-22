import Exact
import Fourth

/-! Transport the two-layer identities to disjoint block flips in any finite cube. -/
namespace FourBias
open Finset

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Toggle the union of the selected blocks. -/
def toggle (x : Finset ι) (B : κ → Finset ι) (s : Finset κ) :=
  symmDiff x (s.biUnion B)

/-- A positive output means that the simultaneous flip changes the value at x. -/
def changes (f : Finset ι → Bool) (x : Finset ι) (B : κ → Finset ι) (s : Finset κ) :=
  decide (f (toggle x B s) ≠ f x)

def Separate (B : κ → Finset ι) : Prop := ∀ i j, i ≠ j → Disjoint (B i) (B j)

variable {B : κ → Finset ι} {f : Finset ι → Bool} {x : Finset ι} {d : ℕ}

omit [Fintype ι] [DecidableEq ι] in
theorem constant (r : ℝ) (n : ℕ) : Poly n (fun _ : Finset ι => r) := by
  classical
  refine ⟨fun s => if s = ∅ then r else 0,?_,?_⟩
  · intro s hs
    dsimp only
    split
    · subst s; simp at hs
    · rfl
  · intro t
    rw [sum_ite_eq']
    simp

omit [Fintype ι] [Fintype κ] in
theorem affine (x : Finset ι) (h : Separate B) (i : ι) :
    Poly 1 (fun s => if i ∈ toggle x B s then (1:ℝ) else 0) := by
  by_cases m : ∃ j, i ∈ B j
  · obtain ⟨j,hj⟩ := m
    have eq (s : Finset κ) : i ∈ s.biUnion B ↔ j ∈ s := by
      constructor
      · intro p
        obtain ⟨k,hk,t⟩ := mem_biUnion.mp p
        have z : j = k := by
          by_contra ne
          exact disjoint_left.mp (h j k ne) hj t
        exact z.symm ▸ hk
      · intro p; exact mem_biUnion.mpr ⟨j,p,hj⟩
    have v : Poly 1 (fun s : Finset κ => if j ∈ s then (1:ℝ) else 0) := by
      have a : Poly 1 (fun s => if bit j s then (1:ℝ) else 0) := coordinate j
      simpa [bit] using a
    by_cases t : i ∈ x
    · convert minus (constant 1 1) v using 1
      funext s
      by_cases r : j ∈ s <;> simp [toggle,mem_symmDiff,t,eq,r]
    · simpa [toggle,mem_symmDiff,t,eq] using v
  · have a (s : Finset κ) : i ∉ s.biUnion B := fun p => by
      obtain ⟨j,_,r⟩ := mem_biUnion.mp p
      exact m ⟨j,r⟩
    simpa [toggle,mem_symmDiff,a] using
      (constant (ι:=κ) (if i ∈ x then 1 else 0) 1)

omit [Fintype ι] in
theorem liftedTerm (x : Finset ι) (h : Separate B) (t : Finset ι) (c : ℝ) :
    Poly t.card (fun s => c * ∏ i ∈ t, if i ∈ toggle x B s then (1:ℝ) else 0) := by
  induction t using Finset.induction_on with
  | empty => simpa using (constant (ι:=κ) c 0)
  | @insert i t hi ih =>
    rw [card_insert_of_notMem hi]
    convert times ih (affine x h i) using 1
    funext s
    rw [prod_insert hi]
    ring

theorem blockDegree (p : Degree d f) (x : Finset ι) (h : Separate B) :
    Degree d (changes f x B) := by
  obtain ⟨a,ha,e⟩ := p
  let term (t : Finset ι) (s : Finset κ) : ℝ :=
    a t * ∏ i ∈ t, if i ∈ toggle x B s then (1:ℝ) else 0
  have good (t : Finset ι) : Poly d (term t) := by
    by_cases r : d < t.card
    · simpa [term,ha t r] using (constant (ι:=κ) 0 d)
    obtain ⟨u,v,k⟩ := liftedTerm x h t (a t)
    exact ⟨u,fun s hs => v s (by omega),k⟩
  have val (s : Finset κ) : (if f (toggle x B s) then (1:ℝ) else 0) = ∑ t, term t s := by
    rw [e,← show univ.filter (fun t => t ⊆ toggle x B s) =
      (toggle x B s).powerset by ext; simp, sum_filter]
    apply sum_congr rfl
    intro t _
    simp only [term,prod_boole,mul_ite,mul_one,mul_zero]
    apply if_congr (show t ⊆ toggle x B s ↔ ∀ i ∈ t, i ∈ toggle x B s from Iff.rfl) rfl rfl
  have all (u : Finset (Finset ι)) : Poly d (fun s => ∑ t ∈ u, term t s) := by
    induction u using Finset.induction_on with
    | empty => simpa using (constant (ι:=κ) 0 d)
    | @insert t ts ht ih => simpa only [sum_insert ht] using plus (good t) ih
  have v : Poly d (fun s => if f (toggle x B s) then (1:ℝ) else 0) := by
    simp only [val]
    exact all univ
  change Poly d (fun s => if changes f x B s then (1:ℝ) else 0)
  cases u : f x with
  | false => simpa [changes,u] using v
  | true =>
    convert minus (constant 1 d) v using 1
    funext s
    cases r : f (toggle x B s) <;> simp [changes,u,r]

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
theorem blockFull (u : ∀ i, f (symmDiff x (B i)) ≠ f x) : Full (changes f x B) := by
  constructor
  · have e : symmDiff x ∅ = x := by ext; simp [mem_symmDiff]
    simp [changes,toggle,e]
  · intro i; simpa [changes,toggle] using u i

/-- The full joint response to nine disjoint sensitive blocks. -/
theorem nineBlocks (p : Degree 4 f) (h : Separate B) (u : ∀ i, f (symmDiff x (B i)) ≠ f x)
    (n : Fintype.card κ = 9) :
    let r := changes f x B
    f (toggle x B univ) = f x ∧
    mass r + 16 * defects r = 288 ∧
    (mass r = 192 ∨ mass r = 224 ∨ mass r = 256 ∨ mass r = 288) ∧
    18 ≤ count r := by
  have d' := blockDegree p x h
  obtain ⟨op,eq,values⟩ := nine (blockFull u) d' n
  exact ⟨by simpa [changes] using op,eq,values,(quartic (blockFull u) d' n).2.2⟩

/- Removing one selector really toggles the same block at the opposite corner. -/
omit [Fintype ι] in
theorem returnFlip (x : Finset ι) (h : Separate B) (i : κ) :
    symmDiff (toggle x B univ) (B i) = toggle x B (univ.erase i) := by
  ext a
  have iff : a ∈ (univ.erase i).biUnion B ↔ a ∈ univ.biUnion B ∧ a ∉ B i := by
    constructor
    · intro t
      obtain ⟨j,hj,r⟩ := mem_biUnion.mp t
      exact ⟨mem_biUnion.mpr ⟨j,mem_univ _,r⟩,disjoint_left.mp (h j i (mem_erase.mp hj).1) r⟩
    · rintro ⟨t,u⟩
      obtain ⟨j,hj,r⟩ := mem_biUnion.mp t
      exact mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨by rintro rfl; contradiction,hj⟩,r⟩
  have sub : a ∈ B i → a ∈ univ.biUnion B := fun t => mem_biUnion.mpr ⟨i,mem_univ _,t⟩
  simp only [toggle,mem_symmDiff,iff]
  tauto

/-- In particular the opposite corner still responds to at least six of the
same nine blocks. A failed double flip reduces the allowance of three misses. -/
theorem missedReturns (p : Degree 4 f) (h : Separate B) (u : ∀ i, f (symmDiff x (B i)) ≠ f x)
    (n : Fintype.card κ = 9) :
    pairs (changes f x B) +
      2 * ((univ.filter fun i => f (symmDiff (toggle x B univ) (B i)) = f (toggle x B univ)).card : ℤ)
      ≤ 6 := by
  obtain ⟨r,t,v,_⟩ := nineBlocks p h u n
  have l : defects (changes f x B) ≤ 6 := by omega
  simp only [returnFlip x h, r]
  unfold defects at l
  unfold pairs
  simpa only [changes,decide_eq_false_iff_not,not_not,sum_boole] using l

theorem disjointCap (p : Degree 4 f) (h : Separate B) (u : ∀ i, f (symmDiff x (B i)) ≠ f x) :
    Fintype.card κ ≤ 9 :=
  cap (blockFull u) (blockDegree p x h)

#print axioms blockDegree
#print axioms nineBlocks
#print axioms missedReturns
#print axioms disjointCap
end FourBias
