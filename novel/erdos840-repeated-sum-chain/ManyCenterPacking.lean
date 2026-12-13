/- SPDX-License-Identifier: Apache-2.0
Many-center reflection packing, using the certified overlap chain.
AI-assisted; no literature priority claim.
-/
import ReflectionCorePacking
import Init.Data.List.Sort.Lemmas
import Init.Data.List.OfFn

namespace ManyCenterPacking

open RepeatedSumChain ReflectionCorePacking

/-- A finite list covering all repeated values bounds any injected family. -/
theorem repeated_injection_le_list (A : Int → Prop) (R : List Int) (n : Nat)
    (hcover : ∀ u : Int, RepeatedSum A u → u ∈ R)
    (h : AtLeastRepeated A n) : n ≤ R.length := by
  obtain ⟨f, hf, hm⟩ := h
  have hn : (List.ofFn f).Nodup := by
    apply List.nodup_iff_eq_of_getElem_eq.mpr
    intro i j hi hj he
    simp only [List.getElem_ofFn] at he
    exact congrArg Fin.val (hf _ _ he)
  have hsub : List.ofFn f ⊆ R := by
    intro u hu
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hu
    exact hcover _ (hm i)
  have hc := hn.length_le_of_subset hsub
  simpa using hc

/-- Actual overlap cardinality is at most floor((q+3)/2) if q listed
centers cover all repeated sums. -/
theorem overlap_card_bound (A R : List Int) (hnd : A.Nodup) (s t : Int)
    (hst : s < t)
    (hcover : ∀ u : Int, RepeatedSum (fun x => x ∈ A) u → u ∈ R) :
    (overlapList A s t).length ≤ (R.length + 3) / 2 := by
  let B := overlapList A s t
  let L := B.mergeSort (fun x y => decide (x ≤ y))
  have hlen : L.length = B.length := List.length_mergeSort _
  have hnB : B.Nodup := by
    unfold B overlapList
    exact List.Pairwise.filter _ hnd
  have hnL : L.Nodup := (List.mergeSort_perm B _).symm.nodup hnB
  have hsrt : L.Pairwise (fun x y => decide (x ≤ y)) := by
    apply List.pairwise_mergeSort
    · intro x y z hxy hyz
      simp at hxy hyz ⊢
      omega
    · intro x y
      simp
      omega
  by_cases hr : 2 ≤ B.length
  · let a : Nat → Int := fun i => (L[i]?).getD 0
    have hinc : ∀ i j : Nat, i < j → j < B.length → a i < a j := by
      intro i j hij hj
      have hiL : i < L.length := by omega
      have hjL : j < L.length := by omega
      have hle := List.pairwise_iff_getElem.mp hsrt i j hiL hjL hij
      have hle' : L[i] ≤ L[j] := by simpa using hle
      have hne : L[i] ≠ L[j] := by
        intro he
        have hh := hnL.eq_of_getElem_eq hiL hjL he
        omega
      have hi' : a i = L[i] := by simp [a, hiL]
      have hj' : a j = L[j] := by simp [a, hjL]
      omega
    have hmem : ∀ i : Nat, i < B.length → CommonCore (fun x => x ∈ A) s t (a i) := by
      intro i hi
      have hiL : i < L.length := by omega
      have hi' : a i = L[i] := by simp [a, hiL]
      have haL : a i ∈ L := List.mem_of_getElem hi'.symm
      have haB : a i ∈ B := List.mem_mergeSort.mp haL
      exact (mem_overlapList A s t (a i)).mp haB
    have h := reflection_overlap_chain (fun x => x ∈ A) a B.length hr s t hst hinc hmem
    have hc := repeated_injection_le_list (fun x => x ∈ A) R _ hcover h
    change B.length ≤ (R.length + 3) / 2
    omega
  · change B.length ≤ (R.length + 3) / 2
    omega

theorem overlap_card_bound_distinct (A R : List Int) (hnd : A.Nodup) (s t : Int)
    (hne : s ≠ t)
    (hcover : ∀ u : Int, RepeatedSum (fun x => x ∈ A) u → u ∈ R) :
    (overlapList A s t).length ≤ (R.length + 3) / 2 := by
  by_cases hst : s < t
  · exact overlap_card_bound A R hnd s t hst hcover
  · have h := overlap_card_bound A R hnd t s (by omega) hcover
    simpa [overlapList, Bool.and_comm] using h

/-- Incidence mass across columns. The ambient predicate stays fixed
when we decompose the row list. -/
def incidence (xs : List Int) (p : Int → Int → Bool) : List Int → Nat
  | [] => 0
  | s :: rs => (xs.filter (fun x => p x s)).length + incidence xs p rs

/-- Total number of intersections over distinct positions in the column list. -/
def pairMass (xs : List Int) (p : Int → Int → Bool) : List Int → Nat
  | [] => 0
  | s :: rs =>
      incidence xs (fun x t => p x s && p x t) rs + pairMass xs p rs

def pairCount : Nat → Nat
  | 0 => 0
  | n+1 => n + pairCount n

theorem pairCount_formula (n : Nat) : pairCount n = n * (n - 1) / 2 := by
  have hsq : 2 * pairCount n + n = n * n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [pairCount, Nat.succ_eq_add_one, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
      omega
  cases n with
  | zero => rfl
  | succ n =>
    simp only [Nat.succ_sub_one, Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul]
    simp only [Nat.succ_eq_add_one, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at hsq
    omega

theorem incidence_cons_row (x : Int) (xs rs : List Int) (p : Int → Int → Bool) :
    incidence (x :: xs) p rs = incidence [x] p rs + incidence xs p rs := by
  induction rs with
  | nil => rfl
  | cons s rs ih =>
    cases hp : p x s <;> simp [incidence, hp, ih] <;> omega

theorem pairMass_cons_row (x : Int) (xs rs : List Int) (p : Int → Int → Bool) :
    pairMass (x :: xs) p rs = pairMass [x] p rs + pairMass xs p rs := by
  induction rs with
  | nil => rfl
  | cons s rs ih =>
    simp only [pairMass]
    rw [incidence_cons_row, ih]
    omega

theorem incidence_singleton_gate (x s : Int) (rs : List Int) (p : Int → Int → Bool) :
    incidence [x] (fun y t => p y s && p y t) rs =
      if p x s then incidence [x] p rs else 0 := by
  induction rs with
  | nil => simp [incidence]
  | cons t rs ih =>
    cases hs : p x s <;> cases ht : p x t <;>
      simp [incidence, hs, ht, ih]

theorem singleton_budget (x : Int) (rs : List Int) (p : Int → Int → Bool) :
    incidence [x] p rs ≤ 1 + pairMass [x] p rs := by
  induction rs with
  | nil => simp [incidence, pairMass]
  | cons s rs ih =>
    cases hs : p x s <;> simp [incidence, pairMass, incidence_singleton_gate, hs] <;> omega

/-- Every row with m memberships pays m ≤ 1+choose(m,2). -/
theorem incidence_budget (xs rs : List Int) (p : Int → Int → Bool) :
    incidence xs p rs ≤ xs.length + pairMass xs p rs := by
  induction xs with
  | nil =>
    have hzero : incidence [] p rs = 0 := by
      induction rs with
      | nil => rfl
      | cons s rs ih => simp [incidence, ih]
    rw [hzero]
    omega
  | cons x xs ih =>
    rw [incidence_cons_row, pairMass_cons_row]
    have hx := singleton_budget x rs p
    simp only [List.length_cons]
    omega

theorem incidence_le (xs rs : List Int) (p : Int → Int → Bool) (M : Nat)
    (h : ∀ s ∈ rs, (xs.filter (fun x => p x s)).length ≤ M) :
    incidence xs p rs ≤ rs.length * M := by
  induction rs with
  | nil => simp [incidence]
  | cons s rs ih =>
    have hs := h s (by simp)
    have ht := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    simp only [incidence, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem pairMass_le (xs rs : List Int) (p : Int → Int → Bool) (M : Nat)
    (hn : rs.Nodup)
    (h : ∀ s ∈ rs, ∀ t ∈ rs, s ≠ t →
      (xs.filter (fun x => p x s && p x t)).length ≤ M) :
    pairMass xs p rs ≤ pairCount rs.length * M := by
  induction rs with
  | nil => simp [pairMass, pairCount]
  | cons s rs ih =>
    have hn' := List.nodup_cons.mp hn
    have hh : incidence xs (fun x t => p x s && p x t) rs ≤ rs.length * M := by
      apply incidence_le
      intro t ht
      apply h s (by simp) t (List.mem_cons_of_mem _ ht)
      intro he
      exact hn'.1 (he.symm ▸ ht)
    have ht := ih hn'.2 (fun a ha b hb hab =>
      h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) hab)
    simp only [pairMass, List.length_cons, pairCount, Nat.add_mul]
    omega

def centerMass (A R : List Int) : Nat :=
  incidence A (fun x s => decide (s - x ∈ A)) R

theorem centerMass_cons (A R : List Int) (s : Int) :
    centerMass A (s :: R) = (coreList A s).length + centerMass A R := rfl

/-- Main finite packing theorem, with all hypotheses discharged except
the intrinsic finite-set and repeated-center-cover hypotheses. -/
theorem many_center_packing (A R : List Int) (hA : A.Nodup) (hR : R.Nodup)
    (hcover : ∀ u : Int, RepeatedSum (fun x => x ∈ A) u → u ∈ R) :
    centerMass A R ≤ A.length +
      (R.length * (R.length - 1) / 2) * ((R.length + 3) / 2) := by
  let p : Int → Int → Bool := fun x s => decide (s - x ∈ A)
  have hpair : pairMass A p R ≤ pairCount R.length * ((R.length + 3) / 2) := by
    apply pairMass_le A R p _ hR
    intro s _ t _ hst
    exact overlap_card_bound_distinct A R hA s t hst hcover
  have h := incidence_budget A R p
  rw [pairCount_formula] at hpair
  change incidence A p R ≤ A.length +
    (R.length * (R.length - 1) / 2) * ((R.length + 3) / 2)
  omega

/-- Cover hypothesis is essential: retaining just two centers of a long
interval loses the bound. -/
theorem false_without_cover :
    centerMass [0,1,2,3,4] [4,5] >
      ([0,1,2,3,4] : List Int).length + 2 := by decide

#print axioms repeated_injection_le_list
#print axioms overlap_card_bound
#print axioms overlap_card_bound_distinct
#print axioms pairCount_formula
#print axioms incidence_cons_row
#print axioms pairMass_cons_row
#print axioms incidence_singleton_gate
#print axioms singleton_budget
#print axioms incidence_budget
#print axioms incidence_le
#print axioms pairMass_le
#print axioms centerMass_cons
#print axioms many_center_packing
#print axioms false_without_cover

end ManyCenterPacking
