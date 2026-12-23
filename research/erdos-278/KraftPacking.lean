/-
Copyright 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

open scoped BigOperators

namespace Erdos278.KraftPacking

/-- The combinatorial Kraft spine, valid for any ordered sequence of
uniform nested finite partitions. A new cell containing an uncovered
point is completely disjoint from every earlier cell. -/
theorem nested_uniform_pack {X : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    (cell : ℕ → X → Finset X) (w : ℕ → ℕ)
    (self : ∀ i x, x ∈ cell i x)
    (size : ∀ i x, (cell i x).card = w i)
    (nested : ∀ i j, i ≤ j → ∀ x y, Disjoint (cell i x) (cell j y) ∨
      cell j y ⊆ cell i x)
    (n : ℕ) :
    (∃ choose : ℕ → X,
      (↑(Finset.range n) : Set ℕ).PairwiseDisjoint (fun i => cell i (choose i))) ↔
      (∑ i ∈ Finset.range n, w i) ≤ Fintype.card X := by
  classical
  constructor
  · rintro ⟨r,hr⟩
    have hc := Finset.card_biUnion hr
    have ht : ((Finset.range n).biUnion (fun i => cell i (r i))).card ≤ Fintype.card X :=
      Finset.card_le_univ _
    rw [hc] at ht
    simpa only [size] using ht
  · intro h
    induction n with
    | zero =>
      exact ⟨fun _ => Classical.choice inferInstance, by simp⟩
    | succ n ih =>
      rw [Finset.sum_range_succ] at h
      obtain ⟨r,hr⟩ := ih (by omega)
      let old := (Finset.range n).biUnion (fun i => cell i (r i))
      have hc : old.card ≤ ∑ i ∈ Finset.range n, w i := by
        unfold old
        calc
          _ ≤ ∑ i ∈ Finset.range n, (cell i (r i)).card := Finset.card_biUnion_le
          _ = _ := by simp only [size]
      have hp : 0 < w n := by
        rw [← size n (r n)]
        exact Finset.card_pos.mpr ⟨r n,self n (r n)⟩
      have hlt : old.card < Fintype.card X := by omega
      have hex : ∃ z : X, z ∉ old := by
        by_contra! habs
        have hs : (Finset.univ : Finset X) ⊆ old := fun z _ => habs z
        have hc' := Finset.card_le_card hs
        rw [Finset.card_univ] at hc'
        omega
      obtain ⟨z,hz⟩ := hex
      have hnew (i : ℕ) (hi : i < n) : Disjoint (cell i (r i)) (cell n z) := by
        rcases nested i n hi.le (r i) z with hd | hs
        · exact hd
        · exact False.elim (hz (Finset.mem_biUnion.mpr
            ⟨i,Finset.mem_range.mpr hi,hs (self n z)⟩))
      refine ⟨fun i => if i = n then z else r i, ?_⟩
      intro i hi j hj hij
      have hi' : i < n+1 := Finset.mem_range.mp hi
      have hj' : j < n+1 := Finset.mem_range.mp hj
      by_cases hin : i = n
      · subst i
        have hjn : j ≠ n := hij.symm
        simpa [Function.onFun,hjn] using (hnew j (by omega)).symm
      · by_cases hjn : j = n
        · subst j
          simpa [Function.onFun,hin] using hnew i (by omega)
        · simpa only [Function.onFun,ite_eq_right hin,ite_eq_right hjn] using
            hr (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega)) hij

/-- Even in the overloaded case, a nested sequence can fill the whole
period. Greedy packing reaches the trivial cardinal upper bound exactly. -/
theorem nested_union_exact {X : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    (cell : ℕ → X → Finset X) (w : ℕ → ℕ)
    (self : ∀ i x, x ∈ cell i x)
    (size : ∀ i x, (cell i x).card = w i)
    (nested : ∀ i j, i ≤ j → ∀ x y, Disjoint (cell i x) (cell j y) ∨
      cell j y ⊆ cell i x)
    (n : ℕ) :
    (∀ r : ℕ → X, ((Finset.range n).biUnion (fun i => cell i (r i))).card ≤
      min (∑ i ∈ Finset.range n, w i) (Fintype.card X)) ∧
    ∃ r : ℕ → X, ((Finset.range n).biUnion (fun i => cell i (r i))).card =
      min (∑ i ∈ Finset.range n, w i) (Fintype.card X) := by
  classical
  constructor
  · intro r
    apply le_min
    · calc
        _ ≤ ∑ i ∈ Finset.range n, (cell i (r i)).card := Finset.card_biUnion_le
        _ = _ := by simp only [size]
    · exact Finset.card_le_univ _
  · induction n with
    | zero => exact ⟨fun _ => Classical.choice inferInstance, by simp⟩
    | succ n ih =>
      obtain ⟨r,hr⟩ := ih
      let old := (Finset.range n).biUnion (fun i => cell i (r i))
      change old.card = _ at hr
      by_cases hfull : old = Finset.univ
      · refine ⟨r,?_⟩
        rw [Finset.range_add_one,Finset.biUnion_insert]
        change (cell n (r n) ∪ old).card = _
        rw [hfull,show cell n (r n) ∪ Finset.univ = (Finset.univ : Finset X) by ext x; simp,Finset.card_univ,← Finset.range_add_one,Finset.sum_range_succ]
        rw [hfull,Finset.card_univ] at hr
        omega
      · have hex : ∃ z : X, z ∉ old := by
          by_contra! hh
          exact hfull (Finset.eq_univ_of_forall hh)
        obtain ⟨z,hz⟩ := hex
        have hd : Disjoint old (cell n z) := by
          apply Finset.disjoint_left.mpr
          intro x hx hx'
          obtain ⟨i,hi,hm⟩ := Finset.mem_biUnion.mp hx
          rcases nested i n (Finset.mem_range.mp hi).le (r i) z with h | h
          · exact Finset.disjoint_left.mp h hm hx'
          · exact hz (Finset.mem_biUnion.mpr ⟨i,hi,h (self n z)⟩)
        let new := fun i => if i = n then z else r i
        have heq : ((Finset.range (n+1)).biUnion (fun i => cell i (new i))) =
            cell n z ∪ old := by
          rw [Finset.range_add_one,Finset.biUnion_insert]
          congr 1
          · simp [new]
          · apply Finset.biUnion_congr rfl
            intro i hi
            have hh : i ≠ n := by have := Finset.mem_range.mp hi; omega
            simp [new,hh]
        refine ⟨new,?_⟩
        rw [heq,Finset.card_union_of_disjoint hd.symm,size,Finset.sum_range_succ]
        have hct := Finset.card_le_univ (cell n z ∪ old)
        rw [Finset.card_union_of_disjoint hd.symm,size] at hct
        have hp : 0 < w n := by
          rw [← size n z]
          exact Finset.card_pos.mpr ⟨z,self n z⟩
        omega

/-- Congruence classes on a common integer period. -/
def cell (L d : ℕ) (r : Fin L) : Finset (Fin L) :=
  Finset.univ.filter (fun x => x.val % d = r.val % d)

theorem cell_self (L d : ℕ) (r : Fin L) : r ∈ cell L d r := by
  simp [cell]

theorem cell_nested (L d e : ℕ) (h : d ∣ e) (x y : Fin L) :
    Disjoint (cell L d x) (cell L e y) ∨ cell L e y ⊆ cell L d x := by
  classical
  by_cases he : y.val % d = x.val % d
  · right
    intro z hz
    have hz' := (Finset.mem_filter.mp hz).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    have hc := congrArg (fun a : ℕ => a % d) hz'
    rw [Nat.mod_mod_of_dvd _ h,Nat.mod_mod_of_dvd _ h] at hc
    exact hc.trans he
  · left
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    apply he
    have ha := (Finset.mem_filter.mp hz).2
    have hb := (Finset.mem_filter.mp hz').2
    have hc := congrArg (fun a : ℕ => a % d) hb
    rw [Nat.mod_mod_of_dvd _ h,Nat.mod_mod_of_dvd _ h] at hc
    exact hc.symm.trans ha

/-- Every residue class has exactly `L / d` points if d divides L. -/
theorem card_cell (L d : ℕ) (hd : 0 < d) (hdiv : d ∣ L) (r : Fin L) :
    (cell L d r).card = L/d := by
  classical
  let f : Fin (L/d) → Fin L := fun t =>
    ⟨r.val % d + d*t.val, by
      calc
        _ < d+d*t.val := Nat.add_lt_add_right (Nat.mod_lt _ hd) _
        _ = d*(t.val+1) := by ring
        _ ≤ d*(L/d) := Nat.mul_le_mul_left _ t.isLt
        _ = L := Nat.mul_div_cancel' hdiv⟩
  have hinj : Function.Injective f := by
    intro a b hab
    apply Fin.ext
    have hh := congrArg (fun x : Fin L => x.val/d) hab
    change (r.val % d+d*a.val)/d = (r.val % d+d*b.val)/d at hh
    rw [Nat.add_mul_div_left _ _ hd,Nat.add_mul_div_left _ _ hd,
      Nat.div_eq_of_lt (Nat.mod_lt _ hd),zero_add,zero_add] at hh
    exact hh
  have heq : cell L d r = Finset.univ.image f := by
    ext x
    constructor
    · intro hx
      have hx' := (Finset.mem_filter.mp hx).2
      let t : Fin (L/d) := ⟨x.val/d, (Nat.div_lt_iff_lt_mul hd).mpr (by
        rw [Nat.mul_comm,Nat.mul_div_cancel' hdiv]
        exact x.isLt)⟩
      refine Finset.mem_image.mpr ⟨t,Finset.mem_univ _,?_⟩
      apply Fin.ext
      change r.val % d+d*(x.val/d) = x.val
      rw [← hx']
      exact Nat.mod_add_div _ _
    · intro hx
      obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hx
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      change (r.val % d+d*t.val)%d = r.val%d
      simp
  rw [heq,Finset.card_image_of_injective _ hinj,Finset.card_univ,Fintype.card_fin]

/-- Exact capacity test for arbitrary nested positive divisor moduli.
The order assumes earlier moduli divide later ones. -/
theorem divisor_chain_kraft (L : ℕ) (hL : 0 < L) (d : ℕ → ℕ)
    (hd : ∀ i, 0 < d i) (hdiv : ∀ i, d i ∣ L)
    (hchain : ∀ i j, i ≤ j → d i ∣ d j) (n : ℕ) :
    (∃ residues : ℕ → Fin L,
      (↑(Finset.range n) : Set ℕ).PairwiseDisjoint
        (fun i => cell L (d i) (residues i))) ↔
      (∑ i ∈ Finset.range n, L/d i) ≤ L := by
  let _ : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
  simpa only [Fintype.card_fin] using
    nested_uniform_pack (fun i => cell L (d i)) (fun i => L/d i)
      (fun i => cell_self L (d i))
      (fun i => card_cell L (d i) (hd i) (hdiv i))
      (fun i j hij => cell_nested L (d i) (d j) (hchain i j hij)) n

/-- The repeated prime-power coordinate of the covering-system problem:
the p-adic Kraft packing is possible iff the exact integer capacity
budget holds. Primality is not needed; the base need only be positive. -/
theorem prime_power_kraft (p E : ℕ) (hp : 0 < p) (e : ℕ → ℕ)
    (he : ∀ i, e i ≤ E) (hm : Monotone e) (n : ℕ) :
    (∃ residues : ℕ → Fin (p^E),
      (↑(Finset.range n) : Set ℕ).PairwiseDisjoint
        (fun i => cell (p^E) (p^(e i)) (residues i))) ↔
      (∑ i ∈ Finset.range n, p^E/p^(e i)) ≤ p^E := by
  exact divisor_chain_kraft (p^E) (pow_pos hp _) (fun i => p^(e i))
    (fun _ => pow_pos hp _) (fun i => pow_dvd_pow p (he i))
    (fun i j hij => pow_dvd_pow p (hm hij)) n

/-- Sharp maximum coverage for every finite ordered chain of divisors,
including chains with total reciprocal mass greater than one. -/
theorem divisor_chain_maximum (L : ℕ) (hL : 0 < L) (d : ℕ → ℕ)
    (hd : ∀ i, 0 < d i) (hdiv : ∀ i, d i ∣ L)
    (hchain : ∀ i j, i ≤ j → d i ∣ d j) (n : ℕ) :
    (∀ residues : ℕ → Fin L,
      ((Finset.range n).biUnion (fun i => cell L (d i) (residues i))).card ≤
      min (∑ i ∈ Finset.range n, L/d i) L) ∧
    ∃ residues : ℕ → Fin L,
      ((Finset.range n).biUnion (fun i => cell L (d i) (residues i))).card =
      min (∑ i ∈ Finset.range n, L/d i) L := by
  let _ : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
  simpa only [Fintype.card_fin] using
    nested_union_exact (fun i => cell L (d i)) (fun i => L/d i)
      (fun i => cell_self L (d i))
      (fun i => card_cell L (d i) (hd i) (hdiv i))
      (fun i j hij => cell_nested L (d i) (d j) (hchain i j hij)) n

/-- Divisibility-chain hypothesis cannot be dropped: the two coprime
moduli 2 and 3 have capacity sum 5/6, but always overlap. -/
theorem nonchain_control : ∀ x y : Fin 6,
    (cell 6 2 x ∪ cell 6 3 y).card = 4 := by decide

#print axioms nonchain_control
#print axioms nested_union_exact
#print axioms divisor_chain_maximum
#print axioms card_cell
#print axioms divisor_chain_kraft
#print axioms prime_power_kraft
#print axioms nested_uniform_pack
#print axioms cell_nested
end Erdos278.KraftPacking
