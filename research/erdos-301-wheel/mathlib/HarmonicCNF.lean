/-
Copyright 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HarmonicRUP
import HarmonicTiling

open Finset
open Erdos301.RUP
namespace Erdos301.Cert

def pos (v : ℕ) : ℕ := 2*v
def neg (v : ℕ) : ℕ := 2*v+1

@[simp] theorem eval_pos (s : ℕ → Bool) (v : ℕ) : litEval s (pos v) = s v := by
  unfold litEval pos
  have h : 2*v%2=0 := by omega
  rw [ite_eq_left h]; congr 1; omega

@[simp] theorem eval_neg (s : ℕ → Bool) (v : ℕ) : litEval s (neg v) = !(s v) := by
  unfold litEval neg
  have h : ¬ (2*v+1)%2=0 := by omega
  rw [ite_eq_right h]
  have hdiv : (2*v+1)/2 = v := by omega
  rw [hdiv]

def count (S : Finset ℕ) (i : ℕ) := (S.filter (· < i)).card

theorem count_mono (S : Finset ℕ) : Monotone (count S) := by
  intro i j hij
  apply card_le_card
  intro x hx
  exact mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.trans_le hij⟩

theorem count_le (S : Finset ℕ) (i : ℕ) : count S i ≤ S.card := card_le_card (filter_subset _ _)

theorem count_succ_mem (S : Finset ℕ) {i : ℕ} (hi : i ∈ S) :
    count S (i+1) = count S i+1 := by
  have h : S.filter (· < i+1) = insert i (S.filter (· < i)) := by
    ext j
    simp only [mem_filter,mem_insert]
    constructor
    · intro hj; by_cases e : j=i
      · exact Or.inl e
      · exact Or.inr ⟨hj.1,by have := hj.2; omega⟩
    · rintro (rfl|⟨hj,hh⟩)
      · exact ⟨hi,by omega⟩
      · exact ⟨hj,by omega⟩
  simp only [count,h]
  rw [card_insert_of_notMem (by simp)]

def v (n r i j : ℕ) : ℕ := n+i*r+j

/-- Atlas of the truth values of selection and unary prefix counters. -/
def assign (S : Finset ℕ) (n r x : ℕ) : Bool :=
  if x ≤ n then decide (x-1 ∈ S)
  else decide ((x-n-1)%r+1 ≤ count S ((x-n-1)/r))

theorem assign_member (S : Finset ℕ) {n r i : ℕ} (hi : i<n) :
    assign S n r (i+1) = decide (i∈S) := by
  simp [assign,show i+1≤n by omega]

theorem assign_counter (S : Finset ℕ) {n r i j : ℕ} (hj : 1≤j) (hjr : j≤r) :
    assign S n r (v n r i j) = decide (j ≤ count S i) := by
  have hgt : ¬ v n r i j≤n := by unfold v; omega
  have he : v n r i j-n-1 = i*r+(j-1) := by unfold v; omega
  have hmod : (i*r+(j-1))%r = j-1 := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hdiv : (i*r+(j-1))/r = i := by
    rw [Nat.mul_comm i r, Nat.mul_add_div (by omega : 0<r),Nat.div_eq_of_lt (by omega),add_zero]
  simp [assign,hgt,he,hmod,hdiv,show j-1+1=j by omega]

def unitMember (n r i : ℕ) := [neg (i+1),pos (v n r (i+1) 1)]
def carry (n r i j : ℕ) := [neg (v n r i j),pos (v n r (i+1) j)]
def rise (n r i j : ℕ) := [neg (i+1),neg (v n r i (j-1)),pos (v n r (i+1) j)]

/-- Exact CNF order used by the untrusted SAT search. Previous prefix lower
bounds and the now-exhausted tail budget are included as checked units. -/
def clauses (n r : ℕ) (E : List (List ℕ)) (prev : List (ℕ×ℕ)) : List (List ℕ) :=
  E.map (fun e => e.map (fun i => pos (i+1))) ++
  (List.range n).flatMap (fun i => [unitMember n r i] ++
    (List.range r).map (fun j => carry n r i (j+1)) ++
    (List.range (r-1)).map (fun j => rise n r i (j+2))) ++
  [[neg (v n r n r)]] ++
  prev.map (fun z => [pos (v n r z.1 z.2)]) ++
  (match prev.getLast? with
   | none => []
   | some z => (List.range (n-z.1)).map (fun i => [neg (z.1+i+1)]))

def db (n r : ℕ) (E : List (List ℕ)) (prev : List (ℕ×ℕ)) : Array ℕ :=
  (clauses n r E prev).toArray.map mask

theorem tail_empty {S : Finset ℕ} {r m : ℕ} (hcard : S.card < r)
    (hold : r-1 ≤ count S m) {i : ℕ} (hi : m ≤ i) : i ∉ S := by
  classical
  intro hm
  have hnot : i ∉ S.filter (· < m) := by simp [not_lt_of_ge hi]
  have hsub : insert i (S.filter (· < m)) ⊆ S := by
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · exact hm
    · exact (mem_filter.mp hj).1
  have hh := card_le_card hsub
  rw [card_insert_of_notMem hnot] at hh
  unfold count at hold
  omega

/-- Every hypothetical small hitting set satisfies the actual CNF; the
SAT solver and certificate generation are not trusted. -/
theorem cnf_sat {S : Finset ℕ} {n r : ℕ} (hr : 0<r)
    (hcard : S.card < r) (E : List (List ℕ)) (prev : List (ℕ×ℕ))
    (hE : ∀ e ∈ E, ∃ i ∈ e, i<n ∧ i∈S)
    (hprev : ∀ z ∈ prev, 1≤z.2 ∧ z.2≤r ∧ z.2≤count S z.1)
    (hlast : ∀ z, prev.getLast?=some z → r-1≤count S z.1) :
    DatabaseSat (assign S n r) (db n r E prev) := by
  classical
  let s := assign S n r
  have aux : ∀ c ∈ clauses n r E prev, ∃ l∈c, litEval s l=true := by
    intro c hc
    simp only [clauses,List.mem_append,List.mem_map,List.mem_flatMap,List.mem_singleton] at hc
    rcases hc with (((⟨edge,he,rfl⟩ | ⟨i,hi,hh⟩) | rfl) | ⟨z,hz,rfl⟩) | ht
    · obtain ⟨i,hi,hin,his⟩ := hE edge he
      exact ⟨pos (i+1),List.mem_map.mpr ⟨i,hi,rfl⟩,by
        simp [s,assign_member S hin,his]⟩
    · have hin := List.mem_range.mp hi
      rcases hh with (rfl | ⟨j,hj,rfl⟩) | ⟨j,hj,rfl⟩
      · by_cases his : i∈S
        · have hh := count_succ_mem S his
          refine ⟨pos (v n r (i+1) 1),by simp [unitMember],?_⟩
          simp [s,assign_counter S (by omega : 1≤(1:ℕ)) (by omega : 1≤r)]
          omega
        · exact ⟨neg (i+1),by simp [unitMember],by simp [s,assign_member S hin,his]⟩
      · have hjr : j+1≤r := by have := List.mem_range.mp hj; omega
        by_cases h : j+1≤count S i
        · refine ⟨pos (v n r (i+1) (j+1)),by simp [carry],?_⟩
          have hh : j+1≤count S (i+1) := h.trans (count_mono S (show i ≤ i + 1 by omega))
          simp [s,assign_counter S (by omega : 1≤j+1) hjr]
          omega
        · exact ⟨neg (v n r i (j+1)),by simp [carry],by
            simp [s,assign_counter S (by omega : 1≤j+1) hjr,h]⟩
      · have hjr : j+2≤r := by have := List.mem_range.mp hj; omega
        by_cases hiS : i∈S
        · by_cases h : j+2-1≤count S i
          · have hh := count_succ_mem S hiS
            refine ⟨pos (v n r (i+1) (j+2)),by simp [rise],?_⟩
            simp [s,assign_counter S (by omega : 1≤j+2) hjr]
            omega
          · have hn : ¬ j+1≤count S i := by omega
            exact ⟨neg (v n r i (j+1)),by simp [rise],by
                simp [s,assign_counter S (by omega : 1≤j+1) (by omega : j+1≤r),hn]⟩
        · exact ⟨neg (i+1),by simp [rise],by simp [s,assign_member S hin,hiS]⟩
    · refine ⟨neg (v n r n r),by simp,?_⟩
      simp [s,assign_counter S (by omega : 1≤r) (le_refl r)]
      linarith [count_le S n]
    · obtain ⟨h1,h2,h3⟩ := hprev z hz
      exact ⟨pos (v n r z.1 z.2),by simp,by simp [s,assign_counter S h1 h2,h3]⟩
    · cases h : prev.getLast? with
      | none => simp [h] at ht
      | some z =>
        simp only [h,List.mem_map] at ht
        obtain ⟨i,hi,rfl⟩ := ht
        have hin : z.1+i<n := by have := List.mem_range.mp hi; omega
        have hn := tail_empty hcard (hlast z h) (show z.1≤z.1+i by omega)
        exact ⟨neg (z.1+i+1),by simp,by simp [s,assign_member S hin,hn]⟩
  intro i hi
  have hlen : i < (clauses n r E prev).length := by simpa [db] using hi
  have hmem := List.getElem_mem hlen
  obtain ⟨l,hl,he⟩ := aux _ hmem
  refine ⟨l,?_ ,he⟩
  simpa only [db,Array.getElem_map,List.getElem_toArray] using (mask_mem _ _).mpr hl

#print axioms cnf_sat
end Erdos301.Cert
