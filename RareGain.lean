module

public import HighDegree
public import BinaryCounts
public import Mathlib.Tactic.Linarith

@[expose] public section
/-! The gain for an unbalanced row, including the exceptional singleton case. -/
namespace Branching
open Finset Equiv
open scoped Classical
set_option maxHeartbeats 1200000
variable {I : Type} [Fintype I] [DecidableEq I] {K : Type*} [Field K]
variable {m p : ℕ} [CharP K p]
variable (hm : 3 ≤ m) (size : Fintype.card I = 2*m) (shape : p+1 = 2*m)
    (D : I → I → K) (row : ∀ x, ∑ i, D x i = 1) (col : ∀ i, ∑ x, D x i = 1)
    (S : Finset (Perm I))
    (cover : ∀ x i y j : I, x ≠ y → i ≠ j → D x j + D y i ≠ 0 →
      ∃ r ∈ S, r i = x ∧ r j = y)
    (exchange : ∀ r ∈ S, ∀ U : Finset I, 2 < U.card →
      ∃ t ∈ S, t ≠ r ∧ ∀ j ∉ U, t j = r j)

include hm size shape row col cover exchange in
/-- Deleting a pivot in a binary row leaves at least m+1 entries of the
second value. If exactly m+1 remain, matching the multiplicities in the
opposite column exposes the large square needed for an extra split. -/
private lemma binary_gain (x i : I) (u v : K) (uv : u ≠ v)
    (bin : ∀ j, D x j = u ∨ D x j = v)
    (hit : ∃ j, i ≠ j ∧ D x j = u)
    (many : m+1 ≤ ((univ.filter fun j => D x j ≠ u).erase i).card) :
    (m+2)*(m-1).factorial ^ 2 ≤ (S.filter fun r => r.symm x = i).card := by
  by_cases more : m+2 ≤ ((univ.filter fun j => D x j ≠ u).erase i).card
  · exact (Nat.mul_le_mul_right _ more).trans (out_lower hm size D S cover exchange u hit)
  let G := (univ.erase i).filter fun j => D x j ≠ u
  have cg : G.card = m+1 := by
    have e : G = (univ.filter fun j => D x j ≠ u).erase i := by
      ext k
      simp [G]
    rw [e]
    omega
  by_cases narrow : ∀ y, x ≠ y → u + D y i = 0 ∨ v + D y i = 0
  · let Y := (univ.erase x).filter fun y => u + D y i = 0
    have cy : Y.card = m+1 := binary_counts hm size shape D row col x i u v uv bin cg narrow
    apply extra_degree hm size S exchange G Y cg cy (by simp [G])
    intro j hj y hy
    obtain ⟨ji,n⟩ := mem_filter.mp hj
    obtain ⟨yx,e⟩ := mem_filter.mp hy
    exact cover x i y j (mem_erase.mp yx).1.symm (mem_erase.mp ji).1.symm
      (fun f => n (add_right_cancel (f.trans e.symm)))
  push Not at narrow
  obtain ⟨y,xy,nu,nv⟩ := narrow
  have h := split_left hm size S exchange (x := x) (i := i) (y := y) (univ.erase i)
    (fun j hj => by
      have ij := (mem_erase.mp hj).1.symm
      refine ⟨ij,cover x i y j xy ij ?_⟩
      rcases bin j with e | e
      · rw [e]; exact nu
      · rw [e]; exact nv)
  rw [card_erase_of_mem (mem_univ _),card_univ,size] at h
  exact (Nat.mul_le_mul_right _ (show m+2 ≤ 2*m-1 by omega)).trans h

include hm size cover exchange in
/-- A nonconstant remaining row already gives an occupied one-position fiber. -/
private lemma occupied (x i j k : I) (ij : i ≠ j) (ik : i ≠ k) (ne : D x j ≠ D x k) :
    m * (m-1).factorial ^ 2 ≤ (S.filter fun r => r.symm x = i).card := by
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (univ.erase x).card by
    rw [card_erase_of_mem (mem_univ _),card_univ,size]; omega)
  have xy := (mem_erase.mp hy).1.symm
  have hit : ∃ r ∈ S, r i = x := by
    by_cases h : D x j + D y i = 0
    · obtain ⟨r,hr,e,_⟩ := cover x i y k xy ik
        (fun f => ne (add_right_cancel (h.trans f.symm)))
      exact ⟨r,hr,e⟩
    obtain ⟨r,hr,e,_⟩ := cover x i y j xy ij h
    exact ⟨r,hr,e⟩
  rw [← quota_two,show m * quota 2 (2*(m-1)) = quota 2 (2*(m-1)+1) by
    rw [quota,show 2*(m-1)/2+1=m by omega]]
  apply count_on _ (univ.erase i)
  · rw [card_erase_of_mem (mem_univ _),card_univ,size]; omega
  · obtain ⟨r,hr,e⟩ := hit
    exact ⟨r,mem_filter.mpr ⟨hr,r.symm_apply_eq.mpr e.symm⟩⟩
  intro r hr U hu big
  obtain ⟨rS,e⟩ := mem_filter.mp hr
  obtain ⟨t,ht,nt,fix⟩ := exchange r rS U big
  have ni : i ∉ U := fun h => (mem_erase.mp (hu h)).1 rfl
  exact ⟨t,mem_filter.mpr ⟨ht,t.symm_apply_eq.mpr
    ((r.symm_apply_eq.mp e).trans (fix i ni).symm)⟩,nt,fix⟩

include hm size shape row col cover exchange in
private lemma singleton_gain (x j : I)
    (single : (univ.filter fun i => D x i = D x j).card = 1) :
    (2*m^2 + 2*m - 2) * (m-1).factorial ^ 2 ≤ S.card := by
  let G := univ.erase j
  let T := fun i => (S.filter fun r => r.symm x = i).card
  let Q := (m-1).factorial ^ 2
  have cg : G.card = 2*m-1 := by
    unfold G
    rw [card_erase_of_mem (mem_univ _),card_univ,size]
  have only : (univ.filter fun i => D x i = D x j) = {j} := by
    apply eq_of_subset_of_card_le
    · intro k hk
      by_contra notin
      have low := card_le_card (show insert k {j} ⊆ (univ.filter fun i => D x i = D x j)
        from insert_subset hk (singleton_subset_iff.mpr (by simp)))
      rw [card_insert_of_notMem notin,card_singleton,single] at low
      omega
    simp [single]
  have same : (univ.filter fun i => D x i ≠ D x j) = G := by
    ext i
    have e := Finset.ext_iff.mp only i
    simp only [mem_filter,mem_univ,true_and,mem_singleton] at e
    simp [G,Ne,e]
  have old (i : I) (hi : i ∈ G) :
      ((univ.filter fun k => D x k ≠ D x j).erase i).card = 2*m-2 := by
    rw [same,card_erase_of_mem hi,cg]; omega
  by_cases diff : ∃ k ∈ G, ∃ l ∈ G, D x k ≠ D x l
  · obtain ⟨k,hk,l,hl,ne⟩ := diff
    have one := occupied hm size D S cover exchange x j k l
      (mem_erase.mp hk).1.symm (mem_erase.mp hl).1.symm ne
    have b : (∑ _i ∈ G, (2*m-2)*Q) ≤ ∑ i ∈ G, T i := by
      apply sum_le_sum
      intro i hi
      have v := out_lower hm size D S cover exchange (x:=x) (i:=i) (D x j)
        ⟨j,(mem_erase.mp hi).1,rfl⟩
      rw [old i hi] at v
      exact v
    rw [sum_const,smul_eq_mul,← Nat.mul_assoc,cg] at b
    change m*Q ≤ T j at one
    have v := Nat.add_le_add b one
    rw [← Nat.add_mul,show ∑ i ∈ G, T i = ∑ i ∈ univ.erase j, T i from rfl,
      sum_erase_add _ _ (mem_univ j)] at v
    have lbd : 2*m^2 + 2*m - 2 ≤ (2*m-1)*(2*m-2)+m := by
      rw [Nat.sub_mul,Nat.mul_sub,Nat.one_mul]
      by_cases e : m = 3
      · subst m; decide
      have : 4*m ≤ m*m := Nat.mul_le_mul_right m (by omega)
      rw [sq, Nat.mul_assoc, Nat.mul_left_comm m 2 m]
      omega
    exact ((Nat.mul_le_mul_right Q lbd).trans v).trans
      (sum_lower S univ (fun r => r.symm x) T (fun _ _ => le_rfl))
  push Not at diff
  have b : (∑ _i ∈ G, (m+2)*Q) ≤ ∑ i ∈ G, T i := by
    apply sum_le_sum
    intro i hi
    have ne : D x i ≠ D x j := (mem_filter.mp (same.symm ▸ hi : i ∈
      (univ.filter fun k => D x k ≠ D x j))).2
    refine binary_gain hm size shape D row col S cover exchange x i (D x j) (D x i)
      ne.symm ?_ ⟨j,(mem_erase.mp hi).1,rfl⟩ ?_
    · intro k
      by_cases e : k = j
      · left; rw [e]
      exact Or.inr (diff k (mem_erase.mpr ⟨e,mem_univ _⟩) i hi)
    rw [old i hi]; omega
  rw [sum_const,smul_eq_mul,← Nat.mul_assoc,cg] at b
  have lbd : 2*m^2 + 2*m - 2 ≤ (2*m-1)*(m+2) := by
    rw [Nat.sub_mul,Nat.mul_add,Nat.one_mul,Nat.mul_assoc,sq]; omega
  exact ((Nat.mul_le_mul_right Q lbd).trans b).trans
    (sum_lower S G (fun r => r.symm x) T (fun _ _ => le_rfl))

include hm size shape row col cover exchange in
/-- Count inverse-position fibers in a row with a value occurring less than m times. -/
theorem rare_gain (x j : I) (rare : (univ.filter fun k => D x k = D x j).card < m) :
    (2*m^2 + 2*m - 2) * (m-1).factorial ^ 2 ≤ S.card := by
  let H := univ.filter fun k => D x k = D x j
  let G := univ.filter fun k => D x k ≠ D x j
  let T := fun i => (S.filter fun r => r.symm x = i).card
  let Q := (m-1).factorial ^ 2
  by_cases single : ∃ k, (univ.filter fun l => D x l = D x k).card = 1
  · obtain ⟨k,hk⟩ := single
    exact singleton_gain hm size shape D row col S cover exchange x k hk
  push Not at single
  have twice (k : I) : 2 ≤ (univ.filter fun l => D x l = D x k).card := by
    have h := card_pos.mpr (show (univ.filter fun l => D x l = D x k).Nonempty from
      ⟨k,by simp⟩)
    have := single k
    omega
  have other (i k : I) : ∃ l, i ≠ l ∧ D x l = D x k := by
    by_contra! bad
    have sub : (univ.filter fun l => D x l = D x k) ⊆ ({i} : Finset I) := by
      intro l hl
      exact mem_singleton.mpr (by by_contra ne; exact bad l (Ne.symm ne) (mem_filter.mp hl).2)
    have bound := (twice k).trans (card_le_card sub)
    rw [card_singleton] at bound
    omega
  have total : H.card + G.card = 2*m := by
    rw [← size,← card_univ]; exact card_filter_add_card_filter_not _
  change H.card < m at rare
  have hg : m+1 ≤ G.card := by omega
  have finish (lb : ∀ i, (m+1)*Q ≤ T i) :
      (2*m^2 + 2*m - 2) * Q ≤ S.card := by
    have b := sum_lower S univ (fun r => r.symm x) (fun _ => (m+1)*Q) (fun i _ => lb i)
    rw [sum_const,smul_eq_mul,card_univ,size,← Nat.mul_assoc] at b
    exact (Nat.mul_le_mul_right Q (show 2*m^2 + 2*m - 2 ≤ 2*m*(m+1) by
      rw [Nat.mul_add,Nat.mul_assoc,Nat.mul_one,sq]; omega)).trans b
  have plain (i : I) : (G.erase i).card * Q ≤ T i :=
    out_lower hm size D S cover exchange (D x j) (other i j)
  by_cases big : m+2 ≤ G.card
  · apply finish
    intro i
    apply (Nat.mul_le_mul_right Q _).trans (plain i)
    by_cases h : i ∈ G
    · rw [card_erase_of_mem h]; omega
    rw [erase_eq_of_notMem h]; omega
  have cg : G.card = m+1 := by omega
  have ch : H.card = m-1 := by omega
  by_cases bin : ∃ v, ∀ l, D x l = D x j ∨ D x l = v
  · obtain ⟨v,bv⟩ := bin
    obtain ⟨k,hk⟩ := card_pos.mp (show 0 < G.card by omega)
    have uv : D x j ≠ v := by
      have ne := (mem_filter.mp hk).2
      exact fun e => ne (((bv k).resolve_left ne).trans e.symm)
    have a : (∑ _i ∈ H, (m+2)*Q) ≤ ∑ i ∈ H, T i := by
      apply sum_le_sum
      intro i hi
      apply binary_gain hm size shape D row col S cover exchange x i (D x j) v uv bv (other i j)
      have ni : i ∉ G := fun e => (mem_filter.mp e).2 (mem_filter.mp hi).2
      change m+1 ≤ (G.erase i).card
      rw [erase_eq_of_notMem ni,cg]
    have b : (∑ _i ∈ G, m*Q) ≤ ∑ i ∈ G, T i := by
      apply sum_le_sum
      intro i hi
      have s := plain i
      rw [card_erase_of_mem hi,cg,Nat.add_sub_cancel] at s
      exact s
    have z := Nat.add_le_add a b
    have eq : ∑ i ∈ H, T i + ∑ i ∈ G, T i = ∑ i, T i :=
      sum_filter_add_sum_filter_not univ (fun k => D x k = D x j) T
    rw [eq,sum_const,sum_const,smul_eq_mul,smul_eq_mul,ch,cg,← Nat.mul_assoc,
      ← Nat.mul_assoc,← Nat.add_mul] at z
    have val : (m-1)*(m+2)+(m+1)*m = 2*m^2 + 2*m - 2 := by
      have : 3*m ≤ m*m := Nat.mul_le_mul_right m hm
      rw [Nat.sub_mul,Nat.one_mul,Nat.mul_add,Nat.add_mul,Nat.one_mul,sq]
      omega
    rw [val] at z
    exact z.trans (sum_lower S univ (fun t => t.symm x) T (fun _ _ => le_rfl))
  push Not at bin
  apply finish
  intro i
  by_cases ok : D x i = D x j
  · have ni : i ∉ G := fun h => (mem_filter.mp h).2 ok
    have a := plain i
    rw [erase_eq_of_notMem ni,cg] at a
    exact a
  obtain ⟨k,kj,ki⟩ := bin (D x i)
  let A := univ.filter fun l => D x l = D x i
  let B := univ.filter fun l => D x l = D x k
  have sub : A ∪ B ⊆ G := by
    intro l hl
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_union.mp hl with h | h
    · exact fun t => ok ((mem_filter.mp h).2.symm.trans t)
    exact fun t => kj ((mem_filter.mp h).2.symm.trans t)
  have dis : Disjoint A B := disjoint_left.mpr fun l ha hb =>
    ki ((mem_filter.mp hb).2.symm.trans (mem_filter.mp ha).2)
  have count := card_le_card sub
  rw [card_union_of_disjoint dis,cg] at count
  have twoB : 2 ≤ B.card := twice k
  let E := univ.filter fun l => D x l ≠ D x i
  have tot : A.card + E.card = 2*m := by
    rw [← size,← card_univ]; exact card_filter_add_card_filter_not _
  have ni : i ∉ E := by simp [E]
  have s : (E.erase i).card * Q ≤ T i :=
    out_lower hm size D S cover exchange (D x i) (other i i)
  rw [erase_eq_of_notMem ni] at s
  exact (Nat.mul_le_mul_right Q (show m+1 ≤ E.card by omega)).trans s

end Branching
