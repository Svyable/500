module

public import Enhanced

@[expose] public section
/-! Distinct entries of a balanced row cannot both lie at narrow positions. -/
namespace Branching
open Finset Equiv
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {K : Type*} [Field K]
set_option maxHeartbeats 1000000

/-- Even after deleting one position, a balanced row retains two distinct
values unless it was constant. This gives a second full-width fiber. -/
theorem balanced_gain {m : ℕ} (hm : 3 ≤ m) (size : Fintype.card I = 2*m)
    (two : (2:K) ≠ 0) (cast : ((2*m:ℕ):K) = 1) (D : I → I → K)
    (row : ∀ x, ∑ i, D x i = 1) (col : ∀ i, ∑ x, D x i = 1)
    (S : Finset (Perm I))
    (cover : ∀ x i y j : I, x ≠ y → i ≠ j → D x j + D y i ≠ 0 →
      ∃ r ∈ S, r i = x ∧ r j = y)
    (exchange : ∀ r ∈ S, ∀ U : Finset I, 2 < U.card →
      ∃ t ∈ S, t ≠ r ∧ ∀ j ∉ U, t j = r j)
    (heavy : ∀ x j, m ≤ (univ.filter fun k => D x k = D x j).card) :
    (2*m^2 + 2*m - 2) * (m-1).factorial ^ 2 ≤ S.card := by
  let Q := (m-1).factorial ^ 2
  let T := fun x i => (S.filter fun r => r.symm x = i).card
  have wide (x i y : I) (xy : x ≠ y) (all : ∀ l, D x l + D y i ≠ 0) :
      (2*m-1)*Q ≤ T x i := by
    have w := split_left hm size S exchange (x := x) (i := i) (y := y) (univ.erase i)
      (fun j hj => ⟨(mem_erase.mp hj).1.symm,cover x i y j xy (mem_erase.mp hj).1.symm (all j)⟩)
    rw [card_erase_of_mem (mem_univ _), card_univ, size] at w
    exact w
  have other (x i j : I) : ∃ l, i ≠ l ∧ D x l = D x j := by
    by_contra! h
    have sub : (univ.filter fun k => D x k = D x j) ⊆ ({i} : Finset I) := by
      intro k hk
      exact mem_singleton.mpr (by by_contra ne; exact h k (Ne.symm ne) (mem_filter.mp hk).2)
    have bound := (heavy x j).trans (card_le_card sub)
    rw [card_singleton] at bound
    omega
  have base : ∃ x, (∀ i, m*Q ≤ T x i) ∧
      ∀ i, ∃ l, i ≠ l ∧ (2*m-1)*Q ≤ T x l := by
    by_cases e : ∃ x j k, D x j ≠ D x k
    · obtain ⟨x,j,k,ne⟩ := e
      refine ⟨x, ?_, ?_⟩
      · intro i
        have given := out_lower hm size D S cover exchange (x := x) (i := i)
          (D x i) (other x i i)
        obtain ⟨a,da⟩ : ∃ a, D x a ≠ D x i := by
          by_cases h : D x j = D x i
          · exact ⟨k,fun g => ne (h.trans g.symm)⟩
          exact ⟨j,h⟩
        refine (Nat.mul_le_mul_right Q ((heavy x a).trans (card_le_card ?_))).trans given
        intro b hb
        have dis : D x b ≠ D x i := fun v => da ((mem_filter.mp hb).2.symm.trans v)
        exact mem_erase.mpr ⟨fun eq => dis (congrArg (D x) eq),mem_filter.mpr ⟨mem_univ _,dis⟩⟩
      intro i
      obtain ⟨a,ia,ha⟩ := other x i j
      obtain ⟨b,ib,hb⟩ := other x i k
      obtain ⟨y,xy,diff⟩ := another_row D col (show D x a ≠ D x b by rwa [ha,hb])
      by_cases l : ∀ u, D x u + D y a ≠ 0
      · exact ⟨a,ia,wide x a y xy l⟩
      push Not at l
      obtain ⟨u,hu⟩ := l
      refine ⟨b,ib,wide x b y xy ?_⟩
      intro v hv
      have uv : D x u ≠ D x v := fun eq =>
        diff (add_left_cancel (hu.trans (by rw [eq,hv])))
      have pair := fun z => pair_sum size cast (D z) (row z) (heavy z)
      have q : (2:K) + 2 = 0 := by
        calc
          _ = (D x u + D x v) + (D y a + D y b) := by rw [pair y a b diff,pair x u v uv]
          _ = 0 := by rw [add_add_add_comm,hu,hv,zero_add]
      exact mul_ne_zero two two (by rwa [two_mul])
    push Not at e
    have all (x j : I) : D x j = 1 := by
      have h := row x
      rw [sum_congr rfl (fun k _ => e x k j),sum_const,card_univ,size,nsmul_eq_mul,cast,
        one_mul] at h
      exact h
    obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
    obtain ⟨y,xy,_⟩ := other x x x
    have full (i : I) : (2*m-1)*Q ≤ T x i := by
      refine wide x i y xy fun j => ?_
      rw [all,all,one_add_one_eq_two]
      exact two
    refine ⟨x,fun i => (Nat.mul_le_mul_right Q (show m ≤ 2*m-1 by omega)).trans (full i),?_⟩
    intro i
    obtain ⟨j,ij,_⟩ := other x i i
    exact ⟨j,ij,full j⟩
  obtain ⟨x,lo,big⟩ := base
  obtain ⟨i,_,hi⟩ := big x
  obtain ⟨j,ij,hj⟩ := big i
  have hj' : j ∈ univ.erase i := mem_erase.mpr ⟨ij.symm,mem_univ _⟩
  have rest : (∑ _l ∈ (univ.erase i).erase j, m*Q) ≤
      ∑ l ∈ (univ.erase i).erase j, T x l := sum_le_sum fun l _ => lo l
  rw [sum_const,smul_eq_mul,card_erase_of_mem hj',card_erase_of_mem (mem_univ _),
    card_univ,size] at rest
  have tot := Nat.add_le_add (Nat.add_le_add rest hj) hi
  rw [sum_erase_add _ (T x) hj',sum_erase_add _ (T x) (mem_univ i),
    ← Nat.mul_assoc,← Nat.add_mul,← Nat.add_mul] at tot
  have eq : (2*m-1-1)*m + (2*m-1) + (2*m-1) = 2*m^2 + 2*m - 2 := by
    rw [Nat.sub_mul,Nat.sub_mul,Nat.mul_assoc 2 m m,pow_two]
    have h : m ≤ m*m := Nat.le_mul_of_pos_left m (by omega)
    omega
  rw [eq] at tot
  exact tot.trans (sum_lower S univ (fun t => t.symm x) (T x) (fun _ _ => le_rfl))

end Branching
