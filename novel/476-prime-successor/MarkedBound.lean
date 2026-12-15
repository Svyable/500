import Adaptive
import CountFormula


/-! A lower bound from two prescribed images and alternatives on triples. -/
namespace Branching
open Finset Equiv
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {K : Type*} [Field K]
set_option maxHeartbeats 1000000

omit [Fintype I] in
/-- A partition into possibly empty fibers. -/
private lemma sum_lower (S : Finset (Perm I)) (L : Finset I) (f : Perm I → I)
    (v : I → ℕ) (lb : ∀ i ∈ L, v i ≤ (S.filter fun r => f r = i).card) :
    ∑ i ∈ L, v i ≤ S.card := by
  have a := sum_le_sum lb
  rw [sum_card_fiberwise_eq_card_filter] at a
  exact a.trans (card_filter_le _ _)

/-- Any occupied two-position fiber inherits all the exchanges on the other slots. -/
private lemma fiber_lower {m : ℕ} (hm : 3 ≤ m) (size : Fintype.card I = 2*m)
    (S : Finset (Perm I))
    (exchange : ∀ r ∈ S, ∀ U : Finset I, 2 < U.card →
      ∃ t ∈ S, t ≠ r ∧ ∀ j ∉ U, t j = r j)
    {x i y j : I} (ij : i ≠ j) (hit : ∃ r ∈ S, r i = x ∧ r j = y) :
    (m-1).factorial ^ 2 ≤
      ((S.filter fun r => r.symm x = i).filter fun r => r j = y).card := by
  rw [← quota_two]
  apply count_on _ ((univ.erase i).erase j)
  · rw [card_erase_of_mem (mem_erase.mpr ⟨ij.symm,mem_univ _⟩),
      card_erase_of_mem (mem_univ _), card_univ, size]
    omega
  · obtain ⟨r,hr,ru,rv⟩ := hit
    exact ⟨r,mem_filter.mpr ⟨mem_filter.mpr ⟨hr,r.symm_apply_eq.mpr ru.symm⟩,rv⟩⟩
  intro r hr U hu big
  obtain ⟨h,rv⟩ := mem_filter.mp hr
  obtain ⟨s,ru⟩ := mem_filter.mp h
  obtain ⟨t,ht,ne,fix⟩ := exchange r s U big
  have ni : i ∉ U := fun hi => (mem_erase.mp (mem_erase.mp (hu hi)).2).1 rfl
  have nj : j ∉ U := fun hj => (mem_erase.mp (hu hj)).1 rfl
  exact ⟨t,mem_filter.mpr ⟨mem_filter.mpr ⟨ht,t.symm_apply_eq.mpr
    ((r.symm_apply_eq.mp ru).trans (fix i ni).symm)⟩,(fix j nj).trans rv⟩,ne,fix⟩

private lemma split_left {m : ℕ} (hm : 3 ≤ m) (size : Fintype.card I = 2*m)
    (S : Finset (Perm I))
    (exchange : ∀ r ∈ S, ∀ U : Finset I, 2 < U.card →
      ∃ t ∈ S, t ≠ r ∧ ∀ j ∉ U, t j = r j)
    {x i y : I} (L : Finset I)
    (all : ∀ j ∈ L, i ≠ j ∧ ∃ r ∈ S, r i = x ∧ r j = y) :
    L.card * (m-1).factorial ^ 2 ≤ (S.filter fun r => r.symm x = i).card := by
  have h := sum_lower (S.filter fun r => r.symm x = i) L (fun r => r.symm y)
    (fun _ => (m-1).factorial ^ 2) (by
      intro j hj
      obtain ⟨ij,hit⟩ := all j hj
      simpa only [Equiv.symm_apply_eq, eq_comm (a := y)] using
        fiber_lower hm size S exchange ij hit)
  simpa only [sum_const,smul_eq_mul] using h

private lemma split_right {m : ℕ} (hm : 3 ≤ m) (size : Fintype.card I = 2*m)
    (S : Finset (Perm I))
    (exchange : ∀ r ∈ S, ∀ U : Finset I, 2 < U.card →
      ∃ t ∈ S, t ≠ r ∧ ∀ j ∉ U, t j = r j)
    {x i j : I} (ij : i ≠ j)
    (all : ∀ y, x ≠ y → ∃ r ∈ S, r i = x ∧ r j = y) :
    (2*m-1) * (m-1).factorial ^ 2 ≤ (S.filter fun r => r.symm x = i).card := by
  have h := sum_lower (S.filter fun r => r.symm x = i) (univ.erase x) (fun r => r j)
    (fun _ => (m-1).factorial ^ 2) (fun y hy =>
      fiber_lower hm size S exchange ij (all y (mem_erase.mp hy).1.symm))
  rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,size] at h
  exact h

/-- If u occurs after deletion of i, all places with a different value
can be counted using a single fixed label, or all labels occur at one place. -/
private lemma out_lower {m : ℕ} (hm : 3 ≤ m) (size : Fintype.card I = 2*m)
    (D : I → I → K) (S : Finset (Perm I))
    (cover : ∀ x i y j : I, x ≠ y → i ≠ j → D x j + D y i ≠ 0 →
      ∃ r ∈ S, r i = x ∧ r j = y)
    (exchange : ∀ r ∈ S, ∀ U : Finset I, 2 < U.card →
      ∃ t ∈ S, t ≠ r ∧ ∀ j ∉ U, t j = r j)
    {x i : I} (u : K) (hit : ∃ j, i ≠ j ∧ D x j = u) :
    ((univ.filter fun j => D x j ≠ u).erase i).card * (m-1).factorial ^ 2 ≤
      (S.filter fun r => r.symm x = i).card := by
  obtain ⟨j,ij,e⟩ := hit
  by_cases a : ∃ y, x ≠ y ∧ u + D y i = 0
  · obtain ⟨y,xy,dy⟩ := a
    apply split_left hm size S exchange (y := y)
    intro k hk
    obtain ⟨ki,h⟩ := mem_erase.mp hk
    exact ⟨ki.symm,cover x i y k xy ki.symm fun v =>
      (mem_filter.mp h).2 (add_right_cancel (v.trans dy.symm))⟩
  push Not at a
  have sub : ((univ.filter fun k => D x k ≠ u).erase i).card ≤ 2*m-1 := by
    rw [← size, ← card_univ, ← card_erase_of_mem (mem_univ i)]
    exact card_le_card (erase_subset_erase _ (filter_subset _ _))
  exact (Nat.mul_le_mul_right _ sub).trans
    (split_right hm size S exchange ij (fun y xy => cover x i y j xy ij (by rw [e]; exact a y xy)))

/-- A value witnessed fewer than m times in a row pays for the improved bound. -/
private lemma rare_row {m : ℕ} (hm : 3 ≤ m) (size : Fintype.card I = 2*m)
    (D : I → I → K) (S : Finset (Perm I))
    (cover : ∀ x i y j : I, x ≠ y → i ≠ j → D x j + D y i ≠ 0 →
      ∃ r ∈ S, r i = x ∧ r j = y)
    (exchange : ∀ r ∈ S, ∀ U : Finset I, 2 < U.card →
      ∃ t ∈ S, t ≠ r ∧ ∀ j ∉ U, t j = r j)
    (x j : I) (rare : (univ.filter fun k => D x k = D x j).card < m) :
    (2*m^2 + m - 1) * (m-1).factorial ^ 2 ≤ S.card := by
  let G := univ.filter fun k => D x k ≠ D x j
  let H := univ.filter fun k => D x k = D x j
  let Q := (m-1).factorial ^ 2
  let T := fun i => (S.filter fun r => r.symm x = i).card
  have total : H.card + G.card = 2*m := by
    rw [← size,← card_univ]; exact card_filter_add_card_filter_not _
  change H.card < m at rare
  have hg : m+1 ≤ G.card := by omega
  have part : ∑ i ∈ G, (G.card-1)*Q ≤ ∑ i ∈ G, T i := by
    apply sum_le_sum
    intro i hi
    have ij : i ≠ j := fun e => (mem_filter.mp hi).2 (congrArg (D x) e)
    have b := out_lower hm size D S cover exchange (x := x) (i := i) (D x j) ⟨j,ij,rfl⟩
    rw [card_erase_of_mem hi] at b
    exact b
  rw [sum_const,smul_eq_mul,← Nat.mul_assoc] at part
  have c : 2*m^2 + m - 1 = (2*m-1)*(m+1) := by
    rw [Nat.sub_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_one,Nat.one_mul,pow_two]
    omega
  by_cases few : H.card ≤ 1
  · have l : 2*m^2 + m - 1 ≤ G.card * (G.card-1) := by
      have a : 2*m-1 ≤ G.card := by omega
      have b : m+1 ≤ G.card-1 := by omega
      rw [c]; exact Nat.mul_le_mul a b
    apply ((Nat.mul_le_mul_right Q l).trans part).trans
    exact sum_lower S G (fun t => t.symm x) T (fun _ _ => le_rfl)
  have hpart : ∑ i ∈ H, G.card*Q ≤ ∑ i ∈ H, T i := by
    apply sum_le_sum
    intro i hi
    obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (H.erase i).card by
      rw [card_erase_of_mem hi]; omega)
    obtain ⟨ki,hk'⟩ := mem_erase.mp hk
    have b := out_lower hm size D S cover exchange (x := x) (i := i) (D x j)
      ⟨k,ki.symm,(mem_filter.mp hk').2⟩
    have ng : i ∉ G := fun g => (mem_filter.mp g).2 (mem_filter.mp hi).2
    rw [erase_eq_of_notMem ng] at b
    exact b
  rw [sum_const,smul_eq_mul,← Nat.mul_assoc] at hpart
  have z := Nat.add_le_add hpart part
  have eq : ∑ i ∈ H, T i + ∑ i ∈ G, T i = ∑ i, T i :=
    sum_filter_add_sum_filter_not univ (fun k => D x k = D x j) T
  rw [eq,← Nat.add_mul] at z
  have l : 2*m^2 + m - 1 ≤ H.card * G.card + G.card * (G.card-1) := by
    rw [c,Nat.mul_comm G.card (G.card-1),← Nat.add_mul]
    exact Nat.mul_le_mul (by omega) hg
  exact ((Nat.mul_le_mul_right Q l).trans z).trans
    (sum_lower S univ (fun t => t.symm x) T (fun _ _ => le_rfl))

omit [DecidableEq I] in
private lemma pair_sum {m : ℕ} (size : Fintype.card I = 2*m) (cast : ((2*m:ℕ):K) = 1)
    (f : I → K) (total : ∑ i, f i = 1)
    (heavy : ∀ j, m ≤ (univ.filter fun k => f k = f j).card)
    (j k : I) (ne : f j ≠ f k) : f j + f k = 2 := by
  let U := univ.filter fun l => f l = f j
  let V := univ.filter fun l => f l ≠ f j
  let T := univ.filter fun l => f l = f k
  have part : U.card + V.card = 2*m := by
    rw [← size,← card_univ]; exact card_filter_add_card_filter_not _
  have sub : T ⊆ V := by
    intro l hl
    exact mem_filter.mpr ⟨mem_univ _,fun e => ne (e.symm.trans (mem_filter.mp hl).2)⟩
  have u : m ≤ U.card := heavy j
  have t : m ≤ T.card := heavy k
  have v := card_le_card sub
  have eq : V = T := (eq_of_subset_of_card_le sub (by omega)).symm
  have s : ∑ l ∈ U, f l + ∑ l ∈ V, f l = ∑ l, f l :=
    sum_filter_add_sum_filter_not univ (fun l => f l = f j) f
  have a : ∑ l ∈ U, f l = ∑ _l ∈ U, f j :=
    sum_congr rfl (fun _ h => (mem_filter.mp h).2)
  have b : ∑ l ∈ T, f l = ∑ _l ∈ T, f k :=
    sum_congr rfl (fun _ h => (mem_filter.mp h).2)
  rw [a,eq,b,total,sum_const,sum_const,show U.card=m by omega,show T.card=m by omega,
    nsmul_eq_mul,nsmul_eq_mul,← mul_add] at s
  rw [Nat.cast_mul,Nat.cast_ofNat] at cast
  calc
    _ = 2 * (m:K) * (f j + f k) := by rw [cast,one_mul]
    _ = 2 := by rw [mul_assoc,s,mul_one]

/-- Two differing columns also differ in a second row. -/
private lemma another_row (D : I → I → K) (col : ∀ i, ∑ x, D x i = 1)
    {x j k : I} (ne : D x j ≠ D x k) :
    ∃ y, x ≠ y ∧ D y j ≠ D y k := by
  by_contra! bad
  have e : ∑ y ∈ univ.erase x, D y j = ∑ y ∈ univ.erase x, D y k :=
    sum_congr rfl fun y hy => bad y (mem_erase.mp hy).1.symm
  have a := sum_erase_add univ (fun y => D y j) (mem_univ x)
  have b := sum_erase_add univ (fun y => D y k) (mem_univ x)
  rw [e,col] at a
  rw [col] at b
  exact ne (add_left_cancel (a.trans b.symm))

/-- A nonconstant balanced row has a place where every other slot is available
for a single second label. -/
private lemma wide_place {m : ℕ} (size : Fintype.card I = 2*m) (two : (2:K) ≠ 0)
    (cast : ((2*m:ℕ):K) = 1) (D : I → I → K)
    (row : ∀ x, ∑ i, D x i = 1) (col : ∀ i, ∑ x, D x i = 1)
    (heavy : ∀ x j, m ≤ (univ.filter fun k => D x k = D x j).card)
    (x : I) :
    ∃ i y, x ≠ y ∧ ∀ l, D x l + D y i ≠ 0 := by
  have pair := fun z => pair_sum size cast (D z) (row z) (heavy z)
  by_cases e : ∃ j k, D x j ≠ D x k
  · obtain ⟨j,k,ne⟩ := e
    obtain ⟨y,xy,diff⟩ := another_row D col ne
    by_contra! bad
    obtain ⟨u,hu⟩ := bad j y xy
    obtain ⟨v,hv⟩ := bad k y xy
    have uv : D x u ≠ D x v := fun eq =>
      diff (add_left_cancel (hu.trans (by rw [eq,hv])))
    have q : (2:K) + 2 = 0 := by
      rw [← pair x u v uv]
      calc
        _ = (D x u + D x v) + (D y j + D y k) := by rw [pair y j k diff,pair x u v uv]
        _ = 0 := by rw [add_add_add_comm,hu,hv,zero_add]
    exact mul_ne_zero two two (by rwa [two_mul])
  push Not at e
  have row1 : ∀ l, D x l = 1 := by
    intro l
    have h := row x
    rw [sum_congr rfl (fun k _ => e k l),sum_const,card_univ,size,nsmul_eq_mul,cast,one_mul] at h
    exact h
  by_contra! bad
  have v (y : I) (xy : x ≠ y) (i : I) : D y i = -1 := by
    obtain ⟨j,hj⟩ := bad i y xy
    rw [row1] at hj
    exact neg_eq_of_add_eq_zero_right hj |>.symm
  have pos : 1 < Fintype.card I := by
    rw [size]
    have h := Fintype.card_pos_iff.mpr (show Nonempty I from ⟨x⟩)
    omega
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (univ.erase x).card by
    rw [card_erase_of_mem (mem_univ _),card_univ]; omega)
  have h := row y
  rw [sum_congr rfl (fun i _ => v y (mem_erase.mp hy).1.symm i),sum_const,card_univ,size,
    nsmul_eq_mul,cast,one_mul] at h
  exact two (one_add_one_eq_two.symm.trans (by simpa only [h] using neg_add_cancel (1:K)))

/-- Two-position coverage and alternatives on triples imply a uniform bound
strictly greater than twice the balanced factorial estimate. -/
theorem marked_bound {m : ℕ} (hm : 3 ≤ m) (size : Fintype.card I = 2*m)
    (two : (2:K) ≠ 0) (cast : ((2*m:ℕ):K) = 1) (D : I → I → K)
    (row : ∀ x, ∑ i, D x i = 1) (col : ∀ i, ∑ x, D x i = 1)
    (S : Finset (Perm I))
    (cover : ∀ x i y j : I, x ≠ y → i ≠ j → D x j + D y i ≠ 0 →
      ∃ r ∈ S, r i = x ∧ r j = y)
    (exchange : ∀ r ∈ S, ∀ U : Finset I, 2 < U.card →
      ∃ t ∈ S, t ≠ r ∧ ∀ j ∉ U, t j = r j) :
    (2*m^2 + m - 1) * (m-1).factorial ^ 2 ≤ S.card := by
  by_cases rare : ∃ x j, (univ.filter fun k => D x k = D x j).card < m
  · obtain ⟨x,j,h⟩ := rare
    exact rare_row hm size D S cover exchange x j h
  push Not at rare
  let Q := (m-1).factorial ^ 2
  let T := fun x i => (S.filter fun r => r.symm x = i).card
  have base : ∃ x, ∀ i, m*Q ≤ T x i := by
    by_cases e : ∃ x j k, D x j ≠ D x k
    · obtain ⟨x,j,k,ne⟩ := e
      refine ⟨x,fun i => ?_⟩
      obtain ⟨l,hl⟩ := card_pos.mp (show 0 <
          ((univ.filter fun v => D x v = D x i).erase i).card by
        rw [card_erase_of_mem (show i ∈ (univ.filter fun v => D x v = D x i) by simp)]
        have := rare x i
        omega)
      obtain ⟨li,he⟩ := mem_erase.mp hl
      have given := out_lower hm size D S cover exchange (x := x) (i := i)
        (D x i) ⟨l,li.symm,(mem_filter.mp he).2⟩
      obtain ⟨a,da⟩ : ∃ a, D x a ≠ D x i := by
        by_cases h : D x j = D x i
        · exact ⟨k,fun g => ne (h.trans g.symm)⟩
        exact ⟨j,h⟩
      refine (Nat.mul_le_mul_right Q ((rare x a).trans (card_le_card ?_))).trans given
      intro b hb
      have dis : D x b ≠ D x i := fun v => da ((mem_filter.mp hb).2.symm.trans v)
      exact mem_erase.mpr ⟨fun eq => dis (congrArg (D x) eq),mem_filter.mpr ⟨mem_univ _,dis⟩⟩
    push Not at e
    have all (x j : I) : D x j = 1 := by
      have h := row x
      rw [sum_congr rfl (fun k _ => e x k j),sum_const,card_univ,size,nsmul_eq_mul,cast,
        one_mul] at h
      exact h
    obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
    refine ⟨x,fun i => ?_⟩
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (univ.erase i).card by
      rw [card_erase_of_mem (mem_univ _),card_univ]; omega)
    have ij := (mem_erase.mp hj).1.symm
    refine (Nat.mul_le_mul_right Q (show m ≤ 2*m-1 by omega)).trans
      (split_right hm size S exchange ij fun y xy => cover x i y j xy ij ?_)
    rw [all,all,one_add_one_eq_two]
    exact two
  obtain ⟨x,b⟩ := base
  obtain ⟨i,y,xy,all⟩ := wide_place size two cast D row col rare x
  have wide := split_left hm size S exchange (x := x) (i := i) (y := y) (univ.erase i)
    (fun j hj => ⟨(mem_erase.mp hj).1.symm,cover x i y j xy (mem_erase.mp hj).1.symm (all j)⟩)
  rw [card_erase_of_mem (mem_univ _),card_univ,size] at wide
  have rest : (∑ _l ∈ univ.erase i, m*Q) ≤ ∑ l ∈ univ.erase i, T x l :=
    sum_le_sum fun l _ => b l
  rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,size] at rest
  have c : 2*m^2 + m - 1 = (2*m-1)*(m+1) := by
    rw [Nat.sub_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_one,Nat.one_mul,pow_two]
    omega
  rw [c,Nat.mul_add,Nat.mul_one,Nat.add_mul,Nat.mul_assoc]
  apply (Nat.add_le_add rest wide).trans
  change (∑ l ∈ univ.erase i, T x l) + T x i ≤ _
  rw [sum_erase_add _ _ (mem_univ _)]
  exact sum_lower S univ (fun t => t.symm x) (T x) (fun _ _ => le_rfl)

end Branching
#print axioms Branching.marked_bound
