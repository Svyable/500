import Density
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

namespace Trifference.ThreeBlock
open Finset
open scoped Classical
variable {W A B C : Type*}

private theorem tangent (k d : ℕ) : 6*k*d ≤ 9*(d*d) + k*k := by
  rcases le_total k (3*d) with h | h
  · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le h
    have e : 6*k*d + r*r = 9*(d*d) + k*k := by
      calc
        _ = 2*k*(3*d) + r*r := by ring
        _ = (3*d)*(3*d) + k*k := by rw [hr]; ring
        _ = _ := by ring
    omega
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
    have e : 6*(3*d+r)*d + r*r = 9*(d*d) + (3*d+r)*(3*d+r) := by ring
    omega

noncomputable def singles (s : Finset W) (a : W → A) :=
  s.filter fun x => ¬ Shared s a x

private theorem account [Fintype A] (s t : Finset W) (a : W → A)
    (ht : ∀ x ∈ t, x ∈ s ∧ Shared s a x) (k : ℕ) (hk : 9 ≤ k) :
    6*k*t.card + 9*k*(singles s a).card ≤
    9*(∑ x ∈ t, (fiber t a x).card) + Fintype.card A * (k*k) := by
  classical
  let p := singles s a
  have localBound (i : A) :
      (∑ _x ∈ t.filter (fun x => a x = i), 6*k) +
      (∑ _x ∈ p.filter (fun x => a x = i), 9*k) ≤
      (∑ x ∈ t.filter (fun x => a x = i), 9*(fiber t a x).card) + k*k := by
    let u := t.filter fun x => a x = i
    let v := p.filter fun x => a x = i
    have E : (∑ x ∈ u, 9*(fiber t a x).card) = ∑ _x ∈ u, 9*u.card := by
      apply sum_congr rfl
      intro x hx
      unfold fiber
      rw [(mem_filter.mp hx).2]
    change (∑ _x ∈ u, 6*k) + (∑ _x ∈ v, 9*k) ≤ (∑ x ∈ u, 9*(fiber t a x).card) + k*k
    rw [E]
    simp only [sum_const, smul_eq_mul]
    by_cases hv : v.Nonempty
    · obtain ⟨x,hx⟩ := hv
      obtain ⟨hp,hi⟩ := mem_filter.mp hx
      have hn := (mem_filter.mp hp).2
      have unique (y : W) (ys : y ∈ s) (yi : a y = i) : y = x := by
        by_contra ne
        exact hn ⟨y,ys,Ne.symm ne,hi.trans yi.symm⟩
      have uv : u = ∅ := by
        apply eq_empty_of_forall_notMem
        intro y hy
        obtain ⟨yt,yi⟩ := mem_filter.mp hy
        exact hn (unique y (ht y yt).1 yi ▸ (ht y yt).2)
      have vv : v ⊆ {x} := by
        intro y hy
        obtain ⟨yp,yi⟩ := mem_filter.mp hy
        exact mem_singleton.mpr (unique y (mem_filter.mp yp).1 yi)
      have vc := card_le_card vv
      rw [card_singleton] at vc
      simp only [uv,card_empty,zero_mul,zero_add]
      exact (Nat.mul_le_mul_right _ vc).trans (by rw [one_mul]; exact Nat.mul_le_mul_right k hk)
    · rw [not_nonempty_iff_eq_empty.mp hv, card_empty,zero_mul,add_zero,
          Nat.mul_comm u.card (6*k), Nat.mul_left_comm u.card 9 u.card]
      exact tangent k _
  have H := sum_le_sum (s := univ) (fun i _ => localBound i)
  rw [sum_add_distrib, sum_add_distrib, sum_fiberwise, sum_fiberwise, sum_fiberwise,
      ← mul_sum] at H
  simp only [sum_const,smul_eq_mul,card_univ] at H
  rw [Nat.mul_comm (6*k), Nat.mul_comm (9*k)]
  exact H

private theorem pair [Fintype C] {s t : Finset W} {a : W → A} {b : W → B} {c : W → C}
    (h : Separates s a b c) (f : Faithful s a b c)
    (ht : ∀ x ∈ t, x ∈ s ∧ Shared s a x ∧ Shared s b x)
    (x : W) (xs : x ∈ s) (xc : Shared s c x) :
    (fiber t a x).card + (fiber t b x).card ≤ Fintype.card C + 1 := by
  have sub : t ⊆ core s a b := fun y hy => mem_filter.mpr (ht y hy)
  exact (Nat.add_le_add (card_le_card (filter_subset_filter _ sub))
    (card_le_card (filter_subset_filter _ sub))).trans (degree_budget h f xs xc)

variable [Fintype A] [Fintype B] [Fintype C]

/-- Global three-block bound, including arbitrary collisions in two coordinates.
The sum of alphabet sizes is used so that the blocks may be unequal. -/
theorem global_bound {s : Finset W} {a : W → A} {b : W → B} {c : W → C}
    (h : Separates s a b c) (f : Faithful s a b c) :
    let n := Fintype.card A + Fintype.card B + Fintype.card C
    9*s.card ≤ n * max 9 ((n+3)/2) := by
  classical
  intro n
  let k := max 9 ((n+3)/2)
  have hk : 9 ≤ k := le_max_left _ _
  let t := s.filter fun x => Shared s a x ∧ Shared s b x ∧ Shared s c x
  have pack (x : W) (hx : x ∈ t) :
      x ∈ s ∧ Shared s a x ∧ Shared s b x ∧ Shared s c x := mem_filter.mp hx
  have cover : s ⊆ t ∪ singles s a ∪ singles s b ∪ singles s c := by
    intro x hx
    simp only [mem_union,singles,t,mem_filter,hx,true_and]
    by_cases ha : Shared s a x
    · by_cases hb : Shared s b x
      · by_cases hc : Shared s c x
        · exact .inl (.inl (.inl ⟨ha,hb,hc⟩))
        · exact .inr hc
      · exact .inl (.inr hb)
    · exact .inl (.inl (.inr ha))
  have count : s.card ≤ t.card + (singles s a).card + (singles s b).card +
      (singles s c).card := by
    have h₁ := card_union_le t (singles s a)
    have h₂ := card_union_le (t ∪ singles s a) (singles s b)
    exact (card_le_card cover).trans ((card_union_le _ _).trans
      (Nat.add_le_add (h₂.trans (Nat.add_le_add h₁ (Nat.le_refl _))) (Nat.le_refl _)))
  have ha := account s t a (fun x hx => ⟨(pack x hx).1,(pack x hx).2.1⟩) k hk
  have hb := account s t b (fun x hx => ⟨(pack x hx).1,(pack x hx).2.2.1⟩) k hk
  have hc := account s t c (fun x hx => ⟨(pack x hx).1,(pack x hx).2.2.2⟩) k hk
  have bound (x : W) (hx : x ∈ t) :
      (fiber t a x).card + (fiber t b x).card + (fiber t c x).card ≤ k := by
    obtain ⟨xs,xa,xb,xc⟩ := pack x hx
    have ab := pair (t := t) h f
      (fun y hy => ⟨(pack y hy).1,(pack y hy).2.1,(pack y hy).2.2.1⟩) x xs xc
    have h' : Separates s a c b := fun u hu v hv w hw i j l =>
      (h u hu v hv w hw i j l).imp_right Or.symm
    have h'' : Separates s b c a := by
      intro u hu v hv w hw i j l
      rcases h u hu v hv w hw i j l with r | r | r
      · exact Or.inr (Or.inr r)
      · exact Or.inl r
      · exact Or.inr (Or.inl r)
    have ac := pair (t := t) h' (fun u hu v hv i j l => f u hu v hv i l j)
      (fun y hy => ⟨(pack y hy).1,(pack y hy).2.1,(pack y hy).2.2.2⟩) x xs xb
    have bc := pair (t := t) h'' (fun u hu v hv i j l => f u hu v hv l i j)
      (fun y hy => ⟨(pack y hy).1,(pack y hy).2.2⟩) x xs xa
    dsimp [k,n]
    omega
  have total := sum_le_sum bound
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,Nat.mul_comm t.card k] at total
  have cost := Nat.mul_le_mul_left (9*k) count
  simp only [Nat.mul_add,Nat.mul_assoc] at cost ha hb hc
  apply Nat.le_of_mul_le_mul_left _ (show 0 < k by omega)
  change k*(9*s.card) ≤ k*(n*k)
  rw [Nat.mul_left_comm k 9, Nat.mul_left_comm k n]
  unfold n
  simp only [Nat.add_mul]
  omega

#print axioms global_bound
/-- For equal alphabets the parity correction is taken before multiplying by q. -/
theorem equal_bound {q : ℕ} (hq : 5 ≤ q) {s : Finset W} {a b c : W → Fin q}
    (h : Separates s a b c) (f : Faithful s a b c) :
    s.card ≤ q * ((3*q+3)/2) / 3 := by
  have H := global_bound h f
  simp only [Fintype.card_fin] at H
  rw [show q+q+q = 3*q by omega, max_eq_right (by omega), Nat.mul_assoc] at H
  omega

#print axioms equal_bound
end Trifference.ThreeBlock
