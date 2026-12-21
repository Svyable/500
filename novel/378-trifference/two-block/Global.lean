import Density
import Mathlib.Algebra.BigOperators.Ring.Finset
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

private theorem scaleNat (n x : ℕ) : n • x = n*x := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, ih, Nat.succ_mul]

private theorem account [Fintype A] (s t : Finset W) (a : W → A)
    (ht : ∀ x ∈ t, x ∈ s ∧ Shared s a x) (L R P D : ℕ) (hp : R ≤ P)
    (hd : ∀ d, L*d ≤ D*(d*d) + P) :
    L*t.card + R*(singles s a).card ≤
    D*(∑ x ∈ t, (fiber t a x).card) + Fintype.card A * P := by
  classical
  let p := singles s a
  have localBound (i : A) :
      (∑ _x ∈ t.filter (fun x => a x = i), L) +
      (∑ _x ∈ p.filter (fun x => a x = i), R) ≤
      (∑ x ∈ t.filter (fun x => a x = i), D*(fiber t a x).card) + P := by
    let u := t.filter fun x => a x = i
    let v := p.filter fun x => a x = i
    have E : (∑ x ∈ u, D*(fiber t a x).card) = ∑ _x ∈ u, D*u.card := by
      apply sum_congr rfl
      intro x hx
      unfold fiber
      rw [(mem_filter.mp hx).2]
    change (∑ _x ∈ u, L) + (∑ _x ∈ v, R) ≤ (∑ x ∈ u, D*(fiber t a x).card) + P
    rw [E]
    simp only [sum_const, scaleNat]
    by_cases hv : v.Nonempty
    · obtain ⟨x,hx⟩ := hv
      obtain ⟨xp,hi⟩ := mem_filter.mp hx
      have hn := (mem_filter.mp xp).2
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
      exact (Nat.mul_le_mul_right R vc).trans (by simpa only [Nat.one_mul] using hp)
    · rw [not_nonempty_iff_eq_empty.mp hv, card_empty,zero_mul,add_zero,
          Nat.mul_comm u.card (L), Nat.mul_left_comm u.card D u.card]
      exact hd _
  have H := sum_le_sum (s := univ) (fun i _ => localBound i)
  rw [sum_add_distrib, sum_add_distrib, sum_fiberwise t a (fun _ => L),
      sum_fiberwise p a (fun _ => R), sum_fiberwise t a (fun x => D*(fiber t a x).card),
      ← Finset.mul_sum t (fun x => (fiber t a x).card) D] at H
  simp only [sum_const,scaleNat,card_univ] at H
  rw [Nat.mul_comm (L), Nat.mul_comm (R)]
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

private theorem budget {s : Finset W} {a : W → A} {b : W → B} {c : W → C}
    (h : Separates s a b c) (f : Faithful s a b c)
    (k L R P D : ℕ) (hp : R ≤ P) (hd : ∀ d, L*d ≤ D*(d*d) + P)
    (hk : (Fintype.card A + Fintype.card B + Fintype.card C + 3)/2 ≤ k)
    (he : R + D*k = L + L + L) :
    R*s.card ≤ (Fintype.card A + Fintype.card B + Fintype.card C)*P := by
  classical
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
  have ha := account s t a (fun x hx => ⟨(pack x hx).1,(pack x hx).2.1⟩) L R P D hp hd
  have hb := account s t b (fun x hx => ⟨(pack x hx).1,(pack x hx).2.2.1⟩) L R P D hp hd
  have hc := account s t c (fun x hx => ⟨(pack x hx).1,(pack x hx).2.2.2⟩) L R P D hp hd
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
    omega
  have total := sum_le_sum bound
  rw [sum_add_distrib,sum_add_distrib,sum_const,scaleNat,Nat.mul_comm t.card k] at total
  have cost := Nat.mul_le_mul_left R count
  have supply := Nat.mul_le_mul_right t.card (le_of_eq he)
  have energy := Nat.mul_le_mul_left D total
  simp only [Nat.mul_add] at cost energy
  simp only [Nat.add_mul, Nat.mul_assoc] at supply
  simp only [Nat.add_mul]
  omega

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
  have H := budget h f k (6*k) (9*k) (k*k) 9 (Nat.mul_le_mul_right k hk)
    (tangent k) (le_max_right _ _) (by omega)
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < k by omega)
  change k*(9*s.card) ≤ k*(n*k)
  rw [Nat.mul_left_comm k 9, Nat.mul_left_comm k n]
  rw [Nat.mul_assoc 9] at H
  exact H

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

/-- Integrality improves the quadratic estimate by one at alphabet size ten. -/
theorem ten_bound {s : Finset W} {a b c : W → Fin 10}
    (h : Separates s a b c) (f : Faithful s a b c) : s.card ≤ 52 := by
  have hd (d : ℕ) : 11*d ≤ 1*(d*d) + 30 := by
    by_cases h₆ : d ≤ 5
    · have e : ∀ j : Fin 6, 11*j.val ≤ 1*(j.val*j.val) + 30 := by decide
      exact e ⟨d, by omega⟩
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show 6 ≤ d by omega)
      have e : 11*(6+r) + (r*r+r) = 1*((6+r)*(6+r)) + 30 := by ring
      omega
  have H := budget h f 16 11 17 30 1 (by decide) hd
    (by simp only [Fintype.card_fin]; decide) (by decide)
  simp only [Fintype.card_fin] at H
  omega

#print axioms ten_bound
end Trifference.ThreeBlock
