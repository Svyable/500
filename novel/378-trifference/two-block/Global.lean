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

variable {X : Type} {s t : Finset W} {a b c : W → X}

/-- A marked column of degree below k saves two units of integer slack. -/
private theorem marked_energy (u : Finset W) (g : W → X) (k : ℕ) (p : Finset X)
    (sub : p ⊆ u.image g)
    (low : ∀ i ∈ p, (u.filter fun x => g x = i).card < k) :
    (2*k+1)*u.card + 2*p.card ≤
      (∑ x ∈ u, (fiber u g x).card) + (u.image g).card*(k*(k+1)) := by
  classical
  have loc (i : X) :
      (∑ _x ∈ u.filter (fun x => g x = i), (2*k+1)) + (if i ∈ p then 2 else 0) ≤
      (∑ x ∈ u.filter (fun x => g x = i), (fiber u g x).card) + k*(k+1) := by
    let v := u.filter fun x => g x = i
    have e : (∑ x ∈ v, (fiber u g x).card) = ∑ _x ∈ v, v.card := by
      apply sum_congr rfl
      intro x hx
      unfold fiber
      rw [(mem_filter.mp hx).2]
    change (∑ _x ∈ v, (2*k+1)) + _ ≤ (∑ x ∈ v, (fiber u g x).card) + _
    rw [e]
    simp only [sum_const,scaleNat]
    split
    · rename_i hi
      obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show v.card+1 ≤ k from low i hi)
      rw [hr]
      exact Nat.le.intro (k := r*(r+3)) (by ring)
    rw [add_zero]
    rcases le_or_gt v.card k with h|h
    · obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le h
      rw [hr]
      exact Nat.le.intro (k := r*(r+1)) (by ring)
    · obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ v.card by omega)
      rw [hr]
      exact Nat.le.intro (k := r*(r+1)) (by ring)
  have H := sum_le_sum (s := u.image g) (fun i _ => loc i)
  have maps : ∀ x ∈ u, g x ∈ u.image g := fun _ hx => mem_image_of_mem _ hx
  have eq : (u.image g).filter (fun i => i ∈ p) = p := by
    ext i
    exact mem_filter.trans ⟨fun h => h.2, fun h => ⟨sub h,h⟩⟩
  rw [sum_add_distrib,sum_add_distrib, sum_fiberwise_of_maps_to maps,
    sum_fiberwise_of_maps_to maps, ← sum_filter,eq] at H
  simpa only [sum_const,scaleNat,Nat.mul_comm u.card,Nat.mul_comm p.card] using H

private theorem energy (u : Finset W) (g : W → X) (k : ℕ) :
    (2*k+1)*u.card ≤ (∑ x ∈ u, (fiber u g x).card) + (u.image g).card*(k*(k+1)) := by
  simpa using marked_energy u g k ∅ (empty_subset _) (by simp)

/-- The columns occupied by one row contain at most 18 words outside it. -/
private theorem second_row [Fintype X] (q : Fintype.card X = 10)
    (h : Separates s a b c) (f : Faithful s a b c)
    (ht : ∀ x ∈ t, x ∈ s ∧ Shared s a x ∧ Shared s b x ∧ Shared s c x)
    (i : X) :
    let r := t.filter fun x => a x = i
    (∑ x ∈ r, (fiber t b x).card) ≤ r.card + 18 := by
  classical
  intro r
  let u := t.filter fun x => b x ∈ r.image b ∧ a x ≠ i
  have sub : t ⊆ core s a b := fun x hx =>
    mem_filter.mpr ⟨(ht x hx).1,(ht x hx).2.1,(ht x hx).2.2.1⟩
  have I : Set.InjOn b ↑r := by
    intro x hx y hy e
    obtain ⟨xt,xi⟩ := mem_filter.mp hx
    obtain ⟨yt,yi⟩ := mem_filter.mp hy
    by_contra ne
    exact private_of_collision h f (ht x xt).1 (ht y yt).1 ne (xi.trans yi.symm) e
      (ht x xt).2.2.2
  have J : Set.InjOn c ↑r := by
    intro x hx y hy e
    obtain ⟨xt,xi⟩ := mem_filter.mp hx
    obtain ⟨yt,yi⟩ := mem_filter.mp hy
    exact decode h f (ht x xt).1
      (mem_union_left _ (mem_filter.mpr ⟨sub xt,rfl⟩))
      (mem_union_left _ (mem_filter.mpr ⟨sub yt,yi.trans xi.symm⟩)) e
  have dis : Disjoint (u.image c) (r.image c) := by
    apply disjoint_left.mpr
    intro z zu zr
    obtain ⟨x,hx,rfl⟩ := mem_image.mp zu
    obtain ⟨y,hy,ey⟩ := mem_image.mp zr
    obtain ⟨xt,xb,xi⟩ := mem_filter.mp hx
    obtain ⟨p,hp,ep⟩ := mem_image.mp xb
    obtain ⟨pt,pi⟩ := mem_filter.mp hp
    obtain ⟨yt,yi⟩ := mem_filter.mp hy
    have eq : y = x := decode h f (ht p pt).1
      (mem_union_left _ (mem_filter.mpr ⟨sub yt,yi.trans pi.symm⟩))
      (mem_union_right _ (mem_filter.mpr ⟨sub xt,ep.symm⟩)) ey
    exact xi (eq ▸ yi)
  have A9 : (u.image a).card ≤ 9 := by
    have H : u.image a ⊆ univ.erase i := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      exact mem_erase.mpr ⟨(mem_filter.mp hx).2.2,mem_univ _⟩
    simpa [q] using card_le_card H
  have B := card_le_card (show u.image b ⊆ r.image b by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact (mem_filter.mp hx).2.1)
  rw [card_image_of_injOn I] at B
  have bound (x : W) (hx : x ∈ u) :
      (fiber u a x).card + (fiber u b x).card + r.card ≤ 11 := by
    have xt := (mem_filter.mp hx).1
    let v := fiber u a x ∪ fiber u b x
    have us : u ⊆ core s a b := (filter_subset _ t).trans sub
    have vs : v ⊆ u := union_subset (filter_subset _ _) (filter_subset _ _)
    have inj : Set.InjOn c ↑v := (decode h f (ht x xt).1).mono
      (show v ⊆ _ from union_subset_union (filter_subset_filter _ us) (filter_subset_filter _ us))
    have dd : Disjoint (v.image c) (r.image c) := dis.mono_left (image_mono c vs)
    have cap := card_le_univ (v.image c ∪ r.image c)
    rw [card_union_of_disjoint dd,card_image_of_injOn inj,card_image_of_injOn J,
      q] at cap
    have small : fiber u a x ∩ fiber u b x ⊆ {x} := by
      intro y hy
      obtain ⟨ya,yb⟩ := mem_inter.mp hy
      obtain ⟨yu,ea⟩ := mem_filter.mp ya
      have yt := (mem_filter.mp yu).1
      apply mem_singleton.mpr
      by_contra ne
      exact private_of_collision h f (ht y yt).1 (ht x xt).1 ne ea
        (mem_filter.mp yb).2 (ht y yt).2.2.2
    have one := card_le_card small
    rw [card_singleton] at one
    have := card_union_add_card_inter (fiber u a x) (fiber u b x)
    unfold v at cap
    omega
  have total := sum_le_sum bound
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,scaleNat,scaleNat] at total
  have U : u.card ≤ 18 := by
    by_contra bad
    have ea := energy u a 2
    have eb := energy u b 4
    have size : u.card = 19 := by
      by_contra ne
      have := Nat.mul_le_mul_right r.card (show 20 ≤ u.card by omega)
      have := energy u a 1
      omega
    rw [size] at ea eb total
    have e₂ := energy u b 2
    have e₅ := energy u b 5
    rw [size] at e₂ e₅
    have d : r.card = 4 ∨ r.card = 5 := by omega
    have heavy : ∃ x ∈ u, 3 ≤ (fiber u a x).card := by
      by_contra no
      have H := sum_le_sum (s := u) (f := fun x => (fiber u a x).card)
        (g := fun _ => 2) (fun x hx => show (fiber u a x).card ≤ 2 by
          by_contra big
          exact no ⟨x,hx,by omega⟩)
      rw [sum_const,scaleNat,size] at H
      omega
    obtain ⟨x,_,big⟩ := heavy
    let p := (fiber u a x).image b
    have pinj : Set.InjOn b ↑(fiber u a x) := by
      intro y hy z hz e
      obtain ⟨yu,ey⟩ := mem_filter.mp hy
      obtain ⟨zu,ez⟩ := mem_filter.mp hz
      have yt := (mem_filter.mp yu).1
      have zt := (mem_filter.mp zu).1
      by_contra ne
      exact private_of_collision h f (ht y yt).1 (ht z zt).1 ne (ey.trans ez.symm) e
        (ht y yt).2.2.2
    have pc : 3 ≤ p.card := by
      unfold p
      rwa [card_image_of_injOn pinj]
    have ps : p ⊆ u.image b := image_mono b (filter_subset _ _)
    have mark (k : ℕ) (hk : k + r.card = 9) :
        (2*k+1)*u.card + 2*p.card ≤
        (∑ y ∈ u, (fiber u b y).card) + (u.image b).card*(k*(k+1)) := by
      apply marked_energy u b k p ps
      intro j hj
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
      obtain ⟨yu,ey⟩ := mem_filter.mp hy
      have H := bound y yu
      have ee : fiber u a y = fiber u a x := by unfold fiber; rw [ey]
      rw [ee] at H
      change (fiber u b y).card < k
      omega
    rcases d with d|d
    · have m := mark 5 (by omega)
      rw [size] at m
      omega
    · have m := mark 4 (by omega)
      rw [size] at m
      omega
  have eq : t.filter (fun x => b x ∈ r.image b) = r ∪ u := by
    ext x
    simp only [u,mem_union,mem_filter]
    by_cases hi : a x = i
    · have hr : x ∈ t → x ∈ r := fun hx => mem_filter.mpr ⟨hx,hi⟩
      exact ⟨fun h => .inl (hr h.1),fun h => by
        rcases h with hh|hh
        · exact ⟨(mem_filter.mp hh).1,mem_image_of_mem _ hh⟩
        · exact ⟨hh.1,hh.2.1⟩⟩
    · have nr : x ∉ r := fun hx => hi (mem_filter.mp hx).2
      simp [nr,hi]
  have E := sum_card_fiberwise_eq_card_filter t (r.image b) b
  rw [sum_image I,eq] at E
  exact E.le.trans ((card_union_le _ _).trans (Nat.add_le_add_left U _))

private theorem count_budget [Fintype X] (q : Fintype.card X = 10)
    (k : ℕ)
    (localCap : ∀ i : X,
      let r := t.filter fun x => a x = i
      (∑ x ∈ r, (fiber t b x).card) ≤ r.card + k)
    (ht : ∀ x ∈ t, x ∈ s ∧ Shared s a x ∧ Shared s b x ∧ Shared s c x) :
    8*t.card + k*(singles s a).card + 20*(singles s b).card ≤ 200 + 10*k := by
  classical
  have loc (i : X) :
      (∑ x ∈ t.filter (fun x => a x = i), (fiber t b x).card) +
      (∑ _x ∈ (singles s a).filter (fun x => a x = i), k) ≤
      (∑ _x ∈ t.filter (fun x => a x = i), 1) + k := by
    let v := (singles s a).filter fun x => a x = i
    by_cases hv : v.Nonempty
    · obtain ⟨x,hx⟩ := hv
      obtain ⟨xp,hi⟩ := mem_filter.mp hx
      have hn := (mem_filter.mp xp).2
      have uniq (y : W) (ys : y ∈ s) (yi : a y = i) : y = x := by
        by_contra ne
        exact hn ⟨y,ys,Ne.symm ne,hi.trans yi.symm⟩
      have e : t.filter (fun y => a y = i) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro y hy
        obtain ⟨yt,yi⟩ := mem_filter.mp hy
        exact hn (uniq y (ht y yt).1 yi ▸ (ht y yt).2.1)
      have ev : v = {x} := by
        apply Subset.antisymm _ (singleton_subset_iff.mpr hx)
        intro y hy
        obtain ⟨yp,yi⟩ := mem_filter.mp hy
        exact mem_singleton.mpr (uniq y (mem_filter.mp yp).1 yi)
      unfold v at ev
      simp [e,ev]
    · have ev := not_nonempty_iff_eq_empty.mp hv
      unfold v at ev
      simpa only [ev,card_empty,zero_mul,add_zero,sum_const,scaleNat,mul_one] using
        localCap i
  have H := sum_le_sum (s := univ) (fun i _ => loc i)
  rw [sum_add_distrib,sum_add_distrib,sum_fiberwise t a,
    sum_fiberwise (singles s a) a,sum_fiberwise t a] at H
  simp only [sum_const,scaleNat,card_univ,q,mul_one] at H
  have hd (d : ℕ) : 9*d ≤ 1*(d*d) + 20 := by
    by_cases small : d ≤ 4
    · have E : ∀ j : Fin 5, 9*j.val ≤ 1*(j.val*j.val) + 20 := by decide
      exact E ⟨d,by omega⟩
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show 5 ≤ d by omega)
    exact Nat.le.intro (k := r*(r+1)) (by ring)
  have K := account s t b (fun x hx => ⟨(ht x hx).1,(ht x hx).2.2.1⟩)
    9 20 20 1 le_rfl hd
  rw [q] at K
  rw [Nat.mul_comm k (singles s a).card]
  omega

private theorem second_budget [Fintype X] (q : Fintype.card X = 10)
    (h : Separates s a b c) (f : Faithful s a b c)
    (ht : ∀ x ∈ t, x ∈ s ∧ Shared s a x ∧ Shared s b x ∧ Shared s c x) :
    8*t.card + 18*(singles s a).card + 20*(singles s b).card ≤ 380 := by
  exact count_budget q 18 (second_row q h f ht) ht

/-- Use the tangent at 3 on the rows touched by a column and at 5 elsewhere. -/
private theorem split_energy [Fintype X] (q : Fintype.card X = 10)
    (t r : Finset W) (a : W → X) (inj : Set.InjOn a ↑r) :
    11*t.card + 18*r.card ≤ (∑ x ∈ t, (fiber t a x).card) +
      4*(∑ x ∈ r, (fiber t a x).card) + 300 := by
  classical
  have tangent (d k : ℕ) : (2*k+1)*d ≤ d*d + k*(k+1) := by
    rcases le_or_gt d k with h|h
    · obtain ⟨z,e⟩ := Nat.exists_eq_add_of_le h
      rw [e]
      exact Nat.le.intro (k := z*(z+1)) (by ring)
    · obtain ⟨z,e⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ d by omega)
      rw [e]
      exact Nat.le.intro (k := z*(z+1)) (by ring)
  have loc (i : X) :
      (∑ _x ∈ t.filter (fun x => a x = i), 11) +
      (∑ _x ∈ r.filter (fun x => a x = i), 18) ≤
      (∑ x ∈ t.filter (fun x => a x = i), (fiber t a x).card) +
      (∑ x ∈ r.filter (fun x => a x = i), 4*(fiber t a x).card) + 30 := by
    let v := t.filter fun x => a x = i
    let w := r.filter fun x => a x = i
    have E : (∑ x ∈ v, (fiber t a x).card) = ∑ _x ∈ v, v.card := by
      apply sum_congr rfl
      intro x hx
      unfold fiber
      rw [(mem_filter.mp hx).2]
    have F : (∑ x ∈ w, 4*(fiber t a x).card) = ∑ _x ∈ w, 4*v.card := by
      apply sum_congr rfl
      intro x hx
      unfold fiber
      rw [(mem_filter.mp hx).2]
    have small : w.card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨xr,xi⟩ := mem_filter.mp hx
      obtain ⟨yr,yi⟩ := mem_filter.mp hy
      exact inj xr yr (xi.trans yi.symm)
    rw [E,F]
    change (∑ _x ∈ v, 11) + (∑ _x ∈ w, 18) ≤ _
    simp only [sum_const,scaleNat]
    rcases Nat.eq_zero_or_pos w.card with e|e
    · rw [e,zero_mul]
      have := tangent v.card 5
      omega
    · rw [show w.card = 1 by omega,one_mul,one_mul]
      have := tangent v.card 3
      omega
  have H := sum_le_sum (s := univ) (fun i _ => loc i)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_fiberwise t a,
    sum_fiberwise r a,sum_fiberwise t a,sum_fiberwise r a,
    ← Finset.mul_sum r (fun x => (fiber t a x).card) 4] at H
  simp only [sum_const,scaleNat,card_univ,q] at H
  omega

private theorem cap_core [Fintype X] (q : Fintype.card X = 10)
    (h : Separates s a b c) (f : Faithful s a b c)
    (ht : ∀ x ∈ t, x ∈ s ∧ Shared s a x ∧ Shared s b x ∧ Shared s c x) :
    t.card ≤ 46 := by
  classical
  by_contra large
  have h' : Separates s b a c := by
    intro x hx y hy z hz i j k
    rcases h x hx y hy z hz i j k with l|l|l
    · exact .inr (.inl l)
    · exact .inl l
    · exact .inr (.inr l)
  have rev := second_row q h' (fun x hx y hy i j k => f x hx y hy j i k)
    (t := t) (by
      intro x hx
      obtain ⟨xs,xa,xb,xc⟩ := ht x hx
      exact ⟨xs,xb,xa,xc⟩)
  have total : (∑ x ∈ t, (fiber t a x).card) ≤ t.card + 180 := by
    have loc (i : X) : (∑ x ∈ t.filter (fun x => b x = i), (fiber t a x).card) ≤
        (∑ _x ∈ t.filter (fun x => b x = i), 1) + 18 := by
      simpa only [sum_const,scaleNat,mul_one] using rev i
    have H := sum_le_sum (s := univ) (fun i _ => loc i)
    rw [sum_add_distrib,sum_fiberwise t b,sum_fiberwise t b] at H
    simpa only [sum_const,scaleNat,mul_one,card_univ,q] using H
  have deg (x : W) : (fiber t b x).card ≤ 5 := by
    have inj : Set.InjOn a ↑(fiber t b x) := by
      intro y hy z hz e
      obtain ⟨yt,ey⟩ := mem_filter.mp hy
      obtain ⟨zt,ez⟩ := mem_filter.mp hz
      by_contra ne
      exact private_of_collision h f (ht y yt).1 (ht z zt).1 ne e
        (ey.trans ez.symm) (ht y yt).2.2.2
    have lower := split_energy q t _ a inj
    have upper : (∑ y ∈ fiber t b x, (fiber t a y).card) ≤
        (fiber t b x).card + 18 := rev (b x)
    omega
  have loc (i : X) :
      (∑ x ∈ t.filter (fun x => a x = i), (fiber t b x).card) ≤
      (∑ _x ∈ t.filter (fun x => a x = i), 3) + 8 := by
    let r := t.filter fun x => a x = i
    have hi : (∑ x ∈ r, (fiber t b x).card) ≤ r.card + 18 := second_row q h f ht i
    have lo := sum_le_sum (s := r) (g := fun _ => 5) (fun x _ => deg x)
    change (∑ x ∈ r, (fiber t b x).card) ≤ (∑ _x ∈ r, 3) + 8
    rw [sum_const,scaleNat] at lo ⊢
    omega
  have H := sum_le_sum (s := univ) (fun i _ => loc i)
  rw [sum_add_distrib,sum_fiberwise t a,sum_fiberwise t a] at H
  simp only [sum_const,scaleNat,card_univ,q] at H
  have K := energy t b 4
  have M := card_le_univ (t.image b)
  rw [q] at M
  omega

/-- Every triple-separated family of distinct words on three ten-symbol
alphabets has at most 46 words, even with repeated two-coordinate projections. -/
theorem ten_bound_46 {s : Finset W} {a b c : W → Fin 10}
    (h : Separates s a b c) (f : Faithful s a b c) : s.card ≤ 46 := by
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
  have rotate {a b c : W → Fin 10} (H : Separates s a b c) : Separates s b c a := by
    intro x hx y hy z hz i j k
    rcases H x hx y hy z hz i j k with l|l|l
    · exact .inr (.inr l)
    · exact .inl l
    · exact .inr (.inl l)
  have ab := second_budget (Fintype.card_fin 10) h f pack
  have bc := second_budget (t := t) (Fintype.card_fin 10) (rotate h)
    (fun x hx y hy i j k => f x hx y hy k i j) (by
      intro x hx
      obtain ⟨xs,xa,xb,xc⟩ := pack x hx
      exact ⟨xs,xb,xc,xa⟩)
  have ca := second_budget (t := t) (Fintype.card_fin 10) (rotate (rotate h))
    (fun x hx y hy i j k => f x hx y hy j k i) (by
      intro x hx
      obtain ⟨xs,xa,xb,xc⟩ := pack x hx
      exact ⟨xs,xc,xa,xb⟩)
  have := cap_core (Fintype.card_fin 10) h f pack
  omega

#print axioms ten_bound_46

theorem ten_bound_47 {s : Finset W} {a b c : W → Fin 10}
    (h : Separates s a b c) (f : Faithful s a b c) : s.card ≤ 47 :=
  (ten_bound_46 h f).trans (by decide)

#print axioms ten_bound_47

theorem ten_bound_48 {s : Finset W} {a b c : W → Fin 10}
    (h : Separates s a b c) (f : Faithful s a b c) : s.card ≤ 48 :=
  (ten_bound_47 h f).trans (by decide)

#print axioms ten_bound_48

/-- Local obligations for the computer-assisted upper bound.
The two sums include the pivot once per incident word. -/
def LocalCaps (t : Finset W) (a b c : W → X) : Prop :=
  ∀ i : X,
    let r := t.filter fun x => a x = i
    let L := ∑ x ∈ r, (fiber t b x).card
    let R := ∑ x ∈ r, (fiber t c x).card
    (42 ≤ t.card → L ≤ r.card + 17) ∧
    (45 ≤ t.card → L + R ≤ 3*r.card + 27)

/-- Conditional reduction only. The matrix enumeration in check44.py
is external and is not an axiom of the unconditional bounds. -/
theorem ten_bound_44_of_local [Fintype X] (q : Fintype.card X = 10) {s : Finset W} {a b c : W → X}
    (h : Separates s a b c) (f : Faithful s a b c)
    (caps : ∀ t : Finset W,
      (∀ x ∈ t, x ∈ s ∧ Shared s a x ∧ Shared s b x ∧ Shared s c x) →
      LocalCaps t a b c ∧ LocalCaps t b c a ∧ LocalCaps t c a b) : s.card ≤ 44 := by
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
  have rotate {a b c : W → X} (H : Separates s a b c) : Separates s b c a := by
    intro x hx y hy z hz i j k
    rcases H x hx y hy z hz i j k with l|l|l
    · exact .inr (.inr l)
    · exact .inl l
    · exact .inr (.inl l)
  have ab := second_budget q h f pack
  have bc := second_budget (t := t) q (rotate h)
    (fun x hx y hy i j k => f x hx y hy k i j) (by
      intro x hx
      obtain ⟨xs,xa,xb,xc⟩ := pack x hx
      exact ⟨xs,xb,xc,xa⟩)
  have ca := second_budget (t := t) q (rotate (rotate h))
    (fun x hx y hy i j k => f x hx y hy j k i) (by
      intro x hx
      obtain ⟨xs,xa,xb,xc⟩ := pack x hx
      exact ⟨xs,xc,xa,xb⟩)
  by_contra bad
  have large : 42 ≤ t.card := by
    have floor : 41 ≤ t.card := by omega
    by_contra small
    have z : t.card = 41 := by omega
    rw [z] at ab bc ca count
    by_cases ha : 2 ≤ (singles s a).card
    · by_cases hb : 1 ≤ (singles s b).card <;> omega
    by_cases hb : 2 ≤ (singles s b).card
    · by_cases hc : 1 ≤ (singles s c).card <;> omega
    omega
  obtain ⟨A,B,C⟩ := caps t pack
  have ab' := count_budget q 17
    (a := a) (b := b) (t := t) (fun i => (A i).1 large) pack
  have bc' := count_budget q 17
    (a := b) (b := c) (c := a) (t := t) (fun i => (B i).1 large) (by
      intro x hx
      obtain ⟨xs,xa,xb,xc⟩ := pack x hx
      exact ⟨xs,xb,xc,xa⟩)
  have ca' := count_budget q 17
    (a := c) (b := a) (c := b) (t := t) (fun i => (C i).1 large) (by
      intro x hx
      obtain ⟨xs,xa,xb,xc⟩ := pack x hx
      exact ⟨xs,xc,xa,xb⟩)
  have big : 45 ≤ t.card := by
    by_contra small
    have cases : t.card = 42 ∨ t.card = 43 ∨ t.card = 44 := by omega
    rcases cases with e|e|e
    · rw [e] at ab' bc' ca' count
      omega
    · rw [e] at ab' bc' ca' count
      by_cases ha : 1 ≤ (singles s a).card <;> omega
    · rw [e] at ab' bc' ca' count
      omega
  have loc (i : X) :
      (∑ x ∈ t.filter (fun x => a x = i), (fiber t b x).card) +
      (∑ x ∈ t.filter (fun x => a x = i), (fiber t c x).card) ≤
      (∑ _x ∈ t.filter (fun x => a x = i), 3) + 27 := by
    simpa only [sum_const,scaleNat,Nat.mul_comm _ 3] using (A i).2 big
  have H := sum_le_sum (s := univ) (fun i _ => loc i)
  rw [sum_add_distrib,sum_add_distrib,sum_fiberwise t a,sum_fiberwise t a,
    sum_fiberwise t a] at H
  simp only [sum_const,scaleNat,card_univ,q] at H
  have low (g : W → X) : 9*t.card ≤ (∑ x ∈ t, (fiber t g x).card) + 200 := by
    have F := energy t g 4
    have M := card_le_univ (t.image g)
    rw [q] at M
    omega
  have := low b
  have := low c
  omega

#print axioms ten_bound_44_of_local

private def digit (n : ℕ) (i : Fin 44) : Fin 10 :=
  ⟨n / 10^i.val % 10, Nat.mod_lt _ (by decide)⟩

private def wordA := digit 99999888877776666555544443333222221111100000
private def wordB := digit 65210853286427531764195309640987439876543210
private def wordC := digit 43987407630754296329541863185210659876543210

private def occupied (b c : Fin 10) : Prop :=
  (668828719026112805962154084577 / 2^(10*b.val+c.val)) % 2 = 1

set_option maxHeartbeats 4000000 in
private theorem check44 : ∀ i j : Fin 44,
    (wordB i = wordB j → wordC i = wordC j → i = j) ∧
    (wordA i = wordA j → occupied (wordB j) (wordC i) → i = j) ∧
    occupied (wordB i) (wordC i) := by
  unfold occupied
  decide +kernel

theorem ten_lower_44 :
    ∃ a b c : Fin 44 → Fin 10, Separates univ a b c ∧ Faithful univ a b c := by
  let a := wordA
  let b := wordB
  let c := wordC
  have triangle (x y z : Fin 44) (xy : a x = a y) (yz : b y = b z)
      (zx : c z = c x) : x = y ∧ y = z := by
    have occ : occupied (b y) (c x) := by
      rw [yz,← zx]
      exact (check44 z z).2.2
    have e := (check44 x y).2.1 xy occ
    subst y
    exact ⟨rfl,(check44 x z).1 yz zx.symm⟩
  refine ⟨a,b,c,?_,?_⟩
  · intro x _ y _ z _ h₁ h₂ h₃
    have link (p q : Fin 44) (ne : p ≠ q) :
        (a p = a q → b p ≠ b q ∧ c p ≠ c q) ∧ (b p = b q → c p ≠ c q) :=
      ⟨fun A => ⟨fun B => ne (triangle p q p A B.symm rfl).1,
        fun C => ne (triangle p q q A rfl C.symm).1⟩,
        fun B C => ne (triangle p p q rfl B C.symm).2⟩
    have := link x y h₁
    have := link x z h₂
    have := link y z h₃
    unfold Apart
    grind
  · intro x _ y _ h₁ h₂ _
    exact (triangle x y x h₁ h₂.symm rfl).1

#print axioms ten_lower_44
end Trifference.ThreeBlock
