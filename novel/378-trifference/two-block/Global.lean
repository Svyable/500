import Mathlib.Tactic.Linarith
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
namespace Cycles
variable {W : Type*} {q : ℕ} {s t : Finset W} {a b c : W → Fin q}

private def Clean (s t : Finset W) (a b c : W → Fin q) :=
  ∀ x ∈ t, x ∈ s ∧ Shared s a x ∧ Shared s b x ∧ Shared s c x

private theorem linearCell (h : Separates s a b c) (f : Faithful s a b c)
    (ht : Clean s t a b c) {x y : W} (hx : x ∈ t) (hy : y ∈ t)
    (ea : a x = a y) (eb : b x = b y) : x = y := by
  by_contra ne
  exact private_of_collision h f (ht x hx).1 (ht y hy).1 ne ea eb (ht x hx).2.2.2

noncomputable local instance (priority := high) finDec (n : ℕ) : DecidableEq (Fin n) := fun _ _ => Classical.propDecidable _
private noncomputable def forks (t : Finset W) (b : W → Fin q) :=
  (t ×ˢ t).filter fun p => b p.1 = b p.2 ∧ p.1 ≠ p.2

private theorem rectangle (h : Separates s a b c) (f : Faithful s a b c)
    (ht : Clean s t a b c) (i j : Fin q)
    (P : Finset (W × W))
    (hp : ∀ p ∈ P, p ∈ forks t b ∧ (a p.1,a p.2) = (i,j))
    {x y : W} (he : (x,y) ∈ P) :
    (fiber t a x).card + (fiber t b x).card + P.card ≤ q + 2 := by
  have data (u v : W) (hu : (u,v) ∈ P) :
      u ∈ t ∧ v ∈ t ∧ b u = b v ∧ u ≠ v ∧ a u = i ∧ a v = j := by
    have d := hp (u,v) hu
    simp only [forks,mem_filter,mem_product,Prod.mk.injEq] at d
    exact ⟨d.1.1.1,d.1.1.2,d.1.2.1,d.1.2.2,d.2⟩
  obtain ⟨hx,hy,bxy,ne,ax,ay⟩ := data x y he
  have ij : i ≠ j := fun e => ne (linearCell h f ht hx hy (ax.trans (e.trans ay.symm)) bxy)
  let X := fiber t a x
  let Y := fiber t b x
  let Z := P.image Prod.snd
  have zz (v : W) (hv : v ∈ Z) :
      v ∈ t ∧ a v = j ∧ ∃ u ∈ t, a u = i ∧ b u = b v := by
    obtain ⟨⟨u,w⟩,hw,rfl⟩ := mem_image.mp hv
    have d := data u w hw
    exact ⟨d.2.1,d.2.2.2.2.2,u,d.1,d.2.2.2.2.1,d.2.2.1⟩
  have size : Z.card = P.card := by
    apply card_image_of_injOn
    rintro ⟨u,v⟩ hu ⟨w,z⟩ hw (e : v = z)
    subst z
    have d := data u v hu
    have g := data w v hw
    exact Prod.ext (linearCell h f ht d.1 g.1 (d.2.2.2.2.1.trans g.2.2.2.2.1.symm)
      (d.2.2.1.trans g.2.2.1.symm)) rfl
  have cross {u v r : W} (hu : u ∈ t) (hv : v ∈ t) (hr : r ∈ t)
      (ea : a u = a r) (eb : b v = b r) (ec : c u = c v) : u = v := by
    have sub (w : W) (hw : w ∈ t) : w ∈ core s a b :=
      mem_filter.mpr ⟨(ht w hw).1,(ht w hw).2.1,(ht w hw).2.2.1⟩
    exact decode h f (ht r hr).1 (mem_union_left _ (mem_filter.mpr ⟨sub u hu,ea⟩))
      (mem_union_right _ (mem_filter.mpr ⟨sub v hv,eb⟩)) ec
  have inj : Set.InjOn c ↑(X ∪ Y ∪ Z) := by
    have base : Set.InjOn c ↑(X ∪ Y) := by
      have sub : t ⊆ core s a b := fun w hw =>
        mem_filter.mpr ⟨(ht w hw).1,(ht w hw).2.1,(ht w hw).2.2.1⟩
      exact (decode h f (ht x hx).1).mono (union_subset_union
        (filter_subset_filter _ sub) (filter_subset_filter _ sub))
    have side {u v : W} (hu : u ∈ X ∪ Y ∪ Z) (hv : v ∈ Z) (ec : c u = c v) : u = v := by
      obtain ⟨vt,av,r,hr,ar,br⟩ := zz v hv
      rcases mem_union.mp hu with g|g
      · rcases mem_union.mp g with l|l
        · obtain ⟨ut,au⟩ := mem_filter.mp l
          exact cross ut vt hr (au.trans (ax.trans ar.symm)) br.symm ec
        obtain ⟨ut,bu⟩ := mem_filter.mp l
        exact (cross vt ut hy (av.trans ay.symm) (bu.trans bxy) ec.symm).symm
      exact cross (zz u g).1 vt vt ((zz u g).2.1.trans av.symm) rfl ec
    intro u hu v hv ec
    rcases mem_union.mp hu with l|l
    · rcases mem_union.mp hv with k|k
      · exact base l k ec
      exact side hu k ec
    exact (side hv l ec.symm).symm
  have cap := card_le_card_of_injOn c (fun _ _ => mem_univ _) inj
  rw [card_univ,Fintype.card_fin] at cap
  have one : X ∩ Y ⊆ {x} := by
    intro u hu
    obtain ⟨l,r⟩ := mem_inter.mp hu
    exact mem_singleton.mpr (linearCell h f ht (mem_filter.mp l).1 hx
      (mem_filter.mp l).2 (mem_filter.mp r).2)
  have two : (X ∪ Y) ∩ Z ⊆ {y} := by
    intro v hv
    obtain ⟨l,r⟩ := mem_inter.mp hv
    obtain ⟨vt,av,_⟩ := zz v r
    rcases mem_union.mp l with k|k
    · exact False.elim (ij (ax.symm.trans ((mem_filter.mp k).2.symm.trans av)))
    exact mem_singleton.mpr (linearCell h f ht vt hy (av.trans ay.symm)
      ((mem_filter.mp k).2.trans bxy))
  have l := card_le_card one
  have r := card_le_card two
  rw [card_singleton] at l r
  have g := card_union_add_card_inter X Y
  have k := card_union_add_card_inter (X ∪ Y) Z
  change X.card + Y.card + P.card ≤ _
  omega

private noncomputable def price (t : Finset W) (a b : W → Fin q) (k : ℕ) (x : W) :=
  (fiber t a x).card + (fiber t b x).card + 2*k - (q+1)

private theorem smul_eq_mul (n x : ℕ) : n • x = n*x := by simp
private theorem oriented (h : Separates s a b c) (f : Faithful s a b c)
    (ht : Clean s t a b c) (k : ℕ) :
    (∑ x ∈ t, ((fiber t b x).card - 1) * price t a b k x) ≤ q*(q-1)*(k*(k+1)) := by
  let g := fun p : W × W => (a p.1,a p.2)
  let w := fun p : W × W => price t a b k p.1
  let U := (univ : Finset (Fin q)).offDiag
  have maps : ∀ p ∈ forks t b, g p ∈ U := by
    rintro ⟨x,y⟩ hp
    simp only [forks,mem_filter,mem_product] at hp
    exact mem_offDiag.mpr ⟨mem_univ _,mem_univ _,fun e =>
      hp.2.2 (linearCell h f ht hp.1.1 hp.1.2 e hp.2.1)⟩
  have localCap (r : Fin q × Fin q) :
      (∑ p ∈ forks t b with g p = r, w p) ≤ k*(k+1) := by
    obtain ⟨i,j⟩ := r
    let P := (forks t b).filter fun p => g p = (i,j)
    have step (p : W × W) (hp : p ∈ P) : w p ≤ 2*k+1-P.card := by
      obtain ⟨x,y⟩ := p
      have H := rectangle h f ht i j P (fun _ h' => mem_filter.mp h') hp
      change (fiber t a x).card + (fiber t b x).card + 2*k - (q+1) ≤ _
      omega
    apply (sum_le_sum step).trans
    rw [sum_const,smul_eq_mul]
    by_cases small : P.card ≤ 2*k+1
    · rw [Nat.mul_sub]
      rcases le_or_gt P.card k with l|l
      · have H := Nat.mul_le_mul_left (k-P.card) (show P.card ≤ k+1 by omega)
        simp only [Nat.sub_mul] at H
        apply Nat.sub_le_iff_le_add.mpr
        nlinarith
      · apply Nat.sub_le_iff_le_add.mpr
        nlinarith [Nat.mul_le_mul (show k+1 ≤ P.card by omega) l.le]
    · simp [Nat.sub_eq_zero_of_le (le_of_not_ge small)]
  have cap := sum_le_sum (s := U) (fun r _ => localCap r)
  rw [sum_fiberwise_of_maps_to maps w,sum_const,smul_eq_mul] at cap
  simp only [U,offDiag_card,card_univ,Fintype.card_fin] at cap
  rw [Nat.mul_sub q q 1,Nat.mul_one]
  apply le_trans _ cap
  unfold forks
  rw [sum_filter,sum_product]
  apply sum_le_sum
  intro x hx
  have e : (t.filter fun y => b x = b y ∧ x ≠ y) = (fiber t b x).erase x := by
    ext y
    simp only [mem_filter,mem_erase,fiber]
    grind
  change _ ≤ ∑ y ∈ t, if b x = b y ∧ x ≠ y then price t a b k x else 0
  rw [← sum_filter,e,sum_const,smul_eq_mul,card_erase_of_mem (show x ∈ fiber t b x from mem_filter.mpr ⟨hx,rfl⟩)]

set_option maxHeartbeats 1500000 in
private theorem twoSides (h : Separates s a b c) (f : Faithful s a b c)
    (ht : Clean s t a b c) (k u M H : ℕ)
    (hm : M + q + 3 = 2*u + 2*k) (hh : H + 2*q + 2 = u*u + 4*k) :
    M * (∑ x ∈ t, (fiber t a x).card) + M * (∑ x ∈ t, (fiber t b x).card)
      ≤ 2*(q*(q-1)*(k*(k+1))) + H*t.card := by
  have ha := oriented h f ht k
  have h' : Separates s b a c := by
    intro x hx y hy z hz i j l
    exact (h x hx y hy z hz i j l).elim (fun p => .inr (.inl p))
      (fun p => p.elim Or.inl (fun r => .inr (.inr r)))
  have ht' : Clean s t b a c := fun x hx => by
    obtain ⟨r,v,w,l⟩ := ht x hx
    exact ⟨r,w,v,l⟩
  have hb := oriented h' (fun x hx y hy i j l => f x hx y hy j i l) ht' k
  have point (x : W) (hx : x ∈ t) :
      M*(fiber t a x).card + M*(fiber t b x).card ≤
      ((fiber t b x).card-1)*price t a b k x + ((fiber t a x).card-1)*price t b a k x + H := by
    let d := (fiber t a x).card
    let e := (fiber t b x).card
    have hd : 1 ≤ d := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
    have he : 1 ≤ e := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
    let p := d+e+2*k-(q+1)
    have hp : d+e+2*k ≤ p+(q+1) := by unfold p; omega
    have mul := Nat.mul_le_mul_left (d+e-2) hp
    rw [show price t b a k x = price t a b k x by unfold price; omega]
    change M*d + M*e ≤ (e-1)*p + (d-1)*p + H
    have sq : 2*u*(d+e) ≤ u*u + (d+e)*(d+e) := by
      rcases le_total u (d+e) with l|l
      · obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le l
        rw [hv]; nlinarith
      · obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le l
        rw [hv]; nlinarith
    have eq := congrArg (fun n => n*(d+e)) hm
    nlinarith only [sq,mul,eq,hh,congrArg (fun n => n*(d+e+2*k)) (Nat.sub_add_cancel (show 2 ≤ d+e by omega)),
      congrArg (fun n => n*(p+(q+1))) (Nat.sub_add_cancel (show 2 ≤ d+e by omega)),
      congrArg (fun n => n*p) (Nat.sub_add_cancel hd),congrArg (fun n => n*p) (Nat.sub_add_cancel he)]
  have total := sum_le_sum point
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    sum_const,smul_eq_mul,Nat.mul_comm t.card H] at total
  omega

private theorem rotate (h : Separates s a b c) : Separates s b c a := by
  intro x hx y hy z hz i j l
  exact (h x hx y hy z hz i j l).elim (fun p => .inr (.inr p))
    (fun p => p.imp_right Or.inl)

private theorem rotateClean (ht : Clean s t a b c) : Clean s t b c a := by
  intro x hx
  obtain ⟨r,v,w,l⟩ := ht x hx
  exact ⟨r,w,l,v⟩

set_option maxHeartbeats 1500000 in
/-- Two integer parameters k and u select the row-pair price and degree tangent.
M, H and T clear the subtractions. P is a per-symbol budget. -/
theorem cycle_bound (h : Separates s a b c) (f : Faithful s a b c)
    (k u M H T P : ℕ)
    (hm : M + q + 3 = 2*u + 2*k) (hh : H + 2*q + 2 = u*u + 4*k)
    (htot : T + H = 2*u*M) (hp : u*u ≤ 4*P) (hr : 3*T ≤ 2*P*M) :
    T*s.card ≤ 2*(q*P*M + q*(q-1)*(k*(k+1))) := by
  let t := s.filter fun x => Shared s a x ∧ Shared s b x ∧ Shared s c x
  have ht : Clean s t a b c := fun _ hx => mem_filter.mp hx
  have cover : s ⊆ t ∪ singles s a ∪ singles s b ∪ singles s c := by
    intro x hx
    simp only [mem_union,singles,t,mem_filter,hx,true_and]
    tauto
  have count : s.card ≤ t.card + (singles s a).card + (singles s b).card +
      (singles s c).card := by
    have h₁ := card_union_le t (singles s a)
    have h₂ := card_union_le (t ∪ singles s a) (singles s b)
    exact (card_le_card cover).trans ((card_union_le _ _).trans
      (Nat.add_le_add (h₂.trans (Nat.add_le_add h₁ (Nat.le_refl _))) (Nat.le_refl _)))
  have hd (d : ℕ) : u*d ≤ 1*(d*d) + P := by
    rcases le_total u (2*d) with l|l
    · obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le l
      nlinarith [congrArg (fun n => n*n) hv,congrArg (fun n => n*u) hv]
    · obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le l
      rw [hv] at hp ⊢
      nlinarith
  have acc {r : W → Fin q} (z : ∀ x ∈ t, x ∈ s ∧ Shared s r x) :
      2*M*(u*t.card + P*(singles s r).card) ≤
      2*M*((∑ x ∈ t, (fiber t r x).card) + q*P) := by
    apply Nat.mul_le_mul_left
    simpa only [one_mul,Fintype.card_fin] using account s t r z u P P 1 le_rfl hd
  have ha := acc (r := a) (fun x hx => ⟨(ht x hx).1,(ht x hx).2.1⟩)
  have hb := acc (r := b) (fun x hx => ⟨(ht x hx).1,(ht x hx).2.2.1⟩)
  have hc := acc (r := c) (fun x hx => ⟨(ht x hx).1,(ht x hx).2.2.2⟩)
  have ab := twoSides h f ht k u M H hm hh
  have bc := twoSides (rotate h) (fun x hx y hy i j l => f x hx y hy l i j)
    (rotateClean ht) k u M H hm hh
  have ca := twoSides (rotate (rotate h)) (fun x hx y hy i j l => f x hx y hy j l i)
    (rotateClean (rotateClean ht)) k u M H hm hh
  have cost := Nat.mul_le_mul_left (3*T) count
  have reserve := Nat.mul_le_mul_right
    ((singles s a).card+(singles s b).card+(singles s c).card) hr
  have scale := congrArg (fun n => n*t.card) htot
  nlinarith only [ha,hb,hc,ab,bc,ca,cost,reserve,scale]

theorem ten_cycles {a b c : W → Fin 10} (h : Separates s a b c)
    (f : Faithful s a b c) : s.card ≤ 49 := by
  have H := cycle_bound h f 2 10 11 86 134 25 (by decide) (by decide) (by decide)
    (by decide) (by decide)
  omega

theorem twentyseven_cycles {a b c : W → Fin 27} (h : Separates s a b c)
    (f : Faithful s a b c) : s.card ≤ 323 := by
  have H := cycle_bound h f 5 24 28 540 804 144 (by decide) (by decide) (by decide)
    (by decide) (by decide)
  omega

#print axioms cycle_bound
#print axioms ten_cycles
#print axioms twentyseven_cycles
end Trifference.ThreeBlock.Cycles

namespace Trifference.ThreeBlock.Cycles
variable {W : Type*} {s : Finset W}

set_option maxHeartbeats 1000000 in
/-- A uniform quadratic saving along every positive multiple of twelve. -/
theorem dozen {n : ℕ} {a b c : W → Fin (12*(n+1))}
    (h : Separates s a b c) (f : Faithful s a b c) :
    70*s.card ≤ 29*(12*(n+1))^2 + 70*(12*(n+1)) := by
  let q := 12*(n+1)
  let k := 2*(n+1)
  let u := 10*(n+1)
  let M := 12*n+9
  let H := 100*n^2+184*n+82
  let T := 140*n^2+236*n+98
  let P := 25*(n+1)^2
  have reserve : 3*T ≤ 2*P*M := by
    have e : 3*T + (600*n^3+1230*n^2+792*n+156) = 2*P*M := by unfold T P M; ring
    omega
  have cap := cycle_bound h f k u M H T P (by unfold M u k; ring)
    (by unfold H u k; ring) (by unfold T H u M; ring)
    (by apply le_of_eq; unfold u P; ring) reserve
  have e : 70*(2*(q*P*M + q*(q-1)*(k*(k+1)))) +
      (26256*n^3+53520*n^2+29952*n+2688) = T*(29*q^2+70*q) := by
    rw [show q-1 = 12*n+11 by unfold q; omega]
    unfold q P M k T
    ring
  apply Nat.le_of_mul_le_mul_left _ (show 0 < T by unfold T; omega)
  rw [Nat.mul_left_comm]
  exact (Nat.mul_le_mul_left 70 cap).trans ((Nat.le_add_right _ _).trans (le_of_eq e))

#print axioms dozen
end Trifference.ThreeBlock.Cycles
namespace Trifference.ThreeBlock.Cycles
variable {W : Type*} {s : Finset W}

/-- Round the alphabet up to a multiple of twelve. -/
theorem all_sizes {q : ℕ} (hq : 0 < q) {a b c : W → Fin q}
    (h : Separates s a b c) (f : Faithful s a b c) :
    70*s.card ≤ 29*(q+11)^2 + 70*(q+11) := by
  let n := (q-1)/12
  let r := 12*(n+1)
  have lo : q ≤ r := by unfold r n; omega
  have hi : r ≤ q+11 := by unfold r n; omega
  let e : Fin q → Fin r := Fin.castLE lo
  have inj : Function.Injective e := fun x y hx => Fin.ext (congrArg (@Fin.val r) hx)
  have lift {g : W → Fin q} {x y z : W} (v : Apart g x y z) :
      Apart (e ∘ g) x y z :=
    ⟨fun u => v.1 (inj u),fun u => v.2.1 (inj u),fun u => v.2.2 (inj u)⟩
  have h' : Separates s (e ∘ a) (e ∘ b) (e ∘ c) := by
    intro x hx y hy z hz i j l
    exact (h x hx y hy z hz i j l).imp lift (Or.imp lift lift)
  have f' : Faithful s (e ∘ a) (e ∘ b) (e ∘ c) :=
    fun x hx y hy i j l => f x hx y hy (inj i) (inj j) (inj l)
  apply (dozen h' f').trans
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi 2))
    (Nat.mul_le_mul_left _ hi)

#print axioms all_sizes
end Trifference.ThreeBlock.Cycles
