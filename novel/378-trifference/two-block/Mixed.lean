import Global
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators

namespace Trifference.ThreeBlock
open Finset
open scoped Classical
variable {W A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

private theorem reserved {s t : Finset W} {c : W → C}
    (ht : ∀ x ∈ t, x ∈ s ∧ Shared s c x) (inj : Set.InjOn c ↑t) :
    t.card + (singles s c).card ≤ Fintype.card C := by
  classical
  have dis : Disjoint t (singles s c) := by
    exact disjoint_left.mpr fun x hx hy => (mem_filter.mp hy).2 (ht x hx).2
  rw [← card_union_of_disjoint dis, ← card_univ]
  apply card_le_card_of_injOn c (fun _ _ => mem_univ _)
  intro x hx y hy e
  have sub : t ∪ singles s c ⊆ s := union_subset (fun z hz => (ht z hz).1) (filter_subset _ _)
  by_contra ne
  have aux (z w : W) (hz : z ∈ t ∪ singles s c) (hw : w ∈ s)
      (n : z ≠ w) (eq : c z = c w) : z ∈ t :=
    (mem_union.mp hz).resolve_right fun h => (mem_filter.mp h).2 ⟨w,hw,n,eq⟩
  exact ne (inj (aux x y hx (sub hy) ne e) (aux y x hy (sub hx) (Ne.symm ne) e.symm) e)

private theorem private_count {s : Finset W} {D : Type*} [Fintype D] (g : W → D) : (singles s g).card ≤ Fintype.card D := by
    simpa using reserved (s := s) (c := g) (t := ∅) (by simp) (by simp)

private theorem scaleNat (n x : ℕ) : n • x = n*x := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, ih, Nat.succ_mul]

private theorem squareCost (u d : ℕ) : (2*u)*d ≤ 1*(d*d) + u*u := by
  rcases le_total u d with l | l
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l
    have E : (2*u)*(u+r) + r*r = 1*((u+r)*(u+r)) + u*u := by ring
    omega
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l
    have E : (2*(d+r))*d + r*r = 1*(d*d) + (d+r)*(d+r) := by ring
    omega

private theorem scaled {s : Finset W} {a : W → A} {b : W → B} {c : W → C}
    (h : Separates s a b c) (f : Faithful s a b c)
    (K D L M P Q : ℕ) (hk : K = Fintype.card C + 1) (balance : L + M = D*K + D*K)
    (hp : D*K ≤ P) (hq : D*K ≤ Q)
    (lp : ∀ d, L*d ≤ D*(d*d)+P) (mq : ∀ d, M*d ≤ D*(d*d)+Q)
    (large : Fintype.card A + Fintype.card B + 2*Fintype.card C < s.card) :
    D*K*s.card ≤ Fintype.card A*P + Fintype.card B*Q := by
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
  have ta := private_count (s := s) a
  have tb := private_count (s := s) b
  have tc := private_count (s := s) c
  have ht : K ≤ t.card := by omega
  have ha := account s t a (fun x hx => ⟨(pack x hx).1,(pack x hx).2.1⟩)
    L (D*K) P D hp lp
  have hb := account s t b (fun x hx => ⟨(pack x hx).1,(pack x hx).2.2.1⟩)
    M (D*K) Q D hq mq
  have localCost (x : W) (hx : x ∈ t) :
      (fiber t a x).card + (fiber t b x).card + (singles s c).card ≤ K := by
    let X := fiber t a x
    let Y := fiber t b x
    have sub : t ⊆ core s a b := fun y hy =>
      mem_filter.mpr ⟨(pack y hy).1,(pack y hy).2.1,(pack y hy).2.2.1⟩
    have sb : X ∪ Y ⊆ t := union_subset (filter_subset _ _) (filter_subset _ _)
    have hi := reserved (t := X ∪ Y) (s := s) (c := c)
      (fun y hy => ⟨(pack y (sb hy)).1,(pack y (sb hy)).2.2.2⟩)
      ((decode h f (pack x hx).1).mono (show X ∪ Y ⊆ _ from
        union_subset_union (filter_subset_filter _ sub) (filter_subset_filter _ sub)))
    have small : X ∩ Y ⊆ {x} := by
      intro y hy
      obtain ⟨i,j⟩ := mem_inter.mp hy
      apply mem_singleton.mpr
      by_contra ne
      exact private_of_collision h f (pack y (mem_filter.mp i).1).1 (pack x hx).1 ne
        (mem_filter.mp i).2 (mem_filter.mp j).2 (pack y (mem_filter.mp i).1).2.2.2
    have lo := card_le_card small
    rw [card_singleton] at lo
    change X.card + Y.card + _ ≤ _
    rw [← card_union_add_card_inter]
    omega
  have E := sum_le_sum localCost
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,scaleNat,scaleNat,
    Nat.mul_comm t.card K] at E
  have pay := Nat.mul_le_mul_right (singles s c).card ht
  have energy := Nat.mul_le_mul_left D E
  have credit := Nat.mul_le_mul_left D pay
  rw [Nat.mul_add,Nat.mul_add,← Nat.mul_assoc D K] at energy
  rw [← Nat.mul_assoc D K] at credit
  have cost := Nat.mul_le_mul_left (D*K) count
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_add] at cost

  have bal := congrArg (fun j => j*t.card) balance
  simp only [Nat.add_mul] at bal
  omega

private theorem weighted {s : Finset W} {a : W → A} {b : W → B} {c : W → C}
    (h : Separates s a b c) (f : Faithful s a b c)
    (K L M P Q : ℕ) (hk : K = Fintype.card C + 1) (balance : L + M = K + K)
    (hp : K ≤ P) (hq : K ≤ Q)
    (lp : ∀ d, L*d ≤ 1*(d*d)+P) (mq : ∀ d, M*d ≤ 1*(d*d)+Q)
    (large : Fintype.card A + Fintype.card B + 2*Fintype.card C < s.card) :
    K*s.card ≤ Fintype.card A*P + Fintype.card B*Q := by
  simpa only [one_mul] using scaled h f K 1 L M P Q hk (by simpa only [one_mul] using balance)
    (by simpa only [one_mul] using hp) (by simpa only [one_mul] using hq) lp mq large

/-- A family of supporting lines for arbitrary mixed alphabets. -/
theorem mixed_bound {s : Finset W} {a : W → A} {b : W → B} {c : W → C}
    (h : Separates s a b c) (f : Faithful s a b c)
    (u v : ℕ) (hk : u + v = Fintype.card C + 1)
    (hu : u + v ≤ u*u) (hv : u + v ≤ v*v)
    (large : Fintype.card A + Fintype.card B + 2*Fintype.card C < s.card) :
    (u+v)*s.card ≤ Fintype.card A*(u*u) + Fintype.card B*(v*v) := by
  exact weighted h f (u+v) (2*u) (2*v) (u*u) (v*v) hk (by omega)
    hu hv (squareCost u) (squareCost v) large

private theorem integerCost (r d : ℕ) : (2*r+1)*d ≤ 1*(d*d)+r*(r+1) := by
    by_cases lo : d ≤ r
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le lo
      have E : (2*(d+j)+1)*d + j*(j+1) = 1*(d*d)+(d+j)*(d+j+1) := by ring
      omega
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show r+1 ≤ d by omega)
      have E : (2*r+1)*(r+1+j) + j*(j+1) = 1*((r+1+j)*(r+1+j))+r*(r+1) := by ring
      omega

/-- One inequality is simultaneously tight on two neighboring degree pairs. -/
theorem adjacent_bound {s : Finset W} {a : W → A} {b : W → B} {c : W → C}
    (h : Separates s a b c) (f : Faithful s a b c)
    (r v : ℕ) (hc : Fintype.card C = r+v)
    (hr : r+v+1 ≤ r*(r+1)) (hv : r+v+1 ≤ v*(v+1))
    (large : Fintype.card A + Fintype.card B + 2*Fintype.card C < s.card) :
    (r+v+1)*s.card ≤ Fintype.card A*(r*(r+1)) + Fintype.card B*(v*(v+1)) := by
  exact weighted h f (r+v+1) (2*r+1) (2*v+1) _ _ (by omega) (by omega)
    hr hv (integerCost r) (integerCost v) large

#print axioms adjacent_bound
private theorem support (v a b : ℕ) (lo : v*a ≤ b+v) (hi : b ≤ v*(a+1))
    (d : ℕ) : (v*a+b)*d ≤ v*(d*d)+b*a := by
  rcases lt_trichotomy d a with h|h|h
  · have hd := Nat.mul_le_mul_left v h
    rw [Nat.mul_succ] at hd
    obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le h.le
    obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le (show v*d ≤ b by omega)
    rw [hx,hy]
    have E : (v*(d+x)+(v*d+y))*d + x*y = v*(d*d)+(v*d+y)*(d+x) := by ring
    omega
  · subst d
    exact le_of_eq (by ring)
  · have hd := hi.trans (Nat.mul_le_mul_left v h)
    obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le h.le
    obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le hd
    have E : (v*a+b)*d + x*y = v*(d*d)+b*a := by
      calc
        _ = v*a*d + b*(a+x) + x*y := by rw [hx]; ring
        _ = v*a*d + b*a + x*(b+y) := by ring
        _ = _ := by rw [← hy,hx]; ring
    omega

/-- The outer supporting line when columns are plentiful. The other orientation
follows by interchanging the alphabets. Every rectangle is allowed. -/
theorem outer_bound {s : Finset W} {a : W → A} {b : W → B} {c : W → C}
    (h : Separates s a b c) (f : Faithful s a b c)
    (u w : ℕ) (hc : Fintype.card C = u+w)
    (lo : (w+1)*w ≤ u+w+1) (hi : u+w+1 ≤ (w+1)*(w+2))
    (pay : w+1 ≤ u*w) :
    s.card ≤ Fintype.card A + Fintype.card B + 2*Fintype.card C ∨
    (w+1)*s.card ≤ (u*w)*Fintype.card A + (w+1)*Fintype.card B := by
  by_cases small : s.card ≤ Fintype.card A + Fintype.card B + 2*Fintype.card C
  · exact .inl small
  right
  let K := u+w+1
  let v := w+1
  have e : v*u + v*v = v*K := by unfold K v; ring
  have t : K*w + K = v*K := by unfold v; ring
  have g : v*v = (w+1)*w + v := by unfold v; ring
  have g' : (w+1)*(w+2) = v*v + v := by unfold v; ring
  change (w+1)*w ≤ K at lo
  change K ≤ (w+1)*(w+2) at hi
  have l : v*u ≤ K*w + v := by omega
  have r : K*w ≤ v*(u+1) := by rw [Nat.mul_succ]; omega
  have p : v*K ≤ K*w*u := by
    calc
      _ ≤ u*w*K := Nat.mul_le_mul_right K pay
      _ = _ := by ring
  have H := scaled h f K v (v*u+K*w) (v*v+K) (K*w*u) (K*v)
    (by unfold K; omega) (by omega) p (le_of_eq (Nat.mul_comm _ _))
    (support v u (K*w) l r) (support v v K (by omega) hi) (by omega)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < K by unfold K; omega)
  change K*(v*s.card) ≤ K*(u*w*Fintype.card A + v*Fintype.card B)
  rw [show K*(v*s.card) = v*K*s.card by ring]
  exact H.trans (le_of_eq (by ring))

#print axioms outer_bound

/-- Adjacent integer roots give a sharp common coefficient even when q is even. -/
theorem even_bound {s : Finset W} {a : W → A} {b : W → B} {c : W → C}
    (h : Separates s a b c) (f : Faithful s a b c)
    (r : ℕ) (hc : Fintype.card C = 2*r) (hr : 2 ≤ r)
    (large : Fintype.card A + Fintype.card B + 2*Fintype.card C < s.card) :
    (2*r+1)*s.card ≤ (Fintype.card A + Fintype.card B)*(r*(r+1)) := by
  have hp : 2*r+1 ≤ r*(r+1) := by
    have := Nat.mul_le_mul_right (r+1) hr
    omega
  rw [Nat.add_mul (Fintype.card A)]
  exact weighted h f (2*r+1) (2*r+1) (2*r+1) (r*(r+1)) (r*(r+1)) (by omega) rfl hp hp (integerCost r) (integerCost r) large

#print axioms even_bound
#print axioms mixed_bound

abbrev Layer (q k : ℕ) := ↥(powersetCard k (univ : Finset (Fin q)))
abbrev Edge (q k : ℕ) := Σ x : Layer q k, ↥(x.valᶜ)

variable {q k l : ℕ}

private def top (x : Edge q k) : Layer q (k+1) :=
  ⟨insert x.2.val x.1.val, mem_powersetCard.mpr ⟨subset_univ _, by
    rw [card_insert_of_notMem (mem_compl.mp x.2.property),
      (mem_powersetCard.mp x.1.property).2]⟩⟩

private def row (x : Fin l × Edge q k) := (x.1, x.2.1)
private def col (x : Fin l × Edge q k) := (x.1, top x.2)
private def tint (x : Fin l × Edge q k) := x.2.2.val

private theorem recover {x y : Fin l × Edge q k} (r : row x = row y)
    (e : tint x = tint y) : x = y := by
  rcases x with ⟨i,s,a,ha⟩
  rcases y with ⟨j,t,b,hb⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj r
  change a = b at e
  subst b
  rfl

private theorem upper {x y : Fin l × Edge q k} (r : col x = col y)
    (e : tint x = tint y) : x = y := by
  apply recover _ e
  unfold row
  refine Prod.ext (show x.1 = y.1 from congrArg (fun z : Fin l × Layer q (k+1) => z.1) r) (Subtype.ext ?_)
  have E := congrArg (fun z => z.2.val) r
  change insert (tint x) x.2.1.val = insert (tint y) y.2.1.val at E
  rw [e] at E
  have m : tint y ∉ x.2.1.val := e ▸ (show tint x ∉ x.2.1.val from mem_compl.mp x.2.2.property)
  simpa only [erase_insert m, erase_insert (show tint y ∉ y.2.1.val from
    mem_compl.mp y.2.2.property)] using congrArg (fun s => s.erase (tint y)) E

private theorem cross {x y z : Fin l × Edge q k} (e : tint x = tint y)
    (r : row x = row z) (d : col y = col z) : x = z := by
  have m : tint y ∈ (top z.2).val := by
    rw [show top z.2 = top y.2 from congrArg Prod.snd d.symm]
    exact mem_insert_self _ _
  have n : tint y ∉ z.2.1.val := by
    rw [← e, show z.2.1 = x.2.1 from congrArg Prod.snd r.symm]
    exact mem_compl.mp x.2.2.property
  exact recover r (e.trans ((mem_insert.mp m).resolve_right n))

section
variable {X Y Z T : Type} [Fintype X] {row : X → Y} {col : X → Z} {tint : X → T}
    (recover : ∀ {x y}, row x = row y → tint x = tint y → x = y)
    (upper : ∀ {x y}, col x = col y → tint x = tint y → x = y)
    (cross : ∀ {x y z}, tint x = tint y → row x = row z → col y = col z → x = z)
include recover upper cross

omit [Fintype X] in
private theorem splitColor {x y z : X} (xy : x ≠ y) (xz : x ≠ z)
    (yz : y ≠ z) (e : tint x = tint y) : Apart row x y z ∨ Apart col x y z := by
  have r : row x ≠ row y := fun h => xy (recover h e)
  have d : col x ≠ col y := fun h => xy (upper h e)
  by_cases p : row x = row z
  · exact .inr ⟨d, fun h => xz (cross rfl p h), fun h => xz (cross e p h)⟩
  by_cases t : row y = row z
  · exact .inr ⟨d, fun h => yz (cross e.symm t h), fun h => yz (cross rfl t h)⟩
  exact .inl ⟨r,p,t⟩

private theorem separates_of_cross :
    Separates (univ : Finset X) row col tint := by
  intro x _ y _ z _ xy xz yz
  by_cases i : tint x = tint y
  · exact (splitColor recover upper cross xy xz yz i).imp_right Or.inl
  by_cases j : tint x = tint z
  · have swap {D : Type} {g : X → D} (h : Apart g x z y) :
        Apart g x y z := ⟨h.2.1,h.1,h.2.2.symm⟩
    exact (splitColor recover upper cross xz xy yz.symm j).elim (fun h => .inl (swap h))
      (fun h => .inr (.inl (swap h)))
  by_cases d : tint y = tint z
  · have rot {D : Type} {g : X → D} (h : Apart g y z x) :
        Apart g x y z := ⟨h.2.1.symm,h.2.2.symm,h.1⟩
    exact (splitColor recover upper cross yz xy.symm xz.symm d |>.elim
      (fun h => Or.inl (rot h))
      (fun h => Or.inr (Or.inl (rot h))))
  exact .inr (.inr ⟨i,j,d⟩)

end

theorem layers_separate (l q k : ℕ) :
    Separates (univ : Finset (Fin l × Edge q k)) row col tint :=
  separates_of_cross recover upper cross

private theorem layer_card (q k : ℕ) : Fintype.card (Layer q k) = q.choose k := by
  unfold Layer
  rw [Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin]

private theorem edge_card (q k : ℕ) : Fintype.card (Edge q k) = q.choose k * (q-k) := by
  unfold Edge
  rw [Fintype.card_sigma]
  have eq (x : Layer q k) : Fintype.card ↥(x.valᶜ) = q-k := by
    rw [Fintype.card_coe,card_compl,Fintype.card_fin,(mem_powersetCard.mp x.property).2]
  simp only [eq,sum_const,scaleNat,card_univ,layer_card]

/-- Exact mixed perfect hashing number on the two adjacent layer sizes.
The number of copies l can be increased without changing q or k. -/
theorem layers_maximum (q k l : ℕ) (hk : k ≤ q)
    (degrees : (q+1 ≤ (q-k)*(q-k) ∧ q+1 ≤ (k+1)*(k+1)) ∨ (q = 4 ∧ k = 1))
    (size : l*q.choose k + l*q.choose (k+1) + 2*q ≤ l*q.choose k*(q-k)) :
    IsGreatest {n : ℕ | ∃ (s : Finset ((Fin l × Layer q k) × (Fin l × Layer q (k+1)) × Fin q)),
      s.card = n ∧ Separates s Prod.fst (fun x => x.2.1)
        (fun x => x.2.2)} (l*q.choose k*(q-k)) := by
  classical
  constructor
  · let g (x : Fin l × Edge q k) := (row x,col x,tint x)
    refine ⟨univ.image g, ?_, ?_⟩
    · rw [card_image_of_injective _ (show Function.Injective g by
        intro x y e
        exact recover (congrArg Prod.fst e) (congrArg (fun z => z.2.2) e)),
        card_univ,Fintype.card_prod,Fintype.card_fin,edge_card,Nat.mul_assoc]
    · intro x hx y hy z hz xy xz yz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hz
      exact layers_separate l q k i hi j hj d hd (mt (congrArg g) xy)
        (mt (congrArg g) xz) (mt (congrArg g) yz)
  · rintro n ⟨s,rfl,h⟩
    by_cases small : s.card ≤ l*q.choose k*(q-k)
    · exact small
    have F : Faithful s Prod.fst (fun x => x.2.1)
        (fun x => x.2.2) := by
      exact fun _ _ _ _ r t z => Prod.ext r (Prod.ext t z)
    have E : q-k+(k+1) = q+1 := by omega
    rcases degrees with ⟨hu,hv⟩ | ⟨rfl,rfl⟩
    · have H := mixed_bound h F (q-k) (k+1) (by rw [Fintype.card_fin,E])
        (by omega) (by omega) (by
          simp only [Fintype.card_prod,Fintype.card_fin,layer_card]
          omega)
      simp only [Fintype.card_prod,Fintype.card_fin,layer_card] at H
      apply Nat.le_of_mul_le_mul_left _ (show 0 < q-k+(k+1) by omega)
      refine H.trans (le_of_eq ?_)
      rw [← Nat.mul_assoc _ (k+1) (k+1),Nat.mul_assoc l (q.choose (k+1)),
        Nat.choose_succ_right_eq]
      ring
    · have H := even_bound h F 2 (by rw [Fintype.card_fin]) (by decide) (by
        simp only [Fintype.card_prod,Fintype.card_fin,layer_card]
        omega)
      simp only [Fintype.card_prod,Fintype.card_fin,layer_card] at H
      change 5*s.card ≤ (l*4 + l*6)*6 at H
      change s.card ≤ l*4*3
      omega

#print axioms layers_separate
#print axioms layers_maximum

namespace Blend
variable {i j : ℕ}

abbrev Rows (q k i j : ℕ) := (Fin i × Layer q k) ⊕ (Fin j × Layer q (k+1))
abbrev Words (q k i j : ℕ) := (Fin i × Edge q k) ⊕ (Fin j × Edge q (k+1))

private def left : Words q k i j → Rows q k i j :=
  Sum.elim (fun x => .inl (row x)) (fun y => .inr (row y))
private def right : Words q k i j → Rows q (k+1) i j :=
  Sum.elim (fun x => .inl (col x)) (fun y => .inr (col y))
private def color : Words q k i j → Fin q := Sum.elim tint tint

private theorem sameRow {x y : Words q k i j} (r : left x = left y)
    (e : color x = color y) : x = y := by
  cases x <;> cases y <;> simp only [left, color, Sum.elim_inl, Sum.elim_inr,
    Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at * <;> exact recover r e

private theorem sameCol {x y : Words q k i j} (r : right x = right y)
    (e : color x = color y) : x = y := by
  cases x <;> cases y <;> simp only [right, color, Sum.elim_inl, Sum.elim_inr,
    Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at * <;> exact upper r e

private theorem across {x y z : Words q k i j} (e : color x = color y)
    (r : left x = left z) (d : right y = right z) : x = z := by
  cases x <;> cases y <;> cases z <;>
    simp only [left, right, color, Sum.elim_inl, Sum.elim_inr,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at * <;>
    exact cross e r d

def count (q k i j : ℕ) := i * q.choose k + j * q.choose (k+1)
def total (q k i j : ℕ) :=
  i * (q.choose k * (q-k)) + j * (q.choose (k+1) * (q-(k+1)))

private theorem sizes (q k i j : ℕ) : Fintype.card (Rows q k i j) = count q k i j := by
  simp only [Rows, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, layer_card, count]

private theorem tight (r k i j : ℕ) (eq : q = r + (k+1)) :
    count q k i j * (r*(r+1)) + count q (k+1) i j * ((k+1)*(k+1+1)) =
      (r+(k+1)+1)*total q k i j := by
  have h := Nat.choose_succ_right_eq q k
  have g := Nat.choose_succ_right_eq q (k+1)
  have e : q-k = r+1 := by omega
  have d : q-(k+1) = r := by omega
  rw [e] at h
  rw [d] at g
  unfold count total
  rw [e,d]
  calc
    _ = i*(q.choose k*(r+1))*r + j*(q.choose (k+1)*r)*(r+1) +
        i*(q.choose (k+1)*(k+1))*(k+1+1) + j*(q.choose (k+1+1)*(k+1+1))*(k+1) := by ring
    _ = _ := by rw [h,g]; ring

/-- Two independent multiplicities. Competitors may use any cross-component cells. -/
theorem maximum (q k i j : ℕ) (hk : k+1 ≤ q)
    (hr : q+1 ≤ (q-(k+1))*(q-k)) (hv : q+1 ≤ (k+1)*(k+2))
    (size : count q k i j + count q (k+1) i j + 2*q ≤ total q k i j) :
    IsGreatest {n : ℕ | ∃ s : Finset (Rows q k i j × Rows q (k+1) i j × Fin q),
      s.card = n ∧ Separates s Prod.fst (fun x => x.2.1) (fun x => x.2.2)}
      (total q k i j) := by
  classical
  constructor
  · let g (x : Words q k i j) := (left x, right x, color x)
    have sep : Separates (univ : Finset (Words q k i j)) left right color :=
      separates_of_cross sameRow sameCol across
    refine ⟨univ.image g, ?_, ?_⟩
    · rw [card_image_of_injective _ (show Function.Injective g by
        intro x y e
        exact sameRow (congrArg Prod.fst e) (congrArg (fun z => z.2.2) e)),card_univ]
      simp only [Words,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,edge_card,total]
    · intro x hx y hy z hz xy xz yz
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      obtain ⟨c,hc,rfl⟩ := mem_image.mp hz
      exact sep a ha b hb c hc (mt (congrArg g) xy) (mt (congrArg g) xz) (mt (congrArg g) yz)
  · rintro n ⟨s,rfl,h⟩
    by_cases small : s.card ≤ total q k i j
    · exact small
    have F : Faithful s Prod.fst (fun x => x.2.1) (fun x => x.2.2) :=
      fun _ _ _ _ r t z => Prod.ext r (Prod.ext t z)
    let r := q-(k+1)
    have e : q = r+(k+1) := by omega
    have d : q-k = r+1 := by omega
    rw [d] at hr
    have H := adjacent_bound h F r (k+1) (by rw [Fintype.card_fin]; exact e)
      (by rw [← e]; exact hr) (by rw [← e]; exact hv) (by rw [sizes,sizes,Fintype.card_fin]; omega)
    rw [sizes,sizes,tight r k i j e] at H
    exact Nat.le_of_mul_le_mul_left H (by omega)

#print axioms maximum
end Blend
end Trifference.ThreeBlock
