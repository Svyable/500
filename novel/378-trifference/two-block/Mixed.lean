import Global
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

private theorem weighted {s : Finset W} {a : W → A} {b : W → B} {c : W → C}
    (h : Separates s a b c) (f : Faithful s a b c)
    (K L M P Q : ℕ) (hk : K = Fintype.card C + 1) (balance : L + M = K + K)
    (hp : K ≤ P) (hq : K ≤ Q)
    (lp : ∀ d, L*d ≤ 1*(d*d)+P) (mq : ∀ d, M*d ≤ 1*(d*d)+Q)
    (large : Fintype.card A + Fintype.card B + 2*Fintype.card C < s.card) :
    K*s.card ≤ Fintype.card A*P + Fintype.card B*Q := by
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
    L K P 1 hp lp
  have hb := account s t b (fun x hx => ⟨(pack x hx).1,(pack x hx).2.2.1⟩)
    M K Q 1 hq mq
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
  have cost := Nat.mul_le_mul_left K count
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_add] at cost
  rw [one_mul] at ha hb
  have bal := congrArg (fun j => j*t.card) balance
  simp only [Nat.add_mul] at bal
  omega

/-- A family of supporting lines for arbitrary mixed alphabets. -/
theorem mixed_bound {s : Finset W} {a : W → A} {b : W → B} {c : W → C}
    (h : Separates s a b c) (f : Faithful s a b c)
    (u v : ℕ) (hk : u + v = Fintype.card C + 1)
    (hu : u + v ≤ u*u) (hv : u + v ≤ v*v)
    (large : Fintype.card A + Fintype.card B + 2*Fintype.card C < s.card) :
    (u+v)*s.card ≤ Fintype.card A*(u*u) + Fintype.card B*(v*v) := by
  exact weighted h f (u+v) (2*u) (2*v) (u*u) (v*v) hk (by omega)
    hu hv (squareCost u) (squareCost v) large

/-- Adjacent integer roots give a sharp common coefficient even when q is even. -/
theorem even_bound {s : Finset W} {a : W → A} {b : W → B} {c : W → C}
    (h : Separates s a b c) (f : Faithful s a b c)
    (r : ℕ) (hc : Fintype.card C = 2*r) (hr : 2 ≤ r)
    (large : Fintype.card A + Fintype.card B + 2*Fintype.card C < s.card) :
    (2*r+1)*s.card ≤ (Fintype.card A + Fintype.card B)*(r*(r+1)) := by
  have hp : 2*r+1 ≤ r*(r+1) := by
    have := Nat.mul_le_mul_right (r+1) hr
    omega
  have cost (d : ℕ) : (2*r+1)*d ≤ 1*(d*d)+r*(r+1) := by
    by_cases lo : d ≤ r
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le lo
      have E : (2*(d+j)+1)*d + j*(j+1) = 1*(d*d)+(d+j)*(d+j+1) := by ring
      omega
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show r+1 ≤ d by omega)
      have E : (2*r+1)*(r+1+j) + j*(j+1) = 1*((r+1+j)*(r+1+j))+r*(r+1) := by ring
      omega
  rw [Nat.add_mul (Fintype.card A)]
  exact weighted h f (2*r+1) (2*r+1) (2*r+1) (r*(r+1)) (r*(r+1)) (by omega) rfl hp hp cost cost large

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

private theorem splitColor {x y z : Fin l × Edge q k} (xy : x ≠ y) (xz : x ≠ z)
    (yz : y ≠ z) (e : tint x = tint y) : Apart row x y z ∨ Apart col x y z := by
  have r : row x ≠ row y := fun h => xy (recover h e)
  have d : col x ≠ col y := fun h => xy (upper h e)
  by_cases p : row x = row z
  · exact .inr ⟨d, fun h => xz (cross rfl p h), fun h => xz (cross e p h)⟩
  by_cases t : row y = row z
  · exact .inr ⟨d, fun h => yz (cross e.symm t h), fun h => yz (cross rfl t h)⟩
  exact .inl ⟨r,p,t⟩

theorem layers_separate (l q k : ℕ) :
    Separates (univ : Finset (Fin l × Edge q k)) row col tint := by
  intro x _ y _ z _ xy xz yz
  by_cases i : tint x = tint y
  · exact (splitColor xy xz yz i).imp_right Or.inl
  by_cases j : tint x = tint z
  · have swap {D : Type} {g : Fin l × Edge q k → D} (h : Apart g x z y) :
        Apart g x y z := ⟨h.2.1,h.1,h.2.2.symm⟩
    exact (splitColor xz xy yz.symm j).elim (fun h => .inl (swap h))
      (fun h => .inr (.inl (swap h)))
  by_cases d : tint y = tint z
  · have rot {D : Type} {g : Fin l × Edge q k → D} (h : Apart g y z x) :
        Apart g x y z := ⟨h.2.1.symm,h.2.2.symm,h.1⟩
    exact (splitColor yz xy.symm xz.symm d |>.elim
      (fun h => Or.inl (rot h))
      (fun h => Or.inr (Or.inl (rot h))))
  exact .inr (.inr ⟨i,j,d⟩)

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
end Trifference.ThreeBlock
