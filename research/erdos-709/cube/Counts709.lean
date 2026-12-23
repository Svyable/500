module
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import TwoFifths709
@[expose] public section
namespace Erdos709
open Finset
variable {α β γ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
def rel (A : Finset α) (B : Finset β) (f : α → γ) (g : β → γ) :=
  ((A ×ˢ B).filter fun p => f p.1 = g p.2).card
def norm2 (A : Finset α) (f : α → γ) := rel A A f f

theorem cross_sq (A : Finset α) (B : Finset β) (f : α → γ) (g : β → γ) :
    (rel A B f g)^2 ≤ norm2 A f * norm2 B g := by
  let Z := A.image f ∪ B.image g
  have aux {X Y : Type} [DecidableEq X] [DecidableEq Y]
      (S : Finset X) (T : Finset Y) (u : X → γ) (v : Y → γ) (h : ∀ x ∈ S, u x ∈ Z) :
      rel S T u v = ∑ z ∈ Z, (S.filter fun x => u x = z).card *
        (T.filter fun y => v y = z).card := by
    unfold rel
    rw [card_eq_sum_card_fiberwise (t := Z) (f := fun p => u p.1) ?_]
    · apply sum_congr rfl
      intro z _
      rw [← card_product]
      congr 1
      ext ⟨x,y⟩
      simp only [mem_filter,mem_product]
      grind
    · intro p hp
      exact h _ (mem_product.mp (mem_filter.mp hp).1).1
  have a : ∀ x ∈ A, f x ∈ Z := fun x h => mem_union_left _ (mem_image_of_mem f h)
  have b : ∀ x ∈ B, g x ∈ Z := fun x h => mem_union_right _ (mem_image_of_mem g h)
  unfold norm2
  rw [aux A B f g a,aux A A f f a,aux B B g g b]
  simp_rw [← sq]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

abbrev Pt := ℕ × ℤ
def cloud (D : Finset ℕ) (L : ℕ) : Finset Pt := D ×ˢ Icc (-(L:ℤ)) (L:ℤ)
def val (p : Pt) := (p.1:ℤ)*p.2
def live (D : Finset ℕ) (L : ℕ) := (cloud D L).filter fun p => p.2 ≠ 0
def gap (p : Pt × Pt) := val p.1 - val p.2
variable {D : Finset ℕ} {L : ℕ}
theorem live_norm (D : Finset ℕ) (L : ℕ) :
    norm2 (live D L) val ≤ 4*collisions D L := by
  let code (p : Pt) := (p.1,p.2.natAbs)
  let sign (p : Pt) := decide (p.2 < 0)
  have good (p : Pt) (h : p ∈ live D L) : code p ∈ D ×ˢ Icc 1 L := by
    simp only [live,cloud,mem_filter,mem_product,mem_Icc] at h
    unfold code; exact mem_product.mpr ⟨h.1.1,mem_Icc.mpr ⟨by omega,by omega⟩⟩
  have inj (p q : Pt) (a : sign p = sign q) (b : code p = code q) : p = q := by
    simp only [sign,decide_eq_decide] at a
    simp only [code,Prod.mk.injEq] at b
    exact Prod.ext b.1 (by omega)
  refine (card_le_card_of_injOn (t := (univ : Finset Bool) ×ˢ univ ×ˢ equalProducts D L)
    (s := (live D L ×ˢ live D L).filter fun p => val p.1 = val p.2)
    (fun p => (sign p.1,sign p.2,code p.1,code p.2)) ?_ ?_).trans ?_
  · intro p hp
    obtain ⟨h,e⟩ := mem_filter.mp hp
    obtain ⟨a,b⟩ := mem_product.mp h
    refine mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨mem_univ _,
      mem_filter.mpr ⟨mem_product.mpr ⟨good _ a,good _ b⟩,?_⟩⟩⟩
    simpa [val,stepSize,code,Int.natAbs_mul] using congrArg Int.natAbs e
  · intro p _ q _ e
    simp only [Prod.mk.injEq] at e
    exact Prod.ext (inj _ _ e.1 e.2.2.1) (inj _ _ e.2.1 e.2.2.2)
  · simp only [card_product,card_univ,Fintype.card_bool,collisions]
    exact le_of_eq (by ring)

def slice (S : Finset Pt) (z : ℤ) := (S ×ˢ S).filter fun p => gap p = z

theorem slice_bound (D : Finset ℕ) (L : ℕ) (z : ℤ) :
    (slice (cloud D L) z).card ≤ 4*collisions D L + 2*D.card*(2*L+1) +
      (if z = 0 then D.card^2 else 0) := by
  let S := cloud D L
  let T := slice S z
  let P (p : Pt × Pt) := p.1.2 ≠ 0 ∧ p.2.2 ≠ 0
  let Q (p : Pt × Pt) := p.1.2 = 0 ∧ p.2.2 = 0
  have first : (T.filter P).card ≤ 4*collisions D L := by
    let V := live D L
    have c := cross_sq V V val (fun p => z+val p)
    have eq : norm2 V (fun p => z+val p) = norm2 V val := by simp [norm2,rel]
    rw [eq,← sq] at c
    refine (card_le_card ?_).trans (((Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp c).trans (live_norm _ _))
    intro p hp
    simp only [T,slice,P,mem_filter,mem_product] at hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨hp.1.1.1,hp.2.1⟩,
      mem_filter.mpr ⟨hp.1.1.2,hp.2.2⟩⟩,sub_eq_iff_eq_add.mp (show val p.1 - val p.2 = z from hp.1.2)⟩
  let B := T.filter fun p => ¬ P p
  have both : (B.filter Q).card ≤ if z = 0 then D.card^2 else 0 := by
    split
    · rw [sq,← card_product]
      apply card_le_card_of_injOn (fun p => (p.1.1,p.2.1))
      · intro p hp
        simp only [mem_coe,B,T,slice,S,cloud,mem_product,mem_filter] at hp
        exact mem_product.mpr ⟨hp.1.1.1.1.1,hp.1.1.1.2.1⟩
      · intro p hp q hq e
        have a := (mem_filter.mp hp).2
        have b := (mem_filter.mp hq).2
        simp only [Q] at a b
        simp only [Prod.mk.injEq] at e
        exact Prod.ext (Prod.ext e.1 (a.1.trans b.1.symm))
          (Prod.ext e.2 (a.2.trans b.2.symm))
    · apply le_of_eq
      apply card_eq_zero.mpr
      ext p
      simp only [B,T,slice,Q,mem_filter,notMem_empty,iff_false]
      rintro ⟨⟨⟨_,e⟩,_⟩,a,b⟩
      simp [gap,val,a,b] at e
      grind
  have one : (B.filter fun p => ¬ Q p).card ≤ 2*D.card*(2*L+1) := by
    let code (p : Pt × Pt) := if p.1.2 = 0 then (true,p.1.1,p.2.2) else (false,p.2.1,p.1.2)
    refine (card_le_card_of_injOn (t := (univ : Finset Bool) ×ˢ D ×ˢ Icc (-(L:ℤ)) L)
      code ?_ ?_).trans ?_
    · intro p hp
      simp only [mem_coe,B,T,slice,S,cloud,mem_filter,mem_product] at hp
      unfold code
      split <;> simp only [mem_coe,mem_product,mem_univ,true_and] <;> tauto
    · rintro ⟨⟨a,i⟩,b,j⟩ hp ⟨⟨c,u⟩,d,v⟩ hq e
      simp only [mem_coe,B,T,slice,P,Q,mem_filter] at hp hq
      simp only [code] at e
      simp only [gap,val] at hp hq
      split at e <;> split at e <;> simp at e
      · obtain ⟨rfl,rfl⟩ := e
        have nv : j ≠ 0 := by tauto
        have eq : (b:ℤ)*j = d*j := by have hi : i = 0 := (by assumption); have hu : u = 0 := (by assumption); rw [hi,mul_zero] at hp; rw [hu,mul_zero] at hq; omega
        have : b = d := by exact_mod_cast mul_right_cancel₀ nv eq
        grind
      · obtain ⟨rfl,rfl⟩ := e
        have hz : j = 0 ∧ v = 0 := by tauto
        have ni : i ≠ 0 := by assumption
        have eq : (a:ℤ)*i = c*i := by rw [hz.1,mul_zero,sub_zero] at hp; rw [hz.2,mul_zero,sub_zero] at hq; omega
        have : a = c := by exact_mod_cast mul_right_cancel₀ ni eq
        grind
    · rw [card_product,card_product,card_univ,Fintype.card_bool,Int.card_Icc,
        show ((L:ℤ)+1 - -L).toNat = 2*L+1 by omega,mul_assoc]
  have u := card_filter_add_card_filter_not (s := T) P
  have v := card_filter_add_card_filter_not (s := B) Q
  change T.card ≤ _
  change _ + B.card = _ at u
  omega

theorem cloud_fourth {k C : ℕ} (hk : 0 < k) (hc : 0 < C) (size : D.card ≤ k^3)
    (cost : collisions D (12*k) ≤ C*D.card*k) :
    let S := cloud D (12*k)
    norm2 (S ×ˢ S) gap ≤ 40000*C*D.card^3*k^3 := by
  intro S
  let A := S ×ˢ S
  let n := D.card
  let B := 54*C*n*k
  have b (z : ℤ) : (slice S z).card ≤ B + (if z = 0 then n^2 else 0) := by
    refine (slice_bound _ _ _).trans (Nat.add_le_add_right ?_ _)
    have l : 2*(12*k)+1 ≤ 25*k := by omega
    have v : 2*n*(2*(12*k)+1) ≤ 2*n*(25*k)*C :=
      (Nat.mul_le_mul_left _ l).trans (Nat.le_mul_of_pos_right _ hc)
    exact (Nat.add_le_add (Nat.mul_le_mul_left _ cost) v).trans (by unfold B n; exact le_of_eq (by ring))
  have card : A.card ≤ (n*(25*k))^2 := by
    simp only [A,S,cloud,card_product,Int.card_Icc,← sq]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _
  have a : norm2 A gap ≤ A.card*B + (slice S 0).card*n^2 := by
    calc
      _ = ∑ p ∈ A, (slice S (gap p)).card := by
        simp only [norm2,rel,card_filter,sum_product,slice,A]
        apply sum_congr rfl; intro p _; apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _; apply sum_congr rfl; intro z _; split <;> split <;> grind
      _ ≤ ∑ p ∈ A, (B + if gap p = 0 then n^2 else 0) := sum_le_sum fun p _ => b _
      _ = _ := by rw [sum_add_distrib,← sum_filter]; simp [slice,A]
  have zero : (slice S 0).card ≤ B+n^2 := by simpa using b 0
  have l : n^3*k ≤ n^3*k^3 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)
  have q : n^4 ≤ C*n^3*k^3 := by
    rw [pow_succ]
    exact Nat.mul_le_mul (Nat.le_mul_of_pos_left _ hc) size
  calc
    _ ≤ _ := a
    _ ≤ (n*(25*k))^2*B + (B+n^2)*n^2 := Nat.add_le_add
      (Nat.mul_le_mul_right _ card) (Nat.mul_le_mul_right _ zero)
    _ = 33750*C*n^3*k^3 + 54*C*(n^3*k) + n^4 := by unfold B; ring
    _ ≤ 33750*C*n^3*k^3 + 54*C*(n^3*k^3) + C*n^3*k^3 :=
      Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ l) _) q
    _ ≤ _ := by unfold n; nlinarith [Nat.zero_le (C*D.card^3*k^3)]
end Erdos709
