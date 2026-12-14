module
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.SDiff
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
Finite alteration with an arbitrary ordered pair test depending on the outcome.
The estimate of the first moments and the asymptotic analysis are external.
-/
namespace Trifference
open Finset
abbrev Label := Fin 3 × Fin 3
abbrev Word (m : ℕ) := Fin m → Label
abbrev Codeword (m : ℕ) := Fin m × Fin 4 → Fin 3

def sep {α : Type} (a b c : α) : Prop := a ≠ b ∧ a ≠ c ∧ b ≠ c

instance {α : Type} [DecidableEq α] (a b c : α) : Decidable (sep a b c) := by
  unfold sep
  infer_instance

def inner (a : Label) (i : Fin 4) : Fin 3 :=
  match i.val with
  | 0 => a.1
  | 1 => a.2
  | 2 => a.1 + a.2
  | _ => a.1 + 2 * a.2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem inner_sep :
    ∀ a b c : Label, sep a b c → ∃ i, sep (inner a i) (inner b i) (inner c i) := by
  decide

variable {m : ℕ}
def encode (x : Word m) : Codeword m := fun ij => inner (x ij.1) ij.2

theorem encode_inj : Function.Injective (encode (m := m)) := by
  intro a b h
  funext i
  exact Prod.ext (congrFun h (i,0)) (congrFun h (i,1))

def trifferent (C : Finset (Codeword m)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, sep x y z → ∃ i, sep (x i) (y i) (z i)

abbrev Test (m : ℕ) := Word m → Word m → Bool

def pairs (S : Finset (Word m)) (p : Test m) :=
  (S ×ˢ S).filter fun e => e.1 ≠ e.2 ∧ p e.1 e.2 = true

def triples (S : Finset (Word m)) (p : Test m) :=
  (S ×ˢ (S ×ˢ S)).filter fun e =>
    sep e.1 e.2.1 e.2.2 ∧ p e.1 e.2.1 = false ∧ p e.1 e.2.2 = false ∧
    p e.2.1 e.2.2 = false ∧ ∀ i, ¬sep (e.1 i) (e.2.1 i) (e.2.2 i)

theorem delete (S : Finset (Word m)) (p : Test m) :
    ∃ C : Finset (Codeword m), trifferent C ∧
      S.card ≤ C.card + (pairs S p).card + (triples S p).card := by
  let P := (pairs S p).image Prod.fst
  let T := (triples S p).image Prod.fst
  let R := S \ (P ∪ T)
  have good : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → p x y = false := by
    intro x hx y hy hxy
    cases h : p x y with
    | false => rfl
    | true =>
      have hmem : (x,y) ∈ pairs S p :=
        mem_filter.mpr ⟨mem_product.mpr ⟨(mem_sdiff.mp hx).1,(mem_sdiff.mp hy).1⟩,hxy,h⟩
      exact False.elim ((mem_sdiff.mp hx).2 (mem_union.mpr
        (.inl (mem_image.mpr ⟨(x,y),hmem,rfl⟩))))
  refine ⟨R.image encode, ?_, ?_⟩
  · intro x hx y hy z hz hxyz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hz
    have hs : sep a b c := ⟨fun h => hxyz.1 (congrArg encode h),
      fun h => hxyz.2.1 (congrArg encode h), fun h => hxyz.2.2 (congrArg encode h)⟩
    by_contra hno
    have bad : ∀ i, ¬sep (a i) (b i) (c i) := by
      intro i h
      obtain ⟨j,hj⟩ := inner_sep _ _ _ h
      exact hno ⟨(i,j),hj⟩
    have ht : (a,b,c) ∈ triples S p := mem_filter.mpr
      ⟨mem_product.mpr ⟨(mem_sdiff.mp ha).1, mem_product.mpr
        ⟨(mem_sdiff.mp hb).1,(mem_sdiff.mp hc).1⟩⟩,
        hs,good a ha b hb hs.1,good a ha c hc hs.2.1,good b hb c hc hs.2.2,bad⟩
    exact (mem_sdiff.mp ha).2 (mem_union.mpr (.inr (mem_image.mpr ⟨(a,b,c),ht,rfl⟩)))
  · rw [card_image_of_injective R encode_inj]
    have hP : P.card ≤ (pairs S p).card := card_image_le
    have hT : T.card ≤ (triples S p).card := card_image_le
    have hR : S.card - (P ∪ T).card ≤ R.card := le_card_sdiff _ _
    have hU := card_union_le P T
    omega

theorem from_average {Ω : Type} (F : Finset Ω) (mass : Ω → ℕ)
    (S : Ω → Finset (Word m)) (p : Ω → Test m) (K : ℕ)
    (h : (∑ i ∈ F, mass i * (K + (pairs (S i) (p i)).card + (triples (S i) (p i)).card)) <
         ∑ i ∈ F, mass i * (S i).card) :
    ∃ C : Finset (Codeword m), trifferent C ∧ K < C.card := by
  by_contra hno
  apply (not_le.mpr h)
  refine sum_le_sum fun i _ => Nat.mul_le_mul_left (mass i) ?_
  obtain ⟨C,hC,hcard⟩ := delete (S i) (p i)
  have hK : C.card ≤ K := Nat.le_of_not_gt fun hgt => hno ⟨C,hC,hgt⟩
  omega

theorem thinning_slack :
    9^5 * 43589145600 * 1000000000^20 > 9^14 * (1162585135 : ℕ)^20 := by decide

#print axioms inner_sep
#print axioms encode_inj
#print axioms delete
#print axioms from_average
#print axioms thinning_slack
end Trifference
