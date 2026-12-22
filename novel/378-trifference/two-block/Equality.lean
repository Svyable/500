import Ternary
import Recolor

open Finset
open scoped Classical
namespace Trifference.ThreeBlock.Equality
noncomputable section

variable {W A B : Type*} {s : Finset W} {a : W → A} {b : W → B} {c : W → Fin 3}
variable [Fintype A] [Fintype B]

/-- Number of symbols receiving exactly k units. -/
def level (s : Finset W) (a : W → A) (b : W → B) (k : ℕ) :=
  (univ.filter (fun r => load s a b r = k)).card

def isolated (s : Finset W) (a : W → A) (b : W → B) :=
  (leaves s a ∩ leaves s b).card

def vacant (s : Finset W) (a : W → A) (b : W → B) :=
  level s a b 0 + level s b a 0

def ends (s : Finset W) (a : W → A) (b : W → B) :=
  level s a b 1 + level s b a 1

omit [Fintype B] in
private theorem side (h : Separates s a b c) (f : Faithful s a b c) (hs : 3 < s.card) :
    2 * (leaves s a).card + (core s a b).card +
    2 * level s a b 0 + level s a b 1 = 2 * Fintype.card A := by
  have localEq (r : A) : load s a b r + 2 * (if load s a b r = 0 then 1 else 0) +
      (if load s a b r = 1 then 1 else 0) = 2 := by
    have := layer_load h f hs r
    split_ifs <;> omega
  have eq := sum_const_nat (s := univ) (fun r _ => localEq r)
  have count (T : Finset W) : (∑ r : A, (T.filter fun x => a x = r).card) = T.card := by
    simpa using (sum_card_fiberwise_eq_card_filter T (univ : Finset A) a)
  unfold level
  rw [card_filter,card_filter]
  simp only [sum_add_distrib,← mul_sum,card_univ] at eq
  have v : (∑ r : A, load s a b r) = 2*(leaves s a).card + (core s a b).card := by
    unfold load
    rw [sum_add_distrib,← mul_sum,count,count]
  rw [v,Nat.mul_comm (Fintype.card A)] at eq
  exact eq

/-- Exact loss at every size above three, including repeated projected cells. -/
theorem defect (h : Separates s a b c) (f : Faithful s a b c) (hs : 3 < s.card) :
    2*s.card + 2*isolated s a b + 2*vacant s a b + ends s a b =
      2*(Fintype.card A + Fintype.card B) := by
  have r := side h f hs
  have h' : Separates s b a c := by
    intro x hx y hy z hz i j k
    rcases h x hx y hy z hz i j k with t|t|t
    · exact .inr (.inl t)
    · exact .inl t
    · exact .inr (.inr t)
  have l := side h' (fun i hi j hj u v w => f i hi j hj v u w) hs
  rw [show core s b a = core s a b by simp [core,and_comm]] at l
  have part : (leaves s a ∪ leaves s b) ∪ core s a b = s := by
    ext x
    simp only [leaves,core,mem_union,mem_filter]
    grind
  have dis : Disjoint (leaves s a ∪ leaves s b) (core s a b) := by
    apply disjoint_left.mpr
    intro x u v
    simp only [leaves,core,mem_union,mem_filter] at u v
    grind
  have p := card_union_of_disjoint dis
  rw [part] at p
  have u := card_union_add_card_inter (leaves s a) (leaves s b)
  unfold isolated vacant ends
  omega

/-- Local possibilities for an extremizer. The unique dimension pair with optimum three is (2,2). -/
def Profile (s : Finset W) (a : W → A) (b : W → B) :=
  if 3 < s.card then
    if Fintype.card A = Fintype.card B ∧ 3 ∣ Fintype.card A then
      isolated s a b = 0 ∧ vacant s a b = 0 ∧ ends s a b = 0
    else
      (isolated s a b = 1 ∧ vacant s a b = 0 ∧ ends s a b = 0) ∨
      (isolated s a b = 0 ∧ vacant s a b = 1 ∧ ends s a b = 0) ∨
      (isolated s a b = 0 ∧ vacant s a b = 0 ∧ ends s a b = 2)
  else Fintype.card A = 2 ∧ Fintype.card B = 2 ∧ s.card = 3

theorem equality_iff (ha : 2 ≤ Fintype.card A) (hb : 2 ≤ Fintype.card B)
    (h : Separates s a b c) (f : Faithful s a b c) :
    IsGreatest (spectrum (min (Fintype.card A) (Fintype.card B))
      (max (Fintype.card A) (Fintype.card B))) s.card ↔ Profile s a b := by
  have best := exact_maximum (min (Fintype.card A) (Fintype.card B))
    (max (Fintype.card A) (Fintype.card B)) (by omega) (by omega)
  rw [show (IsGreatest (spectrum (min (Fintype.card A) (Fintype.card B))
      (max (Fintype.card A) (Fintype.card B))) s.card) ↔ s.card =
        (if Fintype.card A = Fintype.card B ∧ 3 ∣ Fintype.card A then
          Fintype.card A + Fintype.card B else Fintype.card A + Fintype.card B - 1) from by
    have e : (if min (Fintype.card A) (Fintype.card B) = max (Fintype.card A) (Fintype.card B) ∧
        3 ∣ min (Fintype.card A) (Fintype.card B) then
          min (Fintype.card A) (Fintype.card B) + max (Fintype.card A) (Fintype.card B)
        else min (Fintype.card A) (Fintype.card B) + max (Fintype.card A) (Fintype.card B) - 1) =
        (if Fintype.card A = Fintype.card B ∧ 3 ∣ Fintype.card A then
          Fintype.card A + Fintype.card B else Fintype.card A + Fintype.card B - 1) := by
      split_ifs <;> omega
    rw [e] at best
    exact ⟨fun t => t.unique best, fun t => t.symm ▸ best⟩]
  unfold Profile
  by_cases hs : 3 < s.card
  · have := defect h f hs
    rw [ite_eq_left hs]
    split <;> omega
  · rw [ite_eq_right hs]
    split <;> omega


private theorem drop_card {X : Type*} [Fintype X] (r : X) :
    Fintype.card {x // x ≠ r} = Fintype.card X - 1 := by
  rw [Fintype.card_subtype_compl (fun x => x = r)]
  simp

/-- Relabelling on any subset that avoids a symbol. -/
private theorem drop {X : Type*} [Fintype X] (hX : 3 ≤ Fintype.card X)
    (d : W → X) (r : X) (avoid : ∀ x ∈ s, d x ≠ r) :
    ∃ d' : W → {x // x ≠ r}, ∀ x ∈ s, (d' x).val = d x := by
  have pos : 0 < Fintype.card {x // x ≠ r} := by rw [drop_card]; omega
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp pos
  refine ⟨fun x => if h : d x ≠ r then ⟨d x,h⟩ else u,?_⟩
  intro x hx
  simp [avoid x hx]

omit [Fintype A] [Fintype B] in
private theorem transport {X Y : Type*} (h : Separates s a b c) (f : Faithful s a b c)
    {t : Finset W} (sub : t ⊆ s) {a' : W → X} {b' : W → Y}
    (u : X → A) (v : Y → B) (ea : ∀ x ∈ t, u (a' x) = a x)
    (eb : ∀ x ∈ t, v (b' x) = b x) :
    Separates t a' b' c ∧ Faithful t a' b' c := by
  constructor
  · intro x hx y hy z hz i j k
    have p := h x (sub hx) y (sub hy) z (sub hz) i j k
    have x₁ := ea x hx
    have y₁ := ea y hy
    have z₁ := ea z hz
    have x₂ := eb x hx
    have y₂ := eb y hy
    have z₂ := eb z hz
    unfold Apart at *
    grind
  · intro x hx y hy i j k
    exact f x (sub hx) y (sub hy) ((ea x hx).symm.trans ((congrArg u i).trans (ea y hy)))
      ((eb x hx).symm.trans ((congrArg v j).trans (eb y hy))) k

private theorem tight_dims (ha : 2 ≤ Fintype.card A) (hb : 2 ≤ Fintype.card B)
    (h : Separates s a b c) (f : Faithful s a b c)
    (big : Fintype.card A + Fintype.card B ≤ s.card) :
    Fintype.card A = Fintype.card B ∧ 3 ∣ Fintype.card A := by
  have eq : Fintype.card A = Fintype.card B := by
    rcases lt_trichotomy (Fintype.card A) (Fintype.card B) with t|t|t
    · have := unequal_cap h f ha t
      omega
    · exact t
    have rev : Separates s b a c := by
      intro x hx y hy z hz i j k
      rcases h x hx y hy z hz i j k with u|u|u
      · exact .inr (.inl u)
      · exact .inl u
      · exact .inr (.inr u)
    have := unequal_cap rev (fun i hi j hj u v w => f i hi j hj v u w) hb t
    omega
  have := ternary_cap h f (by omega)
  exact ⟨eq,balanced_divides h f ha eq (by omega)⟩

/-- A missing row in a near-extremizer forces the dimensions 3k+1 by 3k. -/
theorem unused_row (ha : 3 ≤ Fintype.card A) (hb : 2 ≤ Fintype.card B)
    (h : Separates s a b c) (f : Faithful s a b c)
    (big : Fintype.card A + Fintype.card B ≤ s.card + 1)
    (r : A) (miss : ∀ x ∈ s, a x ≠ r) :
    Fintype.card A = Fintype.card B + 1 ∧ 3 ∣ Fintype.card B := by
  obtain ⟨a',ea⟩ := drop ha a r miss
  obtain ⟨hh,ff⟩ := transport h f (Subset.refl s) (b' := b) Subtype.val id ea (fun _ _ => rfl)
  have size := drop_card r
  have := tight_dims (by omega) hb hh ff (by omega)
  omega

/-- A word private on both sides can occur near the cap only on a
square of side 1 modulo 3. -/
theorem isolated_word (ha : 3 ≤ Fintype.card A) (hb : 3 ≤ Fintype.card B)
    (h : Separates s a b c) (f : Faithful s a b c)
    (big : Fintype.card A + Fintype.card B ≤ s.card + 1)
    {x : W} (hx : x ∈ leaves s a ∩ leaves s b) :
    Fintype.card A = Fintype.card B ∧ 3 ∣ (Fintype.card A - 1) := by
  obtain ⟨u,v⟩ := mem_inter.mp hx
  obtain ⟨xs,i⟩ := mem_filter.mp u
  have j := (mem_filter.mp v).2
  have ra (y) (hy : y ∈ s.erase x) : a y ≠ a x :=
    fun e => i ⟨y,(mem_erase.mp hy).2,Ne.symm (mem_erase.mp hy).1,e.symm⟩
  have rb (y) (hy : y ∈ s.erase x) : b y ≠ b x :=
    fun e => j ⟨y,(mem_erase.mp hy).2,Ne.symm (mem_erase.mp hy).1,e.symm⟩
  obtain ⟨a',ea⟩ := drop ha a (a x) ra
  obtain ⟨b',eb⟩ := drop hb b (b x) rb
  obtain ⟨hh,ff⟩ := transport h f (erase_subset x s) Subtype.val Subtype.val ea eb
  have sa := drop_card (a x)
  have sb := drop_card (b x)
  have sc := card_erase_of_mem xs
  have := tight_dims (by omega) (by omega) hh ff (by omega)
  omega

#print axioms unused_row
#print axioms isolated_word

variable [Fintype W]

/-- Decide from the two coordinates alone whether an optimal ternary
completion exists. Indices are labelled and all symbols count, even unused ones. -/
theorem classify (ha : 2 ≤ Fintype.card A) (hb : 2 ≤ Fintype.card B)
    (a : W → A) (b : W → B) :
    (∃ c : W → Fin 3, Separates univ a b c ∧ Faithful univ a b c ∧
      IsGreatest (spectrum (min (Fintype.card A) (Fintype.card B))
        (max (Fintype.card A) (Fintype.card B))) (Fintype.card W)) ↔
    Recolor.Clean a b ∧ Profile univ a b := by
  constructor
  · rintro ⟨c,h,f,t⟩
    exact ⟨(Recolor.feasible a b).mp ⟨c,h⟩,(equality_iff ha hb h f).mp (by rwa [card_univ])⟩
  · rintro ⟨ok,p⟩
    obtain ⟨c,h⟩ := (Recolor.feasible a b).mpr ok
    have big : 2 < (univ : Finset W).card := by
      unfold Profile at p
      split at p <;> omega
    have f : Faithful univ a b c := by
      intro i hi j hj e d l
      by_contra ne
      have ex : ∃ x : W, i ≠ x ∧ j ≠ x := by
        by_contra! bad
        have sub : univ ⊆ ({i,j} : Finset W) := by
          intro x _
          simp only [mem_insert,mem_singleton]
          by_cases xi : x = i
          · exact .inl xi
          exact .inr (bad x (Ne.symm xi)).symm
        exact (not_le.mpr big) ((card_le_card sub).trans card_le_two)
      obtain ⟨x,u,v⟩ := ex
      have sep := h i hi j hj x (mem_univ _) ne u v
      unfold Apart at sep
      grind
    exact ⟨c,h,f,by simpa using (equality_iff ha hb h f).mpr p⟩

#print axioms defect
#print axioms equality_iff
#print axioms classify
end
end Trifference.ThreeBlock.Equality
