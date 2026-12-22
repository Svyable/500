import Ternary
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
open Finset
namespace Trifference.Ternary
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

/-- A labelled subset is specified by the set of occupied cells in each layer. -/
abbrev Layers (q : ℕ) := Fin q → Finset Cell

def internalOK (A : Finset Cell) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → x ≠ z → y ≠ z → R x y z

def allows (A : Finset Cell) (z : Cell) := ∀ x ∈ A, ∀ y ∈ A, x ≠ y → R x y z

def crossOK (A B : Finset Cell) := ∀ z ∈ B, allows A z

instance (A : Finset Cell) : Decidable (internalOK A) := by unfold internalOK; infer_instance
instance (A : Finset Cell) (z : Cell) : Decidable (allows A z) := by unfold allows; infer_instance
instance (A B : Finset Cell) : Decidable (crossOK A B) := by unfold crossOK; infer_instance

def allowed (t : Finset Cell × Finset Cell) : Finset Cell :=
  univ.filter fun z => allows t.1 z ∧ allows t.2 z

def templates (one : Bool) : Finset (Finset Cell × Finset Cell) :=
  let c := (univ : Finset Cell)
  if one then
    ((c.powersetCard 3).filter internalOK).image (fun A => (A,A))
  else
    ((c.powersetCard 2) ×ˢ (c.powersetCard 2)).filter fun t =>
      crossOK t.1 t.2 ∧ crossOK t.2 t.1

def bucket (one : Bool) (k : ℕ) :=
  (templates one).filter fun t => (allowed t).card = k

private theorem single_counts :
    (bucket true 0).card = 12 ∧ (bucket true 1).card = 36 ∧
    (templates true).card = 48 := by decide +kernel

private theorem pair_counts :
    (bucket false 1).card = 18 ∧ (bucket false 2).card = 36 ∧
    (templates false).card = 54 := by decide +kernel

variable {q : ℕ}

/-- The only triples needing a test have three words in one layer
or a pair in one layer and a third word elsewhere. -/
def Optimal (s : Layers q) :=
  (∑ i, (s i).card) = q+2 ∧ (∀ i, internalOK (s i)) ∧
    ∀ i j, i ≠ j → crossOK (s i) (s j)

private theorem occupied (hq : 5 ≤ q) {s : Layers q} (h : Optimal s) (i : Fin q) :
    0 < (s i).card := by
  let W := Σ j, ↥(s j)
  have size : Fintype.card W = q+2 := by
    simp only [W,Fintype.card_sigma,Fintype.card_coe,h.1]
  let e := (Fintype.equivFinOfCardEq size).symm
  let f (x : Fin (q+2)) := (e x).2.val
  let g (x : Fin (q+2)) := (e x).1
  have sep : Valid f g := by
    have diff (x y) (ne : x ≠ y) (eq : g x = g y) : f x ≠ f y := by
      intro u
      apply ne
      apply e.injective
      unfold f at u
      unfold g at eq
      generalize e x = w at eq u ⊢
      generalize e y = v at eq u ⊢
      rcases w with ⟨j,a⟩
      rcases v with ⟨k,b⟩
      change j = k at eq
      subst k
      exact congrArg (Sigma.mk j) (Subtype.ext u)
    have mem (x) : f x ∈ s (g x) := (e x).2.property
    intro x y z a eq
    have hy : f y ∈ s (g x) := eq.symm ▸ mem y
    by_cases ez : g x = g z
    · exact h.2.1 _ _ (mem x) _ hy _ (ez.symm ▸ mem z)
        (diff x y a.1 eq) (diff x z a.2.1 ez) (diff y z a.2.2 (eq.symm.trans ez))
    exact h.2.2 _ _ ez _ (mem z) _ (mem x) _ hy (diff x y a.1 eq)
  obtain ⟨_,_,_,bij,_⟩ := (classify hq f g).mp ((valid_iff (by omega) f g).mp sep)
  obtain ⟨x,hx⟩ := bij.2 i
  change g x.val = i at hx
  rw [← hx]
  exact card_pos.mpr ⟨_,(e x.val).2.property⟩

private theorem pick {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → ℕ)
    {n : ℕ} (h : ∑ i, f i = n+1) :
    ∃ j, ∃ g : ι → ℕ, (∑ i, g i) = n ∧ ∀ i, f i = g i + if i = j then 1 else 0 := by
  have ex : ∃ j, f j ≠ 0 := by
    by_contra! bad
    simp [bad] at h
  obtain ⟨j,hj⟩ := ex
  let g (i : ι) := if i = j then f i - 1 else f i
  have eq (i) : f i = g i + if i = j then 1 else 0 := by
    unfold g
    split
    · subst i; omega
    · omega
  refine ⟨j,g,?_,eq⟩
  have t := sum_congr (s₁ := (univ : Finset ι)) rfl (fun i _ => eq i)
  rw [sum_add_distrib,h] at t
  simpa using t.symm

private theorem sizes {s : Layers q} (h : Optimal s) (hq : 5 ≤ q) :
    ∃ i j : Fin q, i ≤ j ∧ ∀ k, (s k).card =
      1 + (if k = i then 1 else 0) + (if k = j then 1 else 0) := by
  let f (i : Fin q) := (s i).card - 1
  have eq (i) : (s i).card = 1 + f i := by have := occupied hq h i; unfold f; omega
  have t := sum_congr (s₁ := (univ : Finset (Fin q))) rfl (fun i _ => eq i)
  rw [sum_add_distrib,h.1] at t
  have hf : ∑ i, f i = 2 := by simpa using t.symm
  obtain ⟨i,g,hg,e⟩ := pick f (n := 1) hf
  obtain ⟨j,r,hr,d⟩ := pick g (n := 0) hg
  have zero (k) : r k = 0 := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hr k (mem_univ _)
  rcases le_total i j with l|l
  · exact ⟨i,j,l,fun k => by rw [eq,e,d,zero]; omega⟩
  · exact ⟨j,i,l,fun k => by rw [eq,e,d,zero]; omega⟩

private abbrev Slot (q : ℕ) := {p : Fin q × Fin q // p.1 ≤ p.2}
private abbrev Plan (p : Slot q) := ↥(templates (decide (p.val.1 = p.val.2)))
private def outside (p : Slot q) := (univ : Finset (Fin q)) \ {p.val.1,p.val.2}
private abbrev Fill (p : Slot q) (t : Plan p) := ↥(outside p) → ↥(allowed t.val)

private theorem tiny {A : Finset Cell} (h : A.card = 2) : internalOK A := by
  obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp h
  intro i hi j hj k hk
  simp only [mem_insert,mem_singleton] at hi hj hk
  grind

private theorem facts (p : Slot q) (t : Plan p) :
    internalOK t.val.1 ∧ internalOK t.val.2 ∧
    (if p.val.1 = p.val.2 then t.val.1.card = 3 ∧ t.val.1 = t.val.2
     else t.val.1.card = 2 ∧ t.val.2.card = 2 ∧
        crossOK t.val.1 t.val.2 ∧ crossOK t.val.2 t.val.1) := by
  have h := t.property
  by_cases e : p.val.1 = p.val.2
  · simp only [templates,e,decide_true,ite_true,mem_image,mem_filter,mem_powersetCard] at h
    obtain ⟨A,⟨⟨_,sz⟩,ok⟩,eq⟩ := h
    rw [← eq,ite_eq_left e]
    exact ⟨ok,ok,sz,rfl⟩
  · simp only [templates,e,decide_false,ite_false,Bool.false_eq_true,mem_filter,mem_product,
      mem_powersetCard] at h
    rw [ite_eq_right e]
    exact ⟨tiny h.1.1.2,tiny h.1.2.2,h.1.1.2,h.1.2.2,h.2⟩

private def build (p : Slot q) (t : Plan p) (f : Fill p t) (k : Fin q) : Finset Cell :=
  if h : k ∈ outside p then {(f ⟨k,h⟩).val}
  else if k = p.val.1 then t.val.1 else t.val.2

private theorem first (p : Slot q) (t : Plan p) (f : Fill p t) :
    build p t f p.val.1 = t.val.1 := by simp [build,outside]

private theorem second (p : Slot q) (t : Plan p) (f : Fill p t) :
    build p t f p.val.2 = t.val.2 := by
  by_cases e : p.val.1 = p.val.2
  · have h := (facts p t).2.2
    rw [ite_eq_left e] at h
    exact (congrArg (build p t f) e.symm).trans ((first p t f).trans h.2)
  simp [build,outside,Ne.symm e]

private theorem lengthAt (p : Slot q) (t : Plan p) (f : Fill p t) (k : Fin q) :
    (build p t f k).card = 1 + (if k = p.val.1 then 1 else 0) +
      (if k = p.val.2 then 1 else 0) := by
  have h := (facts p t).2.2
  by_cases i : k = p.val.1
  · subst k; rw [first]; split at h <;> rename_i e <;> simp [h.1,e]
  by_cases j : k = p.val.2
  · subst k
    rw [ite_eq_right (Ne.symm i)] at h
    simp [second,i,h.2.1]
  simp [build,outside,i,j]

private theorem sound (p : Slot q) (t : Plan p) (f : Fill p t) : Optimal (build p t f) := by
  obtain ⟨a,b,h⟩ := facts p t
  have cross (j : Fin q) (e : j ∈ outside p) :
      crossOK t.val.1 (build p t f j) ∧ crossOK t.val.2 (build p t f j) := by
    have u := (mem_filter.mp (f ⟨j,e⟩).property).2
    simp only [crossOK,build,dite_eq_left e,mem_singleton,forall_eq]
    exact u
  have off (i) (l : i ≠ p.val.1) (r : i ≠ p.val.2) :
      i ∈ outside p := by simp [outside,l,r]
  refine ⟨?_,?_,?_⟩
  · simp [lengthAt,sum_add_distrib]
  · intro i
    by_cases l : i = p.val.1
    · rw [l,first]; exact a
    by_cases r : i = p.val.2
    · rw [r,second]; exact b
    simp [build,off i l r,internalOK]
  · intro i j ne
    by_cases l : i = p.val.1
    · subst i
      rw [first]
      by_cases r : j = p.val.2
      · subst j; rw [ite_eq_right ne] at h; rw [second]; exact h.2.2.1
      exact (cross j (off j ne.symm r)).1
    by_cases r : i = p.val.2
    · subst i
      rw [second]
      by_cases u : j = p.val.1
      · subst j; rw [ite_eq_right (Ne.symm ne)] at h; rw [first]; exact h.2.2.2
      exact (cross j (off j u ne.symm)).2
    intro z _
    simp [allows,build,off i l r]

private abbrev Recipes (q : ℕ) := Σ p : Slot q, Σ t : Plan p, Fill p t

private def encode (u : Recipes q) : {s : Layers q // Optimal s} :=
  ⟨_,sound u.1 u.2.1 u.2.2⟩

private theorem inject : Function.Injective (encode (q := q)) := by
  rintro ⟨p,t,f⟩ ⟨r,u,g⟩ e
  have h : build p t f = build r u g := congrArg Subtype.val e
  have sizesEq (i) := congrArg Finset.card (congrFun h i)
  have both (i) : (i = p.val.1 ∨ i = p.val.2) ↔ (i = r.val.1 ∨ i = r.val.2) := by
    have hi := sizesEq i
    rw [lengthAt,lengthAt] at hi
    split_ifs at hi <;> omega
  have pr : p = r := by
    have a := (both p.val.1).mp (.inl rfl)
    have b := (both p.val.2).mp (.inr rfl)
    have c := (both r.val.1).mpr (.inl rfl)
    have d := (both r.val.2).mpr (.inr rfl)
    have hp := p.property
    have hr := r.property
    exact Subtype.ext (Prod.ext (by omega) (by omega))
  subst r
  have tu : t = u := by
    have a := congrFun h p.val.1
    have b := congrFun h p.val.2
    rw [first,first] at a
    rw [second,second] at b
    exact Subtype.ext (Prod.ext a b)
  subst u
  have fg : f = g := by
    funext i
    have a := congrFun h i.val
    simp only [build,dite_eq_left i.property,singleton_inj] at a
    exact Subtype.ext a
  subst g
  rfl

private theorem onto (hq : 5 ≤ q) : Function.Surjective (encode (q := q)) := by
  rintro ⟨s,h⟩
  obtain ⟨i,j,le,sz⟩ := sizes h hq
  let p : Slot q := ⟨(i,j),le⟩
  have ht : (s i,s j) ∈ templates (decide (i = j)) := by
    by_cases e : i = j
    · subst j
      simp only [templates,decide_true,ite_true,mem_image]
      exact ⟨s i,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by simp [sz]⟩,h.2.1 i⟩,rfl⟩
    · simp only [templates,e,decide_false,Bool.false_eq_true,ite_false,mem_filter,mem_product,
        mem_powersetCard]
      exact ⟨⟨⟨subset_univ _,by simp [sz,e]⟩,⟨subset_univ _,by simp [sz,Ne.symm e]⟩⟩,
        h.2.2 _ _ e,h.2.2 _ _ (Ne.symm e)⟩
  let t : Plan p := ⟨(s i,s j),ht⟩
  have ex (k : ↥(outside p)) : ∃ z : ↥(allowed t.val), s k.val = {z.val} := by
    have d : k.val ≠ i ∧ k.val ≠ j := by
      have a := k.property
      simpa [outside,p] using a
    obtain ⟨z,hz⟩ := card_eq_one.mp (show (s k.val).card = 1 by simp [sz,d.1,d.2])
    have m : z ∈ s k.val := by simp [hz]
    exact ⟨⟨z,mem_filter.mpr ⟨mem_univ _,h.2.2 _ _ d.1.symm z m,h.2.2 _ _ d.2.symm z m⟩⟩,hz⟩
  choose f hf using ex
  refine ⟨⟨p,t,f⟩,Subtype.ext ?_⟩
  change build p t f = s
  funext k
  by_cases l : k = i
  · subst k; exact first p t f
  by_cases r : k = j
  · subst k; exact second p t f
  have m : k ∈ outside p := by simp [outside,p,l,r]
  simpa only [build,dite_eq_left m] using (hf ⟨k,m⟩).symm

private theorem weighted (one : Bool) (l r n : ℕ) (ne : l ≠ r)
    (h : (bucket one l).card + (bucket one r).card = (templates one).card) :
    (∑ t ∈ templates one, (allowed t).card ^ n) =
      (bucket one l).card * l^n + (bucket one r).card * r^n := by
  have dis : Disjoint (bucket one l) (bucket one r) := by
    apply disjoint_left.mpr
    intro t u v
    exact ne ((mem_filter.mp u).2.symm.trans (mem_filter.mp v).2)
  have all : bucket one l ∪ bucket one r = templates one := by
    apply eq_of_subset_of_card_le (union_subset (filter_subset _ _) (filter_subset _ _))
    exact (card_union_of_disjoint dis).trans h |>.symm.le
  rw [← all,sum_union dis]
  exact congrArg₂ (· + ·)
    (sum_const_nat (fun t ht => by rw [(mem_filter.mp ht).2]))
    (sum_const_nat (fun t ht => by rw [(mem_filter.mp ht).2]))

private theorem contribution (p : Slot q) (hq : 5 ≤ q) :
    Fintype.card (Σ t : Plan p, Fill p t) =
      if p.val.1 = p.val.2 then 36 else 2*(9 + 18*2^(q-2)) := by
  simp only [Fintype.card_sigma,Fill,Fintype.card_fun,Fintype.card_coe,Plan]
  have k : (outside p).card = q - (if p.val.1 = p.val.2 then 1 else 2) := by
    unfold outside
    rw [card_sdiff_of_subset (subset_univ _),card_fin]
    split <;> rename_i e <;> simp [e]
  rw [k, sum_coe_sort (templates _) (fun t => (allowed t).card ^ (q - (if p.val.1 = p.val.2 then 1 else 2)))]
  by_cases e : p.val.1 = p.val.2
  · simp only [e,decide_true,ite_true]
    obtain ⟨x,y,z⟩ := single_counts
    rw [weighted true 0 1 _ (by decide) (by omega),x,y,zero_pow (by omega : q-1 ≠ 0)]
    simp
  · simp only [e,decide_false,ite_false]
    obtain ⟨x,y,z⟩ := pair_counts
    rw [weighted false 1 2 _ (by decide) (by omega),x,y,one_pow]
    omega

private theorem slot_sum (v : ℕ) :
    (∑ p : Slot q, if p.val.1 = p.val.2 then 36 else 2*v) = 36*q + q*(q-1)*v := by
  let w (i j : Fin q) := if i ≤ j then (if i = j then 36 else 2*v) else 0
  have reduce : (∑ p : Slot q, if p.val.1 = p.val.2 then 36 else 2*v) =
      ∑ i, ∑ j, w i j := by
    let s := (univ : Finset (Fin q × Fin q)).filter (fun p => p.1 ≤ p.2)
    have t := sum_subtype (F := inferInstanceAs (Fintype (Slot q))) (p := fun p : Fin q × Fin q => p.1 ≤ p.2) s
      (by intro x; simp [s]) (fun p => if p.1 = p.2 then 36 else 2*v)
    unfold s at t
    rw [sum_filter,Fintype.sum_prod_type] at t
    exact t.symm
  rw [reduce]
  have both (i j) : w i j + w j i = if j = i then 72 else 2*v := by
    unfold w
    split_ifs <;> omega
  have row (i) : (∑ j, (w i j + w j i)) = 72 + (q-1)*(2*v) := by
    simp only [both]
    rw [← sum_erase_add _ _ (mem_univ i)]
    rw [sum_const_nat (m := 2*v) (by
      intro j h
      exact ite_eq_right (mem_erase.mp h).1)]
    simp [Nat.add_comm]
  have t := sum_congr (s₁ := univ) rfl (fun i _ => row i)
  rw [sum_const_nat (s := univ) (f := fun _ : Fin q => 72 + (q-1)*(2*v)) (m := 72 + (q-1)*(2*v)) (fun _ _ => rfl),card_fin] at t
  simp only [sum_add_distrib] at t
  rw [sum_comm (f := fun i j => w j i)] at t
  have eq : q * (72 + (q-1)*(2*v)) = 2*(36*q + q*(q-1)*v) := by ring
  omega

open scoped Classical
/-- Number of unordered labelled codes of size q+2, represented by their layers. -/
theorem exact_count (q : ℕ) (hq : 5 ≤ q) :
    Fintype.card {s : Layers q // Optimal s} = 36*q + q*(q-1)*(9+18*2^(q-2)) := by
  rw [← Fintype.card_congr (Equiv.ofBijective encode ⟨inject,onto hq⟩)]
  unfold Recipes
  rw [Fintype.card_sigma]
  exact (sum_congr rfl (fun p _ => contribution p hq)).trans (slot_sum _)

#print axioms exact_count

/-- The layer label followed by the two ternary coordinates. -/
abbrev Word (q : ℕ) := Σ _ : Fin q, Cell

def Family (S : Finset (Word q)) : Prop :=
  S.card = q+2 ∧ ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, Binary.Apart x y z →
    R x.2 y.2 z.2 ∨ Binary.Apart x.1 y.1 z.1

private def flatten (s : Layers q) : Finset (Word q) := univ.sigma s

private theorem member (s : Layers q) (i : Fin q) (x : Cell) :
    (⟨i,x⟩ : Word q) ∈ flatten s ↔ x ∈ s i := by simp [flatten]

private theorem dictionary (s : Layers q) : Family (flatten s) ↔ Optimal s := by
  have sz : (flatten s).card = ∑ i, (s i).card := card_sigma _ _
  constructor
  · rintro ⟨len,h⟩
    refine ⟨sz.symm.trans len,?_,?_⟩
    · intro i x hx y hy z hz xy xz yz
      have a := h _ ((member s i _).mpr hx) _ ((member s i _).mpr hy)
        _ ((member s i _).mpr hz) (by simp [Binary.Apart,xy,xz,yz])
      exact a.resolve_right (fun t => t.1 rfl)
    · intro i j ne z hz x hx y hy xy
      have a := h _ ((member s i _).mpr hx) _ ((member s i _).mpr hy)
        _ ((member s j _).mpr hz) (by simp [Binary.Apart,xy,ne])
      exact a.resolve_right (fun t => t.1 rfl)
  · rintro ⟨len,inr,between⟩
    refine ⟨sz.trans len,?_⟩
    rintro ⟨i,x⟩ hx ⟨j,y⟩ hy ⟨k,z⟩ hz h
    rw [member] at hx hy hz
    simp only [Binary.Apart] at h ⊢
    by_cases a : i = j
    · subst j
      have xy : x ≠ y := fun e => h.1 (by rw [e])
      by_cases b : i = k
      · subst k
        exact .inl (inr i x hx y hy z hz xy (fun e => h.2.1 (by rw [e]))
          (fun e => h.2.2 (by rw [e])))
      exact .inl (between i k b z hz x hx y hy xy)
    by_cases b : i = k
    · subst k
      have t := between i j a y hy x hx z hz (fun e => h.2.1 (by rw [e]))
      left; unfold R at *; grind
    by_cases d : j = k
    · subst k
      have t := between j i (Ne.symm a) x hx y hy z hz (fun e => h.2.2 (by rw [e]))
      left; unfold R at *; grind
    exact .inr ⟨a,b,d⟩

theorem labelled_count (q : ℕ) (hq : 5 ≤ q) :
    Fintype.card {S : Finset (Word q) // Family S} =
      36*q + q*(q-1)*(9+18*2^(q-2)) := by
  let F : {s : Layers q // Optimal s} → {S : Finset (Word q) // Family S} :=
    fun s => ⟨flatten s.val,(dictionary s.val).mpr s.property⟩
  have bij : Function.Bijective F := by
    constructor
    · intro s t h
      have e : flatten s.val = flatten t.val := congrArg Subtype.val h
      apply Subtype.ext
      funext i
      ext x
      rw [← member,← member,e]
    · rintro ⟨S,h⟩
      let s : Layers q := fun i => univ.filter fun x => (⟨i,x⟩ : Word q) ∈ S
      have e : flatten s = S := by
        ext ⟨i,x⟩
        simp [member,s]
      exact ⟨⟨s,(dictionary s).mp (e.symm ▸ h)⟩,Subtype.ext e⟩
  rw [← Fintype.card_congr (Equiv.ofBijective F bij)]
  exact exact_count q hq

#print axioms labelled_count
end Trifference.Ternary
