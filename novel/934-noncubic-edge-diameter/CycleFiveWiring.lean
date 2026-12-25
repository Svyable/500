/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CycleFiveTokens

namespace Erdos934Subcubic.CycleFiveWiring
open Finset
set_option maxHeartbeats 30000000
set_option maxRecDepth 10000

/-- The three matchings of the four star indices, written as
permutations. This is coordinate naming, not an automorphism of
the original graph. -/
def partner (k : Fin 3) (s : Fin 4) : Fin 4 :=
  if k=0 then (if s.val%2=0 then s+1 else s-1)
  else if k=1 then s+2 else 3-s

theorem partner_involution : ∀ k s,partner k (partner k s)=s := by decide +kernel
theorem partner_ne : ∀ k s,partner k s≠s := by decide +kernel
theorem partner_exhaustive :
    ∀ s t : Fin 4,s≠t→∃! k : Fin 3,partner k s=t := by
  change ∀ s t : Fin 4,s≠t→∃ k : Fin 3,partner k s=t ∧ ∀ j : Fin 3,partner j s=t→j=k
  decide +kernel

/-- The number of branch labels carried by a matching. -/
def count (m : Fin 5→Fin 3) (k : Fin 3) : ℕ :=
  (univ.filter fun i=>m i=k).card

/-- Every pair of stars is bridged. -/
def Cover (m : Fin 5→Fin 3) : Prop := ∀ k : Fin 3,0<count m k

/-- A singleton bridge must use a center port. -/
def Singleton (m : Fin 5→Fin 3) (c : Fin 4→Fin 5) : Prop :=
  ∀ i : Fin 5,count m (m i)=1 → ∀ s : Fin 4,c s=i ∨ c (partner (m i) s)=i

/-- The two bad opposite-leaf labels force a center at distance
two at their remote endpoint. -/
def BadPair (m : Fin 5→Fin 3) (c : Fin 4→Fin 5) : Prop :=
  ∀ s : Fin 4,∀ j : Fin 5,j=1 ∨ j=4 →
    c (partner (m (c s+j)) s)=c s+2 ∨
    c (partner (m (c s+j)) s)=c s+3

instance (m : Fin 5→Fin 3) : Decidable (Cover m) := by unfold Cover; infer_instance
instance (m : Fin 5→Fin 3) (c : Fin 4→Fin 5) : Decidable (Singleton m c) := by
  unfold Singleton; infer_instance
instance (m : Fin 5→Fin 3) (c : Fin 4→Fin 5) : Decidable (BadPair m c) := by
  unfold BadPair; infer_instance

/-- Coordinate normalizations for four stars.  The first old
matching is sent to matching 0, and representatives of its
different pairs are sent to stars 0 and 2. -/
def starCoord (k : Fin 3) (a b : Fin 4) (s : Fin 4) : Fin 4 :=
  if s=0 then a else if s=1 then partner k a else if s=2 then b else partner k b
def matchCoord (k : Fin 3) (a b : Fin 4) (l : Fin 3) : Fin 3 :=
  if l=k then 0 else if partner l a=b then 1 else 2

theorem matchCoord_transport :
    ∀ k : Fin 3,∀ a b : Fin 4,b≠a→b≠partner k a→
      ∀ l : Fin 3,∀ s : Fin 4,
        starCoord k a b (partner (matchCoord k a b l) s)=partner l (starCoord k a b s) := by
  decide +kernel
theorem matchCoord_injective :
    ∀ k : Fin 3,∀ a b : Fin 4,b≠a→b≠partner k a→
      ∀ l l' : Fin 3,matchCoord k a b l=matchCoord k a b l'→l=l' := by
  decide +kernel
theorem matchCoord_surjective :
    ∀ k : Fin 3,∀ a b : Fin 4,b≠a→b≠partner k a→
      ∀ l' : Fin 3,∃ l : Fin 3,matchCoord k a b l=l' := by
  decide +kernel
theorem singleton_centers :
    ∀ k : Fin 3,∀ v : Fin 4→Bool,
      (∀ s : Fin 4,v s=true ∨ v (partner k s)=true)→
      ∃ a b : Fin 4,v a=true ∧ v b=true ∧ b≠a ∧ b≠partner k a := by
  decide +kernel

def tupleM (a b c d e : Fin 3) (i : Fin 5) : Fin 3 :=
  if i=0 then a else if i=1 then b else if i=2 then c else if i=3 then d else e
def tupleC (a b c d : Fin 5) (s : Fin 4) : Fin 5 :=
  if s=0 then a else if s=1 then b else if s=2 then c else d

theorem tupleM_eta (m : Fin 5→Fin 3) : tupleM (m 0) (m 1) (m 2) (m 3) (m 4)=m := by
  funext i
  fin_cases i <;> simp [tupleM]
theorem tupleC_eta (c : Fin 4→Fin 5) : tupleC (c 0) (c 1) (c 2) (c 3)=c := by
  funext i
  fin_cases i <;> simp [tupleC]

theorem tuple_singleton_exists :
    ∀ a b c d e : Fin 3,Cover (tupleM a b c d e) →
      ∃ i : Fin 5,count (tupleM a b c d e) ((tupleM a b c d e) i)=1 := by
  decide +kernel

theorem singleton_exists (m : Fin 5→Fin 3) (h : Cover m) :
    ∃ i : Fin 5,count m (m i)=1 := by
  have ht := tupleM_eta m
  have h' : Cover (tupleM (m 0) (m 1) (m 2) (m 3) (m 4)) := by rw [ht]; exact h
  have hh := tuple_singleton_exists (m 0) (m 1) (m 2) (m 3) (m 4) h'
  rwa [ht] at hh

/-- Only 3^4 × 5^2 scalar tuples now remain after coordinate
normalization. The finite kernel computation does not enumerate
all pairs of functions. -/
theorem normalized_no_wiring :
    ∀ a b c d : Fin 3,∀ e f : Fin 5,
      Cover (tupleM 0 a b c d) → Singleton (tupleM 0 a b c d) (tupleC 0 e 0 f) →
      BadPair (tupleM 0 a b c d) (tupleC 0 e 0 f) → False := by
  decide +kernel

theorem count_coord (m : Fin 5→Fin 3) (i0 : Fin 5)
    (k : Fin 3) (a b : Fin 4) (hab : b≠a) (hpair : b≠partner k a) (l : Fin 3) :
    count (fun i=>matchCoord k a b (m (i+i0))) (matchCoord k a b l)=count m l := by
  classical
  let f := fun i : Fin 5=>i+i0
  let S := (univ : Finset (Fin 5)).filter fun i=>matchCoord k a b (m (i+i0))=matchCoord k a b l
  have him : S.image f=(univ : Finset (Fin 5)).filter fun i=>m i=l := by
    ext j
    constructor
    · intro hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      have he := (mem_filter.mp hi).2
      exact mem_filter.mpr ⟨mem_univ _,matchCoord_injective k a b hab hpair _ _ he⟩
    · intro hj
      let i := j-i0
      have he : i+i0=j := (by decide : ∀ j i0 : Fin 5,j-i0+i0=j) j i0
      have hi : i∈S := by
        apply mem_filter.mpr
        refine ⟨mem_univ _,?_⟩
        rw [he,(mem_filter.mp hj).2]
      exact mem_image.mpr ⟨i,hi,he⟩
  have hf : Function.Injective f := by
    intro x y h
    exact add_right_cancel h
  change S.card=((univ : Finset (Fin 5)).filter fun i=>m i=l).card
  rw [←him,card_image_of_injective _ hf]

/-- Actual scalar terminal obstruction. The relabeling argument
reduces to the checked finite normal form, preserving every rule. -/
theorem no_four_star_wiring (m : Fin 5→Fin 3) (c : Fin 4→Fin 5)
    (hC : Cover m) (hS : Singleton m c) (hB : BadPair m c) : False := by
  obtain ⟨i0,hi0⟩ := singleton_exists m hC
  let k := m i0
  let v := fun s : Fin 4=>decide (c s=i0)
  have hv : ∀ s : Fin 4,v s=true ∨ v (partner k s)=true := by
    intro s
    rcases hS i0 hi0 s with h|h
    · exact Or.inl (by simp [v,h])
    · exact Or.inr (by simp [v,k,h])
  obtain ⟨a,b,ha,hb,hab,hpair⟩ := singleton_centers k v hv
  have ha' : c a=i0 := of_decide_eq_true ha
  have hb' : c b=i0 := of_decide_eq_true hb
  let m' := fun i : Fin 5=>matchCoord k a b (m (i+i0))
  let c' := fun s : Fin 4=>c (starCoord k a b s)-i0
  have hm0 : m' 0=0 := by simp [m',k,matchCoord]
  have hc0 : c' 0=0 := by simp [c',starCoord,ha']
  have hc2 : c' 2=0 := by simp [c',starCoord,hb']
  have hC' : Cover m' := by
    intro l'
    obtain ⟨l,hl⟩ := matchCoord_surjective k a b hab hpair l'
    rw [←hl,count_coord m i0 k a b hab hpair l]
    exact hC l
  have hS' : Singleton m' c' := by
    intro i hi s
    have hcount := count_coord m i0 k a b hab hpair (m (i+i0))
    have h' : count m (m (i+i0))=1 := hcount.symm.trans hi
    rcases hS (i+i0) h' (starCoord k a b s) with h|h
    · left
      change c (starCoord k a b s)-i0=i
      rw [h]
      exact (by decide : ∀ i j : Fin 5,i+j-j=i) i i0
    · right
      change c (starCoord k a b (partner (matchCoord k a b (m (i+i0))) s))-i0=i
      rw [matchCoord_transport k a b hab hpair _ _,h]
      exact (by decide : ∀ i j : Fin 5,i+j-j=i) i i0
  have hB' : BadPair m' c' := by
    intro s j hj
    have harg : c' s+j+i0=c (starCoord k a b s)+j :=
      (by decide : ∀ x j i : Fin 5,x-i+j+i=x+j) _ _ _
    have he : starCoord k a b (partner (m' (c' s+j)) s)=
        partner (m (c (starCoord k a b s)+j)) (starCoord k a b s) := by
      change starCoord k a b (partner (matchCoord k a b (m (c' s+j+i0))) s)=_
      rw [harg,matchCoord_transport k a b hab hpair]
    rcases hB (starCoord k a b s) j hj with h|h
    · left
      change c (starCoord k a b (partner (m' (c' s+j)) s))-i0=c' s+2
      rw [he,h]
      exact (by decide : ∀ x i : Fin 5,x+2-i=x-i+2) _ _
    · right
      change c (starCoord k a b (partner (m' (c' s+j)) s))-i0=c' s+3
      rw [he,h]
      exact (by decide : ∀ x i : Fin 5,x+3-i=x-i+3) _ _
  have hm := tupleM_eta m'
  rw [hm0] at hm
  have hc' := tupleC_eta c'
  rw [hc0,hc2] at hc'
  exact normalized_no_wiring (m' 1) (m' 2) (m' 3) (m' 4) (c' 1) (c' 3)
    (hm.symm ▸ hC') (by rw [hm,hc']; exact hS') (by rw [hm,hc']; exact hB')

/-- Mutation controls: singleton and bad-pair clauses are genuine
constraints, not definitions that make Cover false. -/
theorem cover_singleton_example :
    Cover (fun i : Fin 5=>if i=0 then 0 else if i=1 ∨ i=2 then 1 else 2) ∧
    Singleton (fun i : Fin 5=>if i=0 then 0 else if i=1 ∨ i=2 then 1 else 2) (fun _ : Fin 4=>0) ∧
    ¬BadPair (fun i : Fin 5=>if i=0 then 0 else if i=1 ∨ i=2 then 1 else 2) (fun _ : Fin 4=>0) := by
  decide +kernel

/-- Dropping the singleton-center clause admits an explicit scalar wiring. -/
theorem singleton_necessary :
    let m : Fin 5→Fin 3 := fun i=>if i=0 then 2 else if i=1 then 1 else 0
    let c : Fin 4→Fin 5 := fun s=>if s=0 ∨ s=3 then 0 else 2
    Cover m ∧ ¬Singleton m c ∧ BadPair m c := by decide +kernel

/-- Dropping bridge coverage admits a scalar wiring even with both
remaining conditions. -/
theorem cover_necessary :
    let m : Fin 5→Fin 3 := fun _=>0
    let c : Fin 4→Fin 5 := fun s=>if s.val%2=0 then 2 else 0
    ¬Cover m ∧ Singleton m c ∧ BadPair m c := by decide +kernel

#print axioms partner_involution
#print axioms partner_exhaustive
#print axioms no_four_star_wiring
#print axioms cover_singleton_example
#print axioms singleton_necessary
#print axioms cover_necessary
end Erdos934Subcubic.CycleFiveWiring
