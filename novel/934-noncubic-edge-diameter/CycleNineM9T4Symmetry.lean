/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Exact dihedral key definitions mirror C9NineFourCensus.lean at f9b84fcb.
-/
import CycleNineM9T4Core
namespace C9NineFourKey
open C9Loss4
def edgeCode (e : Edge) : Nat := 9*min e.1 e.2+max e.1 e.2
def insertCode (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b::bs => if a≤b then a::b::bs else b::insertCode a bs
def directKey (es : List Edge) : Nat :=
  (es.foldl (fun a e=>insertCode (edgeCode e) a) []).foldl (fun a v=>81*a+v) 0
def dihedral (s i : Nat) : Nat :=
  if s<9 then (i+s)%9 else ((9-i)+(s%9))%9
def canonicalDirect (es : List Edge) : Bool :=
  (List.range 18).all (fun s=>decide (directKey es ≤ directKey
    (es.map fun e=>(dihedral s e.1,dihedral s e.2))))

theorem insertCode_comm (a b : Nat) (l : List Nat) :
    insertCode a (insertCode b l)=insertCode b (insertCode a l) := by
  by_cases h : a=b
  · subst b; rfl
  · rcases lt_or_gt_of_ne h with hab|hab
    · have hale : a≤b := hab.le
      have hblt : ¬b≤a := by omega
      induction l with
      | nil => simp [insertCode,hale,hblt]
      | cons c cs ih =>
        by_cases ha : a≤c <;> by_cases hb : b≤c <;> first | omega | simp [insertCode, *]
    · have hble : b≤a := hab.le
      have halt : ¬a≤b := by omega
      induction l with
      | nil => simp [insertCode,hble,halt]
      | cons c cs ih =>
        by_cases ha : a≤c <;> by_cases hb : b≤c <;> first | omega | simp [insertCode, *]

theorem directKey_perm {a b : List Edge} (h : a.Perm b) : directKey a=directKey b := by
  unfold directKey
  rw [h.foldl_eq' (by
    intro x _ y _ z
    exact insertCode_comm (edgeCode y) (edgeCode x) z) []]

theorem directKey_codes {a b : List Edge} (h : a.map edgeCode=b.map edgeCode) :
    directKey a=directKey b := by
  have hh (es : List Edge) : directKey es =
      (((es.map edgeCode).foldl (fun acc v=>insertCode v acc) []).foldl (fun x v=>81*x+v) 0) := by
    simp [directKey,List.foldl_map]
  rw [hh a,hh b,h]
end C9NineFourKey

namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
namespace Cycle9Frame
namespace NineSpokeFourContext

def orientFin (a b : Fin 9) : Fin 9 × Fin 9 := (min a b,max a b)
def prev (r : Fin 9) (b : Bool) (i : Fin 9) : Fin 9 := if b then r-i else i-r
def relabel (r : Fin 9) (b : Bool) (i : Fin 9) : Fin 9 := dihedral9 r b i
def transform (T : Cycle9Frame G) (r : Fin 9) (b : Bool) : Cycle9Frame G :=
  if b then T.reflect9 r else T.rotate9 (-r)

theorem prev_relabel : ∀ r : Fin 9,∀ b : Bool,∀ i : Fin 9,prev r b (relabel r b i)=i := by
  decide +kernel
theorem relabel_prev : ∀ r : Fin 9,∀ b : Bool,∀ i : Fin 9,relabel r b (prev r b i)=i := by
  decide +kernel
theorem relabel_injective (r : Fin 9) (b : Bool) : Function.Injective (relabel r b) := by
  intro i j h
  simpa only [prev_relabel] using congrArg (prev r b) h

theorem orient_eq_iff : ∀ a b c d : Fin 9,
    orientFin a b=orientFin c d ↔ (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by decide +kernel

theorem orient_cases (a b : Fin 9) : orientFin a b=(a,b) ∨ orientFin a b=(b,a) := by
  by_cases h : a≤b
  · exact Or.inl (by simp [orientFin,min_eq_left h,max_eq_right h])
  · have hh : b≤a := le_of_not_ge h
    exact Or.inr (by simp [orientFin,min_eq_right hh,max_eq_left hh])

theorem orient_sorted {p : Fin 9×Fin 9} (h : p.1<p.2) : orientFin p.1 p.2=p := by
  simp [orientFin,min_eq_left h.le,max_eq_right h.le]
theorem orient_swap (a b : Fin 9) : orientFin a b=orientFin b a := by
  simp [orientFin,min_comm,max_comm]

theorem transform_X (T : Cycle9Frame G) (r : Fin 9) (b : Bool) (i : Fin 9) :
    (transform T r b).X i=T.X (prev r b i) := by
  cases b <;> simp [transform,prev,rotate9,reflect9,sub_eq_add_neg]

theorem transform_C (T : Cycle9Frame G) (r : Fin 9) (b : Bool) (i : Fin 9) :
    (transform T r b).C i=T.C (prev r b i) := by
  cases b <;> simp [transform,prev,rotate9,reflect9,sub_eq_add_neg] <;> rfl

theorem transform_X9s (T : Cycle9Frame G) (r : Fin 9) (b : Bool) :
    (transform T r b).X9s=T.X9s := by
  ext x
  simp only [X9s,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨prev r b i,(transform_X T r b i).symm.trans hi⟩
  · rintro ⟨i,hi⟩
    exact ⟨relabel r b i,by rw [transform_X,prev_relabel,hi]⟩

theorem transform_C9s (T : Cycle9Frame G) (r : Fin 9) (b : Bool) :
    (transform T r b).C9s=T.C9s := by
  ext x
  simp only [C9s,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨prev r b i,(transform_C T r b i).symm.trans hi⟩
  · rintro ⟨i,hi⟩
    exact ⟨relabel r b i,by rw [transform_C,prev_relabel,hi]⟩

variable {T : Cycle9Frame G} (F : NineSpokeFourContext T)
include F

theorem transformContext (r : Fin 9) (b : Bool) : NineSpokeFourContext (transform T r b) where
  cubic := F.cubic
  girth := F.girth
  edges := F.edges
  noFar := F.noFar
  spokes := by rw [transform_X9s,F.spokes]
  direct := by rw [transform_X9s,F.direct]

theorem orient_mem_direct {a b : Fin 9} (h : G.Adj (T.X a) (T.X b)) :
    orientFin a b∈T.Direct9 := by
  have hn : a≠b := fun he=>h.ne (congrArg T.X he)
  rcases lt_or_gt_of_ne hn with hlt|hlt
  · exact F.direct_mem.mpr ⟨by simpa [orientFin,min_eq_left hlt.le,max_eq_right hlt.le] using hlt,
      by simpa [orientFin,min_eq_left hlt.le,max_eq_right hlt.le] using h⟩
  · exact F.direct_mem.mpr ⟨by simpa [orientFin,min_eq_right hlt.le,max_eq_left hlt.le] using hlt,
      by simpa [orientFin,min_eq_right hlt.le,max_eq_left hlt.le] using h.symm⟩

omit F in
def movePair (r : Fin 9) (b : Bool) (p : Fin 9×Fin 9) : Fin 9×Fin 9 :=
  orientFin (relabel r b p.1) (relabel r b p.2)

omit F in
theorem movePair_inj (r : Fin 9) (b : Bool) {p q : Fin 9×Fin 9}
    (hp : p.1<p.2) (hq : q.1<q.2) (h : movePair r b p=movePair r b q) : p=q := by
  rcases (orient_eq_iff _ _ _ _).mp h with ⟨he₁,he₂⟩|⟨he₁,he₂⟩
  · exact Prod.ext (relabel_injective r b he₁) (relabel_injective r b he₂)
  · have h₁ := relabel_injective r b he₁
    have h₂ := relabel_injective r b he₂
    exact False.elim (lt_asymm hq (by simpa only [h₁,h₂] using hp))

theorem directList_transform_perm (r : Fin 9) (b : Bool) :
    (directList (T:=transform T r b)).Perm ((directList (T:=T)).map (movePair r b)) := by
  have hn : ((directList (T:=T)).map (movePair r b)).Nodup :=
    List.Nodup.map_on (fun p hp q hq h=>movePair_inj r b
      (F.directList_edge p hp).1 (F.directList_edge q hq).1 h) directList_nodup
  apply (List.perm_ext_iff_of_nodup directList_nodup hn).mpr
  intro p
  constructor
  · intro hp
    obtain ⟨hlt,ha⟩ := (F.transformContext r b).direct_mem.mp ((directList_mem p).mp hp)
    rw [transform_X,transform_X] at ha
    let q := orientFin (prev r b p.1) (prev r b p.2)
    have hq : q∈directList (T:=T) := (directList_mem q).mpr (F.orient_mem_direct ha)
    refine List.mem_map.mpr ⟨q,hq,?_⟩
    rcases orient_cases (prev r b p.1) (prev r b p.2) with hh|hh
    · simp only [q,hh,movePair,relabel_prev]
      exact orient_sorted hlt
    · simp only [q,hh,movePair,relabel_prev]
      rw [orient_swap]
      exact orient_sorted hlt
  · intro hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    have ha := (F.directList_edge q hq).2.1
    have ht : G.Adj ((transform T r b).X (relabel r b q.1))
        ((transform T r b).X (relabel r b q.2)) := by
      rw [transform_X,transform_X,prev_relabel,prev_relabel]
      exact ha
    exact (directList_mem _).mpr ((F.transformContext r b).orient_mem_direct ht)

omit F in
def pairNat (p : Fin 9×Fin 9) : C9Loss4.Edge := (p.1.val,p.2.val)
omit F in
noncomputable def numericList (T : Cycle9Frame G) : List C9Loss4.Edge :=
  (directList (T:=T)).map pairNat

omit F in
theorem orient_code : ∀ a b : Fin 9,
    C9NineFourKey.edgeCode (pairNat (orientFin a b))=C9NineFourKey.edgeCode (a.val,b.val) := by
  decide +kernel

theorem transform_key (r : Fin 9) (b : Bool) :
    C9NineFourKey.directKey (numericList (transform T r b)) =
      C9NineFourKey.directKey ((directList (T:=T)).map
        (fun p => ((relabel r b p.1).val,(relabel r b p.2).val))) := by
  calc
    _ = C9NineFourKey.directKey (((directList (T:=T)).map (movePair r b)).map pairNat) :=
      C9NineFourKey.directKey_perm ((F.directList_transform_perm r b).map pairNat)
    _ = _ := by
      apply C9NineFourKey.directKey_codes
      simp only [List.map_map]
      congr 1
      funext p
      exact orient_code _ _

omit F in
theorem prev_comp_closed : ∀ r s : Fin 9, ∀ b c : Bool,
    ∃ t : Fin 9, ∃ d : Bool, ∀ i : Fin 9,
      prev r b (prev s c i)=prev t d i := by decide +kernel

omit F in
theorem numeric_match : ∀ s : Fin 18, ∀ i : Fin 9,
    (relabel ⟨s.val%9,Nat.mod_lt _ (by decide)⟩ (decide (9≤s.val)) i).val =
      C9NineFourKey.dihedral s.val i.val := by decide +kernel

omit F in
theorem direct_same_X {A B : Cycle9Frame G} (h : ∀ i, A.X i=B.X i) :
    numericList A=numericList B := by
  have hx : A.X=B.X := funext h
  have he : A.Direct9=B.Direct9 := by simp [Direct9,DoubleSet,hx] <;> rfl
  simp [numericList,directList,he]

theorem exists_canonical :
    ∃ (A : Cycle9Frame G), Nonempty (NineSpokeFourContext A) ∧
      A.X9s=T.X9s ∧ A.C9s=T.C9s ∧ C9NineFourKey.canonicalDirect (numericList A)=true := by
  classical
  let key : Fin 9 × Bool → Nat := fun p=>C9NineFourKey.directKey (numericList (transform T p.1 p.2))
  obtain ⟨p,_,hp⟩ := Finset.exists_min_image (univ : Finset (Fin 9 × Bool)) key univ_nonempty
  let A := transform T p.1 p.2
  let FA := F.transformContext p.1 p.2
  refine ⟨A,⟨FA⟩,transform_X9s T p.1 p.2,transform_C9s T p.1 p.2,?_⟩
  unfold C9NineFourKey.canonicalDirect
  apply List.all_eq_true.mpr
  intro n hn
  have hn' : n<18 := List.mem_range.mp hn
  let s : Fin 18 := ⟨n,hn'⟩
  let r : Fin 9 := ⟨n%9,Nat.mod_lt _ (by decide)⟩
  let b := decide (9≤n)
  apply decide_eq_true
  have he : C9NineFourKey.directKey (numericList (transform A r b)) =
      C9NineFourKey.directKey ((numericList A).map
        (fun e=>(C9NineFourKey.dihedral n e.1,C9NineFourKey.dihedral n e.2))) := by
    rw [FA.transform_key]
    unfold numericList
    simp only [List.map_map]
    congr 1
    apply List.map_congr_left
    intro q _
    exact Prod.ext (numeric_match s q.1) (numeric_match s q.2)
  obtain ⟨t,d,ht⟩ := prev_comp_closed p.1 r p.2 b
  have hs : numericList (transform A r b)=numericList (transform T t d) := by
    apply direct_same_X
    intro i
    dsimp [A]
    rw [transform_X,transform_X,transform_X,ht]
  rw [← he,hs]
  exact hp (t,d) (mem_univ _)

end NineSpokeFourContext
end Cycle9Frame
end Erdos934Subcubic

#print axioms C9NineFourKey.insertCode_comm
#print axioms C9NineFourKey.directKey_perm
#print axioms C9NineFourKey.directKey_codes
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.prev_relabel
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.relabel_prev
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.relabel_injective
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.orient_eq_iff
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.orient_cases
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.orient_sorted
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.orient_swap
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.transform_X
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.transform_C
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.transform_X9s
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.transform_C9s
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.orient_mem_direct
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.movePair_inj
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.directList_transform_perm
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.orient_code
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.transform_key
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.prev_comp_closed
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.numeric_match
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.direct_same_X
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.exists_canonical
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.transformContext
