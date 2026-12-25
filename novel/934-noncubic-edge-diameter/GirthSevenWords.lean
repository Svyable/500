/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AdjacentRoot

namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def Cycle8Word (w : Fin 8→V) : Prop :=
  Function.Injective w ∧ ∀ i : Fin 8,G.Adj (w i) (w (i+1))

noncomputable def cycle8Words : Finset (Fin 8→V) := by
  classical
  exact univ.filter (Cycle8Word G)

def rotate8 (w : Fin 8→V) (r : Fin 8) : Fin 8→V := fun i=>w (r+i)

theorem cycle8_rotate {w : Fin 8→V} (hw : Cycle8Word G w) (r : Fin 8) :
    Cycle8Word G (rotate8 w r) := by
  constructor
  · intro i j h
    exact add_left_cancel (hw.1 h)
  · intro i
    change G.Adj (w (r+i)) (w (r+(i+1)))
    simpa only [add_assoc] using hw.2 (r+i)

theorem cycle8_words_divisible [LinearOrder V] :
    8∣(cycle8Words G).card := by
  classical
  let N := (cycle8Words G).filter fun w=>∀ i : Fin 8,w 0≤w i
  let S := N.product (univ : Finset (Fin 8))
  let f := fun p : (Fin 8→V)×Fin 8=>rotate8 p.1 p.2
  have hr : ∀ w∈cycle8Words G,∃ i : Fin 8,∀ j : Fin 8,w i≤w j := by
    intro w hw
    let M := (univ : Finset (Fin 8)).image w
    have hM : M.Nonempty := ⟨w 0,mem_image.mpr ⟨0,mem_univ _,rfl⟩⟩
    obtain ⟨i,_,hi⟩ := mem_image.mp (min'_mem M hM)
    exact ⟨i,fun j=>by rw [hi]; exact min'_le M _ (mem_image.mpr ⟨j,mem_univ _,rfl⟩)⟩
  have him : S.image f=cycle8Words G := by
    ext w
    constructor
    · intro hw
      obtain ⟨⟨v,r⟩,hp,rfl⟩ := mem_image.mp hw
      have hv := (mem_filter.mp (mem_product.mp hp).1).1
      exact mem_filter.mpr ⟨mem_univ _,cycle8_rotate G (mem_filter.mp hv).2 r⟩
    · intro hw
      obtain ⟨i,hi⟩ := hr w hw
      have hnorm : rotate8 w i∈N := by
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,cycle8_rotate G (mem_filter.mp hw).2 i⟩,?_⟩
        intro j
        simp only [rotate8,add_zero]
        exact hi (i+j)
      refine mem_image.mpr ⟨(rotate8 w i,-i),mem_product.mpr ⟨hnorm,mem_univ _⟩,?_⟩
      funext j
      change w (i+(-i+j))=w j
      rw [←add_assoc,add_neg_cancel,zero_add]
  have hinj : Set.InjOn f (S:Set ((Fin 8→V)×Fin 8)) := by
    intro p hp q hq h
    rcases p with ⟨w,r⟩
    rcases q with ⟨v,s⟩
    obtain ⟨hw,hW⟩ := mem_filter.mp (mem_product.mp hp).1
    obtain ⟨hv,hV⟩ := mem_filter.mp (mem_product.mp hq).1
    have h' : rotate8 w r=rotate8 v s := h
    have h0 : ∀ j : Fin 8,rotate8 w r (-r)≤rotate8 w r j := by
      intro j
      simp only [rotate8,add_neg_cancel]
      exact hW (r+j)
    have h1 : ∀ j : Fin 8,rotate8 w r (-s)≤rotate8 w r j := by
      intro j
      rw [h']
      simp only [rotate8,add_neg_cancel]
      exact hV (s+j)
    have hh : rotate8 w r (-r)=rotate8 w r (-s) := le_antisymm (h0 _) (h1 _)
    have he := (cycle8_rotate G (mem_filter.mp hw).2 r).1 hh
    have hrs : r=s := neg_injective he
    subst s
    have hwv : w=v := by
      funext j
      have h := congrFun h' (-r+j)
      simpa [rotate8,←add_assoc] using h
    exact Prod.ext hwv rfl
  rw [←him,card_image_iff.mpr hinj]
  change 8∣(N.product (univ : Finset (Fin 8))).card
  rw [Finset.product_eq_sprod,card_product,card_univ,Fintype.card_fin]
  exact ⟨N.card,by omega⟩

abbrev ThetaTuple (V : Type*) := (Fin 4→V)×(Fin 5→V)×(Fin 5→V)

def PathFour (p : Fin 4→V) : Prop :=
  Function.Injective p ∧ G.Adj (p 0) (p 1) ∧ G.Adj (p 1) (p 2) ∧ G.Adj (p 2) (p 3)
def PathFive (p : Fin 5→V) : Prop :=
  Function.Injective p ∧ G.Adj (p 0) (p 1) ∧ G.Adj (p 1) (p 2) ∧
    G.Adj (p 2) (p 3) ∧ G.Adj (p 3) (p 4)
abbrev IntFour (i : Fin 4) : Prop := (0 : ℕ) < i.val ∧ i.val < 3
abbrev IntFive (i : Fin 5) : Prop := (0 : ℕ) < i.val ∧ i.val < 4

theorem intFour_rev (i : Fin 4) : IntFour i → IntFour i.rev := by
  unfold IntFour
  fin_cases i <;> decide
theorem intFive_rev (i : Fin 5) : IntFive i → IntFive i.rev := by
  unfold IntFive
  fin_cases i <;> decide

def ThetaWord (t : ThetaTuple V) : Prop :=
  PathFour G t.1 ∧ PathFive G t.2.1 ∧ PathFive G t.2.2 ∧
  t.1 0=t.2.1 0 ∧ t.1 0=t.2.2 0 ∧
  t.1 3=t.2.1 4 ∧ t.1 3=t.2.2 4 ∧
  (∀ i : Fin 4,IntFour i → ∀ j : Fin 5,IntFive j → t.1 i≠t.2.1 j) ∧
  (∀ i : Fin 4,IntFour i → ∀ j : Fin 5,IntFive j → t.1 i≠t.2.2 j) ∧
  (∀ i j : Fin 5,IntFive i → IntFive j → t.2.1 i≠t.2.2 j)

noncomputable def thetaWords : Finset (ThetaTuple V) := by
  classical
  exact univ.filter (ThetaWord G)

def revTheta (t : ThetaTuple V) : ThetaTuple V :=
  (fun i=>t.1 i.rev,fun i=>t.2.1 i.rev,fun i=>t.2.2 i.rev)
def swapTheta (t : ThetaTuple V) : ThetaTuple V := (t.1,t.2.2,t.2.1)

theorem theta_rev_rev (t : ThetaTuple V) : revTheta (revTheta t)=t := by
  rcases t with ⟨p,q,r⟩
  simp [revTheta,Fin.rev_rev]
theorem theta_swap_swap (t : ThetaTuple V) : swapTheta (swapTheta t)=t := by
  rcases t with ⟨p,q,r⟩
  rfl

theorem path_four_rev {p : Fin 4→V} (h : PathFour G p) :
    PathFour G (fun i=>p i.rev) := by
  exact ⟨fun _ _ he=>Fin.rev_injective (h.1 he),h.2.2.2.symm,h.2.2.1.symm,h.2.1.symm⟩
theorem path_five_rev {p : Fin 5→V} (h : PathFive G p) :
    PathFive G (fun i=>p i.rev) := by
  exact ⟨fun _ _ he=>Fin.rev_injective (h.1 he),h.2.2.2.2.symm,h.2.2.2.1.symm,
    h.2.2.1.symm,h.2.1.symm⟩

theorem theta_rev_word {t : ThetaTuple V} (h : ThetaWord G t) :
    ThetaWord G (revTheta t) := by
  obtain ⟨hp,hq,hr,h0q,h0r,hlq,hlr,hpq,hpr,hqr⟩ := h
  refine ⟨path_four_rev G hp,path_five_rev G hq,path_five_rev G hr,hlq,hlr,h0q,h0r,?_,?_,?_⟩
  · intro i hi j hj
    exact hpq i.rev (intFour_rev i hi)
      j.rev (intFive_rev j hj)
  · intro i hi j hj
    exact hpr i.rev (intFour_rev i hi)
      j.rev (intFive_rev j hj)
  · intro i j hi hj
    exact hqr i.rev j.rev (intFive_rev i hi)
      (intFive_rev j hj)

theorem theta_swap_word {t : ThetaTuple V} (h : ThetaWord G t) :
    ThetaWord G (swapTheta t) := by
  obtain ⟨hp,hq,hr,h0q,h0r,hlq,hlr,hpq,hpr,hqr⟩ := h
  exact ⟨hp,hr,hq,h0r,h0q,hlr,hlq,hpr,hpq,fun i j hi hj=>(hqr j i hj hi).symm⟩

/-- Endpoint orientation and order of the two alternative arms
supply two independent binary choices. -/
theorem theta_words_divisible [LinearOrder V] : 4∣(thetaWords G).card := by
  classical
  let S := thetaWords G
  let A := S.filter fun t=>t.1 0<t.1 3
  let B := A.filter fun t=>t.2.1 1<t.2.2 1
  have hA : A∪A.image revTheta=S := by
    ext t
    constructor
    · intro h0
      rcases mem_union.mp h0 with h|h
      · exact (mem_filter.mp h).1
      · obtain ⟨v,hv,rfl⟩ := mem_image.mp h
        exact mem_filter.mpr ⟨mem_univ _,theta_rev_word G (mem_filter.mp (mem_filter.mp hv).1).2⟩
    · intro ht
      have hw := (mem_filter.mp ht).2
      have hne : t.1 0≠t.1 3 := fun he=>(by decide : (0:Fin 4)≠3) (hw.1.1 he)
      rcases lt_or_gt_of_ne hne with h|h
      · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨ht,h⟩))
      · have hv : revTheta t∈A := mem_filter.mpr ⟨
          mem_filter.mpr ⟨mem_univ _,theta_rev_word G hw⟩,h⟩
        exact mem_union.mpr (Or.inr (mem_image.mpr ⟨revTheta t,hv,theta_rev_rev t⟩))
  have hdA : Disjoint A (A.image revTheta) := by
    rw [Finset.disjoint_left]
    intro t ht ht'
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ht'
    have h1 := (mem_filter.mp hv).2
    have h2 := (mem_filter.mp ht).2
    exact lt_asymm h1 h2
  have hAcard := congrArg Finset.card hA
  have hiA : Function.Injective (revTheta : ThetaTuple V→ThetaTuple V) := by
    intro t v h
    have hh := congrArg revTheta h
    rwa [theta_rev_rev,theta_rev_rev] at hh
  rw [card_union_of_disjoint hdA,card_image_of_injective _ hiA] at hAcard
  have hB : B∪B.image swapTheta=A := by
    ext t
    constructor
    · intro h0
      rcases mem_union.mp h0 with h|h
      · exact (mem_filter.mp h).1
      · obtain ⟨v,hv,rfl⟩ := mem_image.mp h
        obtain ⟨hvA,_⟩ := mem_filter.mp hv
        obtain ⟨hvS,hv0⟩ := mem_filter.mp hvA
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,theta_swap_word G (mem_filter.mp hvS).2⟩,hv0⟩
    · intro ht
      obtain ⟨htS,ht0⟩ := mem_filter.mp ht
      have hw := (mem_filter.mp htS).2
      have hn : t.2.1 1≠t.2.2 1 := hw.2.2.2.2.2.2.2.2.2 1 1 (by norm_num [IntFive]) (by norm_num [IntFive])
      rcases lt_or_gt_of_ne hn with h|h
      · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨ht,h⟩))
      · have hv : swapTheta t∈B := mem_filter.mpr ⟨mem_filter.mpr ⟨
          mem_filter.mpr ⟨mem_univ _,theta_swap_word G hw⟩,ht0⟩,h⟩
        exact mem_union.mpr (Or.inr (mem_image.mpr ⟨swapTheta t,hv,theta_swap_swap t⟩))
  have hdB : Disjoint B (B.image swapTheta) := by
    rw [Finset.disjoint_left]
    intro t ht ht'
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ht'
    exact lt_asymm (mem_filter.mp hv).2 (mem_filter.mp ht).2
  have hBcard := congrArg Finset.card hB
  have hiB : Function.Injective (swapTheta : ThetaTuple V→ThetaTuple V) := by
    intro t v h
    have hh := congrArg swapTheta h
    rwa [theta_swap_swap,theta_swap_swap] at hh
  rw [card_union_of_disjoint hdB,card_image_of_injective _ hiB] at hBcard
  exact ⟨B.card,by change S.card=4*B.card; omega⟩

#print axioms cycle8_words_divisible
#print axioms theta_words_divisible
end Erdos934Subcubic
