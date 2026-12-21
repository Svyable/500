import Path
namespace Patterson.Mirror
open Rofa
set_option maxHeartbeats 2000000

/-! Each branch has m edges. Its root is adjacent to a center X and to
Y. Y has a leaf Z. All other vertices are leaves of X. With root label
zero, x,y,z determine every remaining leaf label as a set. -/
def Covers (m x y z w : Nat) : Prop :=
  w=y ∨ w=gap y z ∨
  ∃ a, a≤m ∧ a≠x ∧ a≠y ∧ a≠z ∧ gap x a=w

def Rooted (m : Nat) : Prop :=
  ∃ x y z, 0<x ∧ x≤m ∧ 0<y ∧ y≤m ∧ 0<z ∧ z≤m ∧
    x≠y ∧ x≠z ∧ y≠z ∧ ∀ w, 0<w → w≤m → Covers m x y z w

theorem localCriterion (m : Nat) (hm : 5≤m) :
    Rooted m ↔ 3∣m ∨ 4∣m := by
  constructor
  · rintro ⟨x,y,z,hx,bx,hy,by',hz,bz,xy,xz,yz,h⟩
    unfold Covers gap at h
    have top := h m (by omega) (by omega)
    have cases' : x=m ∨ y=m := by
      rcases top with e|e|⟨a,ha,_,_,_,e⟩ <;> omega
    rcases cases' with hxm|hym
    · subst m
      have p := h (x-y) (by omega) (by omega)
      have q := h (x-z) (by omega) (by omega)
      have u : x-y=y ∨ x-y=y-z+(z-y) := by
        rcases p with e|e|⟨a,ha,_,_,ne,e⟩ <;> omega
      have v : x-z=y ∨ x-z=y-z+(z-y) := by
        rcases q with e|e|⟨a,ha,_,_,ne,e⟩ <;> omega
      omega
    · subst m
      have p := h (y-1) (by omega) (by omega)
      have u : x=y-1 ∨ z=1 := by
        rcases p with e|e|⟨a,ha,_,_,_,e⟩ <;> omega
      have v : y-2≤x := by
        by_cases b : x=y-1
        · omega
        have q := h (y-2) (by omega) (by omega)
        rcases q with e|e|⟨a,ha,_,_,_,e⟩ <;> omega
      have r := h (x-z) (by omega) (by omega)
      rcases r with e|e|⟨a,ha,_,_,_,e⟩ <;> omega
  · rintro (⟨a,rfl⟩|⟨a,rfl⟩)
    · refine ⟨3*a,2*a,a,by omega,by omega,by omega,by omega,by omega,by omega,
        by omega,by omega,by omega,?_⟩
      intro w hw bw
      unfold Covers gap
      by_cases t : w=2*a ∨ w=a
      · rcases t with t|t
        · exact Or.inl t
        · exact Or.inr (Or.inl (by omega))
      exact Or.inr (Or.inr ⟨3*a-w,by omega,by omega,by omega,by omega,by omega⟩)
    · refine ⟨4*a,2*a,3*a,by omega,by omega,by omega,by omega,by omega,by omega,
        by omega,by omega,by omega,?_⟩
      intro w hw bw
      unfold Covers gap
      by_cases t : w=2*a ∨ w=a
      · rcases t with t|t
        · exact Or.inl t
        · exact Or.inr (Or.inl (by omega))
      exact Or.inr (Or.inr ⟨4*a-w,by omega,by omega,by omega,by omega,by omega⟩)


#print axioms localCriterion
end Patterson.Mirror
