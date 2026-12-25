import TwentyThreeMasks

namespace Erdos600
namespace TwentyThreeOutside
noncomputable section
open Classical
open Seventeen TwentyThree TwentyThreeMasks
variable {V : Type}

/-- The center, its open neighborhood, and its outside vertices
partition the same actual list. -/
theorem outside_degree_split {G : V → V → Prop} (L : List V)
    (v w : V) (irr : ¬G v v) :
    deg G L w=deg G (part L (G v)) w+
      deg G (part L (fun z=>¬G v z ∧ z≠v)) w+
      deg G (part L (fun z=>z=v)) w := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    by_cases eq : x=v
    · subst x
      by_cases e : G w v <;>
        simp [part,deg,List.filter_cons,List.countP_cons,irr,e] at ih ⊢ <;> omega
    by_cases a : G v x <;> by_cases b : G w x <;>
      simp [part,deg,List.filter_cons,List.countP_cons,eq,a,b] at ih ⊢ <;> omega

/-- Exact number of misses in an outside column, when its center-neighbor
has four neighbors inside the center's neighborhood. -/
theorem outside_column_miss {G : V → V → Prop} {L : List V}
    (nd : L.Nodup) (v z : V) (hv : v∈L) (irr : ¬G v v)
    (back : G z v)
    (outsideSize : (part L (fun w=>¬G v w ∧ w≠v)).length=10)
    (insideDegree : deg G (part L (G v)) z=4) :
    (part (part L (fun w=>¬G v w ∧ w≠v)) (fun w=>¬G z w)).length+
      deg G L z=15 := by
  let O := part L (fun w=>¬G v w ∧ w≠v)
  let C := part L (fun w=>w=v)
  have csize := singleton_part_length nd hv
  change C.length=1 at csize
  have cdeg : deg G C z=1 := by
    rw [deg_sumOn]
    have eq : sumOn C (fun w=>if G z w then 1 else 0)=sumOn C (fun _=>1) := by
      apply sumOn_congr
      intro w hw
      have a : w=v := (part_mem.mp hw).2
      rw [a,if_pos back]
    rw [eq,sumOn_const,csize]
  have split := outside_degree_split (G := G) L v z irr
  change deg G L z=deg G (part L (G v)) z+deg G O z+deg G C z at split
  have p := part_lengths O (G z)
  rw [filter_degree_length] at p
  change O.length=10 at outsideSize
  change (part O (fun w=>¬G z w)).length+deg G L z=15
  omega

/-- Simultaneous outside misses on an actual neighborhood edge are
a subset of that triangle's uniform fourth rows. -/
theorem simultaneous_outside_misses {G : V → V → Prop} {L : List V}
    (nd : L.Nodup) (v x y : V) :
    (part (part L (fun z=>¬G v z ∧ z≠v)) (fun z=>¬G x z ∧ ¬G y z)).length
      ≤Lower.fourRows G L v x y := by
  let O := part L (fun z=>¬G v z ∧ z≠v)
  let M := part O (fun z=>¬G x z ∧ ¬G y z)
  have nodup : M.Nodup := part_nodup (part_nodup nd (fun z=>¬G v z ∧ z≠v)) (fun z=>¬G x z ∧ ¬G y z)
  have sub : ∀ z∈M, z∈part L (Lower.uniformBits G v x y) := by
    intro z hz
    have a := part_mem.mp hz
    have b := part_mem.mp a.1
    have c := a.2
    have d := b.2.1
    apply part_mem.mpr
    refine ⟨b.1,?_⟩
    unfold Lower.uniformBits
    simp [d,c.1,c.2]
  have h := subset_length nodup sub
  change M.length≤Lower.fourRows G L v x y
  simpa only [Lower.fourRows,part_length] using h

/-- Degree-sum-35 ordinary columns cannot have simultaneous misses;
degree-sum-34 special columns allow at most one. -/
theorem outside_overlap_cap {G : V → V → Prop} {L : List V}
    (len : L.length=23) (nd : L.Nodup) (old : ∀ x y, G x y → Book G 4 x y)
    {v x y : V} (a : G v x) (b : G x y) (c : G y v) :
    let overlap := (part (part L (fun z=>¬G v z ∧ z≠v)) (fun z=>¬G x z ∧ ¬G y z)).length
    (deg G L v+deg G L x+deg G L y=35 → overlap=0) ∧
    (34≤deg G L v+deg G L x+deg G L y → overlap≤1) := by
  have a' := simultaneous_outside_misses (G := G) nd v x y
  constructor
  · intro h
    have z := ((triangle_cap23 (G := G) len nd old a b c).2 h).2.2.2
    omega
  · intro h
    have z := uniform_fourth_one (G := G) len nd old a b c h
    omega

/-- For an outside high vertex, its high-degree sum is the high-outside
degree plus six minus its missed positions in the six high neighbors. -/
theorem outside_high_degree_miss {G : V → V → Prop} (H : List V)
    (sym : ∀ {x y}, G x y → G y x) (v w : V) (non : ¬G v w)
    (size : (part H (G v)).length=6) :
    deg G (part H (fun z=>¬G v z ∧ z≠v)) w+6=
      deg G H w+(part (part H (G v)) (fun z=>¬G w z)).length := by
  have e := outside_degree_eq (G := G) H sym v w non
  have a := part_lengths (part H (G v)) (G w)
  rw [filter_degree_length,size] at a
  omega

/-- For a high neighbor of the center, the high-outside column miss
count determines its total high degree, since the center contributes
one and its high neighborhood contributes zero. -/
theorem high_column_degree_miss {G : V → V → Prop} {H : List V}
    (nd : H.Nodup) (v z : V) (hv : v∈H) (irr : ¬G v v)
    (back : G z v) (indep : deg G (part H (G v)) z=0) :
    (part (part H (fun w=>¬G v w ∧ w≠v)) (fun w=>¬G z w)).length+
      deg G H z=(part H (fun w=>¬G v w ∧ w≠v)).length+1 := by
  let R := part H (fun w=>¬G v w ∧ w≠v)
  let C := part H (fun w=>w=v)
  have csize := singleton_part_length nd hv
  change C.length=1 at csize
  have cdeg : deg G C z=1 := by
    rw [deg_sumOn]
    have eq : sumOn C (fun w=>if G z w then 1 else 0)=sumOn C (fun _=>1) := by
      apply sumOn_congr
      intro w hw
      have a : w=v := (part_mem.mp hw).2
      rw [a,if_pos back]
    rw [eq,sumOn_const,csize]
  have split := outside_degree_split (G := G) H v z irr
  change deg G H z=deg G (part H (G v)) z+deg G R z+deg G C z at split
  have p := part_lengths R (G z)
  rw [filter_degree_length] at p
  change (part R (fun w=>¬G z w)).length+deg G H z=R.length+1
  omega

#print axioms outside_degree_split
#print axioms outside_column_miss
#print axioms simultaneous_outside_misses
#print axioms outside_overlap_cap
#print axioms outside_high_degree_miss
#print axioms high_column_degree_miss
end
end TwentyThreeOutside
end Erdos600
