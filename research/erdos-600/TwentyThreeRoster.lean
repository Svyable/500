import TwentyThreeProfile
import TwentyThreeRelabel
import TwentyThreeOutside

namespace Erdos600
namespace TwentyThreeRoster

open Classical Seventeen TwentyThree TwentyThreeMasks TwentyThreeCycle
open TwentyThreeRelabel TwentyThreeOutside
noncomputable section
variable {V : Type}

/-- Actual three-way partition, including the center only where it belongs. -/
theorem outer_partition_length (G : V → V → Prop) (A : List V)
    (v : V) (irr : ¬G v v) :
    (part A (G v)).length +
      (part A (fun z=>¬G v z ∧ z≠v)).length +
      (part A (fun z=>z=v)).length=A.length := by
  induction A with
  | nil => rfl
  | cons x A ih =>
    by_cases eq : x=v
    · subst x
      simp [part,List.filter_cons,irr] at ih ⊢ <;> omega
    by_cases e : G v x <;>
      simp [part,List.filter_cons,eq,e] at ih ⊢ <;> omega

/-- Predicates on actual vertex lists determine their lengths independently
of how the lists are ordered, provided the vertices are not repeated. -/
theorem part_count_transport {A B : List V} (nda : A.Nodup) (ndb : B.Nodup)
    (h : ∀ x, x∈A ↔ x∈B) (p : V → Prop) :
    (part A p).length=(part B p).length := by
  apply Nat.le_antisymm
  · exact subset_length (part_nodup nda p) (fun x hx=>part_mem.mpr
      ⟨(h x).mp (part_mem.mp hx).1,(part_mem.mp hx).2⟩)
  · exact subset_length (part_nodup ndb p) (fun x hx=>part_mem.mpr
      ⟨(h x).mpr (part_mem.mp hx).1,(part_mem.mp hx).2⟩)

theorem degree_transport {G : V → V → Prop} {A B : List V}
    (nda : A.Nodup) (ndb : B.Nodup) (h : ∀ x,x∈A↔x∈B) (z : V) :
    deg G A z=deg G B z := by
  rw [←filter_degree_length,←filter_degree_length]
  exact part_count_transport nda ndb h (G z)

/-- A normalized roster is tied to the actual graph: X,S are the six
high/low neighbors after canonical column permutation; R,T are exactly
the high/low outside vertices (not independent mask choices). -/
structure Roster (G : V → V → Prop) (L : List V) where
  v : V
  X : List V
  S : List V
  R : List V
  T : List V
  k : Fin 4
  center_high : 12≤deg G L v
  center_degree : deg G L v=12
  center_six : deg G (part L (fun z=>12≤deg G L z)) v=6
  x_perm : List.Perm (part (part L (fun z=>12≤deg G L z)) (G v)) X
  s_perm : List.Perm S (part (part L (fun z=>¬12≤deg G L z)) (G v))
  r_eq : R=part (part L (fun z=>12≤deg G L z)) (fun z=>¬G v z ∧ z≠v)
  t_eq : T=part (part L (fun z=>¬12≤deg G L z)) (fun z=>¬G v z ∧ z≠v)
  nx : X.length=6
  ns : S.length=6
  canonical_rows : X.map (missingMask G S)=(canonical[k.val]?).getD []
  profile :
    (R.length=6 ∧ T.length=4 ∧
      (part L (fun z=>¬12≤deg G L z)).length=10 ∧
      num (L.map (deg G L)) 10=0) ∨
    (R.length=7 ∧ T.length=3 ∧
      (part L (fun z=>¬12≤deg G L z)).length=9 ∧
      num (L.map (deg G L)) 10=1)
  high_degrees : ∀ x∈part L (fun z=>12≤deg G L z),
    deg G L x=12 ∧
    4≤deg G (part L (fun z=>12≤deg G L z)) x ∧
    deg G (part L (fun z=>12≤deg G L z)) x≤6 ∧
    ((part L (fun z=>¬12≤deg G L z)).length=9 →
      5≤deg G (part L (fun z=>12≤deg G L z)) x)
  low_degrees : ∀ x∈part L (fun z=>¬12≤deg G L z),
    deg G L x=10 ∨ deg G L x=11
  high_saturation : ∀ x y,12≤deg G L x →12≤deg G L y →
    G x y → Lower.pg G L x y=4

/-- Every actual cap-four graph supplies the full normalized roster
with outer lengths exactly 6+4 or 7+3 and the genuine low degree flags. -/
theorem actual_roster {G : V → V → Prop} {L : List V}
    (len : L.length=23) (nd : L.Nodup) (all : ∀ x,x∈L)
    (irr : ∀ x,¬G x x) (sym : ∀ {x y},G x y→G y x)
    (old : ∀ x y,G x y→Book G 4 x y) (edges : arcs G L=266) :
    Nonempty (Roster G L) := by
  let d := deg G L
  let H := part L (fun z=>12≤d z)
  let K := part L (fun z=>¬12≤d z)
  let ds := L.map d
  have core := actual_high_core (G := G) len nd all irr sym old edges
  change num ds 9=0 ∧
    ((H.length=13 ∧ K.length=10 ∧ num ds 10=0) ∨
      (H.length=14 ∧ K.length=9 ∧ num ds 10=1)) ∧
    (∀ x∈H,d x=12 ∧ 4≤deg G H x ∧ deg G H x≤6 ∧
      (K.length=9 →5≤deg G H x)) ∧
    (∀ x y,12≤d x→12≤d y→G x y→Lower.pg G L x y=4) ∧
    ∃ v∈H,deg G H v=6 at core
  obtain ⟨n9,profile,highdeg,hsat,v,hv,six⟩ := core
  have dv := (highdeg v hv).1
  have hvhigh := (part_mem.mp hv).2
  let X0 := part H (G v)
  let S0 := part K (G v)
  let R := part H (fun z=>¬G v z ∧ z≠v)
  let T := part K (fun z=>¬G v z ∧ z≠v)
  have nb := high_six_neighborhood (G := G) len nd sym old hsat v dv six
  change X0.length=6 ∧ S0.length=6 ∧
    (∀ x∈X0,deg G X0 x=0 ∧ deg G S0 x=4) ∧
    (∀ s∈S0,deg G X0 s=4 ∧ deg G S0 s=0) at nb
  obtain ⟨nx0,ns0,xrow,srow⟩ := nb
  obtain ⟨X,S,k,px,ps,hc⟩ := actual_normalized_lists X0 S0 nx0 ns0 sym
    (fun x hx=>(xrow x hx).2) (fun s hs=>(srow s hs).1)
  have nX : X.length=6 := by have := px.length_eq; omega
  have nS : S.length=6 := by have := ps.length_eq; omega
  have singH := singleton_part_length (part_nodup nd (fun z=>12≤d z)) hv
  change (part H (fun z=>z=v)).length=1 at singH
  have singK : (part K (fun z=>z=v)).length=0 := by
    cases eq : part K (fun z=>z=v) with
    | nil => rfl
    | cons z zs =>
      have hz : z∈part K (fun z=>z=v) := by rw [eq]; simp
      obtain ⟨hz,hzv⟩ := part_mem.mp hz
      subst z
      exact False.elim ((part_mem.mp hz).2 hvhigh)
  have outH := outer_partition_length G H v (irr v)
  have outK := outer_partition_length G K v (irr v)
  change X0.length+R.length+(part H (fun z=>z=v)).length=H.length at outH
  change S0.length+T.length+(part K (fun z=>z=v)).length=K.length at outK
  have lowdeg (x : V) (hx : x∈K) : d x=10 ∨ d x=11 := by
    have range := final_actual_degree_range (G := G) len nd all sym old edges x
    change 9≤d x ∧ d x≤12 at range
    have hhi := (part_mem.mp hx).2
    change ¬12≤d x at hhi
    by_cases e : d x=9
    · have m : x∈part L (fun z=>d z=9) := part_mem.mpr ⟨all x,e⟩
      have pos := member_length_pos m
      have count := degree_part_count L d 9
      change (part L (fun z=>d z=9)).length=num ds 9 at count
      omega
    omega
  refine ⟨⟨v,X,S,R,T,k,hvhigh,dv,six,px,ps,rfl,rfl,nX,nS,hc,?_,highdeg,lowdeg,hsat⟩⟩
  rcases profile with h|h
  · exact Or.inl ⟨by omega,by omega,h.2.1,h.2.2⟩
  · exact Or.inr ⟨by omega,by omega,h.2.1,h.2.2⟩

#print axioms outer_partition_length
#print axioms part_count_transport
#print axioms degree_transport
#print axioms actual_roster

end
end TwentyThreeRoster
end Erdos600
