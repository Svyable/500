import TwentyThreeRosterAllowed

namespace Erdos600
namespace TwentyThreeRoster
noncomputable section
open Classical Seventeen TwentyThree TwentyThreeOutside
variable {V : Type} {G : V → V → Prop} {L : List V}

namespace Roster

/-- Ordinary X–S edges exclude simultaneous misses and the unique lower
degree-ten column permits at most one, using the same actual outside list. -/
theorem overlap_bill (f : Roster G L) (len : L.length=23) (nd : L.Nodup)
    (sym : ∀ {x y},G x y→G y x) (old : ∀ x y,G x y→Book G 4 x y)
    {x s : V} (hx : x∈f.X) (hs : s∈f.S) (e : G x s) :
    let M := (part f.O (fun z=>¬G x z ∧ ¬G s z)).length
    (deg G L s=11 → M=0) ∧ M≤1 := by
  have hX := (f.x_mem x).mp hx
  have hS := (f.s_mem s).mp hs
  have dX := (f.high_degrees x (part_mem.mpr ⟨hX.1,hX.2.1⟩)).1
  have dS := f.low_degrees s (part_mem.mpr ⟨hS.1,hS.2.1⟩)
  have h := outside_overlap_cap (G := G) len nd old hX.2.2 e (sym hS.2.2)
  change (deg G L f.v+deg G L x+deg G L s=35 →
      (part (part L (fun z=>¬G f.v z ∧ z≠f.v)) (fun z=>¬G x z ∧ ¬G s z)).length=0) ∧
      (34≤deg G L f.v+deg G L x+deg G L s →
      (part (part L (fun z=>¬G f.v z ∧ z≠f.v)) (fun z=>¬G x z ∧ ¬G s z)).length≤1) at h
  change (deg G L s=11 → (part f.O (fun z=>¬G x z ∧ ¬G s z)).length=0) ∧
    (part f.O (fun z=>¬G x z ∧ ¬G s z)).length≤1
  rw [f.o_count nd]
  have dv := f.center_degree
  exact ⟨fun ds=>h.1 (by omega),h.2 (by omega)⟩

/-- High–high contact imposes the exact high-degree sum floor,
10 in the perfect profile and 11 in the single-ten profile. -/
theorem high_pair_floor (f : Roster G L) (len : L.length=23) (nd : L.Nodup)
    (sym : ∀ {x y},G x y→G y x) (old : ∀ x y,G x y→Book G 4 x y)
    {x y : V} (hx : x∈f.H) (hy : y∈f.H) (e : G x y) :
    24≤deg G f.H x+deg G f.H y+f.K.length+4 := by
  have hx' := (part_mem.mp hx).2
  have hy' := (part_mem.mp hy).2
  exact high_pair_intersection len nd sym old
    (f.high_degrees x hx).1 (f.high_degrees y hy).1 e
    (f.high_saturation x y hx' hy' e)

/-- Low vertices are partitioned into the six low neighbors and the
actual outside low roster; the high center is never counted as low. -/
theorem low_union (f : Roster G L) (nd : L.Nodup) (p : V→Prop) :
    (part f.K p).length=(part f.S p).length+(part f.T p).length := by
  let K := f.K
  let S0 := part K (G f.v)
  let T0 := part K (fun z=>¬G f.v z)
  have tc : ∀ z,z∈f.T↔z∈T0 := by
    intro z
    change z∈f.T ↔ z∈part (part L (fun z=>¬12≤deg G L z)) (fun z=>¬G f.v z)
    rw [f.t_mem,part_mem,part_mem]
    constructor
    · intro h; exact ⟨⟨h.1,h.2.1⟩,h.2.2.1⟩
    · intro h
      refine ⟨h.1.1,h.1.2,h.2,?_⟩
      intro e
      subst z
      exact h.1.2 f.center_high
  have s0 := part_count_transport (f.s_nd nd) (part_nodup (part_nodup nd _) _)
    (fun z=>f.s_perm.mem_iff) p
  have t0 := part_count_transport (f.t_nd nd) (part_nodup (part_nodup nd _) _) tc p
  change (part f.S p).length=(part S0 p).length at s0
  change (part f.T p).length=(part T0 p).length at t0
  rw [s0,t0]
  change (part K p).length=(part S0 p).length+(part T0 p).length
  have a := part_length_congr K (p := p) (q := fun z=>(G f.v z ∧ p z) ∨ (¬G f.v z ∧ p z))
    (by intro z _; by_cases e : G f.v z <;> simp [e])
  have b := part_or_length K (fun z=>G f.v z ∧ p z) (fun z=>¬G f.v z ∧ p z)
    (by intro z _ h; exact h.2.1 h.1.1)
  have qS : (part S0 p).length=(part K (fun z=>G f.v z ∧ p z)).length := by
    apply Nat.le_antisymm
    · exact subset_length (part_nodup (part_nodup (part_nodup nd _) _) _)
        (fun z hz=>by simpa only [S0,part_mem,and_assoc] using hz)
    · exact subset_length (part_nodup (part_nodup nd _) _)
        (fun z hz=>by simpa only [S0,part_mem,and_assoc] using hz)
  have qT : (part T0 p).length=(part K (fun z=>¬G f.v z ∧ p z)).length := by
    apply Nat.le_antisymm
    · exact subset_length (part_nodup (part_nodup (part_nodup nd _) _) _)
        (fun z hz=>by simpa only [T0,part_mem,and_assoc] using hz)
    · exact subset_length (part_nodup (part_nodup nd _) _)
        (fun z hz=>by simpa only [T0,part_mem,and_assoc] using hz)
  rw [qS,qT,←b,←a]

/-- The high row misses at most the number of low outside vertices in the
six low-neighbor columns; the high degree cap is load-bearing. -/
theorem high_y_cap (f : Roster G L) (nd : L.Nodup) (w : V) (hw : w∈f.R) :
    (part f.S (fun z=>¬G w z)).length≤f.T.length := by
  have h := (f.r_mem w).mp hw
  have d := f.high_degrees w (part_mem.mpr ⟨h.1,h.2.1⟩)
  change deg G L w=12 ∧ 4≤deg G f.H w ∧ deg G f.H w≤6 ∧
    (f.K.length=9 → 5≤deg G f.H w) at d
  have a := low_union f nd (G w)
  rw [filter_degree_length,filter_degree_length,filter_degree_length] at a
  have p := deg_partition G L (fun z=>12≤deg G L z) w
  change deg G f.H w+deg G f.K w=deg G L w at p
  have b := part_lengths f.S (G w)
  rw [filter_degree_length,f.ns] at b
  have cap := degree_le_length G f.T w
  omega

end Roster
#print axioms Roster.overlap_bill
#print axioms Roster.high_pair_floor
#print axioms Roster.low_union
#print axioms Roster.high_y_cap

end
end TwentyThreeRoster
end Erdos600
