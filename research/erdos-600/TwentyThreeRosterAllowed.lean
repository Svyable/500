import TwentyThreeRosterLedger

namespace Erdos600
namespace TwentyThreeRoster
noncomputable section
open Classical Seventeen TwentyThree TwentyThreeMasks TwentyThreeCycle TwentyThreeOutside
variable {V : Type} {G : V → V → Prop} {L : List V}

namespace Roster

/-- Local necessary condition for an allowable edge between outside rows,
on the actual normalized neighbor list. -/
def allowed (f : Roster G L) (x y : V) : Prop :=
  x≠y ∧ Lower.pg G f.N x y≤4 ∧
    (12≤deg G L x → 12≤deg G L y → Lower.pg G f.X x y=0) ∧
    ∀ z∈f.N, Page G x y z →
      Lower.pg G f.N x z<4 ∧ Lower.pg G f.N y z<4

theorem page_n (f : Roster G L) (nd : L.Nodup) (x y : V) :
    Lower.pg G f.N x y=Lower.pg G (part L (G f.v)) x y := by
  have a := f.n_count nd (Page G x y)
  simpa only [part_length] using a

theorem actual_edge_allowed (f : Roster G L) (len : L.length=23)
    (nd : L.Nodup) (all : ∀ x,x∈L) (irr : ∀ x,¬G x x)
    (sym : ∀ {x y},G x y→G y x) (old : ∀ x y,G x y→Book G 4 x y)
    {x y : V} (hx : x∈f.O) (hy : y∈f.O) (e : G x y) :
    f.allowed x y := by
  have ne : x≠y := by intro eq; subst y; exact irr x e
  have cap := page_cap (G := G) nd old e
  have mono := page_mono_part G L (G f.v) x y
  rw [←f.page_n nd] at mono
  refine ⟨ne,by omega,?_,?_⟩
  · intro hxh hyh
    have z := high_pages_low (G := G) len nd sym old hxh hyh e
    have sub : ∀ w∈part f.X (Page G x y),
        w∈part (part L (fun z=>12≤deg G L z)) (Page G x y) := by
      intro w hw
      obtain ⟨ha,hb⟩ := part_mem.mp hw
      have h := (f.x_mem w).mp ha
      exact part_mem.mpr ⟨part_mem.mpr ⟨h.1,h.2.1⟩,hb⟩
    have le := subset_length (part_nodup (f.x_nd nd) _) sub
    simp only [part_length] at le
    change Lower.pg G f.X x y≤Lower.pg G (part L (fun z=>12≤deg G L z)) x y at le
    omega
  · intro z hz hp
    have monoX := page_mono_part G L (G f.v) x z
    have monoY := page_mono_part G L (G f.v) y z
    rw [←f.page_n nd] at monoX monoY
    have capX := page_cap (G := G) nd old hp.1
    have capY := page_cap (G := G) nd old hp.2
    have hxy := (f.o_mem x).mp hx
    have hyx := (f.o_mem y).mp hy
    have fx : Page G x z y := ⟨e,sym hp.2⟩
    have fy : Page G y z x := ⟨sym e,sym hp.1⟩
    constructor
    · by_cases hi : Lower.pg G f.N x z<4
      · exact hi
      exfalso
      have eq : Lower.pg G (part L (G f.v)) x z=4 := by
        rw [←f.page_n nd]; omega
      exact saturated_inside_forbids_outside_page nd all old f.v x z y hp.1 hyx.2.1 eq fx
    · by_cases hi : Lower.pg G f.N y z<4
      · exact hi
      exfalso
      have eq : Lower.pg G (part L (G f.v)) y z=4 := by
        rw [←f.page_n nd]; omega
      exact saturated_inside_forbids_outside_page nd all old f.v y z x hp.2 hxy.2.1 eq fy

/-- The true outside degree is paid by local allowed-edge capacity. -/
theorem outside_allowed_degree (f : Roster G L) (len : L.length=23)
    (nd : L.Nodup) (all : ∀ x,x∈L) (irr : ∀ x,¬G x x)
    (sym : ∀ {x y},G x y→G y x) (old : ∀ x y,G x y→Book G 4 x y)
    (w : V) (hw : w∈f.O) :
    deg G f.O w≤(part f.O (f.allowed w)).length := by
  rw [←filter_degree_length]
  exact subset_length (part_nodup (f.o_nd nd) _) (fun z hz=>
    let h := part_mem.mp hz
    part_mem.mpr ⟨h.1,f.actual_edge_allowed len nd all irr sym old hw h.1 h.2⟩)

/-- The analogous high-outside capacity is independent of low-row payments. -/
theorem outside_high_allowed_degree (f : Roster G L) (len : L.length=23)
    (nd : L.Nodup) (all : ∀ x,x∈L) (irr : ∀ x,¬G x x)
    (sym : ∀ {x y},G x y→G y x) (old : ∀ x y,G x y→Book G 4 x y)
    (w : V) (hw : w∈f.R) :
    deg G f.R w≤(part f.R (f.allowed w)).length := by
  rw [←filter_degree_length]
  exact subset_length (part_nodup (f.r_nd nd) _) (fun z hz=>
    let h := part_mem.mp hz
    part_mem.mpr ⟨h.1,f.actual_edge_allowed len nd all irr sym old
      (List.mem_append.mpr (Or.inl hw)) (List.mem_append.mpr (Or.inl h.1)) h.2⟩)

/-- The high-outside row's missed high-neighborhood coordinates determine
its total high degree. -/
theorem high_row_count (f : Roster G L) (nd : L.Nodup)
    (sym : ∀ {x y},G x y→G y x) (w : V) (hw : w∈f.R) :
    deg G f.R w+6=deg G f.H w+(part f.X (fun z=>¬G w z)).length := by
  have h := (f.r_mem w).mp hw
  have nx := f.x_perm.length_eq
  rw [f.nx] at nx
  have eq := outside_high_degree_miss (G := G) f.H sym f.v w h.2.2.1 nx
  have px := part_count_transport (f.x_nd nd) (part_nodup (part_nodup nd _) _)
      (fun x=>f.x_perm.mem_iff.symm) (fun z=>¬G w z)
  change (part f.X (fun z=>¬G w z)).length=
    (part (part f.H (G f.v)) (fun z=>¬G w z)).length at px
  rw [←px] at eq
  change deg G f.R w+6=_
  rw [f.r_eq]
  exact eq

/-- The high-neighborhood column's outside misses determine its total high degree. -/
theorem high_column_count (f : Roster G L) (len : L.length=23) (nd : L.Nodup)
    (all : ∀ x,x∈L) (irr : ∀ x,¬G x x) (sym : ∀ {x y},G x y→G y x)
    (old : ∀ x y,G x y→Book G 4 x y) (z : V) (hz : z∈f.X) :
    (part f.R (fun w=>¬G z w)).length+deg G f.H z=f.R.length+1 := by
  have h := (f.x_mem z).mp hz
  have hv : f.v∈f.H := part_mem.mpr ⟨all f.v,f.center_high⟩
  have hnb := high_six_neighborhood (G := G) len nd sym old f.high_saturation f.v
    f.center_degree f.center_six
  have hi := (hnb.2.2.1 z (f.x_perm.mem_iff.mpr hz)).1
  rw [f.r_eq]
  exact high_column_degree_miss (G := G) (part_nodup nd _) f.v z hv (irr f.v) (sym h.2.2) hi

end Roster

#print axioms Roster.actual_edge_allowed
#print axioms Roster.outside_allowed_degree
#print axioms Roster.outside_high_allowed_degree
#print axioms Roster.high_row_count
#print axioms Roster.high_column_count

end
end TwentyThreeRoster
end Erdos600
