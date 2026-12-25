import TwentyThreeRoster

namespace Erdos600
namespace TwentyThreeRoster
noncomputable section
open Classical Seventeen TwentyThree TwentyThreeMasks TwentyThreeCycle
open TwentyThreeOutside
variable {V : Type} {G : V → V → Prop} {L : List V}

namespace Roster

def H (_f : Roster G L) : List V := part L (fun z=>12≤deg G L z)
def K (_f : Roster G L) : List V := part L (fun z=>¬12≤deg G L z)
def N (f : Roster G L) : List V := f.X++f.S
def O (f : Roster G L) : List V := f.R++f.T

theorem x_mem (f : Roster G L) (x : V) :
    x∈f.X ↔ x∈L ∧ 12≤deg G L x ∧ G f.v x := by
  rw [← f.x_perm.mem_iff]
  simp only [part_mem,and_assoc]

theorem s_mem (f : Roster G L) (x : V) :
    x∈f.S ↔ x∈L ∧ ¬12≤deg G L x ∧ G f.v x := by
  rw [f.s_perm.mem_iff]
  simp only [part_mem,and_assoc]

theorem r_mem (f : Roster G L) (x : V) :
    x∈f.R ↔ x∈L ∧ 12≤deg G L x ∧ ¬G f.v x ∧ x≠f.v := by
  rw [f.r_eq]
  simp only [part_mem,and_assoc]

theorem t_mem (f : Roster G L) (x : V) :
    x∈f.T ↔ x∈L ∧ ¬12≤deg G L x ∧ ¬G f.v x ∧ x≠f.v := by
  rw [f.t_eq]
  simp only [part_mem,and_assoc]

theorem n_mem (f : Roster G L) (x : V) : x∈f.N ↔ x∈L ∧ G f.v x := by
  unfold N
  rw [List.mem_append,f.x_mem,f.s_mem]
  by_cases h : 12≤deg G L x <;> simp [h]

theorem o_mem (f : Roster G L) (x : V) :
    x∈f.O ↔ x∈L ∧ ¬G f.v x ∧ x≠f.v := by
  unfold O
  rw [List.mem_append,f.r_mem,f.t_mem]
  by_cases h : 12≤deg G L x <;> simp [h]

theorem x_nd (f : Roster G L) (nd : L.Nodup) : f.X.Nodup :=
  f.x_perm.nodup_iff.mp (part_nodup (part_nodup nd _) _)

theorem s_nd (f : Roster G L) (nd : L.Nodup) : f.S.Nodup :=
  f.s_perm.nodup_iff.mpr (part_nodup (part_nodup nd _) _)

theorem r_nd (f : Roster G L) (nd : L.Nodup) : f.R.Nodup := by
  rw [f.r_eq]
  exact part_nodup (part_nodup nd _) _

theorem t_nd (f : Roster G L) (nd : L.Nodup) : f.T.Nodup := by
  rw [f.t_eq]
  exact part_nodup (part_nodup nd _) _

private theorem append_nd {A B : List V} (ha : A.Nodup) (hb : B.Nodup)
    (dis : ∀ x∈A,x∉B) : (A++B).Nodup := by
  induction A with
  | nil => exact hb
  | cons x A ih =>
    have h := List.nodup_cons.mp ha
    apply List.nodup_cons.mpr
    refine ⟨?_,ih h.2 (fun z hz=>dis z (by simp [hz]))⟩
    intro e
    rcases List.mem_append.mp e with e|e
    · exact h.1 e
    · exact dis x (by simp) e

theorem n_nd (f : Roster G L) (nd : L.Nodup) : f.N.Nodup :=
  append_nd (f.x_nd nd) (f.s_nd nd) (fun x hx hs=>
    (f.s_mem x |>.mp hs).2.1 (f.x_mem x |>.mp hx).2.1)

theorem o_nd (f : Roster G L) (nd : L.Nodup) : f.O.Nodup :=
  append_nd (f.r_nd nd) (f.t_nd nd) (fun x hx hs=>
    (f.t_mem x |>.mp hs).2.1 (f.r_mem x |>.mp hx).2.1)

theorem n_len (f : Roster G L) : f.N.length=12 := by
  simp [N,f.nx,f.ns]

theorem o_len (f : Roster G L) : f.O.length=10 := by
  unfold O
  rw [List.length_append]
  rcases f.profile with h|h <;> omega

theorem n_count (f : Roster G L) (nd : L.Nodup) (p : V → Prop) :
    (part f.N p).length=(part (part L (G f.v)) p).length :=
  part_count_transport (f.n_nd nd) (part_nodup nd _) (fun x=> (f.n_mem x).trans part_mem.symm) p

theorem o_count (f : Roster G L) (nd : L.Nodup) (p : V → Prop) :
    (part f.O p).length=(part (part L (fun z=>¬G f.v z ∧ z≠f.v)) p).length :=
  part_count_transport (f.o_nd nd) (part_nodup nd _) (fun x=>by rw [f.o_mem,part_mem]) p

private theorem countTrue (A : List V) : (part A (fun _=>True)).length=A.length := by
  induction A with
  | nil => rfl
  | cons x A ih => simp [part,List.filter_cons] at ih ⊢ <;> omega

theorem n_degree (f : Roster G L) (nd : L.Nodup) (z : V) :
    deg G f.N z=deg G (part L (G f.v)) z := by
  rw [←filter_degree_length,←filter_degree_length]
  exact f.n_count nd (G z)

theorem o_degree (f : Roster G L) (nd : L.Nodup) (z : V) :
    deg G f.O z=deg G (part L (fun w=>¬G f.v w ∧ w≠f.v)) z := by
  rw [←filter_degree_length,←filter_degree_length]
  exact f.o_count nd (G z)

private theorem append_degree (A B : List V) (z : V) :
    deg G (A++B) z=deg G A z+deg G B z := by
  simp [deg,List.countP_append]

/-- Every actual neighborhood vertex has four neighbors within the
normalized neighborhood, independently of how its labels were sorted. -/
theorem n_internal_degree (f : Roster G L) (len : L.length=23) (nd : L.Nodup)
    (sym : ∀ {x y},G x y→G y x) (old : ∀ x y,G x y→Book G 4 x y)
    (z : V) (hz : z∈f.N) : deg G f.N z=4 := by
  let X0 := part (part L (fun x=>12≤deg G L x)) (G f.v)
  let S0 := part (part L (fun x=>¬12≤deg G L x)) (G f.v)
  have h := high_six_neighborhood (G := G) len nd sym old f.high_saturation f.v
    f.center_degree f.center_six
  change X0.length=6 ∧ S0.length=6 ∧
    (∀ x∈X0,deg G X0 x=0 ∧ deg G S0 x=4) ∧
    (∀ s∈S0,deg G X0 s=4 ∧ deg G S0 s=0) at h
  have px : deg G f.X z=deg G X0 z :=
    degree_transport (f.x_nd nd) (part_nodup (part_nodup nd _) _)
      (fun x=>f.x_perm.mem_iff.symm) z
  have ps : deg G f.S z=deg G S0 z :=
    degree_transport (f.s_nd nd) (part_nodup (part_nodup nd _) _)
      (fun x=>f.s_perm.mem_iff) z
  change z∈f.X++f.S at hz
  change deg G (f.X++f.S) z=4
  rw [append_degree,px,ps]
  rcases List.mem_append.mp hz with hx|hs
  · have p := h.2.2.1 z (f.x_perm.mem_iff.mpr hx)
    omega
  · have p := h.2.2.2 z (f.s_perm.mem_iff.mp hs)
    omega

/-- All normalized outside columns have precisely three, four or five misses,
as certified by the total degree of their actual vertex. -/
theorem column_miss (f : Roster G L) (len : L.length=23) (nd : L.Nodup)
    (all : ∀ x,x∈L) (irr : ∀ x,¬G x x) (sym : ∀ {x y},G x y→G y x)
    (old : ∀ x y,G x y→Book G 4 x y) (z : V) (hz : z∈f.N) :
    (part f.O (fun w=>¬G z w)).length+deg G L z=15 := by
  have inside := f.n_degree nd z
  rw [f.n_internal_degree len nd sym old z hz] at inside
  have nb := (f.n_mem z).mp hz
  have os := f.o_count nd (fun _=>True)
  rw [countTrue,countTrue,f.o_len] at os
  have hlen' : (part L (fun w=>¬G f.v w ∧ w≠f.v)).length=10 := os.symm
  rw [f.o_count nd]
  exact outside_column_miss nd f.v z (all f.v) (irr f.v) (sym nb.2) hlen' inside.symm

/-- Outside row degree is the sum of its missing neighborhood coordinates
plus its total graph degree, less twelve. -/
theorem row_miss (f : Roster G L) (nd : L.Nodup)
    (sym : ∀ {x y},G x y→G y x) (w : V) (hw : w∈f.O) :
    deg G f.O w+12=deg G L w+(part f.N (fun z=>¬G w z)).length := by
  have hlen : (part L (G f.v)).length=12 := by
    have h := f.n_count nd (fun _=>True)
    rw [countTrue,countTrue,f.n_len] at h
    exact h.symm
  rw [f.o_degree nd,f.n_count nd]
  exact outside_miss_degree L sym f.v w (f.o_mem w |>.mp hw).2.1 hlen

end Roster

#print axioms Roster.x_mem
#print axioms Roster.n_count
#print axioms Roster.o_count
#print axioms Roster.n_internal_degree
#print axioms Roster.column_miss
#print axioms Roster.row_miss

end
end TwentyThreeRoster
end Erdos600
