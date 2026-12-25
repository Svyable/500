import TwentyThreeMaskTransport

namespace Erdos600
namespace TwentyThreeMaskTransport
open Classical Seventeen TwentyThree TwentyThreeMasks TwentyThreeCycle TwentyThreeFinite
open TwentyThreeRoster
noncomputable section
variable {V : Type} {G : V→V→Prop} {L : List V}

/-- A normalized column count is precisely the number of actual missing
edges to that vertex in the specified outside list. -/
theorem column_mask_count (f : Roster G L) (A : List V) (j : Nat) (hj : j<12) :
    misses (A.map (rowMask f)) j =
      (part A (fun w=>¬G w (f.N.get ⟨j,by rw [f.n_len];exact hj⟩))).length := by
  induction A with
  | nil => rfl
  | cons w A ih =>
    unfold misses at ih ⊢
    simp only [List.map_cons,List.sum_cons]
    rw [rowMask_bit f w j hj,ih]
    let z := f.N.get ⟨j,by rw [f.n_len];exact hj⟩
    change boolNum (decide (¬G w z)) + (part A (fun v=>¬G v z)).length = (part (w::A) (fun v=>¬G v z)).length
    by_cases e : G w z <;> simp [part,boolNum,List.filter_cons,e,Nat.add_comm]

theorem column_mask_count_sym (f : Roster G L) (sym : ∀ {x y},G x y→G y x)
    (A : List V) (j : Nat) (hj : j<12) :
    misses (A.map (rowMask f)) j =
      (part A (fun w=>¬G (f.N.get ⟨j,by rw [f.n_len];exact hj⟩) w)).length := by
  rw [column_mask_count f A j hj]
  exact part_length_congr A (fun w _=>⟨fun h e=>h (sym e),fun h e=>h (sym e)⟩)

/-- Component type projections are genuine high and low miss counts. -/
theorem row_type_x (f : Roster G L) (w : V) :
    rowType (rowMask f w)/10=(part f.X (fun z=>¬G w z)).length := by
  rw [rowMask_type]
  have b := part_lengths f.S (G w)
  rw [f.ns] at b
  omega

theorem row_type_y (f : Roster G L) (w : V) :
    rowType (rowMask f w)%10=(part f.S (fun z=>¬G w z)).length := by
  rw [rowMask_type]
  have b := part_lengths f.S (G w)
  rw [f.ns] at b
  omega

private theorem miss_indicator (A : List V) (w : V) :
    (part A (fun z=>¬G w z)).length=sumOn A (fun z=>if ¬G w z then 1 else 0) := by
  rw [part_length]
  induction A with
  | nil => rfl
  | cons a A ih =>
    by_cases e : G w a <;>
      simp [Lower.cnt,sumOn,List.countP_cons,e] at ih ⊢ <;> omega

/-- Total high/low miss populations can be billed by columns, rather than
by a guessed distribution of row types. -/
theorem total_xsum (f : Roster G L) (A : List V) (sym : ∀ {x y},G x y→G y x) :
    xsum ((A.map (rowMask f)).map rowType)=sumOn f.X (fun z=>
      (part A (fun w=>¬G z w)).length) := by
  unfold xsum
  rw [List.map_map,List.map_map]
  change sumOn A (fun w=>rowType (rowMask f w)/10)=_
  have h : sumOn A (fun w=>rowType (rowMask f w)/10)=
      sumOn A (fun w=>sumOn f.X (fun z=>if ¬G w z then 1 else 0)) := by
    apply sumOn_congr
    intro w _
    rw [row_type_x,miss_indicator]
  rw [h,sumOn_swap]
  apply sumOn_congr
  intro z _
  rw [miss_indicator]
  apply sumOn_congr
  intro w _
  by_cases e : G z w
  · simp [e,sym e]
  · have n : ¬G w z := fun q=>e (sym q)
    simp [e,n]

theorem total_ysum (f : Roster G L) (A : List V) (sym : ∀ {x y},G x y→G y x) :
    ysum ((A.map (rowMask f)).map rowType)=sumOn f.S (fun z=>
      (part A (fun w=>¬G z w)).length) := by
  unfold ysum
  rw [List.map_map,List.map_map]
  change sumOn A (fun w=>rowType (rowMask f w)%10)=_
  have h : sumOn A (fun w=>rowType (rowMask f w)%10)=
      sumOn A (fun w=>sumOn f.S (fun z=>if ¬G w z then 1 else 0)) := by
    apply sumOn_congr
    intro w _
    rw [row_type_y,miss_indicator]
  rw [h,sumOn_swap]
  apply sumOn_congr
  intro z _
  rw [miss_indicator]
  apply sumOn_congr
  intro w _
  by_cases e : G z w
  · simp [e,sym e]
  · have n : ¬G w z := fun q=>e (sym q)
    simp [e,n]

/-- Every actual outer roster has exactly eighteen high-column misses. -/
theorem actual_x_total (f : Roster G L) (len : L.length=23) (nd : L.Nodup)
    (all : ∀ x,x∈L) (irr : ∀ x,¬G x x)
    (sym : ∀ {x y},G x y→G y x) (old : ∀ x y,G x y→Book G 4 x y) :
    xsum ((f.O.map (rowMask f)).map rowType)=18 := by
  rw [total_xsum f f.O sym]
  have h : sumOn f.X (fun z=>(part f.O (fun w=>¬G z w)).length)=
      sumOn f.X (fun _=>3) := by
    apply sumOn_congr
    intro z hz
    have d := (f.high_degrees z (part_mem.mpr
      ⟨(f.x_mem z |>.mp hz).1,(f.x_mem z |>.mp hz).2.1⟩)).1
    have bill := f.column_miss len nd all irr sym old z
      (List.mem_append.mpr (Or.inl hz))
    omega
  rw [h,sumOn_const,f.nx]

/-- The low-column miss count is 24 plus the number of degree-ten
vertices inside the normalized low neighborhood (zero or one). -/
theorem actual_y_total (f : Roster G L) (len : L.length=23) (nd : L.Nodup)
    (all : ∀ x,x∈L) (irr : ∀ x,¬G x x)
    (sym : ∀ {x y},G x y→G y x) (old : ∀ x y,G x y→Book G 4 x y) :
    ysum ((f.O.map (rowMask f)).map rowType)=
      24+(part f.S (fun z=>deg G L z=10)).length := by
  rw [total_ysum f f.O sym]
  have h : sumOn f.S (fun z=>(part f.O (fun w=>¬G z w)).length)=
      sumOn f.S (fun z=>4+(if deg G L z=10 then 1 else 0)) := by
    apply sumOn_congr
    intro z hz
    have d := f.low_degrees z (part_mem.mpr
      ⟨(f.s_mem z |>.mp hz).1,(f.s_mem z |>.mp hz).2.1⟩)
    have bill := f.column_miss len nd all irr sym old z
      (List.mem_append.mpr (Or.inr hz))
    rcases d with d|d <;> simp [d] <;> omega
  rw [h,sumOn_add,sumOn_const,f.ns]
  have c : sumOn f.S (fun z=>if deg G L z=10 then 1 else 0)=
      (part f.S (fun z=>deg G L z=10)).length := by
    induction f.S with
    | nil => rfl
    | cons z zs ih =>
      by_cases e : deg G L z=10 <;>
        simp [part,sumOn,List.filter_cons,e] at ih ⊢ <;> omega
  rw [c]

#print axioms column_mask_count
#print axioms row_type_x
#print axioms row_type_y
#print axioms total_xsum
#print axioms total_ysum
#print axioms actual_x_total
#print axioms actual_y_total

end
end Erdos600.TwentyThreeMaskTransport
