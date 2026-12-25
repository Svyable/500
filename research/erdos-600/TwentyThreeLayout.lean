import TwentyThreeOrdered

namespace Erdos600
namespace TwentyThreeLayout
open Classical Seventeen TwentyThree TwentyThreeMasks TwentyThreeCycle TwentyThreeFinite
open TwentyThreeRoster TwentyThreeMaskTransport TwentyThreeMarker TwentyThreeOrdered
noncomputable section
variable {V : Type} {G : V→V→Prop} {L : List V}

/-- The degree-ten mark is either absent, outside, or a canonical
low-column orbit. This reduces all actual graphs to thirteen scenarios. -/
structure Layout (f : Roster G L) where
  special : Nat
  special_range : special=6 ∨ special=0 ∨ (f.k.val=1 ∧ special=4)
  column_degree : ∀ j : Fin 6,
    deg G L (f.S.get ⟨j.val,by rw [f.ns];exact j.isLt⟩)=
      (if j.val=special then 10 else 11)
  lowTen : (part f.T (fun w=>deg G L w=10)).length=
    if f.R.length=7 ∧ special=6 then 1 else 0
  high6_noSpecial : f.R.length=6 → special=6

theorem low_count (f : Roster G L) (nd : L.Nodup) :
    (part f.S (fun w=>deg G L w=10)).length+
      (part f.T (fun w=>deg G L w=10)).length=
      num (L.map (deg G L)) 10 := by
  rw [←f.low_union nd]
  rw [←degree_part_count]
  apply Nat.le_antisymm
  · exact subset_length (part_nodup (part_nodup nd _) _) (fun z hz=>by
      have a := part_mem.mp hz
      exact part_mem.mpr ⟨(part_mem.mp a.1).1,a.2⟩)
  · exact subset_length (part_nodup nd _) (fun z hz=>by
      have a := part_mem.mp hz
      exact part_mem.mpr ⟨part_mem.mpr ⟨a.1,by have := a.2;omega⟩,a.2⟩)

theorem marker_count (f : Roster G L) :
    (f.S.map (fun w=>decide (deg G L w=10))).countP id=
      (part f.S (fun w=>deg G L w=10)).length := by
  induction f.S with
  | nil => rfl
  | cons w ws ih =>
    by_cases e : deg G L w=10 <;>
      simp [part,List.filter_cons,List.countP_cons,e] at ih ⊢ <;> omega

theorem no_marker_degree (f : Roster G L)
    (h : (part f.S (fun w=>deg G L w=10)).length=0) (j : Fin 6) :
    deg G L (f.S.get ⟨j.val,by rw [f.ns];exact j.isLt⟩)=11 := by
  let w := f.S.get ⟨j.val,by rw [f.ns];exact j.isLt⟩
  have hw : w∈f.S := List.get_mem _ _
  have a := (f.s_mem w).mp hw
  have d := f.low_degrees w (part_mem.mpr ⟨a.1,a.2.1⟩)
  rcases d with d|d
  · have z : w∈part f.S (fun w=>deg G L w=10) := part_mem.mpr ⟨hw,d⟩
    have ne : (part f.S (fun w=>deg G L w=10)).length>0 := by
      cases e : part f.S (fun w=>deg G L w=10) with
      | nil => simp [e] at z
      | cons _ _ => simp
    omega
  · exact d

theorem actual_layout (f : Roster G L) (nd : L.Nodup) :
    ∃ f' : Roster G L, Nonempty (Layout f') := by
  have h := low_count f nd
  rcases f.profile with p|p
  · have hS : (part f.S (fun w=>deg G L w=10)).length=0 := by omega
    have hT : (part f.T (fun w=>deg G L w=10)).length=0 := by omega
    exact ⟨f,⟨{special:=6,special_range:=Or.inl rfl,
      column_degree:=fun j=>by
        rw [if_neg (by have := j.isLt;omega)]
        exact no_marker_degree f hS j,
     
      lowTen:=by simp [p.1,hT],high6_noSpecial:=fun _=>rfl}⟩⟩
  by_cases hS : (part f.S (fun w=>deg G L w=10)).length=0
  · have hT : (part f.T (fun w=>deg G L w=10)).length=1 := by omega
    exact ⟨f,⟨{special:=6,special_range:=Or.inl rfl,
      column_degree:=fun j=>by
        rw [if_neg (by have := j.isLt;omega)]
        exact no_marker_degree f hS j,
     
      lowTen:=by simp [p.1,hT],high6_noSpecial:=fun _=>rfl}⟩⟩
  have one : (part f.S (fun w=>deg G L w=10)).length=1 := by omega
  have hT : (part f.T (fun w=>deg G L w=10)).length=0 := by omega
  obtain ⟨f',j,hv,hk,hR,hTf,hX,hS',hm⟩ :=
    normalize_marker f (fun w=>decide (deg G L w=10)) (by rw [marker_count];exact one)
  let special := representative f.k j
  have range : special=0 ∨ (f'.k.val=1 ∧ special=4) := by
    unfold special representative
    by_cases e : f.k.val=1 ∧ 4≤j.val
    · simp [e,hk]
    · simp [e]
  have sr : special<6 := by rcases range with r|r <;> omega
  let i : Fin 6 := ⟨special,sr⟩
  have he : encodeBits (f'.S.map (fun w=>decide (deg G L w=10)))=2^i.val := hm
  refine ⟨f',⟨{special:=special,special_range:=Or.inr range,column_degree:=?_,
    lowTen:=?_,high6_noSpecial:=?_}⟩⟩
  · intro u
    let w := f'.S.get ⟨u.val,by rw [f'.ns];exact u.isLt⟩
    have a := (f'.s_mem w).mp (List.get_mem _ _)
    have d := f'.low_degrees w (part_mem.mpr ⟨a.1,a.2.1⟩)
    have b := marker_at f' (fun w=>decide (deg G L w=10)) i he u
    change decide (deg G L w=10)=decide (i=u) at b
    change deg G L w=if u.val=special then 10 else 11
    by_cases e : u.val=special
    · have eq : i=u := Fin.ext e.symm
      rw [if_pos e]
      simpa [eq] using b
    · have ne : i≠u := fun eq=>e (congrArg Fin.val eq).symm
      rw [if_neg e]
      have n : ¬deg G L w=10 := by simpa [ne] using b
      omega
  · rw [hTf,hT,hR,p.1]
    have ne : special≠6 := by omega
    simp [ne]
  · rw [hR,p.1]
    omega

private theorem pairwise_index {A : Type} {P : A→A→Prop} (xs : List A)
    (h : xs.Pairwise P) (i j : Nat) (hi : i<xs.length) (hj : j<xs.length)
    (lt : i<j) : P xs[i] xs[j] := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons x xs ih =>
    have p := List.pairwise_cons.mp h
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j =>
        change P x (xs.get ⟨j,by simp at hj;omega⟩)
        exact p.1 _ (List.get_mem _ _)
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        have a : i<xs.length := by simp at hi;omega
        have b : j<xs.length := by simp at hj;omega
        exact ih p.2 i j a b (by omega)

private theorem count_zero_no {A : Type} (xs : List A) (p : A→Prop)
    (zero : (part xs p).length=0) {w : A} (hw : w∈xs) : ¬p w := by
  intro e
  have z : w∈part xs p := part_mem.mpr ⟨hw,e⟩
  cases h : part xs p with
  | nil => simpa [h] using z
  | cons a l => simp [h] at zero

theorem unique_low_last (f : Roster G L) (nd : L.Nodup)
    (one : (part f.T (fun w=>deg G L w=10)).length=1)
    (i : Fin (T' f).length) :
    deg G L ((T' f).get i)=10 ↔ i.val+1=(T' f).length := by
  let T := T' f
  let p := fun w : V=>deg G L w=10
  have perm := t_perm f
  have tn : T.Nodup := perm.nodup_iff.mpr (f.t_nd nd)
  have h : (part T p).length=1 := by
    rw [part_count_transport tn (f.t_nd nd) (fun _=>perm.mem_iff),one]
  obtain ⟨w,hw⟩ : ∃ w, w∈part T p := by
    cases e : part T p with
    | nil => simp [e] at h
    | cons w l => exact ⟨w,by simp [e]⟩
  have unique : ∀ x∈part T p, x=w := by
    intro x hx
    cases e : part T p with
    | nil => simp [e] at hx
    | cons z l =>
      have hl : l.length=0 := by simp [e] at h;omega
      have el : l=[] := List.length_eq_zero.mp hl
      simp [e,el] at hx hw
      exact hx.trans hw.symm
  obtain ⟨j,hj,eq⟩ := List.getElem_of_mem (part_mem.mp hw).1
  have dw : deg G L w=10 := (part_mem.mp hw).2
  have jlast : j+1=T.length := by
    by_cases e : j+1=T.length
    · exact e
    · have j1 : j+1<T.length := by omega
      have ord := pairwise_index T (t_sorted f) j (j+1) hj j1 (by omega)
      rw [eq] at ord
      have dy := ten_last f w (T.get ⟨j+1,j1⟩) ord dw
      have hy : T.get ⟨j+1,j1⟩∈part T p := part_mem.mpr ⟨List.get_mem _ _,dy⟩
      have cy := unique _ hy
      have same : T[j]?=T[j+1]? := by
        simp only [List.getElem?_eq_getElem,hj,j1,Option.some.injEq]
        exact eq.trans cy.symm
      have bad := List.getElem?_inj hj tn same
      omega
  constructor
  · intro di
    have hh : T.get i∈part T p := part_mem.mpr ⟨List.get_mem _ _,di⟩
    have x := unique _ hh
    have same : T[i.val]?=T[j]? := by
      simp only [List.getElem?_eq_getElem,i.isLt,hj,Option.some.injEq]
      exact x.trans eq.symm
    have ij := List.getElem?_inj i.isLt tn same
    omega
  · intro li
    have eqi : i.val=j := by omega
    change deg G L (T.get i)=10
    have e : T.get i=w := by simpa [eqi] using eq
    rw [e]
    exact dw

theorem degree_flag (f : Roster G L) (lay : Layout f) (s : Scenario)
    (hsR : s.R=f.R.length) (hsS : s.special=lay.special) (nd : L.Nodup)
    (i : Fin (O' f).length) :
    deg G L ((O' f).get i)+flag s i.val=12 := by
  let w := (O' f).get i
  by_cases hi : i.val<f.R.length
  · have hh := high_index f i hi
    have hw : w∈f.O := (o_perm f).mem_iff.mp (List.get_mem _ i)
    have d := f.high_degrees w (part_mem.mpr ⟨(f.o_mem _ |>.mp hw).1,hh⟩)
    change deg G L w+(flag s i.val)=12
    rw [d.1]
    simp [flag,hsR,hi]
  let j : Fin (T' f).length := ⟨i.val-f.R.length,by
    have h := i.isLt
    unfold O' at h
    rw [List.length_append,r_len] at h
    omega⟩
  have wj : w=(T' f).get j := by
    unfold w O'
    have q : (R' f).length≤i.val := by rw [r_len];omega
    simp [List.getElem_append_right,q,j,r_len]
  have hw : w∈f.T := (t_perm f).mem_iff.mp (by rw [wj];exact List.get_mem _ _)
  have d := f.low_degrees w (part_mem.mpr ⟨(f.t_mem _ |>.mp hw).1,(f.t_mem _ |>.mp hw).2.1⟩)
  by_cases special : f.R.length=7 ∧ lay.special=6
  · have one : (part f.T (fun w=>deg G L w=10)).length=1 := by
      rw [lay.lowTen,if_pos special]
    have mark := unique_low_last f nd one j
    have Tlen : (T' f).length=3 := by
      rw [show (T' f).length=f.T.length from (t_perm f).length_eq]
      rcases f.profile with h|h <;> omega
    change deg G L w+flag s i.val=12
    by_cases last : i.val=9
    · have jl : j.val+1=(T' f).length := by change i.val-f.R.length+1=_;omega
      rw [wj,mark.mpr jl]
      simp [flag,hsR,hsS,hi,special,last]
    · have jl : j.val+1≠(T' f).length := by
        change i.val-f.R.length+1≠_
        omega
      have no : deg G L w≠10 := by rw [wj];exact fun e=>jl (mark.mp e)
      have d11 : deg G L w=11 := by omega
      rw [d11]
      simp [flag,hsR,hsS,hi,last]
  · have zero : (part f.T (fun w=>deg G L w=10)).length=0 := by
      rw [lay.lowTen,if_neg special]
    have no := count_zero_no f.T (fun w=>deg G L w=10) zero hw
    have d11 : deg G L w=11 := by omega
    change deg G L w+flag s i.val=12
    rw [d11]
    simp [flag,hsR,hsS,hi,special]

#print axioms degree_flag
#print axioms unique_low_last
#print axioms low_count
#print axioms marker_count
#print axioms actual_layout
end
end Erdos600.TwentyThreeLayout
