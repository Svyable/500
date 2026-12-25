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
    refine ⟨f,⟨⟨6,Or.inl rfl,?_,?_,fun _=>rfl⟩⟩⟩
    · intro j
      rw [if_neg (by have := j.isLt;omega)]
      exact no_marker_degree f hS j
    · simp [p.1,hT]
  by_cases hS : (part f.S (fun w=>deg G L w=10)).length=0
  · have hT : (part f.T (fun w=>deg G L w=10)).length=1 := by omega
    refine ⟨f,⟨⟨6,Or.inl rfl,?_,?_,fun _=>rfl⟩⟩⟩
    · intro j
      rw [if_neg (by have := j.isLt;omega)]
      exact no_marker_degree f hS j
    · simp [p.1,hT]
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
  refine ⟨f',⟨⟨special,Or.inr range,?_,?_,?_⟩⟩⟩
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

theorem pairwise_index {A : Type} {P : A→A→Prop} (xs : List A)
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
  | nil => simp [h] at z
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
      have hl : l.length=0 := by rw [e] at h;change l.length+1=1 at h;omega
      have el : l=[] := List.length_eq_zero_iff.mp hl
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
  have il : i.val<T.length := i.isLt
  change j+1=(T' f).length at jlast
  constructor
  · intro di
    have hh : T.get i∈part T p := part_mem.mpr ⟨List.get_mem _ _,di⟩
    have x := unique _ hh
    have same : T[i.val]?=T[j]? := by
      simp only [List.getElem?_eq_getElem,il,hj,Option.some.injEq]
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
    have h : i.val<(R' f).length+(T' f).length := by simpa [O'] using i.isLt
    have q := r_len f
    omega⟩
  have wj : w=(T' f).get j := by
    unfold w O'
    have q : (R' f).length≤i.val := by rw [r_len];omega
    change (R' f++T' f)[i.val]'(i.isLt)=(T' f)[j.val]'(j.isLt)
    rw [List.getElem_append_right q] <;> simp [j,r_len]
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
    have no' : ¬(f.R.length=7 ∧ lay.special=6 ∧ i.val=9) := fun h=>special ⟨h.1,h.2.1⟩
    simp [flag,hsR,hsS,hi,no']

theorem column_degree_all (f : Roster G L) (lay : Layout f)
    (s : Scenario) (hs : s.special=lay.special) (j : Fin 12) :
    15-deg G L (coreVertex f j)=capColumn s j.val := by
  unfold capColumn
  by_cases hi : j.val<6
  · rw [if_pos hi,coreVertex_x f j hi]
    let x := f.X.get ⟨j.val,by rw [f.nx];exact hi⟩
    have hx : x∈f.X := List.get_mem _ _
    have e := (f.x_mem x).mp hx
    have d := (f.high_degrees x (part_mem.mpr ⟨e.1,e.2.1⟩)).1
    change 15-deg G L x=3
    omega
  · have hj : 6≤j.val := by omega
    let i : Fin 6 := ⟨j.val-6,by have := j.isLt;omega⟩
    rw [if_neg hi,coreVertex_s f j hj]
    have d := lay.column_degree i
    change deg G L (f.S.get ⟨j.val-6,by rw [f.ns];have := j.isLt;omega⟩)=
      (if j.val-6=lay.special then 10 else 11) at d
    rw [d,hs]
    by_cases e : j.val=6+lay.special
    · have he : j.val-6=lay.special := by omega
      rw [if_pos he,if_pos e] <;> decide
    · have ne : j.val-6≠lay.special := by omega
      simp [e,ne]

theorem actual_column_exact (f : Roster G L) (lay : Layout f)
    (s : Scenario) (hs : s.special=lay.special)
    (len : L.length=23) (nd : L.Nodup) (all : ∀ x,x∈L) (irr : ∀ x,¬G x x)
    (sym : ∀ {x y},G x y→G y x) (old : ∀ x y,G x y→Book G 4 x y) :
    (List.range 12).all (fun j=>decide (misses (rows f) j=capColumn s j))=true := by
  apply List.all_eq_true.mpr
  intro j hj
  let i : Fin 12 := ⟨j,List.mem_range.mp hj⟩
  have h := ordered_column_count f nd sym j i.isLt
  have d := f.column_miss len nd all irr sym old (coreVertex f i) (List.get_mem _ _)
  have c := column_degree_all f lay s hs i
  change misses (rows f) j=(part f.O (fun w=>¬G (coreVertex f i) w)).length at h
  apply decide_eq_true_eq.mpr
  change misses (rows f) j=capColumn s i.val
  omega

theorem actual_high_column_bounds (f : Roster G L) (s : Scenario)
    (hsR : s.R=f.R.length)
    (len : L.length=23) (nd : L.Nodup) (all : ∀ x,x∈L) (irr : ∀ x,¬G x x)
    (sym : ∀ {x y},G x y→G y x) (old : ∀ x y,G x y→Book G 4 x y)
    (j : Fin 6) :
    s.R-5≤misses ((rows f).take s.R) j.val ∧
      misses ((rows f).take s.R) j.val≤s.R+1-lo s := by
  let z := f.X.get ⟨j.val,by rw [f.nx];exact j.isLt⟩
  have hz : z∈f.X := List.get_mem _ _
  have a := (f.x_mem z).mp hz
  have d := f.high_degrees z (part_mem.mpr ⟨a.1,a.2.1⟩)
  have e := f.high_column_count len nd all irr sym old z hz
  have c := ordered_high_column f nd sym j.val j.isLt
  rw [high_mask_prefix f s hsR,c,hsR]
  change (f.R.length-5≤(part f.R (fun w=>¬G z w)).length) ∧
    (part f.R (fun w=>¬G z w)).length≤f.R.length+1-lo s
  have cap : deg G f.H z≤6 := d.2.2.1
  have lb : lo s≤deg G f.H z := by
    rcases f.profile with q|q
    · have h : lo s=4 := by simp [lo,hsR,q.1]
      have h' : 4≤deg G f.H z := d.2.1
      omega
    · have h : lo s=5 := by simp [lo,hsR,q.1]
      have h' : 5≤deg G f.H z := d.2.2.2 q.2.2.1
      omega
  omega

/-- Every terminal numerical condition belongs to the actual graph,
not to an independently generated mask assignment. -/
theorem actual_fullOK (f : Roster G L) (lay : Layout f)
    (s : Scenario) (hsR : s.R=f.R.length) (hsS : s.special=lay.special)
    (hsN : s.neighbors=(coreNeighbors[f.k.val]?).getD [])
    (len : L.length=23) (nd : L.Nodup) (all : ∀ x,x∈L) (irr : ∀ x,¬G x x)
    (sym : ∀ {x y},G x y→G y x) (old : ∀ x y,G x y→Book G 4 x y) :
    fullOK s (types f) (rows f)=true := by
  unfold fullOK
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨actual_column_exact f lay s hsS len nd all irr sym old,?_⟩,
    all_actual_totalCap f s hsR hsN len nd all irr sym old (degree_flag f lay s hsR hsS nd)⟩,?_⟩
  · apply List.all_eq_true.mpr
    intro j hj
    exact decide_eq_true_eq.mpr
      (actual_high_column_bounds f s hsR len nd all irr sym old ⟨j,List.mem_range.mp hj⟩).1
  · apply List.all_eq_true.mpr
    intro j hj
    have hi : j<f.R.length := by rw [←hsR];exact List.mem_range.mp hj
    let i : Fin (O' f).length := ⟨j,by rw [o_len f];rcases f.profile with h|h <;> omega⟩
    have hlo : lo s+6=20-f.K.length := by
      rcases f.profile with p|p
      · change lo s+6=20-(part L (fun w=>¬12≤deg G L w)).length
        rw [p.2.2.1]
        simp [lo,hsR,p.1]
      · change lo s+6=20-(part L (fun w=>¬12≤deg G L w)).length
        rw [p.2.2.1]
        simp [lo,hsR,p.1]
    exact decide_eq_true_eq.mpr
      (Nat.le_trans (actual_highNeed f s nd len all irr sym old hsR hlo i hi)
        (actual_highCap f s hsR hsN len nd all irr sym old i hi))

/-- Every actual mask is present in a checked option table. -/
theorem actual_option_flat (f : Roster G L) (lay : Layout f)
    (s : Scenario) (hsS : s.special=lay.special)
    (hsM : s.missing=(canonical[f.k.val]?).getD [])
    (ht : matchingTables s=true)
    (len : L.length=23) (nd : L.Nodup)
    (sym : ∀ {x y},G x y→G y x) (old : ∀ x y,G x y→Book G 4 x y)
    {w : V} (hw : w∈f.O) : rowMask f w∈s.options.flatten := by
  have ho := actual_ordinaryOK f len nd sym old s hsM (by
    intro j hj
    rw [lay.column_degree]
    rw [if_neg (by intro e;exact hj (e.trans hsS.symm))]) w hw
  have hm := matching_options s ht (rowMask_bound f w) ho
  apply List.mem_flatten.mpr
  refine ⟨_,?_,hm⟩
  by_cases h : rowType (rowMask f w)<s.options.length
  · rw [List.getElem?_eq_getElem h]
    exact List.get_mem _ _
  · have eq : s.options[rowType (rowMask f w)]?=none := List.getElem?_eq_none_iff.mpr (by omega)
    simp [eq] at hm

/-- The actual graph also supplies the complete option-following roster
required by the finite search soundness theorem. -/
theorem actual_follows (f : Roster G L) (lay : Layout f)
    (s : Scenario) (hsS : s.special=lay.special)
    (hsM : s.missing=(canonical[f.k.val]?).getD [])
    (ht : matchingTables s=true)
    (len : L.length=23) (nd : L.Nodup)
    (sym : ∀ {x y},G x y→G y x) (old : ∀ x y,G x y→Book G 4 x y) :
    Follows s (types f) (rows f) := by
  apply follows_actual s ht
  intro m hm
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hm
  exact ⟨rowMask_bound f w,actual_ordinaryOK f len nd sym old s hsM
    (by intro j hj; rw [lay.column_degree,if_neg (fun e=>hj (e.trans hsS.symm))])
    w ((o_perm f).mem_iff.mp hw)⟩

/-- Relaxing exact mask compatibility to checked type compatibility
cannot reduce any actual degree capacity. -/
theorem mask_type_capacity (f : Roster G L) (lay : Layout f)
    (s : Scenario) (hsS : s.special=lay.special)
    (hsM : s.missing=(canonical[f.k.val]?).getD [])
    (ht : matchingTables s=true)
    (len : L.length=23) (nd : L.Nodup)
    (sym : ∀ {x y},G x y→G y x) (old : ∀ x y,G x y→Book G 4 x y)
    (i : Fin (O' f).length) :
    totalCap s (rows f) i.val ≤
      ((List.range 10).filter (fun j=>decide (i.val≠j) &&
        typeEdge s ((types f)[i.val]?.getD 0) ((types f)[j]?.getD 0)
          (decide (i.val<s.R ∧ j<s.R)))).length := by
  unfold totalCap
  apply subset_length (List.nodup_range.filter _)
  intro j hj
  have a := List.mem_filter.mp hj
  have b := a.2
  simp only [Bool.and_eq_true] at b
  let k : Fin (O' f).length := ⟨j,by rw [o_len f];exact List.mem_range.mp a.1⟩
  let x := (O' f).get i
  let y := (O' f).get k
  have hx : x∈f.O := (o_perm f).mem_iff.mp (List.get_mem _ _)
  have hy : y∈f.O := (o_perm f).mem_iff.mp (List.get_mem _ _)
  have optx := actual_option_flat f lay s hsS hsM ht len nd sym old hx
  have opty := actual_option_flat f lay s hsS hsM ht len nd sym old hy
  have he := b.2
  change allowedEdge s ((rows f)[i.val]?.getD 0) ((rows f)[k.val]?.getD 0)
    (decide (i.val<s.R ∧ k.val<s.R))=true at he
  rw [mask_get f i,mask_get f k] at he
  have q := matching_typeEdge s ht optx opty _ he
  refine List.mem_filter.mpr ⟨a.1,?_⟩
  simp only [Bool.and_eq_true]
  refine ⟨b.1,?_⟩
  change typeEdge s ((types f)[i.val]?.getD 0) ((types f)[k.val]?.getD 0)
    (decide (i.val<s.R ∧ k.val<s.R))=true
  rw [type_get f i,type_get f k]
  exact q

theorem high_mask_type_capacity (f : Roster G L) (lay : Layout f)
    (s : Scenario) (hsR : s.R=f.R.length) (hsS : s.special=lay.special)
    (hsM : s.missing=(canonical[f.k.val]?).getD [])
    (ht : matchingTables s=true)
    (len : L.length=23) (nd : L.Nodup)
    (sym : ∀ {x y},G x y→G y x) (old : ∀ x y,G x y→Book G 4 x y)
    (i : Fin (O' f).length) :
    highCap s (rows f) i.val ≤
      ((List.range s.R).filter (fun j=>decide (i.val≠j) &&
        typeEdge s ((types f)[i.val]?.getD 0) ((types f)[j]?.getD 0) true)).length := by
  unfold highCap
  apply subset_length (List.nodup_range.filter _)
  intro j hj
  have a := List.mem_filter.mp hj
  have b := a.2
  simp only [Bool.and_eq_true] at b
  have jr := List.mem_range.mp a.1
  let k : Fin (O' f).length := ⟨j,by rw [o_len f];rcases f.profile with p|p <;> omega⟩
  let x := (O' f).get i
  let y := (O' f).get k
  have hx : x∈f.O := (o_perm f).mem_iff.mp (List.get_mem _ _)
  have hy : y∈f.O := (o_perm f).mem_iff.mp (List.get_mem _ _)
  have optx := actual_option_flat f lay s hsS hsM ht len nd sym old hx
  have opty := actual_option_flat f lay s hsS hsM ht len nd sym old hy
  have he := b.2
  change allowedEdge s ((rows f)[i.val]?.getD 0) ((rows f)[k.val]?.getD 0) true=true at he
  rw [mask_get f i,mask_get f k] at he
  have q := matching_typeEdge s ht optx opty true he
  refine List.mem_filter.mpr ⟨a.1,?_⟩
  simp only [Bool.and_eq_true]
  refine ⟨b.1,?_⟩
  change typeEdge s ((types f)[i.val]?.getD 0) ((types f)[k.val]?.getD 0) true=true
  rw [type_get f i,type_get f k]
  exact q

private theorem fold_ge {A : Type} (a : List A) (F : Nat→A→Nat) (n : Nat)
    (step : ∀ j∈a,∀ m,m≤F m j) : n≤a.foldl F n := by
  induction a generalizing n with
  | nil => exact Nat.le_refl _
  | cons x a ih =>
    exact Nat.le_trans (step x (by simp) n) (ih (F n x)
      (fun j hj m=>step j (by simp [hj]) m))

theorem highNeed_ge (s : Scenario) (types rows : List Nat) (i : Nat) :
    (types[i]?.getD 0)/10-(6-lo s)≤highNeed s types rows i := by
  unfold highNeed
  apply fold_ge
  intro j hj m
  split <;> omega

/-- The finite type-profile capacity filter follows from actual terminal
capacity and the checked compatibility table. -/
theorem actual_profileOK (f : Roster G L) (lay : Layout f)
    (s : Scenario) (hsR : s.R=f.R.length) (hsS : s.special=lay.special)
    (hsN : s.neighbors=(coreNeighbors[f.k.val]?).getD [])
    (hsM : s.missing=(canonical[f.k.val]?).getD [])
    (ht : matchingTables s=true)
    (len : L.length=23) (nd : L.Nodup) (all : ∀ x,x∈L) (irr : ∀ x,¬G x x)
    (sym : ∀ {x y},G x y→G y x) (old : ∀ x y,G x y→Book G 4 x y) :
    profileOK s (types f)=true := by
  have full := actual_fullOK f lay s hsR hsS hsN len nd all irr sym old
  unfold fullOK at full
  simp only [Bool.and_eq_true] at full
  unfold profileOK
  simp only [Bool.and_eq_true]
  constructor
  · apply List.all_eq_true.mpr
    intro j hj
    let i : Fin (O' f).length := ⟨j,by rw [o_len f];exact List.mem_range.mp hj⟩
    have e := List.all_eq_true.mp full.1.2 j hj
    have m := mask_type_capacity f lay s hsS hsM ht len nd sym old i
    exact decide_eq_true_eq.mpr (Nat.le_trans (decide_eq_true_eq.mp e) m)
  · apply List.all_eq_true.mpr
    intro j hj
    let i : Fin (O' f).length := ⟨j,by
      rw [o_len f]
      have e := List.mem_range.mp hj
      rcases f.profile with h|h <;> omega⟩
    have e := List.all_eq_true.mp full.2 j hj
    have m := high_mask_type_capacity f lay s hsR hsS hsM ht len nd sym old i
    exact decide_eq_true_eq.mpr (Nat.le_trans (highNeed_ge s (types f) (rows f) j)
      (Nat.le_trans (decide_eq_true_eq.mp e) m))

#print axioms actual_profileOK
#print axioms high_mask_type_capacity
#print axioms mask_type_capacity
#print axioms actual_follows
#print axioms actual_option_flat
#print axioms actual_fullOK
#print axioms actual_column_exact
#print axioms actual_high_column_bounds
#print axioms degree_flag
#print axioms unique_low_last
#print axioms low_count
#print axioms marker_count
#print axioms actual_layout
end
end Erdos600.TwentyThreeLayout
