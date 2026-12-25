import TwentyThreeMarker

namespace Erdos600
namespace TwentyThreeOrdered
open Classical Seventeen TwentyThree TwentyThreeMasks TwentyThreeCycle TwentyThreeFinite
open TwentyThreeRoster TwentyThreeMaskTransport
noncomputable section
variable {V : Type} {G : V→V→Prop} {L : List V}

def key (f : Roster G L) (w : V) : Nat :=
  4096*rowType (rowMask f w)+rowMask f w

def lowKey (f : Roster G L) (w : V) : Nat :=
  (if deg G L w=10 then 409600 else 0)+key f w

def R' (f : Roster G L) : List V :=
  f.R.mergeSort (fun x y=>decide (key f x≤key f y))

def T' (f : Roster G L) : List V :=
  f.T.mergeSort (fun x y=>decide (lowKey f x≤lowKey f y))

def O' (f : Roster G L) : List V := R' f++T' f
def rows (f : Roster G L) : List Nat := (O' f).map (rowMask f)
def types (f : Roster G L) : List Nat := (rows f).map rowType

theorem r_perm (f : Roster G L) : (R' f).Perm f.R :=
  List.mergeSort_perm _ _

theorem t_perm (f : Roster G L) : (T' f).Perm f.T :=
  List.mergeSort_perm _ _

theorem o_perm (f : Roster G L) : (O' f).Perm f.O :=
  (r_perm f).append (t_perm f)

theorem row_bound (f : Roster G L) (w : V) : rowType (rowMask f w)≤66 := by
  rw [rowMask_type]
  have x := part_lengths f.X (G w)
  have y := part_lengths f.S (G w)
  rw [f.nx] at x
  rw [f.ns] at y
  omega

theorem key_bound (f : Roster G L) (w : V) : key f w<409600 := by
  have x := row_bound f w
  have y := rowMask_bound f w
  unfold key
  omega

theorem key_mono (f : Roster G L) (x y : V) (h : key f x≤key f y) :
    rowType (rowMask f x)≤rowType (rowMask f y) ∧
      (rowType (rowMask f x)=rowType (rowMask f y) → rowMask f x≤rowMask f y) := by
  have hx := rowMask_bound f x
  have hy := rowMask_bound f y
  unfold key at h
  omega

theorem r_sorted (f : Roster G L) :
    (R' f).Pairwise (fun x y=>key f x≤key f y) := by
  have h := List.sorted_mergeSort (le := fun x y : V=>decide (key f x≤key f y))
    (by intro a b c h1 h2; simp at *; omega)
    (by intro a b; simp; omega) f.R
  simpa [R'] using h

theorem t_sorted (f : Roster G L) :
    (T' f).Pairwise (fun x y=>lowKey f x≤lowKey f y) := by
  have h := List.sorted_mergeSort (le := fun x y : V=>decide (lowKey f x≤lowKey f y))
    (by intro a b c h1 h2; simp at *; omega)
    (by intro a b; simp; omega) f.T
  simpa [T'] using h

theorem low_same_order (f : Roster G L) (x y : V)
    (h : lowKey f x≤lowKey f y)
    (eq : (deg G L x=10 ↔ deg G L y=10)) : key f x≤key f y := by
  unfold lowKey at h
  by_cases a : deg G L x=10
  · have b := eq.mp a
    simp [a,b] at h
    exact h
  · have b : ¬deg G L y=10 := fun z=>a (eq.mpr z)
    simpa [a,b] using h

theorem ten_last (f : Roster G L) (x y : V)
    (h : lowKey f x≤lowKey f y) (dx : deg G L x=10) :
    deg G L y=10 := by
  by_cases dy : deg G L y=10
  · exact dy
  · have z := key_bound f y
    unfold lowKey at h
    simp [dx,dy] at h
    omega

/-- The high rows are sorted by their exact miss type, with ties sorted
by mask; the low rows sort ordinary rows the same way and put any
degree-ten row last. No graph realization is invented. -/
theorem ordered_high_types (f : Roster G L) :
    ((R' f).map (fun w=>rowType (rowMask f w))).Pairwise (fun a b=>a≤b) :=
  List.Pairwise.map _ (fun x y h=>(key_mono f x y h).1) (r_sorted f)

theorem ordered_low_types (f : Roster G L)
    (h : ∀ w∈T' f,deg G L w≠10) :
    ((T' f).map (fun w=>rowType (rowMask f w))).Pairwise (fun a b=>a≤b) := by
  have helper (A : List V) (hs : A.Pairwise (fun x y=>lowKey f x≤lowKey f y))
      (ha : ∀ w∈A,deg G L w≠10) :
      (A.map (fun w=>rowType (rowMask f w))).Pairwise (fun a b=>a≤b) := by
    induction A with
    | nil => simp
    | cons x A ih =>
      have p := List.pairwise_cons.mp hs
      simp only [List.map_cons,List.pairwise_cons]
      constructor
      · intro a ha'
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha'
        exact (key_mono f x y (low_same_order f x y (p.1 y hy)
          (by simp [ha x (by simp),ha y (by simp [hy])]))).1
      · exact ih p.2 (fun w hw=>ha w (by simp [hw]))
  exact helper _ (t_sorted f) h

/-- The index representation of a finite vertex list preserves every
predicate count exactly, including empty lists. -/
theorem index_filter {A : Type} (xs : List A) (g : A→Bool) :
    ((List.range xs.length).filter (fun j=>(xs[j]?.map g).getD false)).length=
      (xs.filter g).length := by
  simp only [←List.countP_eq_length_filter]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons,List.range_succ_eq_map,List.countP_cons,List.countP_map]
    change (List.range xs.length).countP (fun j=>(xs[j]?.map g).getD false) +
      (if g x then 1 else 0)=xs.countP g+(if g x then 1 else 0)
    rw [ih]

/-- A necessary eligibility predicate on indexed vertices always pays
the true count of a filtered subset. -/
theorem index_capacity {A : Type} (xs : List A) (g : A→Bool) (b : Nat→Bool)
    (h : ∀ i : Fin xs.length,g (xs.get i)=true→b i.val=true) :
    (xs.filter g).length≤((List.range xs.length).filter b).length := by
  rw [←index_filter xs g]
  exact subset_length (List.nodup_range.filter _) (fun j hj=>by
    have t := List.mem_filter.mp hj
    have hj' := List.mem_range.mp t.1
    have q : g (xs.get ⟨j,hj'⟩)=true := by
      simpa [List.getElem?_eq_getElem,hj'] using t.2
    exact List.mem_filter.mpr ⟨t.1,h ⟨j,hj'⟩ q⟩)

/-- Reordering the outside roster does not alter any missed-column count. -/
theorem ordered_column_count (f : Roster G L) (nd : L.Nodup)
    (sym : ∀ {x y},G x y→G y x) (j : Nat) (hj : j<12) :
    misses (rows f) j=
      (part f.O (fun w=>¬G (f.N.get ⟨j,by rw [f.n_len];exact hj⟩) w)).length := by
  unfold rows
  rw [column_mask_count_sym f sym _ j hj]
  exact part_count_transport ((o_perm f).nodup_iff.mpr (f.o_nd nd)) (f.o_nd nd)
    (fun _=> (o_perm f).mem_iff) _

/-- Reordering the high roster does not alter the high-column count. -/
theorem ordered_high_column (f : Roster G L) (nd : L.Nodup)
    (sym : ∀ {x y},G x y→G y x) (j : Nat) (hj : j<6) :
    misses ((R' f).map (rowMask f)) j=
      (part f.R (fun w=>¬G (f.X.get ⟨j,by rw [f.nx];exact hj⟩) w)).length := by
  rw [column_mask_count_sym f sym _ j (by omega)]
  have q := coreVertex_x f ⟨j,by omega⟩ hj
  change f.N.get ⟨j,by rw [f.n_len];omega⟩=f.X.get ⟨j,by rw [f.nx];exact hj⟩ at q
  rw [q]
  exact part_count_transport ((r_perm f).nodup_iff.mpr (f.r_nd nd)) (f.r_nd nd)
    (fun _=> (r_perm f).mem_iff) _

theorem high_row_sum_min (f : Roster G L)
    (len : L.length=23) (nd : L.Nodup) (all : ∀ x,x∈L) (irr : ∀ x,¬G x x)
    (sym : ∀ {x y},G x y→G y x) (old : ∀ x y,G x y→Book G 4 x y) :
    6*(f.R.length-5)≤xsum (((R' f).map (rowMask f)).map rowType) := by
  rw [total_xsum f (R' f) sym]
  have c : sumOn f.X (fun z=>(part (R' f) (fun w=>¬G z w)).length)=
      sumOn f.X (fun z=>(part f.R (fun w=>¬G z w)).length) := by
    apply sumOn_congr
    intro z _
    exact part_count_transport ((r_perm f).nodup_iff.mpr (f.r_nd nd)) (f.r_nd nd)
      (fun _=> (r_perm f).mem_iff) _
  rw [c]
  have h : sumOn f.X (fun _=>f.R.length-5)≤
      sumOn f.X (fun z=>(part f.R (fun w=>¬G z w)).length) := by
    apply sumOn_mono
    intro z hz
    have d := f.high_degrees z (part_mem.mpr
      ⟨(f.x_mem z |>.mp hz).1,(f.x_mem z |>.mp hz).2.1⟩)
    have c := f.high_column_count len nd all irr sym old z hz
    have cap : deg G f.H z≤6 := d.2.2.1
    omega
  rw [sumOn_const,f.nx] at h
  exact h

/-- The complete ordered row type sum is exactly the actual graph's
column bill, not merely a lower-bound surrogate. -/
theorem ordered_totals (f : Roster G L)
    (len : L.length=23) (nd : L.Nodup) (all : ∀ x,x∈L) (irr : ∀ x,¬G x x)
    (sym : ∀ {x y},G x y→G y x) (old : ∀ x y,G x y→Book G 4 x y) :
    xsum (types f)=18 ∧
      ysum (types f)=24+(part f.S (fun z=>deg G L z=10)).length := by
  unfold types rows
  have p := o_perm f
  constructor
  · rw [total_xsum f (O' f) sym]
    have c : sumOn f.X (fun z=>(part (O' f) (fun w=>¬G z w)).length)=
        sumOn f.X (fun z=>(part f.O (fun w=>¬G z w)).length) := by
      apply sumOn_congr
      intro z _
      exact part_count_transport (p.nodup_iff.mpr (f.o_nd nd)) (f.o_nd nd)
        (fun _=>p.mem_iff) _
    rw [c,←total_xsum f f.O sym]
    exact actual_x_total f len nd all irr sym old
  · rw [total_ysum f (O' f) sym]
    have c : sumOn f.S (fun z=>(part (O' f) (fun w=>¬G z w)).length)=
        sumOn f.S (fun z=>(part f.O (fun w=>¬G z w)).length) := by
      apply sumOn_congr
      intro z _
      exact part_count_transport (p.nodup_iff.mpr (f.o_nd nd)) (f.o_nd nd)
        (fun _=>p.mem_iff) _
    rw [c,←total_ysum f f.O sym]
    exact actual_y_total f len nd all irr sym old

theorem r_len (f : Roster G L) : (R' f).length=f.R.length := (r_perm f).length_eq
theorem o_len (f : Roster G L) : (O' f).length=10 := (o_perm f).length_eq.trans f.o_len

theorem high_index (f : Roster G L) (i : Fin (O' f).length)
    (hi : i.val<f.R.length) : 12≤deg G L ((O' f).get i) := by
  let j : Fin (R' f).length := ⟨i.val,by rw [r_len];exact hi⟩
  have eq : (O' f).get i=(R' f).get j := by
    unfold O'
    have q : i.val<(R' f).length := by rw [r_len];exact hi
    simp [List.getElem_append_left,q,j]
  rw [eq]
  exact (f.r_mem _ |>.mp ((r_perm f).mem_iff.mp (List.get_mem _ j))).2.1

theorem mask_get (f : Roster G L) (i : Fin (O' f).length) :
    (rows f)[i.val]?.getD 0=rowMask f ((O' f).get i) := by
  unfold rows
  simp [List.getElem?_map,List.getElem?_eq_getElem,i.isLt]

theorem type_get (f : Roster G L) (i : Fin (O' f).length) :
    (types f)[i.val]?.getD 0=rowType (rowMask f ((O' f).get i)) := by
  unfold types rows
  simp [List.getElem?_map,List.getElem?_eq_getElem,i.isLt]

/-- Actual outside adjacency is paid by the exact executable total-cap
predicate, even after sorting all outer vertices by their masks. -/
theorem actual_totalCap (f : Roster G L) (s : Scenario)
    (hsR : s.R=f.R.length) (hsN : s.neighbors=(coreNeighbors[f.k.val]?).getD [])
    (len : L.length=23) (nd : L.Nodup) (all : ∀ x,x∈L) (irr : ∀ x,¬G x x)
    (sym : ∀ {x y},G x y→G y x) (old : ∀ x y,G x y→Book G 4 x y)
    (i : Fin (O' f).length) :
    deg G (O' f) ((O' f).get i)≤totalCap s (rows f) i.val := by
  let x := (O' f).get i
  let b := fun j=>decide (i.val≠j) && allowedEdge s ((rows f)[i.val]?.getD 0)
      ((rows f)[j]?.getD 0) (decide (i.val<s.R ∧ j<s.R))
  have h := index_capacity (O' f) (fun y=>decide (G x y)) b (by
    intro j hj
    let y := (O' f).get j
    have e : G x y := decide_eq_true_eq.mp hj
    have hx : x∈f.O := (o_perm f).mem_iff.mp (List.get_mem _ i)
    have hy : y∈f.O := (o_perm f).mem_iff.mp (List.get_mem _ j)
    have ne : i.val≠j.val := by
      intro eq
      have q : i=j := Fin.ext eq
      subst j
      exact irr x e
    have h := f.actual_edge_allowed len nd all irr sym old hx hy e
    have q := actual_allowedEdge f len nd sym old s hsN x y h
      (decide (i.val<s.R ∧ j.val<s.R)) (by
        intro ht
        have hi : i.val<s.R ∧ j.val<s.R := decide_eq_true_eq.mp ht
        rw [hsR] at hi
        exact ⟨high_index f i hi.1,high_index f j hi.2⟩)
    change (decide (i.val≠j.val) && allowedEdge s ((rows f)[i.val]?.getD 0)
      ((rows f)[j.val]?.getD 0) (decide (i.val<s.R ∧ j.val<s.R)))=true
    rw [mask_get f i,mask_get f j]
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨ne,q⟩)
  rw [o_len f] at h
  simpa only [deg,List.countP_eq_length_filter,totalCap,b] using h

theorem actual_highCap (f : Roster G L) (s : Scenario)
    (hsR : s.R=f.R.length) (hsN : s.neighbors=(coreNeighbors[f.k.val]?).getD [])
    (len : L.length=23) (nd : L.Nodup) (all : ∀ x,x∈L) (irr : ∀ x,¬G x x)
    (sym : ∀ {x y},G x y→G y x) (old : ∀ x y,G x y→Book G 4 x y)
    (i : Fin (O' f).length) (hi : i.val<f.R.length) :
    deg G (R' f) ((O' f).get i)≤highCap s (rows f) i.val := by
  let x := (O' f).get i
  let b := fun j=>decide (i.val≠j) && allowedEdge s ((rows f)[i.val]?.getD 0)
      ((rows f)[j]?.getD 0) true
  have h := index_capacity (R' f) (fun y=>decide (G x y)) b (by
    intro j hj
    let y := (R' f).get j
    let j' : Fin (O' f).length := ⟨j.val,by unfold O';simp;have := j.isLt;omega⟩
    have hy' : (O' f).get j'=y := by
      have hj' : j'.val<(R' f).length := j.isLt
      unfold O' y
      simp [List.getElem_append_left,hj',j']
    have e : G x y := decide_eq_true_eq.mp hj
    have hx : x∈f.O := (o_perm f).mem_iff.mp (List.get_mem _ i)
    have hy : y∈f.O := (o_perm f).mem_iff.mp (by rw [←hy'];exact List.get_mem _ j')
    have ne : i.val≠j.val := by
      intro eq
      have q : i=j' := Fin.ext eq
      have xx : x=y := by unfold x;rw [q,hy']
      exact irr x (by simpa [←xx] using e)
    have h := f.actual_edge_allowed len nd all irr sym old hx hy e
    have q := actual_allowedEdge f len nd sym old s hsN x y h true (by
      intro _
      exact ⟨high_index f i hi,(f.r_mem _ |>.mp ((r_perm f).mem_iff.mp (List.get_mem _ j))).2.1⟩)
    change (decide (i.val≠j.val) && allowedEdge s ((rows f)[i.val]?.getD 0)
      ((rows f)[j'.val]?.getD 0) true)=true
    rw [mask_get f i,mask_get f j',hy']
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨ne,q⟩)
  rw [r_len f,←hsR] at h
  simpa only [deg,List.countP_eq_length_filter,highCap,b] using h

/-- The numeric demand of a sorted row is precisely its actual
outside degree once its 12/11/10 degree flag is fixed. -/
theorem actual_need (f : Roster G L) (s : Scenario) (nd : L.Nodup)
    (sym : ∀ {x y},G x y→G y x) (i : Fin (O' f).length)
    (hflag : deg G L ((O' f).get i)+flag s i.val=12) :
    degreeNeed s (types f) i.val=deg G (O' f) ((O' f).get i) := by
  let x := (O' f).get i
  have hx : x∈f.O := (o_perm f).mem_iff.mp (List.get_mem _ i)
  have h := f.row_miss nd sym x hx
  have e : deg G (O' f) x=deg G f.O x :=
    degree_transport ((o_perm f).nodup_iff.mpr (f.o_nd nd)) (f.o_nd nd)
      (fun _=> (o_perm f).mem_iff) x
  rw [←e] at h
  have a : (part f.N (fun z=>¬G x z)).length=
      (part f.X (fun z=>¬G x z)).length+(part f.S (fun z=>¬G x z)).length := by
    simp [Roster.N,part,List.filter_append]
  rw [a] at h
  unfold degreeNeed
  rw [type_get f i]
  change rowType (rowMask f x)/10+rowType (rowMask f x)%10-flag s i.val=deg G (O' f) x
  rw [row_type_x,row_type_y]
  change deg G L x+flag s i.val=12 at hflag
  omega

/-- The numerical degree filter for all ten rows is discharged from
actual eligible-edge capacity, with no estimate of the missing outer graph. -/
theorem all_actual_totalCap (f : Roster G L) (s : Scenario)
    (hsR : s.R=f.R.length) (hsN : s.neighbors=(coreNeighbors[f.k.val]?).getD [])
    (len : L.length=23) (nd : L.Nodup) (all : ∀ x,x∈L) (irr : ∀ x,¬G x x)
    (sym : ∀ {x y},G x y→G y x) (old : ∀ x y,G x y→Book G 4 x y)
    (hflag : ∀ i : Fin (O' f).length,deg G L ((O' f).get i)+flag s i.val=12) :
    (List.range 10).all (fun i=>decide (degreeNeed s (types f) i≤totalCap s (rows f) i))=true := by
  apply List.all_eq_true.mpr
  intro j hj
  let i : Fin (O' f).length := ⟨j,by rw [o_len f];exact List.mem_range.mp hj⟩
  have a := actual_need f s nd sym i (hflag i)
  have b := actual_totalCap f s hsR hsN len nd all irr sym old i
  apply decide_eq_true_eq.mpr
  change degreeNeed s (types f) i.val≤totalCap s (rows f) i.val
  rw [a]
  exact b

theorem take_prefix {A : Type} (a b : List A) :
    (a++b).take a.length=a := by
  induction a with
  | nil => rfl
  | cons x a ih => simp [List.take,ih]

theorem high_mask_prefix (f : Roster G L) (s : Scenario) (hsR : s.R=f.R.length) :
    (rows f).take s.R=(R' f).map (rowMask f) := by
  unfold rows O'
  rw [List.map_append,hsR,←r_len f]
  have eq : ((R' f).map (rowMask f)).length=(R' f).length := by simp
  rw [←eq]
  exact take_prefix _ _

theorem fold_bound {A : Type} (a : List A) (F : Nat→A→Nat) (B n : Nat)
    (h : n≤B) (step : ∀ j∈a,∀ m,m≤B→F m j≤B) : a.foldl F n≤B := by
  induction a generalizing n with
  | nil => exact h
  | cons x a ih =>
    exact ih (F n x) (step x (by simp) n h)
      (fun j hj m hm=>step j (by simp [hj]) m hm)

/-- High-row demand includes every exact pair-floor implication of
an adjacent high-neighborhood column. -/
theorem actual_highNeed (f : Roster G L) (s : Scenario) (nd : L.Nodup)
    (len : L.length=23) (all : ∀ x,x∈L) (irr : ∀ x,¬G x x)
    (sym : ∀ {x y},G x y→G y x) (old : ∀ x y,G x y→Book G 4 x y)
    (hsR : s.R=f.R.length)
    (hlo : lo s+6=20-f.K.length)
    (i : Fin (O' f).length) (hi : i.val<f.R.length) :
    highNeed s (types f) (rows f) i.val≤deg G (R' f) ((O' f).get i) := by
  let w := (O' f).get i
  let j' : Fin (R' f).length := ⟨i.val,by rw [r_len];exact hi⟩
  have wr : w=(R' f).get j' := by
    unfold w O'
    have q : i.val<(R' f).length := by rw [r_len];exact hi
    simp [List.getElem_append_left,q,j']
  have hw : w∈f.R := (r_perm f).mem_iff.mp (by rw [wr];exact List.get_mem _ _)
  have hH : w∈f.H := part_mem.mpr ⟨(f.r_mem w |>.mp hw).1,(f.r_mem w |>.mp hw).2.1⟩
  have E : deg G (R' f) w=deg G f.R w :=
    degree_transport ((r_perm f).nodup_iff.mpr (f.r_nd nd)) (f.r_nd nd)
      (fun _=> (r_perm f).mem_iff) w
  have bill := f.high_row_count nd sym w hw
  rw [←E] at bill
  have dh := f.high_degrees w hH
  have lbound : lo s≤deg G f.H w := by
    rcases f.profile with p|p
    · have q : lo s=4 := by simp [lo,hsR,p.1]
      have h : 4≤deg G f.H w := dh.2.1
      omega
    · have q : lo s=5 := by simp [lo,hsR,p.1]
      have h : 5≤deg G f.H w := dh.2.2.2 p.2.2.1
      omega
  have hx := part_lengths f.X (G w)
  rw [f.nx] at hx
  unfold highNeed
  rw [type_get f i,row_type_x,mask_get f i,high_mask_prefix f s hsR]
  apply fold_bound
  · change (part f.X (fun z=>¬G w z)).length-(6-lo s)≤deg G (R' f) w
    omega
  · intro j hj m hm
    have hj' := List.mem_range.mp hj
    let z := f.X.get ⟨j,by rw [f.nx];exact hj'⟩
    by_cases e : G w z
    · have b := rowMask_bit f w j (by omega)
      have q := coreVertex_x f ⟨j,by omega⟩ hj'
      change f.N.get ⟨j,by rw [f.n_len];omega⟩=z at q
      rw [q] at b
      have bz : bit (rowMask f w) j=0 := by rw [b];simp [boolNum,e]
      have hz : z∈f.X := List.get_mem _ _
      have hZ : z∈f.H := part_mem.mpr ⟨(f.x_mem z |>.mp hz).1,(f.x_mem z |>.mp hz).2.1⟩
      have pair := f.high_pair_floor len nd sym old hH hZ e
      have c := f.high_column_count len nd all irr sym old z hz
      have cc := ordered_high_column f nd sym j hj'
      change misses ((R' f).map (rowMask f)) j=(part f.R (fun v=>¬G z v)).length at cc
      change (if bit (rowMask f w) j=1 then m else max m
        ((lo s+6)-(s.R+1-misses ((R' f).map (rowMask f)) j)-
          (6-(part f.X (fun z=>¬G w z)).length)))≤deg G (R' f) w
      rw [bz,if_neg (by decide),cc,hsR]
      apply Nat.max_le.mpr
      exact ⟨hm,by omega⟩
    · have b := rowMask_bit f w j (by omega)
      have q := coreVertex_x f ⟨j,by omega⟩ hj'
      change f.N.get ⟨j,by rw [f.n_len];omega⟩=z at q
      rw [q] at b
      have bz : bit (rowMask f w) j=1 := by rw [b];simp [boolNum,e]
      change (if bit (rowMask f w) j=1 then m else _)≤deg G (R' f) w
      rw [bz,if_pos rfl]
      exact hm

#print axioms actual_highNeed
#print axioms actual_need
#print axioms all_actual_totalCap
#print axioms actual_highCap
#print axioms actual_totalCap
#print axioms ordered_column_count
#print axioms ordered_high_column
#print axioms high_row_sum_min
#print axioms ordered_totals
#print axioms index_filter
#print axioms index_capacity
#print axioms o_perm
#print axioms key_mono
#print axioms r_sorted
#print axioms t_sorted
#print axioms ten_last
#print axioms ordered_high_types
#print axioms ordered_low_types
end
end Erdos600.TwentyThreeOrdered
