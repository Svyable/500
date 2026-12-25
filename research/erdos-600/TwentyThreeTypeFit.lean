import TwentyThreeLayout
import TwentyThreeFiniteFit

namespace Erdos600
namespace TwentyThreeTypeFit
open Seventeen TwentyThree TwentyThreeMasks TwentyThreeCycle TwentyThreeFinite
open TwentyThreeRoster TwentyThreeMaskTransport TwentyThreeOrdered TwentyThreeLayout
open Classical
noncomputable section
variable {V : Type} {G : V→V→Prop} {L : List V}

private theorem any_of_mem {A : Type} (l : List A) (g : A→Bool) {x : A}
    (hx : x∈l) (h : g x=true) : l.any g=true := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    rcases List.mem_cons.mp hx with e|e
    · subst y; simp [h]
    simp [ih e]

theorem actual_active (f : Roster G L) (lay : Layout f)
    (s : Scenario) (hsS : s.special=lay.special)
    (hsM : s.missing=(canonical[f.k.val]?).getD [])
    (ht : matchingTables s=true)
    (len : L.length=23) (nd : L.Nodup)
    (sym : ∀ {x y},G x y→G y x) (old : ∀ x y,G x y→Book G 4 x y)
    {w : V} (hw : w∈f.O) : active s (rowType (rowMask f w))=true := by
  have ho := actual_ordinaryOK f len nd sym old s hsM (by
    intro j hj
    rw [lay.column_degree,if_neg (fun e=>hj (e.trans hsS.symm))]) w hw
  have hm := matching_options s ht (rowMask_bound f w) ho
  unfold active
  cases eq : s.options[rowType (rowMask f w)]?.getD [] with
  | nil => simp [eq] at hm
  | cons a l => rfl

theorem actual_partner (f : Roster G L) (lay : Layout f)
    (s : Scenario) (hsS : s.special=lay.special)
    (hsM : s.missing=(canonical[f.k.val]?).getD [])
    (hsN : s.neighbors=(coreNeighbors[f.k.val]?).getD [])
    (ht : matchingTables s=true)
    (len : L.length=23) (nd : L.Nodup) (all : ∀ x,x∈L) (irr : ∀ x,¬G x x)
    (sym : ∀ {x y},G x y→G y x) (old : ∀ x y,G x y→Book G 4 x y)
    {x y : V} (hx : x∈f.O) (hy : y∈f.O) (e : G x y)
    (hh : Bool) (hhigh : hh=true→12≤deg G L x ∧ 12≤deg G L y) :
    hasPartner s (rowType (rowMask f x)) hh=true := by
  have optx := actual_option_flat f lay s hsS hsM ht len nd sym old hx
  have opty := actual_option_flat f lay s hsS hsM ht len nd sym old hy
  have act := actual_active f lay s hsS hsM ht len nd sym old hy
  have hxy := f.actual_edge_allowed len nd all irr sym old hx hy e
  have edge := actual_allowedEdge f len nd sym old s hsN x y hxy hh hhigh
  have te := matching_typeEdge s ht optx opty hh edge
  have bound := row_bound f y
  unfold hasPartner
  apply any_of_mem _ _ (List.mem_range.mpr (by omega : rowType (rowMask f y)<67))
  simp [act,te]

private theorem edge_of_positive {A : Type} (xs : List A) (p : A→Prop)
    (h : 0<(part xs p).length) : ∃ x∈xs,p x := by
  cases e : part xs p with
  | nil => simp [e] at h
  | cons x ys =>
    have h : x∈part xs p := by rw [e];simp
    exact ⟨x,(part_mem.mp h).1,(part_mem.mp h).2⟩

private theorem degree_positive (A : List V) (w : V)
    (h : 0<deg G A w) : ∃ x∈A,G w x := by
  rw [←filter_degree_length] at h
  exact edge_of_positive A (G w) h

private theorem row_parts (f : Roster G L) (w : V) :
    (part f.N (fun z=>¬G w z)).length=
      rowType (rowMask f w)/10+rowType (rowMask f w)%10 := by
  rw [row_type_x,row_type_y]
  simp [Roster.N,part,List.filter_append]

/-- The exact row type of every high outside vertex passes the small
checked high-type roster filter. -/
theorem actual_high_fit (f : Roster G L) (lay : Layout f)
    (s : Scenario) (hsR : s.R=f.R.length) (hsS : s.special=lay.special)
    (hsM : s.missing=(canonical[f.k.val]?).getD [])
    (hsN : s.neighbors=(coreNeighbors[f.k.val]?).getD [])
    (ht : matchingTables s=true)
    (len : L.length=23) (nd : L.Nodup) (all : ∀ x,x∈L) (irr : ∀ x,¬G x x)
    (sym : ∀ {x y},G x y→G y x) (old : ∀ x y,G x y→Book G 4 x y)
    {w : V} (hw : w∈f.R) : highFit s (rowType (rowMask f w))=true := by
  let t := rowType (rowMask f w)
  have ho : w∈f.O := List.mem_append.mpr (Or.inl hw)
  have hH : w∈f.H := part_mem.mpr ⟨(f.r_mem w |>.mp hw).1,(f.r_mem w |>.mp hw).2.1⟩
  have d := f.high_degrees w hH
  have bill := f.row_miss nd sym w ho
  rw [row_parts] at bill
  change deg G f.O w+12=deg G L w+(t/10+t%10) at bill
  have cap : deg G f.O w≤9 := by
    rw [←filter_degree_length]
    have h := part_lengths f.O (G w)
    rw [f.o_len] at h
    have nn : w∈part f.O (fun x=>¬G w x) := part_mem.mpr ⟨ho,irr w⟩
    have positive : (part f.O (fun x=>¬G w x)).length>0 := by
      cases eq : part f.O (fun x=>¬G w x) with
      | nil => simp [eq] at nn
      | cons _ _ => simp
    omega
  have y := f.high_y_cap nd w hw
  rw [←row_type_y] at y
  have hyl : t%10≤10-s.R := by
    change t%10≤f.T.length at y
    rcases f.profile with p|p <;> omega
  have act := actual_active f lay s hsS hsM ht len nd sym old ho
  have total : t/10+t%10≤9 := by omega
  have totalPartner : (decide (t/10+t%10=0) || hasPartner s t false)=true := by
    by_cases q : t/10+t%10=0
    · simp [q]
    · have positive : 0<deg G f.O w := by omega
      obtain ⟨z,hz,e⟩ := degree_positive f.O w positive
      have p := actual_partner f lay s hsS hsM hsN ht len nd all irr sym old ho hz e false
        (by intro e;cases e)
      change hasPartner s t false=true at p
      simp [p]
  have highPartner : (decide (t/10≤6-lo s) || hasPartner s t true)=true := by
    by_cases q : t/10≤6-lo s
    · simp [q]
    have b := f.high_row_count nd sym w hw
    rw [←row_type_x] at b
    have low : lo s≤deg G f.H w := by
      rcases f.profile with p|p
      · have h : lo s=4 := by simp [lo,hsR,p.1]
        have z : 4≤deg G f.H w := d.2.1
        omega
      · have h : lo s=5 := by simp [lo,hsR,p.1]
        have z : 5≤deg G f.H w := d.2.2.2 p.2.2.1
        omega
    change deg G f.R w+6=deg G f.H w+t/10 at b
    have hlo : lo s≤6 := by unfold lo;split <;> omega
    have positive : 0<deg G f.R w := by omega
    obtain ⟨z,hz,e⟩ := degree_positive f.R w positive
    have zh : z∈f.O := List.mem_append.mpr (Or.inl hz)
    have p := actual_partner f lay s hsS hsM hsN ht len nd all irr sym old ho zh e true
      (fun _=>⟨(f.r_mem w |>.mp hw).2.1,(f.r_mem z |>.mp hz).2.1⟩)
    change hasPartner s t true=true at p
    simp [p]
  change highFit s t=true
  unfold highFit
  change active s t=true at act
  rw [act,show decide (t/10+t%10≤9)=true by simp [total],
    show decide (t%10≤10-s.R)=true by simp [hyl],totalPartner,highPartner] <;> decide

/-- Every low outside vertex has the exact degree-offset type used
by the ordinary or distinguished degree-ten roster. -/
theorem actual_low_fit (f : Roster G L) (lay : Layout f)
    (s : Scenario) (hsS : s.special=lay.special)
    (hsM : s.missing=(canonical[f.k.val]?).getD [])
    (hsN : s.neighbors=(coreNeighbors[f.k.val]?).getD [])
    (ht : matchingTables s=true)
    (len : L.length=23) (nd : L.Nodup) (all : ∀ x,x∈L) (irr : ∀ x,¬G x x)
    (sym : ∀ {x y},G x y→G y x) (old : ∀ x y,G x y→Book G 4 x y)
    {w : V} (hw : w∈f.T) (d : Nat) (hd : deg G L w+d=12) :
    lowFit s (rowType (rowMask f w)) d=true := by
  let t := rowType (rowMask f w)
  have ho : w∈f.O := List.mem_append.mpr (Or.inr hw)
  have bill := f.row_miss nd sym w ho
  rw [row_parts] at bill
  change deg G f.O w+12=deg G L w+(t/10+t%10) at bill
  have cap : deg G f.O w≤9 := by
    rw [←filter_degree_length]
    have h := part_lengths f.O (G w)
    rw [f.o_len] at h
    have nn : w∈part f.O (fun x=>¬G w x) := part_mem.mpr ⟨ho,irr w⟩
    have positive : (part f.O (fun x=>¬G w x)).length>0 := by
      cases eq : part f.O (fun x=>¬G w x) with
      | nil => simp [eq] at nn
      | cons _ _ => simp
    omega
  have act : active s t=true := actual_active f lay s hsS hsM ht len nd sym old ho
  have q1 : d≤t/10+t%10 := by omega
  have q2 : t/10+t%10≤9+d := by omega
  have partner : (decide (t/10+t%10=d) || hasPartner s t false)=true := by
    by_cases q : t/10+t%10=d
    · simp [q]
    have positive : 0<deg G f.O w := by omega
    obtain ⟨z,hz,e⟩ := degree_positive f.O w positive
    have p := actual_partner f lay s hsS hsM hsN ht len nd all irr sym old ho hz e false
      (by intro e;cases e)
    change hasPartner s t false=true at p
    simp [p]
  change lowFit s t d=true
  unfold lowFit
  simp [act,q1,q2,partner]

private theorem low_not_ten (f : Roster G L) {w : V} (hw : w∈f.T)
    (h : (part f.T (fun x=>deg G L x=10)).length=0) : deg G L w≠10 := by
  intro e
  have w' : w∈part f.T (fun x=>deg G L x=10) := part_mem.mpr ⟨hw,e⟩
  cases q : part f.T (fun x=>deg G L x=10) with
  | nil => simp [q] at w'
  | cons _ _ => simp [q] at h

theorem exact_y_total (f : Roster G L) (lay : Layout f) (s : Scenario)
    (hsR : s.R=f.R.length) (hsS : s.special=lay.special)
    (len : L.length=23) (nd : L.Nodup) (all : ∀ x,x∈L) (irr : ∀ x,¬G x x)
    (sym : ∀ {x y},G x y→G y x) (old : ∀ x y,G x y→Book G 4 x y) :
    ysum (types f)=yTotal s := by
  rw [(ordered_totals f len nd all irr sym old).2]
  have count := low_count f nd
  have t := lay.lowTen
  unfold yTotal
  rw [hsS]
  rcases f.profile with p|p
  · have e := lay.high6_noSpecial p.1
    rw [e]
    rw [if_neg (by intro h;omega)] at t
    simp only [if_pos rfl]
    omega
  · by_cases e : lay.special=6
    · rw [e]
      rw [if_pos ⟨p.1,e⟩] at t
      simp only [if_pos rfl]
      omega
    · rw [if_neg e]
      rw [if_neg (fun p=>e p.2)] at t
      omega

/-- The actual sorted graph-row types belong to the checked finite
profile list, including the distinguished degree-ten tail case. -/
theorem actual_profile_member (f : Roster G L) (lay : Layout f)
    (s : Scenario) (hsR : s.R=f.R.length) (hsS : s.special=lay.special)
    (hsM : s.missing=(canonical[f.k.val]?).getD [])
    (hsN : s.neighbors=(coreNeighbors[f.k.val]?).getD [])
    (ht : matchingTables s=true) (hf : fitTable s=true)
    (len : L.length=23) (nd : L.Nodup) (all : ∀ x,x∈L) (irr : ∀ x,¬G x x)
    (sym : ∀ {x y},G x y→G y x) (old : ∀ x y,G x y→Book G 4 x y) :
    types f∈profiles s := by
  let ty := fun w=>rowType (rowMask f w)
  let hi := (R' f).map ty
  let lo' := (T' f).map ty
  have eq : types f=hi++lo' := by simp [types,rows,O',List.map_map,List.map_append,hi,lo',ty,Function.comp_def]
  have hr : hi.length=s.R := by simp [hi,hsR,r_len]
  have tl : (T' f).length=10-s.R := by
    rw [show (T' f).length=f.T.length from (t_perm f).length_eq,hsR]
    rcases f.profile with p|p <;> omega
  have x := (ordered_totals f len nd all irr sym old).1
  have y := exact_y_total f lay s hsR hsS len nd all irr sym old
  rw [eq] at x y
  have hmin := high_row_sum_min f len nd all irr sym old
  rw [List.map_map] at hmin
  change 6*(f.R.length-5)≤xsum hi at hmin
  rw [←hsR] at hmin
  have cap := actual_profileOK f lay s hsR hsS hsN hsM ht len nd all irr sym old
  rw [eq] at cap
  rw [eq]
  apply profiles_complete s hi lo' hr (ordered_high_types f) _ x y hmin _ cap
  · intro t hm
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hm
    have h := actual_high_fit f lay s hsR hsS hsM hsN ht len nd all irr sym old
      ((r_perm f).mem_iff.mp hw)
    exact fit_table_high s hf _ (by have := row_bound f w;omega) h
  · by_cases special : s.R=7 ∧ s.special=6
    · have one : (part f.T (fun w=>deg G L w=10)).length=1 := by
        rw [lay.lowTen,if_pos (by simpa [hsR,hsS] using special)]
      let T := T' f
      have htlen : T.length=3 := by change (T' f).length=3;omega
      have ne : T≠[] := by intro q;rw [q] at htlen;omega
      let A := T.dropLast
      let w := T.getLast ne
      have split : A++[w]=T := List.dropLast_concat_getLast ne
      have al : A.length=2 := by
        have h := congrArg List.length split
        simp only [List.length_append,List.length_cons,List.length_nil] at h
        omega
      have wt : w∈T := by rw [←split];simp
      have wd : deg G L w=10 := by
        let i : Fin T.length := ⟨T.length-1,by omega⟩
        have wi : T.get i=w := by
          unfold w
          rw [List.getLast_eq_getElem]
          rfl
        exact wi ▸ (unique_low_last f nd one i).mpr (by change T.length-1+1=T.length;omega)
      have aord : ∀ z∈A,deg G L z≠10 := by
        intro z hz de
        obtain ⟨k,hk,kz⟩ := List.getElem_of_mem hz
        let i : Fin T.length := ⟨k,by omega⟩
        have zi : T.get i=z := by
          have h := congrArg (fun l : List V=>l[k]?) split
          have h1 : k<(A++[w]).length := by simp;omega
          have h2 : k<T.length := i.isLt
          rw [List.getElem?_eq_getElem h1,List.getElem?_eq_getElem h2,List.getElem_append_left hk] at h
          exact (Option.some.inj h).symm.trans kz
        have dt : deg G L (T.get i)=10 := zi.symm ▸ de
        have last := (unique_low_last f nd one i).mp dt
        change i.val+1=T.length at last
        omega
      have sorted := t_sorted f
      change T.Pairwise (fun a b=>lowKey f a≤lowKey f b) at sorted
      rw [←split] at sorted
      have ap := (List.pairwise_append.mp sorted).1
      have asp : (A.map ty).Pairwise (fun a b=>a≤b) :=
        List.Pairwise.map _ (fun a b h=>h) (List.Pairwise.imp_of_mem
          (fun {a b} ha hb h=>(key_mono f a b (low_same_order f a b h
            (by simp [aord a ha,aord b hb]))).1) ap)
      have aopt : ∀ t∈A.map ty,t∈s.lowTypes := by
        intro t hx
        obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
        have zT : z∈T := by rw [←split];exact List.mem_append.mpr (Or.inl hz)
        have zt : z∈f.T := (t_perm f).mem_iff.mp zT
        have d := f.low_degrees z (part_mem.mpr ⟨(f.t_mem z |>.mp zt).1,(f.t_mem z |>.mp zt).2.1⟩)
        have h : deg G L z+1=12 := by have n := aord z hz;omega
        exact fit_table_low s hf _ (by have := row_bound f z;omega)
          (actual_low_fit f lay s hsS hsM hsN ht len nd all irr sym old zt 1 h)
      have wt' : w∈f.T := (t_perm f).mem_iff.mp wt
      have wopt : ty w∈s.lowTenTypes := fit_table_ten s hf _
        (by have := row_bound f w;omega)
        (actual_low_fit f lay s hsS hsM hsN ht len nd all irr sym old wt' 2 (by omega))
      have le : lo'=A.map ty++[ty w] := by
        unfold lo'
        change T.map ty=_
        rw [←split,List.map_append]
        rfl
      rw [le]
      exact lowCandidates_ten_complete s (A.map ty) (ty w) special
        (by simp [al,special.1]) asp aopt wopt
    have zero : (part f.T (fun w=>deg G L w=10)).length=0 := by
      rw [lay.lowTen,if_neg (fun h=>special (by simpa [hsR,hsS] using h))]
    have all' : ∀ w∈T' f,deg G L w≠10 := fun w hw=>low_not_ten f ((t_perm f).mem_iff.mp hw) zero
    apply lowCandidates_noTen_complete s lo' special (by simp [lo',tl]) (ordered_low_types f all')
    intro t hm
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hm
    have zt := (t_perm f).mem_iff.mp hz
    have d := f.low_degrees z (part_mem.mpr ⟨(f.t_mem z |>.mp zt).1,(f.t_mem z |>.mp zt).2.1⟩)
    have h : deg G L z+1=12 := by have n := all' z hz;omega
    exact fit_table_low s hf _ (by have := row_bound f z;omega)
      (actual_low_fit f lay s hsS hsM hsN ht len nd all irr sym old zt 1 h)

/-- A zero-profile certificate alone excludes the actual graph layout;
no recursive row-completion search is needed for those four cases. -/
theorem actual_no_profile (f : Roster G L) (lay : Layout f)
    (s : Scenario) (hsR : s.R=f.R.length) (hsS : s.special=lay.special)
    (hsM : s.missing=(canonical[f.k.val]?).getD [])
    (hsN : s.neighbors=(coreNeighbors[f.k.val]?).getD [])
    (ht : matchingTables s=true) (hf : fitTable s=true)
    (empty : (profiles s).all (fun p=>([] : List (List Nat)).contains p)=true)
    (len : L.length=23) (nd : L.Nodup) (all : ∀ x,x∈L) (irr : ∀ x,¬G x x)
    (sym : ∀ {x y},G x y→G y x) (old : ∀ x y,G x y→Book G 4 x y) : False := by
  have h := actual_profile_member f lay s hsR hsS hsM hsN ht hf len nd all irr sym old
  have q := List.all_eq_true.mp empty (types f) h
  simp at q

#print axioms actual_no_profile
#print axioms actual_profile_member
#print axioms exact_y_total
#print axioms actual_low_fit
#print axioms actual_active
#print axioms actual_partner
#print axioms actual_high_fit
end
end Erdos600.TwentyThreeTypeFit
