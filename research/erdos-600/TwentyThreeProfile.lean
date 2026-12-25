import TwentyThree

namespace Erdos600
namespace TwentyThree
noncomputable section
open Classical
open Seventeen
variable {V : Type}

/-- The bounded-support iteration pays for the entire 13–high seam:
three possible pages first reduce to degree nine, two to degree eight,
one to degree seven, which is absent. -/
theorem high_thirteen_no_high_small_pool {G : V → V → Prop} {L : List V}
    (len : L.length=23) (nd : L.Nodup) (_all : ∀ x, x∈L)
    (sym : ∀ {x y}, G x y → G y x) (old : ∀ x y, G x y → Book G 4 x y)
    (range : ∀ z, 8≤deg G L z)
    (c10 : (part L (fun z=>deg G L z≤10)).length≤3)
    (c9 : (part L (fun z=>deg G L z≤9)).length≤2)
    (c8 : (part L (fun z=>deg G L z≤8)).length≤1)
    {x y : V} (hx : 13≤deg G L x) (hy : 12≤deg G L y) : ¬G x y := by
  intro e
  have cap := page_cap (G := G) nd old e
  have count10 := page_class_bound (G := G) (L := L) (fun z=>deg G L z≤10) x y (by
    intro z _ p
    have t := page_third_limit (G := G) len nd sym old e p cap
    omega)
  have p3 : Lower.pg G L x y≤3 := by omega
  have count9 := page_class_bound (G := G) (L := L) (fun z=>deg G L z≤9) x y (by
    intro z _ p
    have t := page_third_limit (G := G) len nd sym old e p p3
    omega)
  have p2 : Lower.pg G L x y≤2 := by omega
  have count8 := page_class_bound (G := G) (L := L) (fun z=>deg G L z≤8) x y (by
    intro z _ p
    have t := page_third_limit (G := G) len nd sym old e p p2
    omega)
  have p1 : Lower.pg G L x y≤1 := by omega
  obtain ⟨⟨z,p⟩,_,_,_⟩ := old x y e
  have t := page_third_limit (G := G) len nd sym old e p p1
  have r := range z
  omega

theorem broad_low_counts (L : List V) (f : V → Nat)
    (range : ∀ x∈L,7≤f x ∧ f x≤13) :
    let ds := L.map f
    (part L (fun x=>f x≤8)).length=num ds 7+num ds 8 ∧
    (part L (fun x=>f x≤9)).length=num ds 7+num ds 8+num ds 9 ∧
    (part L (fun x=>f x≤10)).length=num ds 7+num ds 8+num ds 9+num ds 10 := by
  induction L with
  | nil => simp [part,num]
  | cons x L ih =>
    have r := range x (by simp)
    have i := ih (fun y hy=>range y (by simp [hy]))
    have c : f x=7 ∨ f x=8 ∨ f x=9 ∨ f x=10 ∨ f x=11 ∨ f x=12 ∨ f x=13 := by omega
    rcases c with h|h|h|h|h|h|h <;>
      simp [part,num,List.filter_cons,List.countP_cons,h] at i ⊢ <;> omega

/-- The same graph's profile gate and iterative page cutoff eliminate
all degree-eight vertices and all but at most one degree-nine vertex. -/
theorem low_degree_gate {G : V → V → Prop} {L : List V}
    (len : L.length=23) (nd : L.Nodup) (all : ∀ x, x∈L)
    (sym : ∀ {x y}, G x y → G y x) (old : ∀ x y, G x y → Book G 4 x y)
    (edges : arcs G L=266) :
    let ds := L.map (deg G L)
    num ds 8=0 ∧ num ds 9≤1 ∧ (∀ z,9≤deg G L z) := by
  let d := deg G L
  let ds := L.map d
  let H := part L (fun z=>12≤d z)
  let K := part L (fun z=>¬12≤d z)
  have r (z : V) (hz : z∈L) : 7≤d z ∧ d z≤13 :=
    ⟨(initial_degree_range (G := G) len nd sym old edges z hz).1,
      maximum_degree_le_thirteen (G := G) len nd all sym old edges z⟩
  have gate := broad_profile_gate (G := G) len nd all sym old edges
  change num ds 7=0 ∧
    12*num ds 8+6*num ds 9+2*num ds 10+2*num ds 13≤20 ∧
    42*num ds 8+27*num ds 9+13*num ds 10≤32+10*num ds 13 ∧
    num ds 12+2*num ds 13=13+3*num ds 8+2*num ds 9+num ds 10 at gate
  have low := broad_low_counts L d r
  change (part L (fun x=>d x≤8)).length=num ds 7+num ds 8 ∧
    (part L (fun x=>d x≤9)).length=num ds 7+num ds 8+num ds 9 ∧
    (part L (fun x=>d x≤10)).length=num ds 7+num ds 8+num ds 9+num ds 10 at low
  have bc := broad_profile_counts L d r
  have hcount : H.length=num ds 12+num ds 13 := bc.2.2.2.1
  have plen := part_lengths L (fun z=>12≤d z)
  change H.length+K.length=L.length at plen
  have min8 (z : V) : 8≤d z := by
    have rr := r z (all z)
    by_cases h : 8≤d z
    · exact h
    have eq : d z=7 := by omega
    have zmem : z∈part L (fun x=>d x=7) := part_mem.mpr ⟨all z,eq⟩
    have pos := member_length_pos zmem
    have cc := degree_part_count L d 7
    change (part L (fun x=>d x=7)).length=num ds 7 at cc
    omega
  have prune : num ds 8=0 ∧ num ds 9≤1 := by
    by_cases good : num ds 8=0 ∧ num ds 9≤1
    · exact good
    have a10 : (part L (fun z=>d z≤10)).length≤3 := by omega
    have a9 : (part L (fun z=>d z≤9)).length≤2 := by omega
    have a8 : (part L (fun z=>d z≤8)).length≤1 := by omega
    have pos : 0<num ds 13 := by omega
    have eq := degree_part_count L d 13
    change (part L (fun z=>d z=13)).length=num ds 13 at eq
    have positive : 0<(part L (fun z=>d z=13)).length := by omega
    obtain ⟨v,hv⟩ := member_of_length_pos positive
    have dv := (part_mem.mp hv).2
    have dv13 : 13≤deg G L v := by change 13≤d v; omega
    have sub : ∀ z∈part L (G v), z∈K := by
      intro z hz
      have hh := part_mem.mp hz
      apply part_mem.mpr
      refine ⟨hh.1,?_⟩
      intro high
      exact high_thirteen_no_high_small_pool (G := G) len nd all sym old min8 a10 a9 a8 dv13 high hh.2
    have bound := subset_length (part_nodup nd (G v)) sub
    rw [filter_degree_length] at bound
    change d v≤K.length at bound
    omega
  refine ⟨prune.1,prune.2,?_⟩
  intro z
  change 9≤d z
  have rr := min8 z
  by_cases h : 9≤d z
  · exact h
  have eq : d z=8 := by omega
  have m : z∈part L (fun x=>d x=8) := part_mem.mpr ⟨all z,eq⟩
  have p := member_length_pos m
  have c := degree_part_count L d 8
  change (part L (fun x=>d x=8)).length=num ds 8 at c
  omega

/-- A page count splits over two disjoint support classes which cover
every page; this is an exact local incidence identity. -/
private theorem split_page_support {G : V → V → Prop} (L : List V)
    (v w : V) (p q : V → Prop)
    (dis : ∀ z∈L, ¬(p z ∧ q z))
    (cover : ∀ z∈L, Page G v w z → p z ∨ q z) :
    Lower.pg G (part L p) v w+Lower.pg G (part L q) v w=Lower.pg G L v w := by
  induction L with
  | nil => rfl
  | cons z L ih =>
    have d := dis z (by simp)
    have c := cover z (by simp)
    have a := ih (fun x hx=>dis x (by simp [hx])) (fun x hx h=>cover x (by simp [hx]) h)
    by_cases hp : p z <;> by_cases hq : q z <;> by_cases he : Page G v w z
    all_goals first
      | exact False.elim (d ⟨hp,hq⟩)
      | exact False.elim ((c he).elim hp hq)
      | simp [part,Lower.pg,Lower.cnt,List.filter_cons,List.countP_cons,hp,hq,he] at a ⊢ <;> omega

/-- Removing isolated vertices of a list leaves its oriented arc count
unchanged. This retains the nonisolated support size in the page tariff. -/
private theorem isolated_arc_trim {G : V → V → Prop} (A : List V)
    (sym : ∀ {x y}, G x y → G y x) :
    arcs G (part A (fun x=>0<deg G A x))=arcs G A := by
  let R := part A (fun x=>0<deg G A x)
  let Z := part A (fun x=>¬0<deg G A x)
  have noZ (x : V) (hx : x∈A) : deg G Z x=0 := by
    apply deg_zero_on
    intro z hz e
    have zm := part_mem.mp hz
    have zero : deg G A z=0 := by omega
    have h := List.countP_eq_zero.mp (show A.countP (fun w=>decide (G z w))=0 from zero)
    simpa [sym e] using h x hx
  have hdeg (x : V) (hx : x∈R) : deg G R x=deg G A x := by
    have p := deg_partition G A (fun x=>0<deg G A x) x
    change deg G R x+deg G Z x=deg G A x at p
    have z := noZ x (part_mem.mp hx).1
    omega
  change sumOn R (deg G R)=sumOn A (deg G A)
  have e := sumOn_congr R (deg G R) (deg G A) hdeg
  have s := sumOn_partition A (fun x=>0<deg G A x) (deg G A)
  change sumOn R (deg G A)+sumOn Z (deg G A)=sumOn A (deg G A) at s
  have z : sumOn Z (deg G A)=0 := by
    calc
      _ = sumOn Z (fun _=>0) := by
        apply sumOn_congr
        intro x hx
        have h := (part_mem.mp hx).2
        omega
      _ = _ := sumOn_zero Z
  omega

/-- The exact individual low-eleven page tariff. A degree-eleven vertex's
degree-twelve neighbors which are nonisolated among themselves require
four pages from saturation. Each isolated neighbor requires one.
When there are at most six such neighbors, the low-page demand is at
least their count; with at most seven it loses at most three. -/
theorem low_eleven_page_tariff {G : V → V → Prop} {L : List V}
    (len : L.length=23) (nd : L.Nodup) (all : ∀ x, x∈L)
    (sym : ∀ {x y}, G x y → G y x) (old : ∀ x y, G x y → Book G 4 x y)
    (range : ∀ z, deg G L z≤13)
    (no13 : ∀ x y, 13≤deg G L x → 12≤deg G L y → ¬G x y)
    (u : V) (du : deg G L u=11)
    (hcap : (part L (fun z=>deg G L z=12)).length≤7) :
    let A := part L (fun x=>G u x ∧ deg G L x=12)
    let K := part L (fun z=>deg G L z≤11)
    A.length≤sumOn A (Lower.pg G K u)+
      (if (part L (fun z=>deg G L z=12)).length≤6 then 0 else 3) := by
  let d := deg G L
  let A := part L (fun x=>G u x ∧ d x=12)
  let K := part L (fun z=>d z≤11)
  let R := part A (fun x=>0<deg G A x)
  let H12 := part L (fun z=>d z=12)
  change H12.length≤7 at hcap
  change A.length≤sumOn A (Lower.pg G K u)+(if H12.length≤6 then 0 else 3)
  have Acap : A.length≤H12.length :=
    count_part_subset nd (fun x=>G u x ∧ d x=12) (fun x=>d x=12) (fun x _ h=>h.2)
  have Rcap : R.length≤A.length :=
    subset_length (part_nodup (part_nodup nd _) _) (fun x hx=>(part_mem.mp hx).1)
  have charge (x : V) (hx : x∈A) :
      1+(if 0<deg G A x then 3 else 0)≤Lower.pg G K u x+deg G A x := by
    have mh := (part_mem.mp hx).2
    change G u x ∧ d x=12 at mh
    have split := split_page_support L u x (fun z=>G u z ∧ d z=12) (fun z=>d z≤11)
      (by intro z _ h; have a:=h.1.2; have b:=h.2; omega)
      (by
        intro z _ p
        have h := range z
        change d z≤13 at h
        by_cases low : d z≤11
        · exact Or.inr low
        by_cases eq : d z=12
        · exact Or.inl ⟨p.1,eq⟩
        have z13 : 13≤deg G L z := by change 13≤d z; omega
        have x12 : 12≤deg G L x := by change 12≤d x; omega
        exact False.elim (no13 z x z13 x12 (sym p.2)))
    change Lower.pg G A u x+Lower.pg G K u x=Lower.pg G L u x at split
    have eq : Lower.pg G A u x=deg G A x := by
      rw [page_sumOn,deg_sumOn]
      apply sumOn_congr
      intro z hz
      simp [Page,(part_mem.mp hz).2.1]
    rw [eq] at split
    by_cases non : 0<deg G A x
    · have w : ∃ z∈A, G x z := by
        apply Classical.byContradiction
        intro no
        have z := deg_zero_on A x (fun z hz e=>no ⟨z,hz,e⟩)
        omega
      obtain ⟨z,hz,e⟩ := w
      have mz := (part_mem.mp hz).2
      change G u z ∧ d z=12 at mz
      have sum : deg G L u+deg G L x+deg G L z=35 := by
        change d u+d x+d z=35
        have t : d u=11 := du
        omega
      have sat := ((triangle_cap23 (G := G) len nd old mh.1 e (sym mz.1)).2 sum).1
      rw [if_pos non]
      omega
    rw [if_neg non]
    have pos := page_positive (G := G) all (old u x mh.1)
    omega
  have sums := sumOn_mono A (fun x=>1+(if 0<deg G A x then 3 else 0))
    (fun x=>Lower.pg G K u x+deg G A x) charge
  have cw : sumOn A (fun x=>if 0<deg G A x then 3 else 0)=3*R.length := by
    change sumOn A (fun x=>if 0<deg G A x then 3 else 0)=3*(part A (fun x=>0<deg G A x)).length
    rw [←countWeight A (fun x=>0<deg G A x) 3]
    apply sumOn_congr
    intro x _
    by_cases h : 0<deg G A x <;> simp [h]
  rw [sumOn_add,sumOn_const,cw,sumOn_add] at sums
  change A.length*1+3*R.length≤sumOn A (Lower.pg G K u)+arcs G A at sums
  have trim := isolated_arc_trim (G := G) A sym
  change arcs G R=arcs G A at trim
  have free : ∀ x y z, (G x y ∧ d x=12 ∧ d y=12) →
      ¬Page (fun a b=>G a b ∧ d a=12 ∧ d b=12) x y z := by
    intro x y z e p
    have t := (triangle_cap23 (G := G) len nd old e.1 p.2.1 (sym p.1.1)).1
    change d x+d y+d z≤35 at t
    have a := e.2.1
    have b := e.2.2
    have c := p.1.2.2
    omega
  let F := fun x y => G x y ∧ d x=12 ∧ d y=12
  have sF {x y : V} (e : F x y) : F y x := ⟨sym e.1,e.2.2,e.2.1⟩
  have ae : arcs F R=arcs G R := by
    apply sumOn_congr
    intro x hx
    apply deg_congr
    intro y hy
    have mx := (part_mem.mp (part_mem.mp hx).1).2.2
    have my := (part_mem.mp (part_mem.mp hy).1).2.2
    simp [F,mx,my]
  have mantelR : 2*arcs G R≤R.length*R.length := by
    by_cases hn : 0<R.length
    · have t := mantel (G := F) sF free hn
      rwa [ae] at t
    have h : R=[] := by
      have n : R.length=0 := by omega
      simpa using n
    simp [h,arcs]
  by_cases small : H12.length≤6
  · rw [if_pos small]
    have mul := Nat.mul_le_mul_left R.length (show R.length≤6 by omega)
    omega
  rw [if_neg small]
  by_cases r6 : R.length≤6
  · have mul := Nat.mul_le_mul_left R.length r6
    omega
  have r7 : R.length=7 := by omega
  rw [r7] at mantelR sums
  omega

private theorem sumOn_filter (L : List V) (p : V → Prop) (f : V → Nat) :
    sumOn (part L p) f=sumOn L (fun x=>if p x then f x else 0) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    by_cases h : p x <;> simp [part,sumOn,List.filter_cons,h] at ih ⊢ <;> omega

private theorem degree_three_classes (G : V → V → Prop) (L : List V)
    (f : V → Nat) (range : ∀ x∈L, f x≤13) (u : V) :
    deg G L u=deg G (part L (fun z=>f z≤11)) u+
      deg G (part L (fun z=>f z=12)) u+deg G (part L (fun z=>f z=13)) u := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    have r := range x (by simp)
    have a := ih (fun y hy=>range y (by simp [hy]))
    rcases (show f x≤11 ∨ f x=12 ∨ f x=13 by omega) with h|h|h
    · have h12 : f x≠12 := by omega
      have h13 : f x≠13 := by omega
      by_cases e : G u x <;> simp [part,deg,List.filter_cons,List.countP_cons,h,h12,h13,e] at a ⊢ <;> omega
    · by_cases e : G u x <;> simp [part,deg,List.filter_cons,List.countP_cons,h,e] at a ⊢ <;> omega
    · by_cases e : G u x <;> simp [part,deg,List.filter_cons,List.countP_cons,h,e] at a ⊢ <;> omega

/-- Exact page-cap charge for high13 vertices whose neighbors are all low,
combining the low-eleven local tariff and the complementary low-edge ledger.
The cross gap is the actual one-direction deficit, not an assumed constant. -/
theorem high_thirteen_low_bill {G : V → V → Prop} {L : List V}
    (len : L.length=23) (nd : L.Nodup) (all : ∀ x, x∈L)
    (sym : ∀ {x y}, G x y → G y x) (old : ∀ x y, G x y → Book G 4 x y)
    (range : ∀ z, deg G L z≤13)
    (no13 : ∀ x y, 13≤deg G L x → 12≤deg G L y → ¬G x y)
    (hcap : (part L (fun z=>deg G L z=12)).length≤7) :
    let d := deg G L
    let H12 := part L (fun z=>d z=12)
    let H13 := part L (fun z=>d z=13)
    let K := part L (fun z=>d z≤11)
    let C12 := sumOn K (deg G H12)
    let C13 := sumOn K (deg G H13)
    let W := sumOn K (fun u=>sumOn H13 (fun v=>if G u v then 4-Lower.pg G L u v else 0))
    8*C13+5*C12≤4*sumOn K d+W+
      (part L (fun z=>d z≤10)).length*H12.length+
      (if H12.length≤6 then 0 else 3)*K.length := by
  let d := deg G L
  let H12 := part L (fun z=>d z=12)
  let H13 := part L (fun z=>d z=13)
  let K := part L (fun z=>d z≤11)
  let t := fun u => sumOn H13 (fun v=>if G u v then Lower.pg G L u v else 0)
  let q := fun u => sumOn H12 (fun v=>if G u v then Lower.pg G K u v else 0)
  let w := fun u => sumOn H13 (fun v=>if G u v then 4-Lower.pg G L u v else 0)
  let C12 := sumOn K (deg G H12)
  let C13 := sumOn K (deg G H13)
  let W := sumOn K w
  let err := if H12.length≤6 then 0 else 3
  change 8*C13+5*C12≤4*sumOn K d+W+
    (part L (fun z=>d z≤10)).length*H12.length+err*K.length
  have tSwap (u : V) : t u=sumOn K (fun z=>if G u z then Lower.pg G H13 u z else 0) := by
    change sumOn H13 (fun v=>if G u v then Lower.pg G L u v else 0)=_
    rw [←local_cross_pages G H13 K u sym]
    apply sumOn_congr
    intro v hv
    by_cases e : G u v
    · have h13 : d v=13 := (part_mem.mp hv).2
      have eq := page_on_support_eq (G := G) (L := L) (fun z=>d z≤11) u v (by
        intro z _ p
        by_cases g : d z≤11
        · exact g
        have hv13 : 13≤deg G L v := by change 13≤d v; omega
        have hz12 : 12≤deg G L z := by change 12≤d z; omega
        exact False.elim (no13 v z hv13 hz12 p.2))
      change Lower.pg G K u v=Lower.pg G L u v at eq
      rw [if_pos e,if_pos e,eq]
    simp [e]
  have qSwap (u : V) : q u=sumOn K (fun z=>if G u z then Lower.pg G H12 u z else 0) :=
    local_cross_pages G H12 K u sym
  have pageSum (u z : V) : Lower.pg G H12 u z+Lower.pg G H13 u z≤Lower.pg G L u z := by
    rw [page_sumOn,page_sumOn,page_sumOn]
    exact sumOn_disjoint L (fun x=>d x=12) (fun x=>d x=13)
      (fun x=>if Page G u z x then 1 else 0) (by intro x _ h; omega)
  have row (u : V) : t u+q u≤4*deg G K u := by
    rw [tSwap,qSwap,←sumOn_add,←indicator_sum G K u 4]
    apply sumOn_mono
    intro z _
    by_cases e : G u z
    · have a := pageSum u z
      have b := page_cap (G := G) nd old e
      simp only [if_pos e]
      omega
    simp [e]
  have total := sumOn_mono K (fun u=>t u+q u) (fun u=>4*deg G K u) (fun u _=>row u)
  rw [sumOn_add,sumOn_scale] at total
  change sumOn K t+sumOn K q≤4*arcs G K at total
  have tw (u : V) : t u+w u=4*deg G H13 u := by
    change sumOn H13 (fun v=>if G u v then Lower.pg G L u v else 0)+
      sumOn H13 (fun v=>if G u v then 4-Lower.pg G L u v else 0)=_
    rw [←sumOn_add,←indicator_sum G H13 u 4]
    apply sumOn_congr
    intro v _
    by_cases e : G u v
    · have cap := page_cap (G := G) nd old e
      simp only [if_pos e]
      omega
    simp [e]
  have tw' := sumOn_congr K (fun u=>t u+w u) (fun u=>4*deg G H13 u) (fun u _=>tw u)
  rw [sumOn_add,sumOn_scale] at tw'
  change sumOn K t+W=4*C13 at tw'
  have localBill (u : V) (hu : u∈K) :
      deg G H12 u≤q u+err+(if d u≤10 then H12.length else 0) := by
    by_cases lower : d u≤10
    · have b := degree_le_length G H12 u
      rw [if_pos lower]
      omega
    have h := (part_mem.mp hu).2
    change d u≤11 at h
    have du : deg G L u=11 := by change d u=11; omega
    have a := low_eleven_page_tariff (G := G) len nd all sym old range no13 u du hcap
    let A := part L (fun x=>G u x ∧ d x=12)
    change A.length≤sumOn A (Lower.pg G K u)+err at a
    have c : A.length=deg G H12 u := by
      change (part L (fun x=>G u x ∧ d x=12)).length=deg G H12 u
      calc
        _ = sumOn (part L (fun x=>G u x ∧ d x=12)) (fun _=>1) := by rw [sumOn_const,Nat.mul_one]
        _ = sumOn L (fun x=>if G u x ∧ d x=12 then 1 else 0) := by
          rw [sumOn_filter]
          apply sumOn_congr
          intro x _
          by_cases p : G u x ∧ d x=12 <;> simp [p]
        _ = sumOn H12 (fun x=>if G u x then 1 else 0) := by
          change sumOn L (fun x=>if G u x ∧ d x=12 then 1 else 0)=sumOn (part L (fun x=>d x=12)) _
          rw [sumOn_filter]
          apply sumOn_congr
          intro x _
          by_cases p : G u x <;> by_cases r : d x=12 <;> simp [p,r]
        _ = _ := (deg_sumOn G H12 u).symm
    have se : sumOn A (Lower.pg G K u)=q u := by
      change sumOn A (Lower.pg G K u)=sumOn H12 (fun v=>if G u v then Lower.pg G K u v else 0)
      rw [sumOn_filter,sumOn_filter]
      apply sumOn_congr
      intro x _
      by_cases p : G u x <;> by_cases r : d x=12 <;> simp [A,H12,p,r]
    rw [c,se] at a
    rw [if_neg lower]
    omega
  have Q := sumOn_mono K (deg G H12)
    (fun u=>q u+err+(if d u≤10 then H12.length else 0)) localBill
  rw [sumOn_add,sumOn_add,sumOn_const] at Q
  have kprice : sumOn K (fun u=>if d u≤10 then H12.length else 0)≤
      (part L (fun z=>d z≤10)).length*H12.length := by
    have a := sumOn_part_le L (fun z=>d z≤11) (fun u=>if d u≤10 then H12.length else 0)
    have b : sumOn L (fun u=>if d u≤10 then H12.length else 0)=
        H12.length*(part L (fun z=>d z≤10)).length := by
      rw [←countWeight L (fun z=>d z≤10) H12.length]
      apply sumOn_congr
      intro u _
      by_cases h : d u≤10 <;> simp [h]
    change sumOn K (fun u=>if d u≤10 then H12.length else 0)≤_ at a
    rw [Nat.mul_comm]
    omega
  change C12≤sumOn K q+K.length*err+sumOn K (fun u=>if d u≤10 then H12.length else 0) at Q
  rw [Nat.mul_comm K.length err] at Q
  have mass := sumOn_congr K d (fun u=>deg G K u+deg G H12 u+deg G H13 u)
    (fun u _=>degree_three_classes G L d (fun z _=>range z) u)
  rw [sumOn_add,sumOn_add] at mass
  change sumOn K d=arcs G K+C12+C13 at mass
  omega

/-- The actual one-direction low/high13 deficit is at most half the
global directed deficit. This is where the common-graph symmetry is used. -/
theorem high_thirteen_cross_gap {G : V → V → Prop} {L : List V}
    (len : L.length=23) (nd : L.Nodup) (all : ∀ x, x∈L)
    (sym : ∀ {x y}, G x y → G y x) (old : ∀ x y, G x y → Book G 4 x y)
    (edges : arcs G L=266) :
    let d := deg G L
    let A := part L (fun z=>d z=13)
    let K := part L (fun z=>d z≤11)
    let W := sumOn K (fun u=>sumOn A (fun v=>if G u v then 4-Lower.pg G L u v else 0))
    3*OddPage.degreeLoss G L 11+W≤64 := by
  let d := deg G L
  let A := part L (fun z=>d z=13)
  let K := part L (fun z=>d z≤11)
  let g := fun x y => if G x y then 4-Lower.pg G L x y else 0
  let p := fun x y => if G x y then Lower.pg G L x y else 0
  let W := sumOn K (fun u=>sumOn A (g u))
  let M := sumOn L (fun u=>sumOn L (g u))
  let T := sumOn L (fun u=>sumOn L (p u))
  change 3*OddPage.degreeLoss G L 11+W≤64
  have reverse : W=sumOn A (fun u=>sumOn K (g u)) := by
    change sumOn K (fun u=>sumOn A (g u))=_
    rw [sumOn_swap]
    apply sumOn_congr
    intro u _
    apply sumOn_congr
    intro v _
    have e : G u v ↔ G v u := ⟨sym,sym⟩
    by_cases h : G u v
    · have k := sym h
      simp only [g,if_pos h,if_pos k]
      rw [page_comm G L]
    have k : ¬G v u := fun a=>h (sym a)
    simp [g,h,k]
  have a : W≤sumOn K (fun u=>sumOn L (g u)) := by
    change sumOn K (fun u=>sumOn A (g u))≤_
    apply sumOn_mono
    intro u _
    exact sumOn_part_le L (fun z=>d z=13) (g u)
  have b : W≤sumOn A (fun u=>sumOn L (g u)) := by
    rw [reverse]
    apply sumOn_mono
    intro u _
    exact sumOn_part_le L (fun z=>d z≤11) (g u)
  have dis := sumOn_disjoint L (fun z=>d z≤11) (fun z=>d z=13)
    (fun u=>sumOn L (g u)) (by intro z _ h; omega)
  change sumOn K (fun u=>sumOn L (g u))+sumOn A (fun u=>sumOn L (g u))≤M at dis
  have identity : M+T=1064 := by
    change sumOn L (fun x=>sumOn L (g x))+sumOn L (fun x=>sumOn L (p x))=1064
    rw [←sumOn_add]
    have eq := sumOn_congr L (fun x=>sumOn L (g x)+sumOn L (p x)) (fun x=>4*deg G L x)
      (by
        intro x _
        change sumOn L (g x)+sumOn L (p x)=4*deg G L x
        rw [←sumOn_add,←indicator_sum G L x 4]
        apply sumOn_congr
        intro y _
        by_cases e : G x y
        · have cap := page_cap (G := G) nd old e
          simp only [g,p,if_pos e]
          omega
        simp [g,p,e])
    rw [eq,sumOn_scale]
    change 4*arcs G L=1064
    rw [edges]
  have eq : T=Lower.mass G L (Lower.pg G L) := rfl
  have bd := deficit_budget (G := G) len sym nd all old edges
  rw [←eq] at bd
  omega

/-- Exact cross counts and high12 internal arcs in the high13-only-low
regime. Every term comes from the same graph's actual degree partition. -/
theorem high_thirteen_cross_counts {G : V → V → Prop} {L : List V}
    (len : L.length=23) (nd : L.Nodup)
    (sym : ∀ {x y}, G x y → G y x) (old : ∀ x y, G x y → Book G 4 x y)
    (edges : arcs G L=266) (range : ∀ z, deg G L z≤13)
    (no13 : ∀ x y, 13≤deg G L x → 12≤deg G L y → ¬G x y) :
    let d := deg G L
    let H12 := part L (fun z=>d z=12)
    let H13 := part L (fun z=>d z=13)
    let K := part L (fun z=>d z≤11)
    sumOn K (deg G H13)=13*H13.length ∧
    sumOn K (deg G H12)+arcs G H12=12*H12.length ∧
    2*arcs G H12≤H12.length*H12.length ∧
    sumOn K d+12*H12.length+13*H13.length=266 := by
  let d := deg G L
  let A := part L (fun z=>d z=13)
  let B := part L (fun z=>d z=12)
  let K := part L (fun z=>d z≤11)
  change sumOn K (deg G A)=13*A.length ∧
    sumOn K (deg G B)+arcs G B=12*B.length ∧
    2*arcs G B≤B.length*B.length ∧
    sumOn K d+12*B.length+13*A.length=266
  have zeroA (v : V) (hv : v∈A) (C : List V) (high : ∀ z∈C,12≤d z) : deg G C v=0 := by
    apply deg_zero_on
    intro z hz e
    have a : 13≤d v := by have h := (part_mem.mp hv).2; omega
    exact no13 v z a (high z hz) e
  have one (v : V) (hv : v∈A) : deg G K v=13 := by
    have p := degree_three_classes G L d (fun z _=>range z) v
    change d v=deg G K v+deg G B v+deg G A v at p
    have b := zeroA v hv B (fun z hz=>by have h:=(part_mem.mp hz).2; omega)
    have a := zeroA v hv A (fun z hz=>by have h:=(part_mem.mp hz).2; omega)
    have d13 : d v=13 := (part_mem.mp hv).2
    omega
  have c13 : sumOn K (deg G A)=13*A.length := by
    rw [cross_swap G K A sym]
    rw [sumOn_congr A (deg G K) (fun _=>13) one,sumOn_const,Nat.mul_comm]
  have two (v : V) (hv : v∈B) : deg G K v+deg G B v=12 := by
    have p := degree_three_classes G L d (fun z _=>range z) v
    change d v=deg G K v+deg G B v+deg G A v at p
    have d12 : d v=12 := (part_mem.mp hv).2
    have z : deg G A v=0 := by
      apply deg_zero_on
      intro x hx e
      have a : 13≤d x := by have h:=(part_mem.mp hx).2; omega
      have hv12 : 12≤deg G L v := by change 12≤d v; omega
      exact no13 x v a hv12 (sym e)
    omega
  have c12 : sumOn K (deg G B)+arcs G B=12*B.length := by
    rw [cross_swap G K B sym]
    change sumOn B (deg G K)+sumOn B (deg G B)=12*B.length
    rw [←sumOn_add,sumOn_congr B (fun v=>deg G K v+deg G B v) (fun _=>12) two,sumOn_const,Nat.mul_comm]
  let F := fun x y=>G x y ∧ d x=12 ∧ d y=12
  have sF {x y : V} (e : F x y) : F y x := ⟨sym e.1,e.2.2,e.2.1⟩
  have free : ∀ x y z, F x y → ¬Page F x y z := by
    intro x y z e p
    have a := e.2.1
    have b := e.2.2
    have c := p.1.2.2
    have t := (triangle_cap23 (G := G) len nd old e.1 p.2.1 (sym p.1.1)).1
    change d x+d y+d z≤35 at t
    omega
  have eq : arcs F B=arcs G B := by
    apply sumOn_congr
    intro x hx
    apply deg_congr
    intro y hy
    simp [F,(part_mem.mp hx).2,(part_mem.mp hy).2]
  have mant : 2*arcs G B≤B.length*B.length := by
    by_cases p : 0<B.length
    · have h := mantel (G := F) sF free p
      rwa [eq] at h
    have empty : B=[] := by
      have n : B.length=0 := by omega
      simpa using n
    simp [empty,arcs]
  have aSum : sumOn A d=13*A.length := by
    rw [sumOn_congr A d (fun _=>13) (fun x hx=>(part_mem.mp hx).2),sumOn_const,Nat.mul_comm]
  have bSum : sumOn B d=12*B.length := by
    rw [sumOn_congr B d (fun _=>12) (fun x hx=>(part_mem.mp hx).2),sumOn_const,Nat.mul_comm]
  have s : sumOn K d+sumOn B d+sumOn A d=sumOn L d := by
    change sumOn (part L (fun z=>d z≤11)) d+sumOn (part L (fun z=>d z=12)) d+
      sumOn (part L (fun z=>d z=13)) d=sumOn L d
    rw [sumOn_filter,sumOn_filter,sumOn_filter,←sumOn_add,←sumOn_add]
    apply sumOn_congr
    intro z _
    have r := range z
    change d z≤13 at r
    rcases (show d z≤11 ∨ d z=12 ∨ d z=13 by omega) with h|h|h
    · have n12 : d z≠12 := by omega
      have n13 : d z≠13 := by omega
      simp [h,n12,n13]
    · simp [h]
    · simp [h]
  have mass : sumOn L d=266 := edges
  rw [aSum,bSum,mass] at s
  exact ⟨c13,c12,mant,s⟩


end

def scalarH (b c e : Nat) := 13+2*b+c-2*e
def scalarK (b c e : Nat) := 23-scalarH b c e-e
def scalarD (b c e : Nat) := 6*b+2*c+2*e
def scalarW (b c e : Nat) := if b+c=0 then 0 else 64-3*scalarD b c e
def scalarBill (b c e : Nat) := 1064+5*(scalarH b c e*scalarH b c e/2)+scalarW b c e+
  (b+c)*scalarH b c e+(if scalarH b c e≤6 then 0 else 3)*scalarK b c e

/-- This small arithmetic terminal check is not an assumption about the
existence of a graph. It is consumed only after the same graph's cross
degree, page, and defect ledgers have been transported. -/
theorem low_only_scalar : ∀ (b : Fin 2) (c : Fin 4) (e : Fin 8),
    0<e.val → b.val+c.val≤3 → scalarD b.val c.val e.val≤20 →
    2*e.val≤13+2*b.val+c.val → 13≤scalarK b.val c.val e.val →
    scalarH b.val c.val e.val≤7 →
    156*e.val+108*scalarH b.val c.val e.val≤scalarBill b.val c.val e.val →
    b.val=0 ∧ c.val=0 ∧ e.val=6 := by
  intro b c e
  rcases (show b.val=0 ∨ b.val=1 by omega) with hb|hb <;>
    rcases (show c.val=0 ∨ c.val=1 ∨ c.val=2 ∨ c.val=3 by omega) with hc|hc|hc|hc <;>
    rcases (show e.val=0 ∨ e.val=1 ∨ e.val=2 ∨ e.val=3 ∨ e.val=4 ∨ e.val=5 ∨ e.val=6 ∨ e.val=7 by omega) with he|he|he|he|he|he|he|he <;>
    rw [hb,hc,he] <;> decide

noncomputable section
open Classical
open Seventeen

/-- The actual high13-only-low tariff eliminates every small lower pool
except the single e=6 rounding case. The zero-lower regime uses the
actual zero cross-gap, not the coarser global deficit. -/
theorem small_pool_exception {G : V → V → Prop} {L : List V}
    (len : L.length=23) (nd : L.Nodup) (all : ∀ x, x∈L)
    (sym : ∀ {x y}, G x y → G y x) (old : ∀ x y, G x y → Book G 4 x y)
    (edges : arcs G L=266)
    (small : num (L.map (deg G L)) 9+num (L.map (deg G L)) 10≤3)
    (pos : 0<num (L.map (deg G L)) 13) :
    num (L.map (deg G L)) 9=0 ∧ num (L.map (deg G L)) 10=0 ∧
      num (L.map (deg G L)) 13=6 := by
  let d := deg G L
  let ds := L.map d
  let b := num ds 9
  let c := num ds 10
  let e := num ds 13
  let h := num ds 12
  let A := part L (fun z=>d z=13)
  let B := part L (fun z=>d z=12)
  let K := part L (fun z=>d z≤11)
  let W := sumOn K (fun u=>sumOn A (fun v=>if G u v then 4-Lower.pg G L u v else 0))
  let m := b+c
  change b=0 ∧ c=0 ∧ e=6
  change m≤3 at small
  change 0<e at pos
  have gate := low_degree_gate (G := G) len nd all sym old edges
  change num ds 8=0 ∧ b≤1 ∧ (∀ z,9≤d z) at gate
  have broad := broad_profile_gate (G := G) len nd all sym old edges
  change num ds 7=0 ∧
    12*num ds 8+6*b+2*c+2*e≤20 ∧
    42*num ds 8+27*b+13*c≤32+10*e ∧
    h+2*e=13+3*num ds 8+2*b+c at broad
  have max13 (z : V) : d z≤13 := maximum_degree_le_thirteen (G := G) len nd all sym old edges z
  have r (z : V) (_ : z∈L) : 7≤d z ∧ d z≤13 := by
    have q := gate.2.2 z
    exact ⟨by omega,max13 z⟩
  have lc := broad_low_counts L d r
  change (part L (fun x=>d x≤8)).length=num ds 7+num ds 8 ∧
    (part L (fun x=>d x≤9)).length=num ds 7+num ds 8+b ∧
    (part L (fun x=>d x≤10)).length=num ds 7+num ds 8+b+c at lc
  have c8 : (part L (fun x=>d x≤8)).length=0 := by omega
  have c9 : (part L (fun x=>d x≤9)).length=b := by omega
  have c10 : (part L (fun x=>d x≤10)).length=m := by omega
  have r8 (z : V) : 8≤deg G L z := by
    change 8≤d z
    have q := gate.2.2 z
    omega
  have no13 (x y : V) (hx : 13≤d x) (hy : 12≤d y) : ¬G x y := by
    apply high_thirteen_no_high_small_pool (G := G) len nd all sym old r8 _ _ _ hx hy
    · change (part L (fun z=>d z≤10)).length≤3
      omega
    · change (part L (fun z=>d z≤9)).length≤2
      omega
    · change (part L (fun z=>d z≤8)).length≤1
      omega
  have aeq : A.length=e := degree_part_count L d 13
  have beq : B.length=h := degree_part_count L d 12
  have vpos : 0<A.length := by omega
  obtain ⟨v,hv⟩ := member_of_length_pos vpos
  have dv : d v=13 := (part_mem.mp hv).2
  have sub : ∀ z∈part L (G v), z∈K := by
    intro z hz
    have p := part_mem.mp hz
    apply part_mem.mpr
    refine ⟨p.1,?_⟩
    by_cases q : d z≤11
    · exact q
    exact False.elim (no13 v z (by omega) (by omega) p.2)
  have kl := subset_length (part_nodup nd (G v)) sub
  rw [filter_degree_length] at kl
  change d v≤K.length at kl
  have k13 : 13≤K.length := by omega
  have bc := broad_profile_counts L d r
  have plen := part_lengths L (fun z=>12≤d z)
  have keq := part_length_congr L (p := fun z=>¬12≤d z) (q := fun z=>d z≤11) (by intro z _; omega)
  rw [keq] at plen
  change (part L (fun z=>12≤d z)).length+K.length=L.length at plen
  have heq : (part L (fun z=>12≤d z)).length=h+e := bc.2.2.2.1
  have dd : OddPage.degreeLoss G L 11=6*b+2*c+2*e := by
    have t := bc.2.2.1
    change OddPage.degreeLoss G L 11=20*num ds 7+12*num ds 8+6*b+2*c+2*e at t
    omega
  have hc : h≤7 := by omega
  have ec : e≤7 := by omega
  have ccap : c≤3 := by omega
  have bcap : b≤1 := gate.2.1
  have cc := high_thirteen_cross_counts (G := G) len nd sym old edges max13 no13
  change sumOn K (deg G A)=13*A.length ∧
    sumOn K (deg G B)+arcs G B=12*B.length ∧
    2*arcs G B≤B.length*B.length ∧
    sumOn K d+12*B.length+13*A.length=266 at cc
  rw [aeq,beq] at cc
  have bcap7 : (part L (fun z=>deg G L z=12)).length≤7 := by
    change B.length≤7
    rw [beq]
    exact hc
  have bill := high_thirteen_low_bill (G := G) len nd all sym old max13 no13 bcap7
  change 8*sumOn K (deg G A)+5*sumOn K (deg G B)≤4*sumOn K d+W+
    (part L (fun z=>d z≤10)).length*B.length+(if B.length≤6 then 0 else 3)*K.length at bill
  rw [c10,beq,cc.1] at bill
  have gap := high_thirteen_cross_gap (G := G) len nd all sym old edges
  change 3*OddPage.degreeLoss G L 11+W≤64 at gap
  have hh : h=scalarH b c e := by
    unfold scalarH
    omega
  have kk : K.length=scalarK b c e := by
    unfold scalarK
    omega
  have wbound : W≤scalarW b c e := by
    unfold scalarW
    by_cases zero : b+c=0
    · rw [if_pos zero]
      have noLow : ∀ z, 11≤d z := by
        intro z
        by_cases t : 11≤d z
        · exact t
        have p : z∈part L (fun z=>d z≤10) := part_mem.mpr ⟨all z,by omega⟩
        have s := member_length_pos p
        omega
      have wz : W=0 := by
        change sumOn K (fun u=>sumOn A (fun v=>if G u v then 4-Lower.pg G L u v else 0))=0
        calc
          _ = sumOn K (fun _=>0) := by
            apply sumOn_congr
            intro u hu
            calc
              _ = sumOn A (fun _=>0) := by
                apply sumOn_congr
                intro v hv
                by_cases e' : G u v
                · obtain ⟨⟨z,p⟩,_,_,_⟩ := old u v e'
                  have dz : d z≤11 := by
                    by_cases q : d z≤11
                    · exact q
                    have d13 : d v=13 := (part_mem.mp hv).2
                    exact False.elim (no13 v z (by omega) (by omega) p.2)
                  have du := (part_mem.mp hu).2
                  have d13 := (part_mem.mp hv).2
                  have hz := noLow z
                  have hU := noLow u
                  have sum : deg G L u+deg G L v+deg G L z=35 := by change d u+d v+d z=35; omega
                  have sat := ((triangle_cap23 (G := G) len nd old e' p.2 (sym p.1)).2 sum).1
                  rw [if_pos e',sat]
                simp [e']
              _ = _ := sumOn_zero A
          _ = _ := sumOn_zero K
      omega
    rw [if_neg zero]
    unfold scalarD
    omega
  have mant : arcs G B≤h*h/2 := by omega
  have ineq : 156*e+108*h≤1064+5*(h*h/2)+scalarW b c e+m*h+
      (if h≤6 then 0 else 3)*K.length := by omega
  have ineq' : 156*e+108*scalarH b c e≤scalarBill b c e := by
    unfold scalarBill
    rw [←hh,←kk]
    exact ineq
  have F := low_only_scalar ⟨b,by omega⟩ ⟨c,by omega⟩ ⟨e,by omega⟩ pos small
    (by change scalarD b c e≤20; unfold scalarD; omega)
    (by change 2*e≤13+2*b+c; omega)
    (by change 13≤scalarK b c e; rw [←kk]; exact k13)
    (by change scalarH b c e≤7; rw [←hh]; exact hc) ineq'
  exact F

/-- At the sole small-pool scalar survivor, rounding the local page bill
before summing is essential: each low row must pay an additional whole
low-neighbor slot when it sees the unique degree-12 vertex. -/
theorem high_thirteen_rounding {G : V → V → Prop} {L : List V}
    (len : L.length=23) (nd : L.Nodup) (all : ∀ x, x∈L)
    (sym : ∀ {x y}, G x y → G y x) (old : ∀ x y, G x y → Book G 4 x y)
    (range : ∀ z, deg G L z≤13) (min11 : ∀ z,11≤deg G L z)
    (no13 : ∀ x y, 13≤deg G L x → 12≤deg G L y → ¬G x y)
    (hcap : (part L (fun z=>deg G L z=12)).length≤1) :
    let d := deg G L
    let H12 := part L (fun z=>d z=12)
    let H13 := part L (fun z=>d z=13)
    let K := part L (fun z=>d z≤11)
    2*sumOn K (deg G H13)+2*sumOn K (deg G H12)≤11*K.length := by
  let d := deg G L
  let H12 := part L (fun z=>d z=12)
  let H13 := part L (fun z=>d z=13)
  let K := part L (fun z=>d z≤11)
  let t := fun u => sumOn H13 (fun v=>if G u v then Lower.pg G L u v else 0)
  let q := fun u => sumOn H12 (fun v=>if G u v then Lower.pg G K u v else 0)
  change 2*sumOn K (deg G H13)+2*sumOn K (deg G H12)≤11*K.length
  change H12.length≤1 at hcap
  have tSwap (u : V) : t u=sumOn K (fun z=>if G u z then Lower.pg G H13 u z else 0) := by
    change sumOn H13 (fun v=>if G u v then Lower.pg G L u v else 0)=_
    rw [←local_cross_pages G H13 K u sym]
    apply sumOn_congr
    intro v hv
    by_cases e : G u v
    · have h13 : d v=13 := (part_mem.mp hv).2
      have eq := page_on_support_eq (G := G) (L := L) (fun z=>d z≤11) u v (by
        intro z _ p
        by_cases g : d z≤11
        · exact g
        have hv13 : 13≤deg G L v := by change 13≤d v; omega
        have hz12 : 12≤deg G L z := by change 12≤d z; omega
        exact False.elim (no13 v z hv13 hz12 p.2))
      change Lower.pg G K u v=Lower.pg G L u v at eq
      rw [if_pos e,if_pos e,eq]
    simp [e]
  have qSwap (u : V) : q u=sumOn K (fun z=>if G u z then Lower.pg G H12 u z else 0) :=
    local_cross_pages G H12 K u sym
  have pageSum (u z : V) : Lower.pg G H12 u z+Lower.pg G H13 u z≤Lower.pg G L u z := by
    rw [page_sumOn,page_sumOn,page_sumOn]
    exact sumOn_disjoint L (fun x=>d x=12) (fun x=>d x=13)
      (fun x=>if Page G u z x then 1 else 0) (by intro x _ h; omega)
  have row (u : V) : t u+q u≤4*deg G K u := by
    rw [tSwap,qSwap,←sumOn_add,←indicator_sum G K u 4]
    apply sumOn_mono
    intro z _
    by_cases e : G u z
    · have a := pageSum u z
      have b := page_cap (G := G) nd old e
      simp only [if_pos e]
      omega
    simp [e]
  have exactT (u : V) (hu : u∈K) : t u=4*deg G H13 u := by
    change sumOn H13 (fun v=>if G u v then Lower.pg G L u v else 0)=_
    rw [←indicator_sum G H13 u 4]
    apply sumOn_congr
    intro v hv
    by_cases e' : G u v
    · obtain ⟨⟨z,p⟩,_,_,_⟩ := old u v e'
      have dz : d z≤11 := by
        by_cases g : d z≤11
        · exact g
        have d13 : d v=13 := (part_mem.mp hv).2
        exact False.elim (no13 v z (by change 13≤d v; omega) (by change 12≤d z; omega) p.2)
      have du := (part_mem.mp hu).2
      have dv := (part_mem.mp hv).2
      have hz := min11 z
      have hU := min11 u
      change 11≤d z at hz
      change 11≤d u at hU
      have sum : deg G L u+deg G L v+deg G L z=35 := by change d u+d v+d z=35; omega
      have sat := ((triangle_cap23 (G := G) len nd old e' p.2 (sym p.1)).2 sum).1
      rw [if_pos e',if_pos e',sat]
    simp [e']
  have lowerQ (u : V) (hu : u∈K) : deg G H12 u≤q u := by
    have h := (part_mem.mp hu).2
    change d u≤11 at h
    have du : deg G L u=11 := by
      have low := min11 u
      change 11≤d u at low
      change d u=11
      omega
    have a := low_eleven_page_tariff (G := G) len nd all sym old range no13 u du
      (show H12.length≤7 by omega)
    change (part L (fun x=>G u x ∧ d x=12)).length≤
      sumOn (part L (fun x=>G u x ∧ d x=12)) (Lower.pg G K u)+
      (if H12.length≤6 then 0 else 3) at a
    rw [if_pos (show H12.length≤6 by omega),Nat.add_zero] at a
    let A := part L (fun x=>G u x ∧ d x=12)
    change A.length≤sumOn A (Lower.pg G K u) at a
    have c : A.length=deg G H12 u := by
      change (part L (fun x=>G u x ∧ d x=12)).length=deg G H12 u
      calc
        _ = sumOn (part L (fun x=>G u x ∧ d x=12)) (fun _=>1) := by rw [sumOn_const,Nat.mul_one]
        _ = sumOn L (fun x=>if G u x ∧ d x=12 then 1 else 0) := by
          rw [sumOn_filter]
          apply sumOn_congr
          intro x _
          by_cases p : G u x ∧ d x=12 <;> simp [p]
        _ = sumOn H12 (fun x=>if G u x then 1 else 0) := by
          change sumOn L (fun x=>if G u x ∧ d x=12 then 1 else 0)=sumOn (part L (fun x=>d x=12)) _
          rw [sumOn_filter]
          apply sumOn_congr
          intro x _
          by_cases p : G u x <;> by_cases r : d x=12 <;> simp [p,r]
        _ = _ := (deg_sumOn G H12 u).symm
    have se : sumOn A (Lower.pg G K u)=q u := by
      change sumOn A (Lower.pg G K u)=sumOn H12 (fun v=>if G u v then Lower.pg G K u v else 0)
      rw [sumOn_filter,sumOn_filter]
      apply sumOn_congr
      intro x _
      by_cases p : G u x <;> by_cases r : d x=12 <;> simp [A,H12,p,r]
    rw [c,se] at a
    exact a
  have rounded (u : V) (hu : u∈K) :
      2*deg G H13 u+2*deg G H12 u≤11 := by
    have h := row u
    rw [exactT u hu] at h
    have a := lowerQ u hu
    have b := degree_le_length G H12 u
    have c := degree_three_classes G L d (fun z _=>range z) u
    change d u=deg G K u+deg G H12 u+deg G H13 u at c
    have r := (part_mem.mp hu).2
    change d u≤11 at r
    omega
  have s := sumOn_mono K (fun u=>2*deg G H13 u+2*deg G H12 u) (fun _=>11) rounded
  rw [sumOn_add,sumOn_scale,sumOn_scale,sumOn_const,Nat.mul_comm K.length 11] at s
  exact s

/-- No degree-thirteen vertex survives a small lower pool: the sole
scalar exception (six degree-thirteen, one degree-twelve, sixteen
degree-eleven vertices) contradicts rounded row payments. -/
theorem small_pool_no_thirteen {G : V → V → Prop} {L : List V}
    (len : L.length=23) (nd : L.Nodup) (all : ∀ x, x∈L)
    (sym : ∀ {x y}, G x y → G y x) (old : ∀ x y, G x y → Book G 4 x y)
    (edges : arcs G L=266)
    (small : num (L.map (deg G L)) 9+num (L.map (deg G L)) 10≤3) :
    num (L.map (deg G L)) 13=0 := by
  by_cases zero : num (L.map (deg G L)) 13=0
  · exact zero
  apply False.elim
  have positive : 0<num (L.map (deg G L)) 13 := by omega
  obtain ⟨zb,zc,ee⟩ := small_pool_exception (G := G) len nd all sym old edges small positive
  let d := deg G L
  let ds := L.map d
  let A := part L (fun z=>d z=13)
  let B := part L (fun z=>d z=12)
  let K := part L (fun z=>d z≤11)
  change num ds 9=0 at zb
  change num ds 10=0 at zc
  change num ds 13=6 at ee
  have gate := low_degree_gate (G := G) len nd all sym old edges
  change num ds 8=0 ∧ num ds 9≤1 ∧ (∀ z,9≤d z) at gate
  have broad := broad_profile_gate (G := G) len nd all sym old edges
  change num ds 7=0 ∧
    12*num ds 8+6*num ds 9+2*num ds 10+2*num ds 13≤20 ∧
    42*num ds 8+27*num ds 9+13*num ds 10≤32+10*num ds 13 ∧
    num ds 12+2*num ds 13=13+3*num ds 8+2*num ds 9+num ds 10 at broad
  have max13 (z : V) : d z≤13 := maximum_degree_le_thirteen (G := G) len nd all sym old edges z
  have r (z : V) (_ : z∈L) : 7≤d z ∧ d z≤13 := ⟨by have h:=gate.2.2 z; omega,max13 z⟩
  have lc := broad_low_counts L d r
  change (part L (fun x=>d x≤8)).length=num ds 7+num ds 8 ∧
    (part L (fun x=>d x≤9)).length=num ds 7+num ds 8+num ds 9 ∧
    (part L (fun x=>d x≤10)).length=num ds 7+num ds 8+num ds 9+num ds 10 at lc
  have c8 : (part L (fun x=>d x≤8)).length=0 := by omega
  have c9 : (part L (fun x=>d x≤9)).length=0 := by omega
  have c10 : (part L (fun x=>d x≤10)).length=0 := by omega
  have min11 (z : V) : 11≤d z := by
    by_cases z11 : 11≤d z
    · exact z11
    have p : z∈part L (fun x=>d x≤10) := part_mem.mpr ⟨all z,by omega⟩
    have q := member_length_pos p
    omega
  have no13 (x y : V) (hx : 13≤d x) (hy : 12≤d y) : ¬G x y := by
    apply high_thirteen_no_high_small_pool (G := G) len nd all sym old (fun z=>by have h:=min11 z; change 8≤d z; omega) _ _ _ hx hy
    · change (part L (fun z=>d z≤10)).length≤3
      omega
    · change (part L (fun z=>d z≤9)).length≤2
      omega
    · change (part L (fun z=>d z≤8)).length≤1
      omega
  have aeq : A.length=6 := by
    have h := degree_part_count L d 13
    change A.length=num ds 13 at h
    omega
  have beq : B.length=1 := by
    have h := degree_part_count L d 12
    change B.length=num ds 12 at h
    omega
  have bc := broad_profile_counts L d r
  have heq : (part L (fun z=>12≤d z)).length=num ds 12+num ds 13 := bc.2.2.2.1
  have plen := part_lengths L (fun z=>12≤d z)
  have keq := part_length_congr L (p := fun z=>¬12≤d z) (q := fun z=>d z≤11) (by intro z _; omega)
  rw [keq] at plen
  change (part L (fun z=>12≤d z)).length+K.length=L.length at plen
  have k16 : K.length=16 := by omega
  have cc := high_thirteen_cross_counts (G := G) len nd sym old edges max13 no13
  change sumOn K (deg G A)=13*A.length ∧
    sumOn K (deg G B)+arcs G B=12*B.length ∧
    2*arcs G B≤B.length*B.length ∧
    sumOn K d+12*B.length+13*A.length=266 at cc
  rw [aeq,beq] at cc
  have cap : (part L (fun z=>deg G L z=12)).length≤1 := by change B.length≤1; omega
  have round := high_thirteen_rounding (G := G) len nd all sym old max13 min11 no13 cap
  change 2*sumOn K (deg G A)+2*sumOn K (deg G B)≤11*K.length at round
  omega

private theorem degree_three_neighbors (G : V → V → Prop) (L : List V)
    (f : V → Nat) (range : ∀ x∈L, f x≤12) (u : V) :
    deg G L u=deg G (part L (fun z=>f z≤10)) u+
      deg G (part L (fun z=>f z=11)) u+deg G (part L (fun z=>f z=12)) u := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    have r := range x (by simp)
    have a := ih (fun y hy=>range y (by simp [hy]))
    rcases (show f x≤10 ∨ f x=11 ∨ f x=12 by omega) with h|h|h
    · have h11 : f x≠11 := by omega
      have h12 : f x≠12 := by omega
      by_cases e : G u x <;> simp [part,deg,List.filter_cons,List.countP_cons,h,h11,h12,e] at a ⊢ <;> omega
    · by_cases e : G u x <;> simp [part,deg,List.filter_cons,List.countP_cons,h,e] at a ⊢ <;> omega
    · by_cases e : G u x <;> simp [part,deg,List.filter_cons,List.countP_cons,h,e] at a ⊢ <;> omega

/-- Actual degree13 neighborhood in the no-degree9 case. All degree12
neighbors consume four degree10 pages. Every degree11 neighbor consumes
three pages, or four when it has a degree11 neighbor. The triangle-free
nonisolated support is the sole internal credit. -/
theorem thirteen_local_tariff {G : V → V → Prop} {L : List V}
    (len : L.length=23) (nd : L.Nodup) (all : ∀ x, x∈L)
    (sym : ∀ {x y}, G x y → G y x) (old : ∀ x y, G x y → Book G 4 x y)
    (range : ∀ z,10≤deg G L z ∧ deg G L z≤13)
    (v : V) (dv : deg G L v=13) :
    let d := deg G L
    let N := part L (G v)
    let X := part N (fun z=>d z=12)
    let Y := part N (fun z=>d z≤10)
    let Z := part N (fun z=>d z=11)
    let R := part Z (fun z=>0<deg G Z z)
    X.length+Y.length+Z.length=13 ∧
    (0<X.length → 4≤Y.length) ∧ X.length≤Y.length ∧
    4*X.length+3*Z.length+R.length≤4*Y.length+arcs G Z ∧
    2*arcs G Z≤R.length*R.length ∧ R.length≤Z.length := by
  let d := deg G L
  let N := part L (G v)
  let X := part N (fun z=>d z=12)
  let Y := part N (fun z=>d z≤10)
  let Z := part N (fun z=>d z=11)
  let R := part Z (fun z=>0<deg G Z z)
  change X.length+Y.length+Z.length=13 ∧
    (0<X.length → 4≤Y.length) ∧ X.length≤Y.length ∧
    4*X.length+3*Z.length+R.length≤4*Y.length+arcs G Z ∧
    2*arcs G Z≤R.length*R.length ∧ R.length≤Z.length
  have nrange (z : V) (hz : z∈N) : d z≤12 := by
    have e := (part_mem.mp hz).2
    by_cases low : d z≤12
    · exact low
    obtain ⟨⟨w,p⟩,_,_,_⟩ := old v z e
    have cap := (triangle_cap23 (G := G) len nd old e p.2 (sym p.1)).1
    change d v+d z+d w≤35 at cap
    have wlo : 10≤d w := (range w).1
    change d v=13 at dv
    omega
  have nsize : N.length=13 := by
    rw [filter_degree_length,dv]
  have sp (u : V) : deg G N u=deg G Y u+deg G Z u+deg G X u :=
    degree_three_neighbors G N d nrange u
  have sizes : X.length+Y.length+Z.length=13 := by
    have s := degree_three_neighbors (fun (_ _ : V)=>True) N d nrange v
    rw [degree_on_all (G := fun (_ _ : V)=>True) N v (fun _ _=>trivial),
      degree_on_all (G := fun (_ _ : V)=>True) Y v (fun _ _=>trivial),
      degree_on_all (G := fun (_ _ : V)=>True) Z v (fun _ _=>trivial),
      degree_on_all (G := fun (_ _ : V)=>True) X v (fun _ _=>trivial)] at s
    omega
  have cap (u : V) (hu : u∈N) : deg G N u≤4 := by
    have e := (part_mem.mp hu).2
    have a := page_cap (G := G) nd old e
    rw [page_neighbor_degree] at a
    exact a
  have xrow (x : V) (hx : x∈X) : deg G Y x=4 ∧ deg G Z x=0 ∧ deg G X x=0 := by
    have xn := (part_mem.mp hx).1
    have vx := (part_mem.mp xn).2
    have dx : d x=12 := (part_mem.mp hx).2
    have none (z : V) (hz : z∈N) (hi : 11≤d z) : ¬G x z := by
      intro e
      have vz := (part_mem.mp hz).2
      have a := (triangle_cap23 (G := G) len nd old vx e (sym vz)).1
      change d v+d x+d z≤35 at a
      change d v=13 at dv
      omega
    have zeroZ : deg G Z x=0 := by
      apply deg_zero_on
      intro z hz
      exact none z (part_mem.mp hz).1 (by have h:=(part_mem.mp hz).2; change d z=11 at h; omega)
    have zeroX : deg G X x=0 := by
      apply deg_zero_on
      intro z hz
      exact none z (part_mem.mp hz).1 (by have h:=(part_mem.mp hz).2; change d z=12 at h; omega)
    obtain ⟨⟨w,p⟩,_,_,_⟩ := old v x vx
    have a := (triangle_cap23 (G := G) len nd old vx p.2 (sym p.1)).1
    change d v+d x+d w≤35 at a
    have lo : 10≤d w := (range w).1
    change d v=13 at dv
    have sat := ((triangle_cap23 (G := G) len nd old vx p.2 (sym p.1)).2 (by change d v+d x+d w=35; omega)).1
    rw [page_neighbor_degree] at sat
    change deg G N x=4 at sat
    have sc := sp x
    omega
  have zr (z : V) (hz : z∈Z) :
      3+(if 0<deg G Z z then 1 else 0)≤deg G Y z+deg G Z z := by
    have zn := (part_mem.mp hz).1
    have vz := (part_mem.mp zn).2
    have dz : d z=11 := (part_mem.mp hz).2
    have zz : deg G X z=0 := by
      apply deg_zero_on
      intro x hx e
      have xz := (xrow x hx).2.1
      have no := List.countP_eq_zero.mp (show Z.countP (fun y=>decide (G x y))=0 from xz)
      simpa [sym e] using no z hz
    obtain ⟨⟨w,p⟩,_,_,_⟩ := old v z vz
    have a := triangle_degree_eq G L v z w
    have p1 := page_cap (G := G) nd old vz
    have p2 := page_cap (G := G) nd old p.2
    have p3 := page_cap (G := G) nd old (sym p.1)
    have wl : 10≤d w := (range w).1
    rw [len,page_neighbor_degree] at a
    change d v+d z+d w+Lower.fourRows G L v z w=23+deg G N z+
      Lower.pg G L z w+Lower.pg G L w v at a
    change d v=13 at dv
    have sc := sp z
    by_cases r : 0<deg G Z z
    · have existsW : ∃ z'∈Z, G z z' := by
        apply Classical.byContradiction
        intro no
        have q := deg_zero_on Z z (fun z' hz' e=>no ⟨z',hz',e⟩)
        omega
      obtain ⟨z',hz',e⟩ := existsW
      have vz' := (part_mem.mp (part_mem.mp hz').1).2
      have dz' : d z'=11 := (part_mem.mp hz').2
      have sat := ((triangle_cap23 (G := G) len nd old vz e (sym vz')).2 (by change d v+d z+d z'=35; omega)).1
      rw [page_neighbor_degree] at sat
      change deg G N z=4 at sat
      rw [if_pos r]
      omega
    rw [if_neg r]
    omega
  have yrow (y : V) (hy : y∈Y) : deg G X y+deg G Z y≤4 := by
    have c := cap y (part_mem.mp hy).1
    have a := sp y
    omega
  have a := sumOn_mono X (fun _=>4) (deg G Y) (fun x hx=>by rw [(xrow x hx).1]; exact Nat.le_refl _)
  rw [sumOn_const,Nat.mul_comm] at a
  have c := sumOn_mono Y (fun y=>deg G X y+deg G Z y) (fun _=>4) yrow
  rw [sumOn_add,sumOn_const,Nat.mul_comm] at c
  rw [cross_swap G Y X sym,cross_swap G Y Z sym] at c
  have bill := sumOn_mono Z (fun z=>3+(if 0<deg G Z z then 1 else 0))
      (fun z=>deg G Y z+deg G Z z) zr
  have countR : sumOn Z (fun z=>if 0<deg G Z z then 1 else 0)=R.length := by
    change sumOn Z (fun z=>if 0<deg G Z z then 1 else 0)=(part Z (fun z=>0<deg G Z z)).length
    rw [←Nat.one_mul (part Z (fun z=>0<deg G Z z)).length,←countWeight Z (fun z=>0<deg G Z z) 1]
    apply sumOn_congr
    intro z _
    by_cases h : 0<deg G Z z <;> simp [h]
  rw [sumOn_add,sumOn_const,Nat.mul_comm,countR,sumOn_add] at bill
  change 3*Z.length+R.length≤sumOn Z (deg G Y)+arcs G Z at bill
  have trim := isolated_arc_trim (G := G) Z sym
  change arcs G R=arcs G Z at trim
  let F := fun x y => G x y ∧ x∈Z ∧ y∈Z
  have sF {x y : V} (e : F x y) : F y x := ⟨sym e.1,e.2.2,e.2.1⟩
  have free : ∀ x y z, F x y → ¬Page F x y z := by
    intro x y z e p
    have hx : x∈Z := e.2.1
    have hy : y∈Z := e.2.2
    have hz : z∈Z := p.1.2.2
    have vx := (part_mem.mp (part_mem.mp hx).1).2
    have vy := (part_mem.mp (part_mem.mp hy).1).2
    have vz := (part_mem.mp (part_mem.mp hz).1).2
    have dx : d x=11 := (part_mem.mp hx).2
    have dy : d y=11 := (part_mem.mp hy).2
    change d v=13 at dv
    have sat := ((triangle_cap23 (G := G) len nd old vx e.1 (sym vy)).2 (by change d v+d x+d y=35; omega)).2.2.2
    have hu : Lower.uniformBits G v x y z := ⟨⟨fun _=>p.1.1,fun _=>vz⟩,⟨fun _=>p.2.1,fun _=>p.1.1⟩⟩
    have no := List.countP_eq_zero.mp (show L.countP (fun t=>decide (Lower.uniformBits G v x y t))=0 from sat)
    simpa [hu] using no z (all z)
  have ae : arcs F R=arcs G R := by
    apply sumOn_congr
    intro x hx
    apply deg_congr
    intro y hy
    have mx := (part_mem.mp hx).1
    have my := (part_mem.mp hy).1
    simp [F,mx,my]
  have mant : 2*arcs G Z≤R.length*R.length := by
    rw [←trim,←ae]
    by_cases pos : 0<R.length
    · exact mantel (G := F) sF free pos
    have emp : R=[] := by
      have n : R.length=0 := by omega
      simpa using n
    simp [emp,arcs]
  have rc : R.length≤Z.length :=
    subset_length (part_nodup (part_nodup (part_nodup nd _) _) _) (fun z hz=>(part_mem.mp hz).1)
  refine ⟨sizes,?_,by omega,by omega,mant,rc⟩
  intro pos
  obtain ⟨x,hx⟩ := member_of_length_pos pos
  have rr := (xrow x hx).1
  have le := degree_le_length G Y x
  omega

private theorem local_tariff_scalar {x y z r : Nat}
    (sz : x+y+z=13) (pos : 0<x) (lo : 4≤y) (le : x≤y)
    (rc : r≤z) (bill : 8*x+6*z+2*r≤8*y+r*r) :
    (y≤4 → x≤2) ∧ (y≤5 → x≤3) := by
  have rr : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨
      r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=13 := by omega
  rcases rr with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> rw [h] at bill <;> omega

private theorem local_neighbor_count (G : V → V → Prop) (L : List V)
    (p : V → Prop) (v : V) :
    (part (part L (G v)) p).length=deg G (part L p) v := by
  induction L with
  | nil => rfl
  | cons z L ih =>
    by_cases h : G v z <;> by_cases q : p z <;>
      simp [part,deg,List.filter_cons,List.countP_cons,h,q] at ih ⊢ <;> omega

/-- Transport the finite local tariff back to actual degrees on the
whole graph. No list of abstract profiles is assumed realized. -/
theorem thirteen_high_degree_bound {G : V → V → Prop} {L : List V}
    (len : L.length=23) (nd : L.Nodup) (all : ∀ x, x∈L)
    (sym : ∀ {x y}, G x y → G y x) (old : ∀ x y, G x y → Book G 4 x y)
    (range : ∀ z,10≤deg G L z ∧ deg G L z≤13)
    (v : V) (dv : deg G L v=13)
    (kcap : (part L (fun z=>deg G L z≤11)).length<13) :
    let d := deg G L
    let A := part L (fun z=>d z=13)
    let H := part L (fun z=>d z=12)
    let K := part L (fun z=>d z≤11)
    let Y := part L (fun z=>d z≤10)
    let Z := part L (fun z=>d z=11)
    deg G A v=0 ∧ deg G K v+deg G H v=13 ∧
    4≤deg G Y v ∧
    (Y.length≤4 → deg G H v≤2) ∧
    (Y.length≤5 → deg G H v≤3) ∧
    deg G K v=deg G Y v+deg G Z v := by
  let d := deg G L
  let A := part L (fun z=>d z=13)
  let H := part L (fun z=>d z=12)
  let K := part L (fun z=>d z≤11)
  let Y := part L (fun z=>d z≤10)
  let Z := part L (fun z=>d z=11)
  let N := part L (G v)
  let R := part (part N (fun z=>d z=11)) (fun z=>0<deg G (part N (fun z=>d z=11)) z)
  change K.length<13 at kcap
  change deg G A v=0 ∧ deg G K v+deg G H v=13 ∧
    4≤deg G Y v ∧ (Y.length≤4 → deg G H v≤2) ∧
    (Y.length≤5 → deg G H v≤3) ∧ deg G K v=deg G Y v+deg G Z v
  have zero : deg G A v=0 := by
    apply deg_zero_on
    intro w hw e
    obtain ⟨⟨z,p⟩,_,_,_⟩ := old v w e
    have cap := (triangle_cap23 (G := G) len nd old e p.2 (sym p.1)).1
    change d v+d w+d z≤35 at cap
    have dw : d w=13 := (part_mem.mp hw).2
    have dz : 10≤d z := (range z).1
    change d v=13 at dv
    omega
  have split := degree_three_classes G L d (fun z _=>(range z).2) v
  change d v=deg G K v+deg G H v+deg G A v at split
  have kdeg := degree_le_length G K v
  have hs : deg G K v+deg G H v=13 := by change d v=13 at dv; omega
  have pos : 0<deg G H v := by omega
  have tariff := thirteen_local_tariff (G := G) len nd all sym old range v dv
  change (part N (fun z=>d z=12)).length+(part N (fun z=>d z≤10)).length+
      (part N (fun z=>d z=11)).length=13 ∧
    (0<(part N (fun z=>d z=12)).length → 4≤(part N (fun z=>d z≤10)).length) ∧
    (part N (fun z=>d z=12)).length≤(part N (fun z=>d z≤10)).length ∧
    4*(part N (fun z=>d z=12)).length+3*(part N (fun z=>d z=11)).length+R.length≤
      4*(part N (fun z=>d z≤10)).length+arcs G (part N (fun z=>d z=11)) ∧
    2*arcs G (part N (fun z=>d z=11))≤R.length*R.length ∧
    R.length≤(part N (fun z=>d z=11)).length at tariff
  simp only [N,local_neighbor_count] at tariff
  change deg G H v+deg G Y v+deg G Z v=13 ∧ (0<deg G H v→4≤deg G Y v) ∧
    deg G H v≤deg G Y v ∧
    4*deg G H v+3*deg G Z v+R.length≤4*deg G Y v+arcs G (part N (fun z=>d z=11)) ∧
    2*arcs G (part N (fun z=>d z=11))≤R.length*R.length ∧ R.length≤deg G Z v at tariff
  have bill : 8*deg G H v+6*deg G Z v+2*R.length≤8*deg G Y v+R.length*R.length := by omega
  have bound := local_tariff_scalar tariff.1 pos (tariff.2.1 pos) tariff.2.2.1 tariff.2.2.2.2.2 bill
  have yd := degree_le_length G Y v
  exact ⟨zero,hs,tariff.2.1 pos,fun h=>bound.1 (by omega),fun h=>bound.2 (by omega),by omega⟩

/-- The degree13 large-pool possibilities with no degree9 vertex are
excluded using actual low-side support, not only scalar feasibility. -/
theorem large_pool_no_thirteen_no9 {G : V → V → Prop} {L : List V}
    (len : L.length=23) (nd : L.Nodup) (all : ∀ x, x∈L)
    (sym : ∀ {x y}, G x y → G y x) (old : ∀ x y, G x y → Book G 4 x y)
    (edges : arcs G L=266)
    (no9 : num (L.map (deg G L)) 9=0)
    (large : 4≤num (L.map (deg G L)) 10) : num (L.map (deg G L)) 13=0 := by
  by_cases zero : num (L.map (deg G L)) 13=0
  · exact zero
  apply False.elim
  have positive : 0<num (L.map (deg G L)) 13 := by omega
  let d := deg G L
  let ds := L.map d
  let e := num ds 13
  let c := num ds 10
  let A := part L (fun z=>d z=13)
  let H := part L (fun z=>d z=12)
  let K := part L (fun z=>d z≤11)
  let Y := part L (fun z=>d z≤10)
  let Z := part L (fun z=>d z=11)
  change num ds 9=0 at no9
  change 4≤c at large
  change 0<e at positive
  have gate := low_degree_gate (G := G) len nd all sym old edges
  change num ds 8=0 ∧ num ds 9≤1 ∧ (∀ z,9≤d z) at gate
  have broad := broad_profile_gate (G := G) len nd all sym old edges
  change num ds 7=0 ∧
    12*num ds 8+6*num ds 9+2*c+2*e≤20 ∧
    42*num ds 8+27*num ds 9+13*c≤32+10*e ∧
    num ds 12+2*e=13+3*num ds 8+2*num ds 9+c at broad
  have max13 (z : V) : d z≤13 := maximum_degree_le_thirteen (G := G) len nd all sym old edges z
  have r (z : V) (_ : z∈L) : 7≤d z ∧ d z≤13 := ⟨by have h:=gate.2.2 z; omega,max13 z⟩
  have lc := broad_low_counts L d r
  change (part L (fun x=>d x≤8)).length=num ds 7+num ds 8 ∧
    (part L (fun x=>d x≤9)).length=num ds 7+num ds 8+num ds 9 ∧
    Y.length=num ds 7+num ds 8+num ds 9+c at lc
  have c9 : (part L (fun x=>d x≤9)).length=0 := by omega
  have ylen : Y.length=c := by omega
  have min10 (z : V) : 10≤d z := by
    by_cases z10 : 10≤d z
    · exact z10
    have p : z∈part L (fun x=>d x≤9) := part_mem.mpr ⟨all z,by omega⟩
    have q := member_length_pos p
    omega
  have range (z : V) : 10≤deg G L z ∧ deg G L z≤13 := ⟨min10 z,max13 z⟩
  have aeq : A.length=e := degree_part_count L d 13
  have zeq : Z.length=num ds 11 := degree_part_count L d 11
  have bc := broad_profile_counts L d r
  change L.length=num ds 7+num ds 8+num ds 9+c+num ds 11+num ds 12+e ∧ _ at bc
  have heq : (part L (fun z=>12≤d z)).length=num ds 12+e := bc.2.2.2.1
  have plen := part_lengths L (fun z=>12≤d z)
  have keq := part_length_congr L (p := fun z=>¬12≤d z) (q := fun z=>d z≤11) (by intro z _; omega)
  rw [keq] at plen
  change (part L (fun z=>12≤d z)).length+K.length=L.length at plen
  have arith : (c=4 ∧ 2≤e ∧ e≤6) ∨ (c=5 ∧ 4≤e ∧ e≤5) := by omega
  have ksize : K.length+c=10+e := by omega
  have zsize : Z.length+c=K.length := by omega
  have kcap : K.length<13 := by omega
  have vpos : 0<A.length := by omega
  obtain ⟨v,hv⟩ := member_of_length_pos vpos
  have vprops (w : V) (hw : w∈A) :
      deg G K w+deg G H w=13 ∧ 4≤deg G Y w ∧
      (c=4 → deg G H w≤2) ∧ (c=5 → deg G H w≤3) ∧
      deg G K w=deg G Y w+deg G Z w := by
    have dw : d w=13 := (part_mem.mp hw).2
    have tariff := thirteen_high_degree_bound (G := G) len nd all sym old range w dw kcap
    change deg G A w=0 ∧ deg G K w+deg G H w=13 ∧ 4≤deg G Y w ∧
      (Y.length≤4 → deg G H w≤2) ∧
      (Y.length≤5 → deg G H w≤3) ∧ deg G K w=deg G Y w+deg G Z w at tariff
    exact ⟨tariff.2.1,tariff.2.2.1,
      fun h=>tariff.2.2.2.1 (by omega),
      fun h=>tariff.2.2.2.2.1 (by omega),tariff.2.2.2.2.2⟩
  have vp := vprops v hv
  have vd := degree_le_length G K v
  have e5 : 5≤e := by
    rcases arith with h|h
    · have q := vp.2.2.1 h.1
      omega
    · have q := vp.2.2.2.1 h.1
      omega
  have zpos : 0<Z.length := by omega
  have zK (u : V) (hu : u∈Z) : u∈K :=
    part_mem.mpr ⟨(part_mem.mp hu).1,by have h:=(part_mem.mp hu).2; change d u=11 at h; omega⟩
  have yK (u : V) (hu : u∈Y) : u∈K :=
    part_mem.mpr ⟨(part_mem.mp hu).1,by have h:=(part_mem.mp hu).2; change d u≤10 at h; omega⟩
  -- If every high13 meets every low vertex, no low edge can have ≤4 pages.
  by_cases six : e=6
  · have c4 : c=4 := by omega
    have Z8 : Z.length=8 := by omega
    have A6 : A.length=6 := by omega
    have Y4 : Y.length=4 := by omega
    have allY (w : V) (hw : w∈A) (y : V) (hy : y∈Y) : G w y := by
      have p := vprops w hw
      have q := degree_le_length G Y w
      exact degree_full_on (show deg G Y w=Y.length by omega) hy
    have nearZ (w : V) (hw : w∈A) : 7≤deg G Z w := by
      have p := vprops w hw
      have b := p.2.2.1 c4
      have q := degree_le_length G Y w
      omega
    let f := fun u=>6-deg G A u
    let g := fun w=>8-deg G Z w
    have fs : sumOn Z (deg G A)+sumOn Z f=48 := by
      have h := sumOn_congr Z (fun u=>deg G A u+f u) (fun _=>6) (by
        intro u _
        have c := degree_le_length G A u
        change deg G A u+(6-deg G A u)=6
        omega)
      rw [sumOn_add,sumOn_const,Z8] at h
      exact h
    have gs : sumOn A (deg G Z)+sumOn A g=48 := by
      have h := sumOn_congr A (fun w=>deg G Z w+g w) (fun _=>8) (by
        intro w _
        have c := degree_le_length G Z w
        change deg G Z w+(8-deg G Z w)=8
        omega)
      rw [sumOn_add,sumOn_const,A6] at h
      exact h
    have cross := cross_swap G A Z sym
    have spend := sumOn_mono A g (fun _=>1) (by
      intro w hw
      have h := nearZ w hw
      change 8-deg G Z w≤1
      omega)
    rw [sumOn_const,A6] at spend
    have budget : sumOn Z f≤6 := by omega
    have full : ∃ u∈Z, deg G A u=A.length := by
      apply Classical.byContradiction
      intro no
      have h := sumOn_mono Z (fun _=>1) f (by
        intro u hu
        have k := degree_le_length G A u
        have ne : deg G A u≠A.length := fun eq=>no ⟨u,hu,eq⟩
        change 1≤6-deg G A u
        omega)
      rw [sumOn_const,Z8] at h
      omega
    obtain ⟨u,hu,fullu⟩ := full
    have du : d u=11 := (part_mem.mp hu).2
    have noY (y : V) (hy : y∈Y) : ¬G u y := by
      intro edge
      have pag : Lower.pg G A u y=A.length := by
        rw [page_sumOn,←Nat.mul_one A.length,←sumOn_const]
        apply sumOn_congr
        intro w hw
        simp [Page,degree_full_on fullu hw,sym (allY w hw y hy)]
      have mono := page_mono_part G L (fun z=>d z=13) u y
      change Lower.pg G A u y≤Lower.pg G L u y at mono
      have cap := page_cap (G := G) nd old edge
      omega
    have cost (w : V) (hw : w∈Z) (edge : G u w) : 2≤f w := by
      have pag : Lower.pg G A u w=deg G A w := by
        rw [page_sumOn,deg_sumOn]
        apply sumOn_congr
        intro z hz
        simp [Page,degree_full_on fullu hz]
      have mono := page_mono_part G L (fun z=>d z=13) u w
      change Lower.pg G A u w≤Lower.pg G L u w at mono
      have cap := page_cap (G := G) nd old edge
      change 2≤6-deg G A w
      omega
    have uv : G u v := degree_full_on fullu hv
    have dv : d v=13 := (part_mem.mp hv).2
    have support (w : V) (hw : w∈L) (p : Page G v u w) : d w=11 := by
      have cap := (triangle_cap23 (G := G) len nd old (sym uv) p.2 (sym p.1)).1
      change d v+d u+d w≤35 at cap
      by_cases low : d w≤10
      · exact False.elim (noY w (part_mem.mpr ⟨hw,low⟩) p.2)
      omega
    obtain ⟨⟨w,p⟩,_,_,_⟩ := old v u (sym uv)
    have dw := support w (all w) p
    have sat := ((triangle_cap23 (G := G) len nd old (sym uv) p.2 (sym p.1)).2
      (by change d v+d u+d w=35; omega)).1
    have eq := page_on_support_eq (G := G) (L := L) (fun z=>d z=11) v u support
    change Lower.pg G Z v u=Lower.pg G L v u at eq
    rw [page_neighbor_degree,sat] at eq
    have pp := degree_mono_part G Z (G v) u
    have atLeast : 4≤deg G Z u := by omega
    have charge := sumOn_mono Z (fun w=>if G u w then 2 else 0) f (by
      intro w hw
      by_cases edge : G u w
      · change (if G u w then 2 else 0)≤f w
        rw [if_pos edge]
        exact cost w hw edge
      simp [edge])
    rw [indicator_sum G Z u 2] at charge
    omega
  have eEq : e=5 := by omega
  have fullLow (w : V) (hw : w∈A) : deg G K w=K.length := by
    have q := vprops w hw
    have k := degree_le_length G K w
    rcases arith with c4|c5
    · have b := q.2.2.1 c4.1
      omega
    · have b := q.2.2.2.1 c5.1
      omega
  have noLL (u w : V) (hu : u∈K) (hw : w∈K) : ¬G u w := by
    intro edge
    have pg : Lower.pg G A u w=A.length := by
      rw [page_sumOn,←Nat.mul_one A.length,←sumOn_const]
      apply sumOn_congr
      intro v hv
      simp [Page,sym (degree_full_on (fullLow v hv) hu),sym (degree_full_on (fullLow v hv) hw)]
    have mono := page_mono_part G L (fun z=>d z=13) u w
    change Lower.pg G A u w≤Lower.pg G L u w at mono
    have cap := page_cap (G := G) nd old edge
    omega
  obtain ⟨u,hu⟩ := member_of_length_pos zpos
  have vu : G v u := degree_full_on (fullLow v hv) (zK u hu)
  have dv : d v=13 := (part_mem.mp hv).2
  have du : d u=11 := (part_mem.mp hu).2
  obtain ⟨⟨w,p⟩,_,_,_⟩ := old v u vu
  have cap := (triangle_cap23 (G := G) len nd old vu p.2 (sym p.1)).1
  change d v+d u+d w≤35 at cap
  exact noLL u w (zK u hu) (part_mem.mpr ⟨all w,by omega⟩) p.2

/-- A common low vertex supplies a page for every edge between two
disjoint classes. A short page pays its loss twice; a full page pays
the uniform-fourth count twice, on disjoint outer classes. -/
theorem common_low_bill {G : V → V → Prop} {L : List V}
    (all : ∀ x, x∈L) (sym : ∀ {x y}, G x y → G y x)
    (p h k : V→Prop) (u : V) (ku : k u)
    (disPH : ∀ x∈L, ¬(p x ∧ h x))
    (disKH : ∀ x∈L, ¬(k x ∧ h x))
    (uall : ∀ x∈part L p, G u x)
    (pagecap : ∀ x y, G x y → Lower.pg G L x y≤4)
    (pair : ∀ v∈part L p, ∀ w∈part L h, G v w →
      G u w ∧ 3≤Lower.pg G L u w ∧
      (Lower.pg G L u w=4 → Lower.fourRows G L v w u=1 ∧ Lower.fourRows G L w v u=1)) :
    2*sumOn (part L p) (deg G (part L h))≤Lower.loss G L 4+Lower.fourSlack G L := by
  let A := part L p
  let H := part L h
  let R := part H (fun w=>G u w ∧ Lower.pg G L u w=3)
  let S := part H (fun w=>¬(G u w ∧ Lower.pg G L u w=3))
  let m := fun v w=>if G v w then (4-Lower.pg G L v w)*Lower.pg G L v w else 0
  let q := fun v w z=>if G v w ∧ G w z ∧ G z v then Lower.fourRows G L v w z else 0
  have capR (w : V) (hw : w∈R) : deg G A w≤3 := by
    have mr := (part_mem.mp hw).2
    change G u w ∧ Lower.pg G L u w=3 at mr
    have pag : Lower.pg G A u w=deg G A w := by
      rw [page_sumOn,deg_sumOn]
      apply sumOn_congr
      intro v hv
      simp [Page,uall v hv]
    have mono := page_mono_part G L p u w
    change Lower.pg G A u w≤Lower.pg G L u w at mono
    omega
  have lossR := sumOn_mono R (deg G A) (fun _=>3) capR
  rw [sumOn_const,Nat.mul_comm] at lossR
  have rowu : 3*R.length≤sumOn L (m u) := by
    have t := sumOn_mono R (fun _=>3) (m u) (by
      intro w hw
      have p := (part_mem.mp hw).2
      change G u w ∧ Lower.pg G L u w=3 at p
      simp [m,p.1,p.2])
    rw [sumOn_const,Nat.mul_comm] at t
    have a := sumOn_part_le H (fun w=>G u w ∧ Lower.pg G L u w=3) (m u)
    have b := sumOn_part_le L h (m u)
    change sumOn R (m u)≤sumOn H (m u) at a
    change sumOn H (m u)≤sumOn L (m u) at b
    omega
  have rowR : 3*R.length≤sumOn H (fun w=>sumOn L (m w)) := by
    have t := sumOn_mono R (fun _=>3) (fun w=>sumOn L (m w)) (by
      intro w hw
      have p := (part_mem.mp hw).2
      change G u w ∧ Lower.pg G L u w=3 at p
      have k := sumOn_one_le L (m w) (all u)
      have eq : m w u=3 := by simp [m,sym p.1,page_comm G L w u,p.2]
      change 3≤sumOn L (m w)
      omega)
    rw [sumOn_const,Nat.mul_comm] at t
    have a := sumOn_part_le H (fun w=>G u w ∧ Lower.pg G L u w=3) (fun w=>sumOn L (m w))
    change sumOn R (fun w=>sumOn L (m w))≤sumOn H (fun w=>sumOn L (m w)) at a
    omega
  have uk : u∈part L k := part_mem.mpr ⟨all u,ku⟩
  have rowC := sumOn_one_le (part L k) (fun w=>sumOn L (m w)) uk
  change sumOn L (m u)≤sumOn (part L k) (fun w=>sumOn L (m w)) at rowC
  have loss := sumOn_disjoint L k h (fun w=>sumOn L (m w)) disKH
  change sumOn (part L k) (fun w=>sumOn L (m w))+sumOn H (fun w=>sumOn L (m w))≤Lower.loss G L 4 at loss
  have lossBound : 2*sumOn R (deg G A)≤Lower.loss G L 4 := by omega
  have good (w : V) (hw : w∈S) (v : V) (hv : v∈A) (edge : G v w) :
      q v w u=1 ∧ q w v u=1 := by
    have hh := (part_mem.mp hw).1
    have t := pair v hv w hh edge
    have cap := pagecap u w t.1
    have n3 := (part_mem.mp hw).2
    change ¬(G u w ∧ Lower.pg G L u w=3) at n3
    have eq : Lower.pg G L u w=4 := by
      by_cases three : Lower.pg G L u w=3
      · exact False.elim (n3 ⟨t.1,three⟩)
      omega
    simp [q,edge,sym edge,t.1,sym t.1,uall v hv,sym (uall v hv),(t.2.2 eq).1,(t.2.2 eq).2]
  have goodA (v : V) (hv : v∈A) : deg G S v≤sumOn L (fun w=>sumOn L (q v w)) := by
    rw [deg_sumOn]
    have t := sumOn_mono S (fun w=>if G v w then 1 else 0) (fun w=>sumOn L (q v w)) (by
      intro w hw
      by_cases edge : G v w
      · have a := (good w hw v hv edge).1
        have b := sumOn_one_le L (q v w) (all u)
        simp only [if_pos edge]
        omega
      simp [edge])
    have a := sumOn_part_le H (fun w=>¬(G u w ∧ Lower.pg G L u w=3)) (fun w=>sumOn L (q v w))
    have b := sumOn_part_le L h (fun w=>sumOn L (q v w))
    change sumOn S (fun w=>sumOn L (q v w))≤sumOn H (fun w=>sumOn L (q v w)) at a
    change sumOn H (fun w=>sumOn L (q v w))≤sumOn L (fun w=>sumOn L (q v w)) at b
    omega
  have goodS (w : V) (hw : w∈S) : deg G A w≤sumOn L (fun v=>sumOn L (q w v)) := by
    rw [deg_sumOn]
    have t := sumOn_mono A (fun v=>if G w v then 1 else 0) (fun v=>sumOn L (q w v)) (by
      intro v hv
      by_cases edge : G w v
      · have a := (good w hw v hv (sym edge)).2
        have b := sumOn_one_le L (q w v) (all u)
        simp only [if_pos edge]
        omega
      simp [edge])
    have a := sumOn_part_le L p (fun v=>sumOn L (q w v))
    change sumOn A (fun v=>sumOn L (q w v))≤sumOn L (fun v=>sumOn L (q w v)) at a
    omega
  have tA := sumOn_mono A (deg G S) (fun v=>sumOn L (fun w=>sumOn L (q v w))) goodA
  rw [cross_swap G A S sym] at tA
  have tS := sumOn_mono S (deg G A) (fun w=>sumOn L (fun v=>sumOn L (q w v))) goodS
  have subS := sumOn_part_le H (fun w=>¬(G u w ∧ Lower.pg G L u w=3))
    (fun w=>sumOn L (fun v=>sumOn L (q w v)))
  change sumOn S (fun w=>sumOn L (fun v=>sumOn L (q w v)))≤
    sumOn H (fun w=>sumOn L (fun v=>sumOn L (q w v))) at subS
  have slack := sumOn_disjoint L p h (fun w=>sumOn L (fun v=>sumOn L (q w v))) disPH
  change sumOn A (fun w=>sumOn L (fun v=>sumOn L (q w v)))+
    sumOn H (fun w=>sumOn L (fun v=>sumOn L (q w v)))≤Lower.fourSlack G L at slack
  have slackBound : 2*sumOn S (deg G A)≤Lower.fourSlack G L := by omega
  have split := sumOn_partition H (fun w=>G u w ∧ Lower.pg G L u w=3) (deg G A)
  change sumOn R (deg G A)+sumOn S (deg G A)=sumOn H (deg G A) at split
  change 2*sumOn A (deg G H)≤_
  rw [cross_swap G A H sym]
  omega

/-- Exact actual profile consumer of the common-low bill. -/
theorem large_pool_no_thirteen_one9 {G : V → V → Prop} {L : List V}
    (len : L.length=23) (nd : L.Nodup) (all : ∀ x, x∈L)
    (sym : ∀ {x y}, G x y → G y x) (old : ∀ x y, G x y → Book G 4 x y)
    (edges : arcs G L=266)
    (one9 : num (L.map (deg G L)) 9=1)
    (large : 3≤num (L.map (deg G L)) 10) : num (L.map (deg G L)) 13=0 := by
  by_cases zero : num (L.map (deg G L)) 13=0
  · exact zero
  apply False.elim
  have pos : 0<num (L.map (deg G L)) 13 := by omega
  let d := deg G L
  let ds := L.map d
  let A := part L (fun z=>d z=13)
  let H := part L (fun z=>d z=12)
  let K := part L (fun z=>d z≤11)
  let B := part L (fun z=>d z≤10)
  let C := part L (fun z=>d z≤9)
  change num ds 9=1 at one9
  change 3≤num ds 10 at large
  change 0<num ds 13 at pos
  have gate := low_degree_gate (G := G) len nd all sym old edges
  change num ds 8=0 ∧ num ds 9≤1 ∧ (∀ z,9≤d z) at gate
  have broad := broad_profile_gate (G := G) len nd all sym old edges
  change num ds 7=0 ∧
    12*num ds 8+6*num ds 9+2*num ds 10+2*num ds 13≤20 ∧
    42*num ds 8+27*num ds 9+13*num ds 10≤32+10*num ds 13 ∧
    num ds 12+2*num ds 13=13+3*num ds 8+2*num ds 9+num ds 10 at broad
  have max13 (z : V) : d z≤13 := maximum_degree_le_thirteen (G := G) len nd all sym old edges z
  have r (z : V) (_ : z∈L) : 7≤d z ∧ d z≤13 := ⟨by have h:=gate.2.2 z; omega,max13 z⟩
  have lc := broad_low_counts L d r
  change (part L (fun x=>d x≤8)).length=num ds 7+num ds 8 ∧
    C.length=num ds 7+num ds 8+num ds 9 ∧
    B.length=num ds 7+num ds 8+num ds 9+num ds 10 at lc
  have counts : num ds 10=3 ∧ num ds 13=4 ∧ num ds 12=10 := by omega
  have aeq : A.length=4 := by
    have h:=degree_part_count L d 13
    change A.length=num ds 13 at h
    omega
  have C1 : C.length=1 := by omega
  have B4 : B.length=4 := by omega
  have bc := broad_profile_counts L d r
  have heq : (part L (fun z=>12≤d z)).length=num ds 12+num ds 13 := bc.2.2.2.1
  have plen := part_lengths L (fun z=>12≤d z)
  have keq := part_length_congr L (p := fun z=>¬12≤d z) (q := fun z=>d z≤11) (by intro z _; omega)
  rw [keq] at plen
  change (part L (fun z=>12≤d z)).length+K.length=L.length at plen
  have K9 : K.length=9 := by omega
  have dd : OddPage.degreeLoss G L 11=20 := by
    have t := bc.2.2.1
    change OddPage.degreeLoss G L 11=20*num ds 7+12*num ds 8+6*num ds 9+2*num ds 10+2*num ds 13 at t
    omega
  obtain ⟨u,hu⟩ := member_of_length_pos (show 0<C.length by omega)
  have du : d u=9 := by
    have a := (part_mem.mp hu).2
    change d u≤9 at a
    have b:=gate.2.2 u
    omega
  have uB : u∈B := part_mem.mpr ⟨all u,by omega⟩
  have no13 (v w : V) (dv : d v=13) (dw : d w=13) : ¬G v w := by
    intro edge
    have pcap := page_class_bound (G := G) (L := L) (fun z=>d z≤9) v w (by
      intro z _ p
      have c := (triangle_cap23 (G := G) len nd old edge p.2 (sym p.1)).1
      change d v+d w+d z≤35 at c
      omega)
    change Lower.pg G L v w≤C.length at pcap
    obtain ⟨⟨z,p⟩,_,_,_⟩ := old v w edge
    have cap := page_third_limit (G := G) len nd sym old edge p (show Lower.pg G L v w≤1 by omega)
    change d v+d w+d z≤31+1 at cap
    have lo:=gate.2.2 z
    omega
  have vx (v : V) (hv : v∈A) : 4≤deg G H v := by
    have dv : d v=13 := (part_mem.mp hv).2
    have zeroA : deg G A v=0 := by
      apply deg_zero_on
      intro w hw
      exact no13 v w dv (part_mem.mp hw).2
    have split := degree_three_classes G L d (fun z _=>max13 z) v
    change d v=deg G K v+deg G H v+deg G A v at split
    have k := degree_le_length G K v
    omega
  have hh4 (v w : V) (hv : v∈A) (hw : w∈H) (edge : G v w) :
      Lower.pg G L v w=4 := by
    have dv : d v=13 := (part_mem.mp hv).2
    have dw : d w=12 := (part_mem.mp hw).2
    have cap := page_cap (G := G) nd old edge
    by_cases eq : Lower.pg G L v w=4
    · exact eq
    have small : Lower.pg G L v w≤3 := by omega
    have pcap := page_class_bound (G := G) (L := L) (fun z=>d z≤9) v w (by
      intro z _ p
      have q := page_third_limit (G := G) len nd sym old edge p small
      change d v+d w+d z≤31+3 at q
      omega)
    change Lower.pg G L v w≤C.length at pcap
    obtain ⟨⟨z,p⟩,_,_,_⟩ := old v w edge
    have q := page_third_limit (G := G) len nd sym old edge p (show Lower.pg G L v w≤1 by omega)
    change d v+d w+d z≤31+1 at q
    have lo:=gate.2.2 z
    omega
  have sharedU (v w : V) (hv : v∈A) (hw : w∈H) (edge : G v w) : Page G v w u := by
    have dv : d v=13 := (part_mem.mp hv).2
    have dw : d w=12 := (part_mem.mp hw).2
    have eq := page_on_support_eq (G := G) (L := L) (fun z=>d z≤10) v w (by
      intro z _ p
      have a := (triangle_cap23 (G := G) len nd old edge p.2 (sym p.1)).1
      change d v+d w+d z≤35 at a
      omega)
    change Lower.pg G B v w=Lower.pg G L v w at eq
    rw [hh4 v w hv hw edge] at eq
    have full : deg (fun (_ : V) z=>Page G v w z) B v=B.length := by
      change Lower.pg G B v w=B.length
      omega
    exact degree_full_on full uB
  have uall (v : V) (hv : v∈A) : G u v := by
    have p := vx v hv
    have has : ∃ w∈H, G v w := by
      apply Classical.byContradiction
      intro no
      have q := deg_zero_on H v (fun w hw e=>no ⟨w,hw,e⟩)
      omega
    obtain ⟨w,hw,e⟩ := has
    exact sym (sharedU v w hv hw e).1
  have full13u (v : V) (hv : v∈A) : Lower.pg G L v u=4 := by
    have h : deg G H v≤Lower.pg G H v u := by
      rw [deg_sumOn,page_sumOn]
      apply sumOn_mono
      intro w hw
      by_cases e : G v w
      · have p := sharedU v w hv hw e
        have q : Page G v u w := ⟨e,sym p.2⟩
        simp [e,q]
      simp [e]
    have mono := page_mono_part G L (fun z=>d z=12) v u
    change Lower.pg G H v u≤Lower.pg G L v u at mono
    have cap := page_cap (G := G) nd old (sym (uall v hv))
    have p := vx v hv
    omega
  have uvPage (v : V) (hv : v∈A) (w : V) (hw : w∈H) (edge : G v w) :
      G u w ∧ 3≤Lower.pg G L u w ∧
      (Lower.pg G L u w=4 → Lower.fourRows G L v w u=1 ∧ Lower.fourRows G L w v u=1) := by
    have p := sharedU v w hv hw edge
    have a := triangle_degree_eq G L v w u
    have b := triangle_degree_eq G L w v u
    have dv : d v=13 := (part_mem.mp hv).2
    have dw : d w=12 := (part_mem.mp hw).2
    rw [len,hh4 v w hv hw edge,page_comm G L w u,page_comm G L u v,full13u v hv] at a
    rw [len,page_comm G L w v,hh4 v w hv hw edge,full13u v hv] at b
    change d v+d w+d u+Lower.fourRows G L v w u=23+4+Lower.pg G L u w+4 at a
    change d w+d v+d u+Lower.fourRows G L w v u=23+4+4+Lower.pg G L u w at b
    refine ⟨sym p.2,by omega,fun h=>by omega⟩
  have bill := common_low_bill (G := G) (L := L) all sym (fun z=>d z=13) (fun z=>d z=12)
    (fun z=>d z≤9) u (by omega)
    (by intro z _ h; omega) (by intro z _ h; omega)
    uall (fun v w e=>page_cap (G := G) nd old e) uvPage
  change 2*sumOn A (deg G H)≤Lower.loss G L 4+Lower.fourSlack G L at bill
  have total := sumOn_mono A (fun _=>4) (deg G H) vx
  rw [sumOn_const,aeq] at total
  have budget := retained_budget (G := G) len sym nd old edges
  have mcap := (Lower.retained_with_degree (G := G) (L := L) (b := 4) sym nd old).2
  rw [edges] at mcap
  omega

/-- Eliminate every degree-thirteen profile, both low-pool regimes. -/
theorem no_degree_thirteen {G : V → V → Prop} {L : List V}
    (len : L.length=23) (nd : L.Nodup) (all : ∀ x, x∈L)
    (sym : ∀ {x y}, G x y → G y x) (old : ∀ x y, G x y → Book G 4 x y)
    (edges : arcs G L=266) : num (L.map (deg G L)) 13=0 := by
  by_cases sm : num (L.map (deg G L)) 9+num (L.map (deg G L)) 10≤3
  · exact small_pool_no_thirteen (G := G) len nd all sym old edges sm
  have gate := low_degree_gate (G := G) len nd all sym old edges
  by_cases zero : num (L.map (deg G L)) 9=0
  · exact large_pool_no_thirteen_no9 (G := G) len nd all sym old edges zero (by omega)
  exact large_pool_no_thirteen_one9 (G := G) len nd all sym old edges (by omega) (by omega)

/-- This is the actual degree9–12 range consumed by the two normalized
outside-row models. -/
theorem final_actual_degree_range {G : V → V → Prop} {L : List V}
    (len : L.length=23) (nd : L.Nodup) (all : ∀ x, x∈L)
    (sym : ∀ {x y}, G x y → G y x) (old : ∀ x y, G x y → Book G 4 x y)
    (edges : arcs G L=266) (v : V) : 9≤deg G L v ∧ deg G L v≤12 := by
  have gate := low_degree_gate (G := G) len nd all sym old edges
  have hi := maximum_degree_le_thirteen (G := G) len nd all sym old edges v
  refine ⟨gate.2.2 v,?_⟩
  have z := no_degree_thirteen (G := G) len nd all sym old edges
  by_cases good : deg G L v≤12
  · exact good
  have dv : deg G L v=13 := by omega
  have m : v∈part L (fun x=>deg G L x=13) := part_mem.mpr ⟨all v,dv⟩
  have positive := member_length_pos m
  have count := degree_part_count L (deg G L) 13
  omega

/-- At an actual cap-four hypothetical the only profiles are the
degree-perfect and the single-degree10 models, and every high vertex
has high degree in [4,6] or [5,6] respectively. Choose a genuine
degree-six high center in that same graph. -/
theorem actual_high_core {G : V → V → Prop} {L : List V}
    (len : L.length=23) (nd : L.Nodup) (all : ∀ x, x∈L)
    (irr : ∀ x,¬G x x) (sym : ∀ {x y}, G x y → G y x)
    (old : ∀ x y,G x y→Book G 4 x y) (edges : arcs G L=266) :
    let d := deg G L
    let ds := L.map d
    let H := part L (fun z=>12≤d z)
    let K := part L (fun z=>¬12≤d z)
    num ds 9=0 ∧
    ((H.length=13 ∧ K.length=10 ∧ num ds 10=0) ∨
      (H.length=14 ∧ K.length=9 ∧ num ds 10=1)) ∧
    (∀ x∈H,d x=12 ∧ 4≤deg G H x ∧ deg G H x≤6 ∧
      (K.length=9 → 5≤deg G H x)) ∧
    (∀ x y,12≤d x→12≤d y→G x y→Lower.pg G L x y=4) ∧
    ∃ v∈H, deg G H v=6 := by
  let d := deg G L
  let ds := L.map d
  let H := part L (fun z=>12≤d z)
  let K := part L (fun z=>¬12≤d z)
  have range (z : V) (_ : z∈L) : 9≤d z ∧ d z≤12 :=
    final_actual_degree_range (G := G) len nd all sym old edges z
  have terminal := terminal_profiles_of_range (G := G) len nd all sym old edges range
  change num ds 9=0 ∧ num ds 10≤1 ∧
    ((H.length=13 ∧ K.length=10) ∨ (H.length=14 ∧ K.length=9)) ∧
    (∀ x y,12≤d x→12≤d y→G x y→Lower.pg G L x y=4) at terminal
  have cc := final_range_counts L d range
  change L.length=num ds 9+num ds 10+num ds 11+num ds 12 ∧
    sumOn L d=9*num ds 9+10*num ds 10+11*num ds 11+12*num ds 12 ∧
    sumOn L (fun x=>OddPage.degreeDefect (d x) 11)=6*num ds 9+2*num ds 10 ∧
    H.length=num ds 12 ∧ sumOn H d=12*num ds 12 ∧
    (part L (fun x=>d x≤10)).length=num ds 9+num ds 10 at cc
  have total : sumOn L d=266 := edges
  have hd (v : V) (hv : v∈H) : d v=12 := by
    have p := (part_mem.mp hv).2
    change 12≤d v at p
    have a := range v (all v)
    omega
  have hcap (v : V) (hv : v∈H) : deg G H v≤6 :=
    high_degree_cap (G := G) len nd sym old terminal.2.2.2 v (hd v hv)
  have highDegree (v : V) (hv : v∈H) : d v=12 ∧ 4≤deg G H v ∧
      deg G H v≤6 ∧ (K.length=9 → 5≤deg G H v) := by
    have dp := deg_partition G L (fun z=>12≤d z) v
    change deg G H v+deg G K v=d v at dp
    have kc := degree_le_length G K v
    have dv := hd v hv
    have ksize : K.length≤10 := by omega
    have pos : 0<deg G H v := by omega
    obtain ⟨w,hw,e⟩ : ∃ w∈H, G v w := by
      apply Classical.byContradiction
      intro no
      have z := deg_zero_on H v (fun w hw e=>no ⟨w,hw,e⟩)
      omega
    have dw := hd w hw
    have p := high_pair_intersection (G := G) len nd sym old dv dw e
      (terminal.2.2.2 v w (by omega) (by omega) e)
    change 24≤deg G H v+deg G H w+K.length+4 at p
    have vcap := hcap v hv
    have wcap := hcap w hw
    exact ⟨dv,by omega,vcap,by intro h; omega⟩
  have center := high_six_exists (G := G) len nd irr sym old hd terminal.2.2.2 terminal.2.2.1
  change ∃ v∈H, deg G H v=6 at center
  change num ds 9=0 ∧
    ((H.length=13 ∧ K.length=10 ∧ num ds 10=0) ∨
      (H.length=14 ∧ K.length=9 ∧ num ds 10=1)) ∧
    (∀ x∈H,d x=12 ∧ 4≤deg G H x ∧ deg G H x≤6 ∧ (K.length=9 → 5≤deg G H x)) ∧
    (∀ x y,12≤d x→12≤d y→G x y→Lower.pg G L x y=4) ∧ ∃ v∈H,deg G H v=6
  refine ⟨terminal.1,?_,highDegree,terminal.2.2.2,center⟩
  rcases terminal.2.2.1 with h|h
  · exact Or.inl ⟨h.1,h.2,by omega⟩
  · exact Or.inr ⟨h.1,h.2,by omega⟩

#print axioms actual_high_core
#print axioms common_low_bill
#print axioms large_pool_no_thirteen_one9
#print axioms no_degree_thirteen
#print axioms final_actual_degree_range
#print axioms thirteen_high_degree_bound
#print axioms large_pool_no_thirteen_no9
#print axioms thirteen_local_tariff
#print axioms high_thirteen_rounding
#print axioms small_pool_no_thirteen
#print axioms low_only_scalar
#print axioms small_pool_exception
#print axioms high_thirteen_no_high_small_pool
#print axioms broad_low_counts
#print axioms low_degree_gate
#print axioms low_eleven_page_tariff
#print axioms high_thirteen_low_bill
#print axioms high_thirteen_cross_gap
#print axioms high_thirteen_cross_counts
end
end TwentyThree
end Erdos600
