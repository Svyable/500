import Seventeen

namespace Erdos600
namespace TwentyThree
noncomputable section
open Classical
open Seventeen
variable {V : Type}

/-- Keep the actual page mass instead of first replacing it by its cap. -/
theorem retained_budget {G : V → V → Prop} {L : List V}
    (len : L.length=23) (sym : ∀ {x y}, G x y → G y x) (nd : L.Nodup)
    (old : ∀ x y, G x y → Book G 4 x y) (edges : arcs G L=266) :
    24*OddPage.degreeLoss G L 11+3*Lower.loss G L 4+
      2*Lower.fourSlack G L+552 ≤ Lower.mass G L (Lower.pg G L) := by
  have h := OddPage.odd_degree_four_budget (G := G) sym nd old
    (h := 11) (by omega) (by omega)
  rw [len,edges] at h
  omega

/-- The gap units and induced-four-row tariff coexist in the same budget. -/
theorem deficit_budget {G : V → V → Prop} {L : List V}
    (len : L.length=23) (sym : ∀ {x y}, G x y → G y x) (nd : L.Nodup)
    (all : ∀ x, x ∈ L) (old : ∀ x y, G x y → Book G 4 x y)
    (edges : arcs G L=266) :
    24*OddPage.degreeLoss G L 11+4*(1064-Lower.mass G L (Lower.pg G L))+
      2*Lower.fourSlack G L ≤ 512 := by
  have h := retained_budget (G := G) len sym nd old edges
  have m := Lower.loss_covers_missing (G := G) nd all old
  have cap := (Lower.retained_with_degree (G := G) (L := L) (b := 4) sym nd old).2
  rw [edges] at m cap
  omega

/-- Exact local degree bound and saturation at a triangle in the cap-four model. -/
theorem triangle_cap23 {G : V → V → Prop} {L : List V}
    (len : L.length=23) (nd : L.Nodup) (old : ∀ x y, G x y → Book G 4 x y)
    {x y z : V} (a : G x y) (b : G y z) (c : G z x) :
    deg G L x+deg G L y+deg G L z≤35 ∧
    (deg G L x+deg G L y+deg G L z=35 →
      Lower.pg G L x y=4 ∧ Lower.pg G L y z=4 ∧ Lower.pg G L z x=4 ∧
      Lower.fourRows G L x y z=0) := by
  have h := triangle_degree_eq G L x y z
  have pa := page_cap (G := G) nd old a
  have pb := page_cap (G := G) nd old b
  have pc := page_cap (G := G) nd old c
  rw [len] at h
  constructor
  · omega
  intro d
  omega

/-- The iterative edge tariff: a verified cap m on the current edge
reduces the eligible degree of every one of its actual pages. -/
theorem page_third_limit {G : V → V → Prop} {L : List V}
    (len : L.length=23) (nd : L.Nodup)
    (sym : ∀ {x y}, G x y → G y x) (old : ∀ x y, G x y → Book G 4 x y)
    {x y z : V} {m : Nat} (_e : G x y) (p : Page G x y z)
    (small : Lower.pg G L x y≤m) :
    deg G L x+deg G L y+deg G L z≤31+m := by
  have h := triangle_degree_eq G L x y z
  have pb := page_cap (G := G) nd old p.2
  have pc := page_cap (G := G) nd old (sym p.1)
  rw [len] at h
  omega

theorem page_class_bound {G : V → V → Prop} {L : List V}
    (p : V → Prop) (x y : V)
    (support : ∀ z ∈ L, Page G x y z → p z) :
    Lower.pg G L x y≤(part L p).length := by
  have s := page_partition G L p x y
  have z : Lower.pg G (part L (fun v => ¬p v)) x y=0 := by
    apply zero_pages_on
    intro v hv hp
    have h := part_mem.mp hv
    exact h.2 (support v h.1 hp)
  have b : Lower.pg G (part L p) x y≤(part L p).length :=
    degree_le_length (fun (_ : V) z => Page G x y z) (part L p) x
  rw [z,Nat.add_zero] at s
  omega

/-- Actual high-high edges are saturated in the last four degree-profile
models. The two alternatives cover at most one degree-nine exception,
or at most two degree-ten exceptions with no lower vertex. -/
theorem high_edge_saturated_small {G : V → V → Prop} {L : List V}
    (len : L.length=23) (nd : L.Nodup) (all : ∀ x, x ∈ L)
    (sym : ∀ {x y}, G x y → G y x) (old : ∀ x y, G x y → Book G 4 x y)
    (range : ∀ z ∈ L, 9≤deg G L z)
    (bad : (part L (fun z => deg G L z≤10)).length≤1 ∨
      ((part L (fun z => deg G L z≤10)).length≤2 ∧
        ∀ z ∈ L, 10≤deg G L z))
    {x y : V} (hx : 12≤deg G L x) (hy : 12≤deg G L y) (e : G x y) :
    Lower.pg G L x y=4 := by
  have cap := page_cap (G := G) nd old e
  apply Classical.byContradiction
  intro h
  have small : Lower.pg G L x y≤3 := by omega
  have cs := page_class_bound (G := G) (L := L) (fun z => deg G L z≤10) x y
    (by
      intro z _ hp
      have t := page_third_limit (G := G) len nd sym old e hp small
      omega)
  obtain ⟨⟨z,hz⟩,_,_,_⟩ := old x y e
  rcases bad with one|⟨two,range10⟩
  · have d := range z (all z)
    have q : Lower.pg G L x y≤1 := by omega
    have t := page_third_limit (G := G) len nd sym old e hz q
    omega
  · have d := range10 z (all z)
    have q : Lower.pg G L x y≤2 := by omega
    have t := page_third_limit (G := G) len nd sym old e hz q
    omega

/-- In the cap-four model every actual page of an edge between two
vertices of degree at least twelve is low. -/
theorem high_pages_low {G : V → V → Prop} {L : List V}
    (len : L.length=23) (nd : L.Nodup)
    (sym : ∀ {x y}, G x y → G y x) (old : ∀ x y, G x y → Book G 4 x y)
    {x y : V} (hx : 12≤deg G L x) (hy : 12≤deg G L y) (e : G x y) :
    Lower.pg G (part L (fun z => 12≤deg G L z)) x y=0 := by
  apply zero_pages_on
  intro z hz p
  have dz := (part_mem.mp hz).2
  have t := (triangle_cap23 (G := G) len nd old e p.2 (sym p.1)).1
  omega

/-- Every degree-twelve vertex in a saturated high core has at most six
high neighbors: count the same four-page incidences through low neighbors. -/
theorem high_degree_cap {G : V → V → Prop} {L : List V}
    (len : L.length=23) (nd : L.Nodup)
    (sym : ∀ {x y}, G x y → G y x) (old : ∀ x y, G x y → Book G 4 x y)
    (hsat : ∀ x y, 12≤deg G L x → 12≤deg G L y → G x y → Lower.pg G L x y=4)
    (v : V) (dv : deg G L v=12) :
    deg G (part L (fun x => 12≤deg G L x)) v≤6 := by
  let H := part L (fun x => 12≤deg G L x)
  let K := part L (fun x => ¬12≤deg G L x)
  have high : 12≤deg G L v := by omega
  have p4 (w : V) (hw : w ∈ H) (e : G v w) : Lower.pg G K v w=4 := by
    have a := hsat v w high (part_mem.mp hw).2 e
    have b := high_pages_low len nd sym old high (part_mem.mp hw).2 e
    have s := page_partition G L (fun x => 12≤deg G L x) v w
    change Lower.pg G H v w+Lower.pg G K v w=Lower.pg G L v w at s
    change Lower.pg G H v w=0 at b
    omega
  have a : sumOn H (fun w => if G v w then Lower.pg G K v w else 0) =
      4*deg G H v := by
    calc
      _ = sumOn H (fun w => if G v w then 4 else 0) := by
        apply sumOn_congr
        intro w hw
        by_cases e : G v w
        · rw [if_pos e,if_pos e,p4 w hw e]
        simp [e]
      _ = _ := indicator_sum G H v 4
  have b : sumOn K (fun u => if G v u then Lower.pg G H v u else 0) ≤
      4*deg G K v := by
    rw [←indicator_sum G K v 4]
    apply sumOn_mono
    intro u _
    by_cases e : G v u
    · rw [if_pos e,if_pos e]
      have cap := page_cap (G := G) nd old e
      have split := page_partition G L (fun x => 12≤deg G L x) v u
      change Lower.pg G H v u+Lower.pg G K v u=Lower.pg G L v u at split
      omega
    simp [e]
  have swap := local_cross_pages G H K v sym
  have split := deg_partition G L (fun x => 12≤deg G L x) v
  change deg G H v+deg G K v=deg G L v at split
  change deg G H v≤6
  omega

/-- The actual high-edge page intersection gives the required H-degree
sum, ten for a ten-vertex low side and eleven for a nine-vertex low side. -/
theorem high_pair_intersection {G : V → V → Prop} {L : List V}
    (len : L.length=23) (nd : L.Nodup)
    (sym : ∀ {x y}, G x y → G y x) (old : ∀ x y, G x y → Book G 4 x y)
    {x y : V} (dx : deg G L x=12) (dy : deg G L y=12) (e : G x y)
    (sat : Lower.pg G L x y=4) :
    24≤deg G (part L (fun z => 12≤deg G L z)) x+
        deg G (part L (fun z => 12≤deg G L z)) y+
        (part L (fun z => ¬12≤deg G L z)).length+4 := by
  let H := part L (fun z => 12≤deg G L z)
  let K := part L (fun z => ¬12≤deg G L z)
  have hx : 12≤deg G L x := by omega
  have hy : 12≤deg G L y := by omega
  have zero := high_pages_low (G := G) len nd sym old hx hy e
  have sp := page_partition G L (fun z => 12≤deg G L z) x y
  change Lower.pg G H x y+Lower.pg G K x y=Lower.pg G L x y at sp
  change Lower.pg G H x y=0 at zero
  have pair := degree_pair_eq G K x y
  have a := deg_partition G L (fun z => 12≤deg G L z) x
  have b := deg_partition G L (fun z => 12≤deg G L z) y
  change deg G H x+deg G K x=deg G L x at a
  change deg G H y+deg G K y=deg G L y at b
  change 24≤deg G H x+deg G H y+K.length+4
  omega

/-- Multiplication by a fixed scalar commutes with the list sum. -/
private theorem sumOn_scale (L : List V) (f : V → Nat) (a : Nat) :
    sumOn L (fun x => a*f x)=a*sumOn L f := by
  induction L with
  | nil => simp [sumOn]
  | cons x L ih =>
    simp [sumOn,Nat.mul_add] at ih ⊢
    omega

/-- High-core mass ledger before any degree profile is selected.
The exact same graph supplies the page deficit and the high degrees. -/
theorem high_sum_tariff {G : V → V → Prop} {L : List V}
    (len : L.length=23) (nd : L.Nodup) (all : ∀ x, x ∈ L)
    (sym : ∀ {x y}, G x y → G y x) (old : ∀ x y, G x y → Book G 4 x y)
    (edges : arcs G L=266) :
    2*sumOn (part L (fun x => 12≤deg G L x)) (deg G L)+
      OddPage.degreeLoss G L 11≤376 := by
  let H := part L (fun x => 12≤deg G L x)
  let K := part L (fun x => ¬12≤deg G L x)
  let g := fun x y => if G x y then 4-Lower.pg G L x y else 0
  let p := fun x y => if G x y then Lower.pg G L x y else 0
  let M := fun A => sumOn A (fun x => sumOn A (g x))
  let T := fun A => sumOn A (fun x => sumOn A (p x))
  have identity (A : List V) : M A+T A=4*arcs G A := by
    change sumOn A (fun x => sumOn A (g x))+sumOn A (fun x => sumOn A (p x))=4*arcs G A
    rw [←sumOn_add]
    calc
      _ = sumOn A (fun x => 4*deg G A x) := by
        apply sumOn_congr
        intro x _
        rw [←sumOn_add,←indicator_sum G A x 4]
        apply sumOn_congr
        intro y _
        by_cases e : G x y
        · have cap := page_cap (G := G) nd old e
          simp only [g,p,if_pos e]
          omega
        simp [g,p,e]
      _ = _ := by
        rw [sumOn_scale]
        rfl
  have hm : M H≤M L := by
    change sumOn H (fun x => sumOn H (g x))≤sumOn L (fun x => sumOn L (g x))
    calc
      _ ≤ sumOn H (fun x => sumOn L (g x)) := by
        apply sumOn_mono
        intro x _
        exact sumOn_part_le L (fun z => 12≤deg G L z) (g x)
      _ ≤ _ := sumOn_part_le L (fun z => 12≤deg G L z) _
  have tH : T H≤4*sumOn H (deg G K) := by
    change sumOn H (fun v => sumOn H (p v))≤4*sumOn H (deg G K)
    rw [←sumOn_scale]
    apply sumOn_mono
    intro v hv
    have eq : sumOn H (p v)=sumOn H (fun w => if G v w then Lower.pg G K v w else 0) := by
      apply sumOn_congr
      intro w hw
      by_cases e : G v w
      · have a := high_pages_low len nd sym old (part_mem.mp hv).2 (part_mem.mp hw).2 e
        have s := page_partition G L (fun z => 12≤deg G L z) v w
        change Lower.pg G H v w=0 at a
        change Lower.pg G H v w+Lower.pg G K v w=Lower.pg G L v w at s
        simp only [p,if_pos e]
        omega
      simp [p,e]
    rw [eq,local_cross_pages G H K v sym,←indicator_sum G K v 4]
    apply sumOn_mono
    intro u _
    by_cases e : G v u
    · have a := page_cap (G := G) nd old e
      have s := page_partition G L (fun z => 12≤deg G L z) v u
      change Lower.pg G H v u+Lower.pg G K v u=Lower.pg G L v u at s
      rw [if_pos e,if_pos e]
      omega
    simp [e]
  have bal := cut_balance G L (fun x => 12≤deg G L x) sym
  change sumOn H (deg G L)=arcs G H+sumOn H (deg G K) ∧
    sumOn K (deg G L)=arcs G K+sumOn H (deg G K) ∧
    2*sumOn H (deg G L)≤arcs G L+arcs G H at bal
  have il := identity L
  have ih := identity H
  have mass : T L=Lower.mass G L (Lower.pg G L) := rfl
  have bd := deficit_budget (G := G) len sym nd all old edges
  rw [edges] at il
  rw [←mass] at bd
  change 2*sumOn H (deg G L)+OddPage.degreeLoss G L 11≤376
  omega

/-- A high vertex of internal degree six exists in either of the two
terminal degree profiles. The odd thirteen-vertex alternative uses
the actual high-core arc parity, not an assumed graph configuration. -/
theorem high_six_exists {G : V → V → Prop} {L : List V}
    (len : L.length=23) (nd : L.Nodup) (irr : ∀ x, ¬G x x)
    (sym : ∀ {x y}, G x y → G y x) (old : ∀ x y, G x y → Book G 4 x y)
    (hdegree : ∀ x ∈ part L (fun z => 12≤deg G L z), deg G L x=12)
    (hsat : ∀ x y, 12≤deg G L x → 12≤deg G L y → G x y → Lower.pg G L x y=4)
    (sizes : ((part L (fun z => 12≤deg G L z)).length=13 ∧
      (part L (fun z => ¬12≤deg G L z)).length=10) ∨
      ((part L (fun z => 12≤deg G L z)).length=14 ∧
      (part L (fun z => ¬12≤deg G L z)).length=9)) :
    ∃ v ∈ part L (fun z => 12≤deg G L z),
      deg G (part L (fun z => 12≤deg G L z)) v=6 := by
  let H := part L (fun z => 12≤deg G L z)
  let K := part L (fun z => ¬12≤deg G L z)
  change (H.length=13 ∧ K.length=10) ∨ (H.length=14 ∧ K.length=9) at sizes
  change ∃ v ∈ H, deg G H v=6
  apply Classical.byContradiction
  intro no
  have max5 (x : V) (hx : x ∈ H) : deg G H x≤5 := by
    have a := high_degree_cap (G := G) len nd sym old hsat x (hdegree x hx)
    change deg G H x≤6 at a
    by_cases e : deg G H x=6
    · exact False.elim (no ⟨x,hx,e⟩)
    omega
  have neighbor (x : V) (hx : x ∈ H) : ∃ y ∈ H, G x y := by
    apply Classical.byContradiction
    intro e
    have z := deg_zero_on H x (fun y hy g => e ⟨y,hy,g⟩)
    have s := deg_partition G L (fun z => 12≤deg G L z) x
    have b := degree_le_length G K x
    have d := hdegree x hx
    change deg G H x+deg G K x=deg G L x at s
    rcases sizes with t|t <;> omega
  have sumPair (x y : V) (hx : x ∈ H) (hy : y ∈ H) (e : G x y) :
      24≤deg G H x+deg G H y+K.length+4 := by
    have p := hsat x y (part_mem.mp hx).2 (part_mem.mp hy).2 e
    exact high_pair_intersection (G := G) len nd sym old (hdegree x hx) (hdegree y hy) e p
  rcases sizes with t|t
  · have exact5 (x : V) (hx : x ∈ H) : deg G H x=5 := by
      obtain ⟨y,hy,e⟩ := neighbor x hx
      have a := max5 x hx
      have b := max5 y hy
      have p := sumPair x y hx hy e
      omega
    have arcs65 : arcs G H=65 := by
      change sumOn H (deg G H)=65
      have a := sumOn_congr H (deg G H) (fun _ => 5) exact5
      rw [a,sumOn_const,t.1]
    have parity := Lower.arcs_even G H irr sym
    omega
  · obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil H (by intro h; rw [h] at t; simp at t)
    obtain ⟨y,hy,e⟩ := neighbor x hx
    have a := max5 x hx
    have b := max5 y hy
    have p := sumPair x y hx hy e
    omega

private theorem summand_eq (A : List V) (f g : V → Nat)
    (le : ∀ x ∈ A, f x≤g x) (eq : sumOn A f=sumOn A g) {y : V} (hy : y ∈ A) :
    f y=g y := by
  induction A with
  | nil => simp at hy
  | cons x A ih =>
    have h := le x (by simp)
    have tail (z : V) (hz : z ∈ A) := le z (by simp [hz])
    have l := sumOn_mono A f g tail
    change f x+sumOn A f=g x+sumOn A g at eq
    rcases List.mem_cons.mp hy with e|e
    · subst y
      omega
    have q : sumOn A f=sumOn A g := by omega
    exact ih tail q e

/-- At a high-six center the cross incidence count saturates every one
of its low-neighbor edges, and leaves no low pages on those edges. -/
theorem high_six_low_pages {G : V → V → Prop} {L : List V}
    (len : L.length=23) (nd : L.Nodup)
    (sym : ∀ {x y}, G x y → G y x) (old : ∀ x y, G x y → Book G 4 x y)
    (hsat : ∀ x y, 12≤deg G L x → 12≤deg G L y → G x y → Lower.pg G L x y=4)
    (v : V) (dv : deg G L v=12) (six : deg G (part L (fun x => 12≤deg G L x)) v=6)
    (u : V) (hu : u ∈ part L (fun x => ¬12≤deg G L x)) (e : G v u) :
    Lower.pg G (part L (fun x => 12≤deg G L x)) v u=4 ∧
      Lower.pg G (part L (fun x => ¬12≤deg G L x)) v u=0 := by
  let H := part L (fun x => 12≤deg G L x)
  let K := part L (fun x => ¬12≤deg G L x)
  change deg G H v=6 at six
  change u ∈ K at hu
  change Lower.pg G H v u=4 ∧ Lower.pg G K v u=0
  have high : 12≤deg G L v := by omega
  have p4 (w : V) (hw : w ∈ H) (e : G v w) : Lower.pg G K v w=4 := by
    have a := hsat v w high (part_mem.mp hw).2 e
    have b := high_pages_low (G := G) len nd sym old high (part_mem.mp hw).2 e
    have s := page_partition G L (fun x => 12≤deg G L x) v w
    change Lower.pg G H v w+Lower.pg G K v w=Lower.pg G L v w at s
    change Lower.pg G H v w=0 at b
    omega
  have a : sumOn H (fun w => if G v w then Lower.pg G K v w else 0)=24 := by
    calc
      _ = sumOn H (fun w => if G v w then 4 else 0) := by
        apply sumOn_congr
        intro w hw
        by_cases e : G v w
        · rw [if_pos e,if_pos e,p4 w hw e]
        simp [e]
      _ = _ := by rw [indicator_sum,six]
  have split := deg_partition G L (fun x => 12≤deg G L x) v
  change deg G H v+deg G K v=deg G L v at split
  have k6 : deg G K v=6 := by omega
  have b : sumOn K (fun w => if G v w then 4 else 0)=24 := by
    rw [indicator_sum,k6]
  have swap := local_cross_pages G H K v sym
  have eq : sumOn K (fun w => if G v w then Lower.pg G H v w else 0)=
      sumOn K (fun w => if G v w then 4 else 0) := by omega
  have le (w : V) (_ : w ∈ K) :
      (if G v w then Lower.pg G H v w else 0)≤(if G v w then 4 else 0) := by
    by_cases e : G v w
    · have cap := page_cap (G := G) nd old e
      have s := page_partition G L (fun x => 12≤deg G L x) v w
      change Lower.pg G H v w+Lower.pg G K v w=Lower.pg G L v w at s
      rw [if_pos e,if_pos e]
      omega
    simp [e]
  have t := summand_eq K (fun w => if G v w then Lower.pg G H v w else 0)
    (fun w => if G v w then 4 else 0) le eq hu
  change (if G v u then Lower.pg G H v u else 0) = (if G v u then 4 else 0) at t
  rw [if_pos e,if_pos e] at t
  have cap := page_cap (G := G) nd old e
  have s := page_partition G L (fun x => 12≤deg G L x) v u
  change Lower.pg G H v u+Lower.pg G K v u=Lower.pg G L v u at s
  omega

/-- List counts in the final degree range, with the high class and defect
computed from the same actual degree function. -/
theorem final_range_counts (L : List V) (f : V → Nat)
    (range : ∀ x ∈ L, 9≤f x ∧ f x≤12) :
    let ds := L.map f
    L.length=num ds 9+num ds 10+num ds 11+num ds 12 ∧
    sumOn L f=9*num ds 9+10*num ds 10+11*num ds 11+12*num ds 12 ∧
    sumOn L (fun x => OddPage.degreeDefect (f x) 11)=6*num ds 9+2*num ds 10 ∧
    (part L (fun x => 12≤f x)).length=num ds 12 ∧
    sumOn (part L (fun x => 12≤f x)) f=12*num ds 12 ∧
    (part L (fun x => f x≤10)).length=num ds 9+num ds 10 := by
  induction L with
  | nil => simp [part,num,sumOn]
  | cons x L ih =>
    have r := range x (by simp)
    have i := ih (fun y hy => range y (by simp [hy]))
    have cases : f x=9 ∨ f x=10 ∨ f x=11 ∨ f x=12 := by omega
    rcases cases with q|q|q|q <;>
      simp [part,num,sumOn,List.filter_cons,List.countP_cons,OddPage.degreeDefect,q] at i ⊢ <;> omega

/-- Once all degrees lie from nine through twelve, actual graph counts
restrict the lower outliers to at most two tens or a single nine. -/
theorem lower_profile_gate {G : V → V → Prop} {L : List V}
    (len : L.length=23) (nd : L.Nodup) (all : ∀ x, x ∈ L)
    (sym : ∀ {x y}, G x y → G y x) (old : ∀ x y, G x y → Book G 4 x y)
    (edges : arcs G L=266)
    (range : ∀ x ∈ L, 9≤deg G L x ∧ deg G L x≤12) :
    let ds := L.map (deg G L)
    (num ds 9=0 ∧ num ds 10≤2) ∨ (num ds 9=1 ∧ num ds 10=0) := by
  let d := deg G L
  let ds := L.map d
  have c := final_range_counts L d range
  change L.length=num ds 9+num ds 10+num ds 11+num ds 12 ∧
    sumOn L d=9*num ds 9+10*num ds 10+11*num ds 11+12*num ds 12 ∧
    sumOn L (fun x => OddPage.degreeDefect (d x) 11)=6*num ds 9+2*num ds 10 ∧
    (part L (fun x => 12≤d x)).length=num ds 12 ∧
    sumOn (part L (fun x => 12≤d x)) d=12*num ds 12 ∧
    (part L (fun x => d x≤10)).length=num ds 9+num ds 10 at c
  have h := high_sum_tariff (G := G) len nd all sym old edges
  change 2*sumOn (part L (fun x => 12≤d x)) d+
      sumOn L (fun x => OddPage.degreeDefect (d x) 11)≤376 at h
  have a : sumOn L d=266 := edges
  rw [c.2.2.1,c.2.2.2.2.1] at h
  change (num ds 9=0 ∧ num ds 10≤2) ∨ (num ds 9=1 ∧ num ds 10=0)
  omega

/-- Actual high arcs rule out the other two low-degree profiles, so the
local incidence terminal proof needs only the degree-perfect graph and
the one-degree-ten graph, conditional on the range nine through twelve. -/
theorem terminal_profiles_of_range {G : V → V → Prop} {L : List V}
    (len : L.length=23) (nd : L.Nodup) (all : ∀ x, x ∈ L)
    (sym : ∀ {x y}, G x y → G y x) (old : ∀ x y, G x y → Book G 4 x y)
    (edges : arcs G L=266)
    (range : ∀ x ∈ L, 9≤deg G L x ∧ deg G L x≤12) :
    let ds := L.map (deg G L)
    num ds 9=0 ∧ num ds 10≤1 ∧
      ((part L (fun x => 12≤deg G L x)).length=13 ∧
        (part L (fun x => ¬12≤deg G L x)).length=10 ∨
       (part L (fun x => 12≤deg G L x)).length=14 ∧
        (part L (fun x => ¬12≤deg G L x)).length=9) ∧
      (∀ x y, 12≤deg G L x → 12≤deg G L y → G x y → Lower.pg G L x y=4) := by
  let d := deg G L
  let ds := L.map d
  let H := part L (fun x => 12≤d x)
  let K := part L (fun x => ¬12≤d x)
  have cc := final_range_counts L d range
  change L.length=num ds 9+num ds 10+num ds 11+num ds 12 ∧
    sumOn L d=9*num ds 9+10*num ds 10+11*num ds 11+12*num ds 12 ∧
    sumOn L (fun x => OddPage.degreeDefect (d x) 11)=6*num ds 9+2*num ds 10 ∧
    H.length=num ds 12 ∧ sumOn H d=12*num ds 12 ∧
    (part L (fun x => d x≤10)).length=num ds 9+num ds 10 at cc
  have gate := lower_profile_gate (G := G) len nd all sym old edges range
  change (num ds 9=0 ∧ num ds 10≤2) ∨ (num ds 9=1 ∧ num ds 10=0) at gate
  have sat : ∀ x y, 12≤d x → 12≤d y → G x y → Lower.pg G L x y=4 := by
    intro x y hx hy e
    apply high_edge_saturated_small (G := G) len nd all sym old (fun z hz => (range z hz).1) _ hx hy e
    rw [cc.2.2.2.2.2]
    rcases gate with a|a
    · right
      refine ⟨by omega,?_⟩
      intro z hz
      have r := range z hz
      change 9≤d z ∧ d z≤12 at r
      by_cases q : 10≤d z
      · exact q
      have dz : d z=9 := by omega
      have m : z ∈ part L (fun x => d x=9) := part_mem.mpr ⟨hz,dz⟩
      have n := member_length_pos m
      have k := degree_part_count L d 9
      change (part L (fun x => d x=9)).length=num ds 9 at k
      omega
    left
    omega
  have hh (x : V) (hx : x ∈ H) : d x=12 := by
    have a := (part_mem.mp hx).2
    have b := (range x (part_mem.mp hx).1).2
    change d x≤12 at b
    omega
  have hcap : arcs G H≤6*H.length := by
    change sumOn H (deg G H)≤6*H.length
    rw [Nat.mul_comm 6 H.length,←sumOn_const]
    apply sumOn_mono
    intro x hx
    exact high_degree_cap (G := G) len nd sym old sat x (hh x hx)
  have cut := cut_balance G L (fun x => 12≤d x) sym
  have bal := cut.2.2
  change 2*sumOn H d≤arcs G L+arcs G H at bal
  have a : sumOn L d=266 := edges
  have plen := part_lengths L (fun x => 12≤d x)
  change H.length+K.length=L.length at plen
  change num ds 9=0 ∧ num ds 10≤1 ∧
    (H.length=13 ∧ K.length=10 ∨ H.length=14 ∧ K.length=9) ∧ _
  refine ⟨by omega,by omega,by omega,sat⟩

/-- Restricting the page count to the actual neighbors of its first
endpoint is a degree count in that restricted list. -/
theorem page_neighbor_degree (G : V → V → Prop) (A : List V) (v w : V) :
    Lower.pg G A v w=deg G (part A (G v)) w := by
  apply page_support_eq_degree (G := G) (L := A) (p := G v) v w
  · intro _ _ h
    exact h.1
  · intro z hz
    exact (part_mem.mp hz).2

/-- The high-six center has exactly six high and six low neighbors.
Both sides are independent and the crossing graph is 4-regular. -/
theorem high_six_neighborhood {G : V → V → Prop} {L : List V}
    (len : L.length=23) (nd : L.Nodup)
    (sym : ∀ {x y}, G x y → G y x) (old : ∀ x y, G x y → Book G 4 x y)
    (hsat : ∀ x y, 12≤deg G L x → 12≤deg G L y → G x y → Lower.pg G L x y=4)
    (v : V) (dv : deg G L v=12) (six : deg G (part L (fun x => 12≤deg G L x)) v=6) :
    let X := part (part L (fun x => 12≤deg G L x)) (G v)
    let S := part (part L (fun x => ¬12≤deg G L x)) (G v)
    X.length=6 ∧ S.length=6 ∧
      (∀ x ∈ X, deg G X x=0 ∧ deg G S x=4) ∧
      (∀ s ∈ S, deg G X s=4 ∧ deg G S s=0) := by
  let H := part L (fun x => 12≤deg G L x)
  let K := part L (fun x => ¬12≤deg G L x)
  let X := part H (G v)
  let S := part K (G v)
  have sp := deg_partition G L (fun x => 12≤deg G L x) v
  change deg G H v+deg G K v=deg G L v at sp
  change deg G H v=6 at six
  have k6 : deg G K v=6 := by omega
  have hx : X.length=6 := by
    change (part H (G v)).length=6
    rw [filter_degree_length,six]
  have hs : S.length=6 := by
    change (part K (G v)).length=6
    rw [filter_degree_length,k6]
  change X.length=6 ∧ S.length=6 ∧
    (∀ x ∈ X, deg G X x=0 ∧ deg G S x=4) ∧
    (∀ s ∈ S, deg G X s=4 ∧ deg G S s=0)
  refine ⟨hx,hs,?_,?_⟩
  · intro x h
    have m := part_mem.mp h
    have high : 12≤deg G L v := by omega
    have zero := high_pages_low (G := G) len nd sym old high (part_mem.mp m.1).2 m.2
    have sat := hsat v x high (part_mem.mp m.1).2 m.2
    have sp := page_partition G L (fun z => 12≤deg G L z) v x
    change Lower.pg G H v x=0 at zero
    change Lower.pg G H v x+Lower.pg G K v x=Lower.pg G L v x at sp
    rw [page_neighbor_degree G H v x] at zero sp
    rw [page_neighbor_degree G K v x] at sp
    change deg G X x=0 at zero
    change deg G X x+deg G S x=Lower.pg G L v x at sp
    omega
  · intro x h
    have m := part_mem.mp h
    have p := high_six_low_pages (G := G) len nd sym old hsat v dv six x m.1 m.2
    change Lower.pg G H v x=4 ∧ Lower.pg G K v x=0 at p
    rw [page_neighbor_degree G H v x,page_neighbor_degree G K v x] at p
    exact p

/-- In a triangle of degree sum at least thirty-four, the number of
uniform fourth rows is at most one. This is the exceptional low-ten
column restriction, not the stronger ordinary-column restriction. -/
theorem uniform_fourth_one {G : V → V → Prop} {L : List V}
    (len : L.length=23) (nd : L.Nodup) (old : ∀ x y, G x y → Book G 4 x y)
    {x y z : V} (a : G x y) (b : G y z) (c : G z x)
    (big : 34≤deg G L x+deg G L y+deg G L z) :
    Lower.fourRows G L x y z≤1 := by
  have h := triangle_degree_eq G L x y z
  have pa := page_cap (G := G) nd old a
  have pb := page_cap (G := G) nd old b
  have pc := page_cap (G := G) nd old c
  rw [len] at h
  omega

/-- Outside degree is exactly the initial degree minus its actual
neighbors in the center's neighborhood. The center itself contributes
nothing for a nonneighbor, and is explicitly removed. -/
theorem outside_degree_eq {G : V → V → Prop} (L : List V)
    (sym : ∀ {x y}, G x y → G y x) (v w : V) (non : ¬G v w) :
    deg G (part L (G v)) w+
      deg G (part L (fun z => ¬G v z ∧ z≠v)) w=deg G L w := by
  have nw : ¬G w v := fun e => non (sym e)
  induction L with
  | nil => rfl
  | cons x L ih =>
    by_cases a : G v x
    · by_cases b : G w x <;> simp [part,deg,List.filter_cons,List.countP_cons,a,b] at ih ⊢ <;> omega
    by_cases q : x=v
    · subst x
      simp [part,deg,List.filter_cons,List.countP_cons,a,nw] at ih ⊢ <;> omega
    by_cases b : G w x <;> simp [part,deg,List.filter_cons,List.countP_cons,a,q,b] at ih ⊢ <;> omega

/-- The exact outside-row degree formula in terms of the number of
missed vertices in a twelve-element neighborhood. -/
theorem outside_miss_degree {G : V → V → Prop} (L : List V)
    (sym : ∀ {x y}, G x y → G y x) (v w : V) (non : ¬G v w)
    (size : (part L (G v)).length=12) :
    deg G (part L (fun z => ¬G v z ∧ z≠v)) w+12=
      deg G L w+(part (part L (G v)) (fun z => ¬G w z)).length := by
  have a := outside_degree_eq (G := G) L sym v w non
  have b := part_lengths (part L (G v)) (G w)
  rw [filter_degree_length,size] at b
  omega

/-- Every actual edge must have at least eight missed positions in the
union of its two miss rows on a twelve-element neighborhood. -/
theorem outside_pair_union {G : V → V → Prop} {L : List V}
    (nd : L.Nodup) (old : ∀ x y, G x y → Book G 4 x y)
    (v x y : V) (size : (part L (G v)).length=12) (e : G x y) :
    8≤(part (part L (G v)) (fun z => ¬Page G x y z)).length := by
  let N := part L (G v)
  have s := part_lengths N (Page G x y)
  change N.length=12 at size
  have eq : (part N (Page G x y)).length=Lower.pg G N x y := part_length N (Page G x y)
  rw [eq,size] at s
  have cap := page_cap (G := G) nd old e
  have mono := page_mono_part G L (G v) x y
  change Lower.pg G N x y≤Lower.pg G L x y at mono
  change 8≤(part N (fun z => ¬Page G x y z)).length
  omega

/-- An outside common neighbor would add a fifth page if the edge has
already four pages within the actual neighborhood. This is the local
admissible-edge cap used by the finite incidence certificate. -/
theorem saturated_inside_forbids_outside_page {G : V → V → Prop} {L : List V}
    (nd : L.Nodup) (all : ∀ x, x ∈ L) (old : ∀ x y, G x y → Book G 4 x y)
    (v x z y : V) (e : G x z) (outside : ¬G v y)
    (sat : Lower.pg G (part L (G v)) x z=4) (p : Page G x z y) : False := by
  let K := part L (fun w => ¬G v w)
  have mem : y ∈ K := part_mem.mpr ⟨all y,outside⟩
  have pos : 0<Lower.pg G K x z := by
    apply Nat.pos_of_ne_zero
    intro zero
    have no := List.countP_eq_zero.mp
      (show K.countP (fun t => decide (Page G x z t))=0 from zero)
    simpa [p] using no y mem
  have s := page_partition G L (G v) x z
  change Lower.pg G (part L (G v)) x z+Lower.pg G K x z=Lower.pg G L x z at s
  have cap := page_cap (G := G) nd old e
  omega

/-- One degree-defect term is bounded by the graph's total degree loss. -/
theorem member_degree_loss {G : V → V → Prop} {L : List V} {x : V} (hx : x∈L) :
    OddPage.degreeDefect (deg G L x) 11≤OddPage.degreeLoss G L 11 := by
  change OddPage.degreeDefect (deg G L x) 11≤sumOn L (fun z => OddPage.degreeDefect (deg G L z) 11)
  exact sumOn_one_le L (fun z => OddPage.degreeDefect (deg G L z) 11) hx

/-- Unconditional initial degree interval from the actual n=23 defect budget. -/
theorem initial_degree_range {G : V → V → Prop} {L : List V}
    (len : L.length=23) (nd : L.Nodup)
    (sym : ∀ {x y}, G x y → G y x) (old : ∀ x y, G x y → Book G 4 x y)
    (edges : arcs G L=266) (x : V) (hx : x∈L) :
    7≤deg G L x ∧ deg G L x≤16 := by
  have bd := OddPage.twentythree_four_variance (G := G) len sym nd old edges
  have m := member_degree_loss (G := G) hx
  have d : OddPage.degreeDefect (deg G L x) 11≤21 := by omega
  let k := deg G L x
  change OddPage.degreeDefect k 11≤21 at d
  change 7≤k ∧ k≤16
  by_cases lo : k≤6
  · have a : 5≤11-k := by omega
    have b : 6≤12-k := by omega
    have mul := Nat.mul_le_mul a b
    change (k-11)*(k-12)+(11-k)*(12-k)≤21 at d
    change 30≤(11-k)*(12-k) at mul
    omega
  by_cases hi : 17≤k
  · have a : 6≤k-11 := by omega
    have b : 5≤k-12 := by omega
    have mul := Nat.mul_le_mul a b
    change (k-11)*(k-12)+(11-k)*(12-k)≤21 at d
    change 30≤(k-11)*(k-12) at mul
    omega
  omega

private theorem degree_defect_even_range (d : Nat) (range : 7≤d ∧ d≤16) :
    ∃ k : Nat, OddPage.degreeDefect d 11=2*k := by
  have c : d=7 ∨ d=8 ∨ d=9 ∨ d=10 ∨ d=11 ∨ d=12 ∨ d=13 ∨ d=14 ∨ d=15 ∨ d=16 := by omega
  rcases c with e|e|e|e|e|e|e|e|e|e <;> subst d
  · exact ⟨10,rfl⟩
  · exact ⟨6,rfl⟩
  · exact ⟨3,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨0,rfl⟩
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨3,rfl⟩
  · exact ⟨6,rfl⟩
  · exact ⟨10,rfl⟩

private theorem sum_defect_even (L : List V) (f : V → Nat)
    (range : ∀ x∈L,7≤f x ∧ f x≤16) :
    ∃ k : Nat, sumOn L (fun x => OddPage.degreeDefect (f x) 11)=2*k := by
  induction L with
  | nil => exact ⟨0,rfl⟩
  | cons x L ih =>
    obtain ⟨k,h⟩ := degree_defect_even_range (f x) (range x (by simp))
    obtain ⟨j,q⟩ := ih (fun y hy => range y (by simp [hy]))
    refine ⟨k+j,?_⟩
    change OddPage.degreeDefect (f x) 11+sumOn L (fun y => OddPage.degreeDefect (f y) 11)=2*(k+j)
    omega

/-- The actual graph's defect is even and at most twenty. -/
theorem actual_defect_cap {G : V → V → Prop} {L : List V}
    (len : L.length=23) (nd : L.Nodup)
    (sym : ∀ {x y}, G x y → G y x) (old : ∀ x y, G x y → Book G 4 x y)
    (edges : arcs G L=266) :
    OddPage.degreeLoss G L 11≤20 := by
  have bd := OddPage.twentythree_four_variance (G := G) len sym nd old edges
  obtain ⟨k,h⟩ := sum_defect_even L (deg G L) (fun x hx =>
    initial_degree_range (G := G) len nd sym old edges x hx)
  change OddPage.degreeLoss G L 11=2*k at h
  omega

/-- A local directed page tariff for two actual neighbor classes. A class
whose every edge at v needs at least k pages in a second class can consume
at most four such incidences per neighbor in the second class. -/
theorem neighbor_class_tariff {G : V → V → Prop} {L : List V}
    (nd : L.Nodup) (sym : ∀ {x y}, G x y → G y x)
    (old : ∀ x y, G x y → Book G 4 x y)
    (v : V) (p q : V → Prop) (k : Nat)
    (ap : ∀ x ∈ part L p, G v x) (bq : ∀ x ∈ part L q, G v x)
    (lower : ∀ x ∈ part L p, k≤Lower.pg G (part L q) v x) :
    (part L p).length*k≤(part L q).length*4 := by
  let A := part L p
  let B := part L q
  have a : sumOn A (fun _ => k)≤sumOn A (fun w => if G v w then Lower.pg G B v w else 0) := by
    apply sumOn_mono
    intro x hx
    rw [if_pos (ap x hx)]
    exact lower x hx
  have b : sumOn B (fun u => if G v u then Lower.pg G A v u else 0)≤sumOn B (fun _ => 4) := by
    apply sumOn_mono
    intro u hu
    have cap := page_cap (G := G) nd old (bq u hu)
    have m := page_mono_part G L p v u
    change Lower.pg G A v u≤Lower.pg G L v u at m
    rw [if_pos (bq u hu)]
    omega
  have swap := local_cross_pages G A B v sym
  rw [sumOn_const] at a b
  change A.length*k≤B.length*4
  omega

/-- Charge every member of an actual degree class to the graph defect,
together with the distinguished vertex's defect when it lies outside that class. -/
theorem separate_defect_count {G : V → V → Prop} {L : List V}
    (v : V) (hv : v∈L) (q : V → Prop) (outside : ¬q v) (k : Nat)
    (price : ∀ x∈L, q x → k≤OddPage.degreeDefect (deg G L x) 11) :
    (part L q).length*k+OddPage.degreeDefect (deg G L v) 11≤OddPage.degreeLoss G L 11 := by
  let F := fun x => OddPage.degreeDefect (deg G L x) 11
  have a := sumOn_disjoint L q (fun x => x=v) F (by
    intro x _ h
    exact outside (h.2 ▸ h.1))
  have b := sumOn_one_le (part L (fun x => x=v)) F (part_mem.mpr ⟨hv,rfl⟩)
  have c : sumOn (part L q) (fun _ => k)≤sumOn (part L q) F := by
    apply sumOn_mono
    intro x hx
    exact price x (part_mem.mp hx).1 (part_mem.mp hx).2
  rw [sumOn_const] at c
  change (part L q).length*k+F v≤sumOn L F
  omega

private theorem count_part_subset {L : List V} (nd : L.Nodup) (p q : V → Prop)
    (sub : ∀ x∈L, p x → q x) : (part L p).length≤(part L q).length := by
  apply subset_length (part_nodup nd p)
  intro x hx
  have a := part_mem.mp hx
  exact part_mem.mpr ⟨a.1,sub x a.1 a.2⟩

private theorem split_neighbor_count (G : V → V → Prop) (L : List V)
    (v : V) (p : V → Prop) :
    (part L (fun x => G v x ∧ p x)).length+
      (part L (fun x => G v x ∧ ¬p x)).length=deg G L v := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    by_cases e : G v x <;> by_cases h : p x <;>
      simp [part,deg,List.filter_cons,List.countP_cons,e,h] at ih ⊢ <;> omega

private theorem page_positive_on {G : V → V → Prop} {A : List V}
    {v x z : V} (hz : z∈A) (p : Page G v x z) :
    0<Lower.pg G A v x := by
  apply Nat.pos_of_ne_zero
  intro zero
  have h := List.countP_eq_zero.mp (show A.countP (fun t => decide (Page G v x t))=0 from zero)
  simpa [p] using h z hz

/-- A vertex of degree at least fifteen cannot exist. This is an actual
graph-theoretic use of the neighbor-class tariff and the defect budget,
not a degree tuple checked in isolation. -/
theorem maximum_degree_le_fourteen {G : V → V → Prop} {L : List V}
    (len : L.length=23) (nd : L.Nodup) (all : ∀ x, x∈L)
    (sym : ∀ {x y}, G x y → G y x) (old : ∀ x y, G x y → Book G 4 x y)
    (edges : arcs G L=266) (v : V) : deg G L v≤14 := by
  by_cases good : deg G L v≤14
  · exact good
  let d := deg G L
  change ¬d v≤14 at good
  have dv : 15≤d v := by omega
  have hi := (initial_degree_range (G := G) len nd sym old edges v (all v)).2
  change d v≤16 at hi
  have vc : 12≤OddPage.degreeDefect (d v) 11 := by
    rcases (show d v=15 ∨ d v=16 by omega) with h|h <;> rw [h] <;> decide
  have cap := actual_defect_cap (G := G) len nd sym old edges
  have c10 := separate_defect_count (G := G) v (all v) (fun z=>d z≤10)
    (by omega) 2 (by
      intro z _ hz
      have a : 1≤11-d z := by omega
      have b : 2≤12-d z := by omega
      have mul := Nat.mul_le_mul a b
      change 2≤(11-d z)*(12-d z) at mul
      change 2≤(d z-11)*(d z-12)+(11-d z)*(12-d z)
      omega)
  have c9 := separate_defect_count (G := G) v (all v) (fun z=>d z≤9)
    (by omega) 6 (by
      intro z _ hz
      have a : 2≤11-d z := by omega
      have b : 3≤12-d z := by omega
      have mul := Nat.mul_le_mul a b
      change 6≤(11-d z)*(12-d z) at mul
      change 6≤(d z-11)*(d z-12)+(11-d z)*(12-d z)
      omega)
  change (part L (fun z=>d z≤10)).length*2+OddPage.degreeDefect (d v) 11≤OddPage.degreeLoss G L 11 at c10
  change (part L (fun z=>d z≤9)).length*6+OddPage.degreeDefect (d v) 11≤OddPage.degreeLoss G L 11 at c9
  let p := fun x => G v x ∧ 11≤d x
  let q := fun z => G v z ∧ d z≤9
  have shp := neighbor_class_tariff (G := G) nd sym old v p q 1
    (fun x hx=>(part_mem.mp hx).2.1) (fun z hz=>(part_mem.mp hz).2.1) (by
      intro x hx
      have h := (part_mem.mp hx).2
      change G v x ∧ 11≤d x at h
      obtain ⟨⟨z,pz⟩,_,_,_⟩ := old v x h.1
      have t := (triangle_cap23 (G := G) len nd old h.1 pz.2 (sym pz.1)).1
      change d v+d x+d z≤35 at t
      have hz : z∈part L q := part_mem.mpr ⟨all z,pz.1,by omega⟩
      exact page_positive_on hz pz)
  have b := count_part_subset nd q (fun z=>d z≤9) (fun z _ h=>h.2)
  have a := count_part_subset nd (fun x=>G v x ∧ ¬11≤d x) (fun x=>d x≤10)
    (by intro z _ h; have h' := h.2; omega)
  have split := split_neighbor_count G L v (fun x=>11≤d x)
  change (part L p).length+(part L (fun x=>G v x ∧ ¬11≤d x)).length=d v at split
  change d v≤14
  omega

private theorem countWeight (L : List V) (p : V → Prop) (k : Nat) :
    sumOn L (fun x => if p x then k else 0)=k*(part L p).length := by
  let F := fun (_ : V) z => p z
  cases L with
  | nil => simp [sumOn,part]
  | cons x L =>
    have a := indicator_sum F (x::L) x k
    have b := filter_degree_length F (x::L) x
    change sumOn (x::L) (fun z => if p z then k else 0)=k*deg F (x::L) x at a
    change (part (x::L) p).length=deg F (x::L) x at b
    rwa [←b] at a

/-- Cumulative actual low-degree prices, together with one high
distinguished vertex. -/
theorem cumulative_low_budget {G : V → V → Prop} {L : List V}
    (nd : L.Nodup) (v : V) (hv : v∈L) (high : 11≤deg G L v) :
    2*(part L (fun z=>deg G L z≤10)).length+
    4*(part L (fun z=>deg G L z≤9)).length+
    6*(part L (fun z=>deg G L z≤8)).length+
    OddPage.degreeDefect (deg G L v) 11≤OddPage.degreeLoss G L 11 := by
  let d := deg G L
  let a := fun z => if d z≤10 then 2 else 0
  let b := fun z => if d z≤9 then 4 else 0
  let c := fun z => if d z≤8 then 6 else 0
  let e := fun z => if z=v then OddPage.degreeDefect (d v) 11 else 0
  have bound : sumOn L (fun z => a z+b z+c z+e z)≤OddPage.degreeLoss G L 11 := by
    change sumOn L (fun z => a z+b z+c z+e z)≤sumOn L (fun z => OddPage.degreeDefect (d z) 11)
    apply sumOn_mono
    intro z _
    by_cases same : z=v
    · subst z
      change a v+b v+c v+e v≤OddPage.degreeDefect (d v) 11
      have hd : 11≤d v := high
      have h10 : ¬d v≤10 := by omega
      have h9 : ¬d v≤9 := by omega
      have h8 : ¬d v≤8 := by omega
      simp [a,b,c,e,h10,h9,h8]
    by_cases h8 : d z≤8
    · have h9 : d z≤9 := by omega
      have h10 : d z≤10 := by omega
      have x : 3≤11-d z := by omega
      have y : 4≤12-d z := by omega
      have m := Nat.mul_le_mul x y
      change 12≤(11-d z)*(12-d z) at m
      simp only [a,b,c,e,if_pos h8,if_pos h9,if_pos h10,if_neg same]
      change 2+4+6+0≤(d z-11)*(d z-12)+(11-d z)*(12-d z)
      omega
    by_cases h9 : d z≤9
    · have h10 : d z≤10 := by omega
      have x : 2≤11-d z := by omega
      have y : 3≤12-d z := by omega
      have m := Nat.mul_le_mul x y
      change 6≤(11-d z)*(12-d z) at m
      simp only [a,b,c,e,if_neg h8,if_pos h9,if_pos h10,if_neg same]
      change 2+4+0+0≤(d z-11)*(d z-12)+(11-d z)*(12-d z)
      omega
    by_cases h10 : d z≤10
    · have x : 1≤11-d z := by omega
      have y : 2≤12-d z := by omega
      have m := Nat.mul_le_mul x y
      change 2≤(11-d z)*(12-d z) at m
      simp only [a,b,c,e,if_neg h8,if_neg h9,if_pos h10,if_neg same]
      change 2+0+0+0≤(d z-11)*(d z-12)+(11-d z)*(12-d z)
      omega
    simp [a,b,c,e,h8,h9,h10,same]
  rw [sumOn_add,sumOn_add,sumOn_add] at bound
  have aeq : sumOn L a=2*(part L (fun z=>d z≤10)).length := by
    rw [←countWeight L (fun z=>d z≤10) 2]
    apply sumOn_congr
    intro z _
    by_cases h : d z≤10 <;> simp [a,h]
  have beq : sumOn L b=4*(part L (fun z=>d z≤9)).length := by
    rw [←countWeight L (fun z=>d z≤9) 4]
    apply sumOn_congr
    intro z _
    by_cases h : d z≤9 <;> simp [b,h]
  have ceq : sumOn L c=6*(part L (fun z=>d z≤8)).length := by
    rw [←countWeight L (fun z=>d z≤8) 6]
    apply sumOn_congr
    intro z _
    by_cases h : d z≤8 <;> simp [c,h]
  have eeq : sumOn L e=OddPage.degreeDefect (d v) 11 := by
    change sumOn L (fun z=>if z=v then OddPage.degreeDefect (d v) 11 else 0)=_
    rw [countWeight,singleton_part_length nd hv,Nat.mul_one]
  rw [aeq,beq,ceq,eeq] at bound
  exact bound

/-- A four-page upper cap bounds the number of higher-degree neighbors
by the actual lower witness pool. -/
theorem high_neighbors_need_low {G : V → V → Prop} {L : List V}
    (len : L.length=23) (nd : L.Nodup) (all : ∀ x, x∈L)
    (sym : ∀ {x y}, G x y → G y x) (old : ∀ x y, G x y → Book G 4 x y)
    (v : V) (dv : 14≤deg G L v) :
    (part L (fun x=>G v x ∧ 11≤deg G L x)).length≤
      4*(part L (fun z=>deg G L z≤10)).length := by
  let d := deg G L
  have dV : 14≤d v := dv
  let p := fun x => G v x ∧ 11≤d x
  let q := fun z => G v z ∧ d z≤10
  have a := neighbor_class_tariff (G := G) nd sym old v p q 1
    (fun x hx=>(part_mem.mp hx).2.1) (fun z hz=>(part_mem.mp hz).2.1) (by
      intro x hx
      have h := (part_mem.mp hx).2
      change G v x ∧ 11≤d x at h
      obtain ⟨⟨z,pz⟩,_,_,_⟩ := old v x h.1
      have t := (triangle_cap23 (G := G) len nd old h.1 pz.2 (sym pz.1)).1
      change d v+d x+d z≤35 at t
      have hz : z∈part L q := part_mem.mpr ⟨all z,pz.1,by omega⟩
      exact page_positive_on hz pz)
  have b := count_part_subset nd q (fun z=>d z≤10) (fun z _ h=>h.2)
  change (part L p).length≤4*(part L (fun z=>d z≤10)).length
  omega

/-- At a degree-fourteen vertex the whole neighborhood degree cannot
coexist with any degree at most eight. -/
theorem fourteen_forces_minimum_nine {G : V → V → Prop} {L : List V}
    (len : L.length=23) (nd : L.Nodup) (all : ∀ x, x∈L)
    (sym : ∀ {x y}, G x y → G y x) (old : ∀ x y, G x y → Book G 4 x y)
    (edges : arcs G L=266) (v : V) (dv : deg G L v=14) :
    ∀ z, 9≤deg G L z := by
  let d := deg G L
  have cap := actual_defect_cap (G := G) len nd sym old edges
  have budget := cumulative_low_budget (G := G) nd v (all v) (by omega)
  change 2*(part L (fun z=>d z≤10)).length+
    4*(part L (fun z=>d z≤9)).length+6*(part L (fun z=>d z≤8)).length+
    OddPage.degreeDefect (d v) 11≤OddPage.degreeLoss G L 11 at budget
  have vc : OddPage.degreeDefect (d v) 11=6 := by
    change OddPage.degreeDefect (deg G L v) 11=6
    rw [dv]
    rfl
  have sub := count_part_subset nd (fun z=>d z≤8) (fun z=>d z≤9) (by intro z _ h; omega)
  have h := high_neighbors_need_low (G := G) len nd all sym old v (by omega)
  change (part L (fun x=>G v x ∧ 11≤d x)).length≤4*(part L (fun z=>d z≤10)).length at h
  have c := count_part_subset nd (fun x=>G v x ∧ ¬11≤d x) (fun x=>d x≤10)
    (by intro x _ h; have q:=h.2; omega)
  have split := split_neighbor_count G L v (fun x=>11≤d x)
  change (part L (fun x=>G v x ∧ 11≤d x)).length+
    (part L (fun x=>G v x ∧ ¬11≤d x)).length=d v at split
  have vd : d v=14 := dv
  intro z
  change 9≤d z
  by_cases good : 9≤d z
  · exact good
  have hz : z∈part L (fun z=>d z≤8) := part_mem.mpr ⟨all z,by omega⟩
  have pos := member_length_pos hz
  omega

private theorem page_on_support_eq {G : V → V → Prop} {L : List V}
    (q : V → Prop) (v w : V)
    (support : ∀ z∈L, Page G v w z → q z) :
    Lower.pg G (part L q) v w=Lower.pg G L v w := by
  have sp := page_partition G L q v w
  have z : Lower.pg G (part L (fun w => ¬q w)) v w=0 := by
    apply zero_pages_on
    intro t ht h
    have m := part_mem.mp ht
    exact m.2 (support t m.1 h)
  omega

/-- The remaining degree-fourteen case is excluded by paying exceptional
eleven-neighbors through nines and the saturated ordinary ones through
tens. No degree histogram is assumed independently of the graph. -/
theorem maximum_degree_le_thirteen {G : V → V → Prop} {L : List V}
    (len : L.length=23) (nd : L.Nodup) (all : ∀ x, x∈L)
    (sym : ∀ {x y}, G x y → G y x) (old : ∀ x y, G x y → Book G 4 x y)
    (edges : arcs G L=266) (v : V) : deg G L v≤13 := by
  by_cases good : deg G L v≤13
  · exact good
  have m := maximum_degree_le_fourteen (G := G) len nd all sym old edges v
  have dv : deg G L v=14 := by omega
  let d := deg G L
  have vd : d v=14 := dv
  have range := fourteen_forces_minimum_nine (G := G) len nd all sym old edges v dv
  have cap := actual_defect_cap (G := G) len nd sym old edges
  have budget := cumulative_low_budget (G := G) nd v (all v) (by omega)
  let L9 := part L (fun z=>d z≤9)
  let L10 := part L (fun z=>d z≤10)
  let E10 := part L (fun z=>d z=10)
  have vc : OddPage.degreeDefect (d v) 11=6 := by rw [vd]; rfl
  change 2*L10.length+4*L9.length+
    6*(part L (fun z=>d z≤8)).length+OddPage.degreeDefect (d v) 11≤OddPage.degreeLoss G L 11 at budget
  have sub := count_part_subset nd (fun z=>d z≤9) (fun z=>d z≤10) (by intro z _ h; omega)
  change L9.length≤L10.length at sub
  have b2 : L9.length≤2 := by omega
  have no12 (x : V) (e : G v x) : d x≤11 := by
    by_cases h : d x≤11
    · exact h
    have sup (z : V) (_ : z∈L) (p : Page G v x z) : d z≤9 := by
      have t := (triangle_cap23 (G := G) len nd old e p.2 (sym p.1)).1
      change d v+d x+d z≤35 at t
      omega
    have c := page_class_bound (G := G) (L := L) (fun z=>d z≤9) v x sup
    change Lower.pg G L v x≤L9.length at c
    have small : Lower.pg G L v x≤2 := by omega
    obtain ⟨⟨z,p⟩,_,_,_⟩ := old v x e
    have t := page_third_limit (G := G) len nd sym old e p small
    change d v+d x+d z≤33 at t
    have a := range z
    change 9≤d z at a
    omega
  let ex := fun x => ∃ z, d z≤9 ∧ Page G v x z
  let pA := fun x => G v x ∧ 11≤d x ∧ ex x
  let pB := fun x => G v x ∧ 11≤d x ∧ ¬ex x
  let q9 := fun z => G v z ∧ d z≤9
  let q10 := fun z => G v z ∧ d z=10
  have a := neighbor_class_tariff (G := G) nd sym old v pA q9 1
    (fun x hx=>(part_mem.mp hx).2.1) (fun z hz=>(part_mem.mp hz).2.1) (by
      intro x hx
      obtain ⟨z,low,p⟩ := (part_mem.mp hx).2.2.2
      have hz : z∈part L q9 := part_mem.mpr ⟨all z,p.1,low⟩
      exact page_positive_on hz p)
  have a9 := count_part_subset nd q9 (fun z=>d z≤9) (fun z _ h=>h.2)
  change (part L q9).length≤L9.length at a9
  have b := neighbor_class_tariff (G := G) nd sym old v pB q10 4
    (fun x hx=>(part_mem.mp hx).2.1) (fun z hz=>(part_mem.mp hz).2.1) (by
      intro x hx
      have h := (part_mem.mp hx).2
      change G v x ∧ 11≤d x ∧ ¬ex x at h
      have dx : d x=11 := by have q := no12 x h.1; omega
      have sup (z : V) (_ : z∈L) (p : Page G v x z) : q10 z := by
        have t := (triangle_cap23 (G := G) len nd old h.1 p.2 (sym p.1)).1
        change d v+d x+d z≤35 at t
        have low : ¬d z≤9 := fun a=>h.2.2 ⟨z,a,p⟩
        exact ⟨p.1,by omega⟩
      obtain ⟨⟨z,p⟩,_,_,_⟩ := old v x h.1
      have zz := (sup z (all z) p).2
      have ts := (triangle_cap23 (G := G) len nd old h.1 p.2 (sym p.1)).2
      have sum : deg G L v+deg G L x+deg G L z=35 := by
        change d v+d x+d z=35
        omega
      have sat := (ts sum).1
      have eq := page_on_support_eq (G := G) q10 v x sup
      omega)
  have b10 := count_part_subset nd q10 (fun z=>d z=10) (fun z _ h=>h.2)
  change (part L q10).length≤E10.length at b10
  have low := count_part_subset nd (fun x=>G v x ∧ ¬11≤d x) (fun x=>d x≤10)
    (by intro x _ h; have q:=h.2; omega)
  change (part L (fun x=>G v x ∧ ¬11≤d x)).length≤L10.length at low
  have split := split_neighbor_count G L v (fun x=>11≤d x)
  change (part L (fun x=>G v x ∧ 11≤d x)).length+
    (part L (fun x=>G v x ∧ ¬11≤d x)).length=d v at split
  have sp := part_or_length L pA pB (by intro x _ h; exact h.2.2.2 h.1.2.2)
  have same := part_length_congr L (p := fun x=>pA x ∨ pB x) (q := fun x=>G v x ∧ 11≤d x) (by
    intro x _
    constructor
    · intro h
      rcases h with h|h <;> exact ⟨h.1,h.2.1⟩
    intro h
    by_cases q : ex x
    · exact Or.inl ⟨h.1,h.2,q⟩
    exact Or.inr ⟨h.1,h.2,q⟩)
  rw [same] at sp
  have lowSp := part_or_length L (fun z=>d z≤9) (fun z=>d z=10) (by intro z _ h; omega)
  have lowEq := part_length_congr L (p := fun z=>d z≤9 ∨ d z=10) (q := fun z=>d z≤10) (by intro z _; omega)
  rw [lowEq] at lowSp
  change L10.length=L9.length+E10.length at lowSp
  have l7 : 7≤L10.length := by omega
  let F := fun z => if d z≤10 then 4 else 0
  let Q := fun z => if z=v then 4 else 0
  have charge : sumOn L (fun z => d z+F z+Q z)≤
      sumOn L (fun z=>12+OddPage.degreeDefect (d z) 11) := by
    apply sumOn_mono
    intro x _
    by_cases e : x=v
    · subst x
      have h : ¬d v≤10 := by omega
      simp [F,Q,h,vd,OddPage.degreeDefect]
    have r := initial_degree_range (G := G) len nd sym old edges x (all x)
    change 7≤d x ∧ d x≤16 at r
    have cases : d x=7 ∨ d x=8 ∨ d x=9 ∨ d x=10 ∨ d x=11 ∨ d x=12 ∨ d x=13 ∨ d x=14 ∨ d x=15 ∨ d x=16 := by omega
    rcases cases with h|h|h|h|h|h|h|h|h|h <;> simp [F,Q,e,h,OddPage.degreeDefect]
  rw [sumOn_add,sumOn_add,sumOn_add,sumOn_const] at charge
  have mass : sumOn L d=266 := edges
  have f : sumOn L F=4*L10.length := by
    change sumOn L F=4*(part L (fun z=>d z≤10)).length
    rw [←countWeight L (fun z=>d z≤10) 4]
    apply sumOn_congr
    intro z _
    by_cases h : d z≤10 <;> simp [F,h]
  have q : sumOn L Q=4 := by
    change sumOn L (fun z=>if z=v then 4 else 0)=4
    rw [countWeight,singleton_part_length nd (all v)]
  have dd : sumOn L (fun z=>OddPage.degreeDefect (d z) 11)=OddPage.degreeLoss G L 11 := rfl
  rw [mass,f,q,len,dd] at charge
  omega

/-- Actual degree counts through the initial seven-to-thirteen range,
including the precise high-side total and retained defect. -/
theorem broad_profile_counts (L : List V) (f : V → Nat)
    (range : ∀ x∈L,7≤f x ∧ f x≤13) :
    let ds := L.map f
    L.length=num ds 7+num ds 8+num ds 9+num ds 10+num ds 11+num ds 12+num ds 13 ∧
    sumOn L f=7*num ds 7+8*num ds 8+9*num ds 9+10*num ds 10+11*num ds 11+12*num ds 12+13*num ds 13 ∧
    sumOn L (fun x=>OddPage.degreeDefect (f x) 11)=20*num ds 7+12*num ds 8+6*num ds 9+2*num ds 10+2*num ds 13 ∧
    (part L (fun x=>12≤f x)).length=num ds 12+num ds 13 ∧
    sumOn (part L (fun x=>12≤f x)) f=12*num ds 12+13*num ds 13 := by
  induction L with
  | nil => simp [part,num,sumOn]
  | cons x L ih =>
    have r := range x (by simp)
    have i := ih (fun y hy=>range y (by simp [hy]))
    have c : f x=7 ∨ f x=8 ∨ f x=9 ∨ f x=10 ∨ f x=11 ∨ f x=12 ∨ f x=13 := by omega
    rcases c with h|h|h|h|h|h|h <;>
      simp [part,num,sumOn,List.filter_cons,List.countP_cons,OddPage.degreeDefect,h] at i ⊢ <;> omega

/-- The large-case arithmetic gate for all actual graphs once the
degree-fourteen exclusion is available. The seventh-degree possibility
is already eliminated by the high-side mass tariff. -/
theorem broad_profile_gate {G : V → V → Prop} {L : List V}
    (len : L.length=23) (nd : L.Nodup) (all : ∀ x, x∈L)
    (sym : ∀ {x y}, G x y → G y x) (old : ∀ x y, G x y → Book G 4 x y)
    (edges : arcs G L=266) :
    let ds := L.map (deg G L)
    num ds 7=0 ∧
    12*num ds 8+6*num ds 9+2*num ds 10+2*num ds 13≤20 ∧
    42*num ds 8+27*num ds 9+13*num ds 10≤32+10*num ds 13 ∧
    num ds 12+2*num ds 13=13+3*num ds 8+2*num ds 9+num ds 10 := by
  let d := deg G L
  let ds := L.map d
  have r (x : V) (hx : x∈L) : 7≤d x ∧ d x≤13 :=
    ⟨(initial_degree_range (G := G) len nd sym old edges x hx).1,
      maximum_degree_le_thirteen (G := G) len nd all sym old edges x⟩
  have c := broad_profile_counts L d r
  change L.length=num ds 7+num ds 8+num ds 9+num ds 10+num ds 11+num ds 12+num ds 13 ∧
    sumOn L d=7*num ds 7+8*num ds 8+9*num ds 9+10*num ds 10+11*num ds 11+12*num ds 12+13*num ds 13 ∧
    sumOn L (fun x=>OddPage.degreeDefect (d x) 11)=20*num ds 7+12*num ds 8+6*num ds 9+2*num ds 10+2*num ds 13 ∧
    (part L (fun x=>12≤d x)).length=num ds 12+num ds 13 ∧
    sumOn (part L (fun x=>12≤d x)) d=12*num ds 12+13*num ds 13 at c
  have t := high_sum_tariff (G := G) len nd all sym old edges
  change 2*sumOn (part L (fun x=>12≤d x)) d+
    sumOn L (fun x=>OddPage.degreeDefect (d x) 11)≤376 at t
  have cap := actual_defect_cap (G := G) len nd sym old edges
  change sumOn L (fun x=>OddPage.degreeDefect (d x) 11)≤20 at cap
  rw [c.2.2.1,c.2.2.2.2] at t
  rw [c.2.2.1] at cap
  have mass : sumOn L d=266 := edges
  change num ds 7=0 ∧
    12*num ds 8+6*num ds 9+2*num ds 10+2*num ds 13≤20 ∧
    42*num ds 8+27*num ds 9+13*num ds 10≤32+10*num ds 13 ∧
    num ds 12+2*num ds 13=13+3*num ds 8+2*num ds 9+num ds 10
  omega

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
  have local (u : V) (hu : u∈K) :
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
      rw [←filter_degree_length G H12 u]
      change (part L (fun x=>G u x ∧ d x=12)).length=(part (part L (fun x=>d x=12)) (G u)).length
      induction L with
      | nil => rfl
      | cons x L ih =>
        by_cases p : G u x <;> by_cases r : d x=12 <;> simp [part,List.filter_cons,p,r] at ih ⊢ <;> omega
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
    (fun u=>q u+err+(if d u≤10 then H12.length else 0)) local
  rw [sumOn_add,sumOn_add,sumOn_const] at Q
  have kprice : sumOn K (fun u=>if d u≤10 then H12.length else 0)≤
      (part L (fun z=>d z≤10)).length*H12.length := by
    have a := sumOn_part_le L (fun z=>d z≤11) (fun u=>if d u≤10 then H12.length else 0)
    have b := countWeight L (fun z=>d z≤10) H12.length
    change sumOn K (fun u=>if d u≤10 then H12.length else 0)≤_ at a
    rw [Nat.mul_comm]
    omega
  change C12≤sumOn K q+K.length*err+sumOn K (fun u=>if d u≤10 then H12.length else 0) at Q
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
      exact no13 x v a (by omega) (sym e)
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

#print axioms high_thirteen_cross_gap
#print axioms high_thirteen_cross_counts
#print axioms high_thirteen_low_bill
#print axioms low_eleven_page_tariff
#print axioms high_thirteen_no_high_small_pool
#print axioms broad_low_counts
#print axioms low_degree_gate
#print axioms broad_profile_counts
#print axioms broad_profile_gate
#print axioms maximum_degree_le_thirteen
#print axioms cumulative_low_budget
#print axioms high_neighbors_need_low
#print axioms fourteen_forces_minimum_nine
#print axioms separate_defect_count
#print axioms maximum_degree_le_fourteen
#print axioms member_degree_loss
#print axioms initial_degree_range
#print axioms actual_defect_cap
#print axioms neighbor_class_tariff
#print axioms high_six_neighborhood
#print axioms uniform_fourth_one
#print axioms outside_miss_degree
#print axioms outside_pair_union
#print axioms saturated_inside_forbids_outside_page
#print axioms final_range_counts
#print axioms lower_profile_gate
#print axioms terminal_profiles_of_range
#print axioms high_six_exists
#print axioms high_six_low_pages
#print axioms high_sum_tariff
#print axioms retained_budget
#print axioms deficit_budget
#print axioms triangle_cap23
#print axioms page_third_limit
#print axioms page_class_bound
#print axioms high_edge_saturated_small
#print axioms high_pages_low
#print axioms high_degree_cap
#print axioms high_pair_intersection
end
end TwentyThree
end Erdos600
