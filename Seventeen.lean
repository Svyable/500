module
public import OddPage

@[expose] public section

namespace Erdos600
namespace Seventeen
noncomputable section
open Classical
variable {V : Type}

/-- The exact local triangle-degree identity, valid even before restricting to edges. -/
theorem triangle_degree_eq (G : V → V → Prop) (L : List V) (x y z : V) :
    deg G L x + deg G L y + deg G L z + Lower.fourRows G L x y z =
      L.length + Lower.pg G L x y + Lower.pg G L y z + Lower.pg G L z x := by
  induction L with
  | nil => rfl
  | cons t L ih =>
    simp only [Lower.fourRows,Lower.uniformBits,Lower.pg,Lower.cnt,deg,Page,
      List.countP_cons,decide_eq_true_eq,List.length_cons] at ih ⊢
    by_cases a : G x t <;> by_cases b : G y t <;> by_cases c : G z t <;>
      simp [a,b,c] at ih ⊢ <;> omega

theorem page_cap {G : V → V → Prop} {L : List V} {b : Nat}
    (nd : L.Nodup) (old : ∀ x y, G x y → Book G b x y) {x y : V}
    (e : G x y) : Lower.pg G L x y ≤ b := by
  obtain ⟨_,T,h,c⟩ := old x y e
  exact Nat.le_trans (Lower.cover L T nd (fun z _ => c z)) h

/-- Any triangle in the 17-vertex cap-three graph has degree sum at most 26.
Equality saturates all three edge pages and eliminates all uniform fourth rows. -/
theorem triangle_cap {G : V → V → Prop} {L : List V}
    (len : L.length=17) (nd : L.Nodup)
    (old : ∀ x y, G x y → Book G 3 x y) {x y z : V}
    (a : G x y) (b : G y z) (c : G z x) :
    deg G L x + deg G L y + deg G L z ≤ 26 ∧
    (deg G L x + deg G L y + deg G L z = 26 →
      Lower.pg G L x y = 3 ∧ Lower.pg G L y z = 3 ∧ Lower.pg G L z x = 3 ∧
        Lower.fourRows G L x y z = 0) := by
  have h := triangle_degree_eq G L x y z
  have pa := page_cap (G := G) nd old a
  have pb := page_cap (G := G) nd old b
  have pc := page_cap (G := G) nd old c
  rw [len] at h
  constructor
  · omega
  intro d
  omega

/-- Union/intersection counting on the actual neighbor lists. -/
theorem degree_pair_eq (G : V → V → Prop) (L : List V) (x y : V) :
    deg G L x + deg G L y + Lower.slack G L x y =
      L.length + Lower.pg G L x y := by
  induction L with
  | nil => rfl
  | cons z L ih =>
    simp only [Lower.slack,Lower.pg,Lower.cnt,deg,Page,List.countP_cons,
      decide_eq_true_eq,List.length_cons] at ih ⊢
    by_cases a : G x z <;> by_cases b : G y z <;>
      simp [a,b] at ih ⊢ <;> omega

theorem zero_pages {G : V → V → Prop} (L : List V) (x y : V)
    (h : ∀ z, ¬ Page G x y z) : Lower.pg G L x y = 0 := by
  induction L with
  | nil => rfl
  | cons z L ih =>
    simp [Lower.pg,Lower.cnt,List.countP_cons,h] at ih ⊢

/-- The Mantel bound in the packet's own oriented-arc convention, from the
already-proved heavy-edge theorem. No imported extremal graph theorem. -/
theorem mantel {G : V → V → Prop} {L : List V}
    (sym : ∀ {x y}, G x y → G y x)
    (free : ∀ x y z, G x y → ¬ Page G x y z)
    (hn : 0 < L.length) :
    2*arcs G L ≤ L.length*L.length := by
  by_cases hm : 0 < arcs G L
  · obtain ⟨u,v,e,heavy⟩ := heavy_edge sym hn hm
    have a := degree_pair_eq G L u v
    rw [zero_pages L u v (fun z => free u v z e)] at a
    have sum : deg G L u + deg G L v ≤ L.length := by omega
    exact Nat.le_trans heavy (Nat.mul_le_mul_left _ sum)
  omega

/-- All vertices of degree at least nine induce a triangle-free graph. -/
def highGraph (G : V → V → Prop) (L : List V) (x y : V) : Prop :=
  G x y ∧ 9 ≤ deg G L x ∧ 9 ≤ deg G L y

theorem high_free {G : V → V → Prop} {L : List V}
    (len : L.length=17) (nd : L.Nodup)
    (sym : ∀ {x y}, G x y → G y x)
    (old : ∀ x y, G x y → Book G 3 x y) :
    ∀ x y z, highGraph G L x y → ¬ Page (highGraph G L) x y z := by
  intro x y z a p
  obtain ⟨a,dx,dy⟩ := a
  obtain ⟨⟨b,_,dz⟩,⟨c,_,_⟩⟩ := p
  have h := (triangle_cap (G := G) len nd old a c (sym b)).1
  omega

/-- Edge 10–9 must be supported at a degree at most seven, and edge 10–10
is impossible when every degree is at least seven. -/
theorem heavy_pair_page {G : V → V → Prop} {L : List V} {x y z : V}
    (len : L.length=17) (nd : L.Nodup)
    (sym : ∀ {x y}, G x y → G y x)
    (old : ∀ x y, G x y → Book G 3 x y)
    (e : G x y) (p : Page G x y z) :
    (10 ≤ deg G L x → 9 ≤ deg G L y → deg G L z ≤ 7) ∧
    (10 ≤ deg G L x → 10 ≤ deg G L y → deg G L z ≤ 6) := by
  have h := (triangle_cap (G := G) len nd old e p.2 (sym p.1)).1
  omega

/-- List filter partition preserving exact degree counts. -/
def part (L : List V) (p : V → Prop) : List V :=
  L.filter (fun x => decide (p x))

theorem part_mem {L : List V} {p : V → Prop} {x : V} :
    x ∈ part L p ↔ x ∈ L ∧ p x := by
  simp [part]

def sumOn (L : List V) (f : V → Nat) : Nat := (L.map f).sum

theorem sumOn_partition (L : List V) (p : V → Prop) (f : V → Nat) :
    sumOn (part L p) f + sumOn (part L (fun x => ¬ p x)) f = sumOn L f := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    by_cases h : p x <;>
      simp [part,sumOn,h,List.filter_cons] at ih ⊢ <;> omega

theorem sumOn_add (L : List V) (f g : V → Nat) :
    sumOn L (fun x => f x+g x) = sumOn L f + sumOn L g := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    simp [sumOn] at ih ⊢
    omega

theorem sumOn_mono (L : List V) (f g : V → Nat)
    (h : ∀ x ∈ L, f x ≤ g x) : sumOn L f ≤ sumOn L g := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons x L ih =>
    have a := h x (by simp)
    have b := ih (fun y hy => h y (by simp [hy]))
    simp [sumOn] at b ⊢
    omega

theorem sumOn_const (L : List V) (c : Nat) :
    sumOn L (fun _ => c) = L.length*c := by
  induction L with
  | nil => simp [sumOn]
  | cons x L ih =>
    simp [sumOn,Nat.add_mul] at ih ⊢
    omega

theorem deg_sumOn (G : V → V → Prop) (L : List V) (x : V) :
    deg G L x = sumOn L (fun y => if G x y then 1 else 0) := by
  induction L with
  | nil => rfl
  | cons y L ih =>
    simp only [sumOn,deg,List.countP_cons,decide_eq_true_eq,
      List.map_cons,List.sum_cons] at ih ⊢
    by_cases a : G x y <;> simp [a] <;> omega

theorem sumOn_swap (A B : List V) (f : V → V → Nat) :
    sumOn A (fun x => sumOn B (f x)) =
      sumOn B (fun y => sumOn A (fun x => f x y)) := by
  induction A with
  | nil =>
    induction B with
    | nil => rfl
    | cons y B ih => simp [sumOn] at * <;> assumption
  | cons x A ih =>
    change sumOn B (f x) + sumOn A (fun a => sumOn B (f a)) =
      sumOn B (fun y => f x y + sumOn A (fun a => f a y))
    rw [sumOn_add,ih]

theorem cross_swap (G : V → V → Prop) (A B : List V)
    (sym : ∀ {x y}, G x y → G y x) :
    sumOn A (deg G B) = sumOn B (deg G A) := by
  have d (L : List V) : deg G L = fun x => sumOn L (fun y => if G x y then 1 else 0) :=
    funext (deg_sumOn G L)
  rw [d B,d A,sumOn_swap]
  have h (y : V) : (fun x => if G x y then 1 else 0) =
      (fun x => if G y x then 1 else 0) := by
    funext x
    rw [show G x y ↔ G y x from ⟨sym,sym⟩]
  simp only [h]

theorem deg_partition (G : V → V → Prop) (L : List V) (p : V → Prop) (x : V) :
    deg G (part L p) x + deg G (part L (fun x => ¬p x)) x = deg G L x := by
  simp only [deg_sumOn]
  exact sumOn_partition L p _

/-- The double-counting cut identities for any complementary partition.
In particular high internal arcs are at least twice its degree excess. -/
theorem cut_balance (G : V → V → Prop) (L : List V) (p : V → Prop)
    (sym : ∀ {x y}, G x y → G y x) :
    let H := part L p
    let K := part L (fun x => ¬p x)
    sumOn H (deg G L) = arcs G H + sumOn H (deg G K) ∧
    sumOn K (deg G L) = arcs G K + sumOn H (deg G K) ∧
    2*sumOn H (deg G L) ≤ arcs G L + arcs G H := by
  let H := part L p
  let K := part L (fun x => ¬p x)
  have h (x : V) : deg G L x = deg G H x+deg G K x := (deg_partition G L p x).symm
  have a : sumOn H (deg G L) = arcs G H + sumOn H (deg G K) := by
    calc
      _ = sumOn H (fun x => deg G H x+deg G K x) := congrArg (sumOn H) (funext h)
      _ = _ := by rw [sumOn_add]; rfl
  have b : sumOn K (deg G L) = arcs G K + sumOn H (deg G K) := by
    have j := cross_swap G K H sym
    calc
      _ = sumOn K (fun x => deg G K x+deg G H x) := by
        apply congrArg (sumOn K)
        funext x
        rw [h,Nat.add_comm]
      _ = arcs G K + sumOn H (deg G K) := by
        rw [sumOn_add,j]
        rfl
  have all := sumOn_partition L p (deg G L)
  change sumOn H (deg G L) + sumOn K (deg G L) = arcs G L at all
  change sumOn H (deg G L) = arcs G H + sumOn H (deg G K) ∧
    sumOn K (deg G L) = arcs G K + sumOn H (deg G K) ∧
    2*sumOn H (deg G L) ≤ arcs G L + arcs G H
  omega

/-- Any member's defect is bounded by the total defect. -/
theorem defect_le_sum (ds : List Nat) (d : Nat) (h : d ∈ ds) :
    OddPage.degreeDefect d 8 ≤ (ds.map (fun x => OddPage.degreeDefect x 8)).sum := by
  induction ds with
  | nil => simp at h
  | cons a ds ih =>
    simp only [List.mem_cons] at h
    simp only [List.map_cons,List.sum_cons]
    rcases h with h|h
    · subst d
      omega
    have q := ih h
    omega

theorem defect_range (d : Nat) (small : OddPage.degreeDefect d 8 ≤ 7) :
    6 ≤ d ∧ d ≤ 11 := by
  by_cases h : 6 ≤ d ∧ d ≤ 11
  · exact h
  have bad : d ≤ 5 ∨ 12 ≤ d := by omega
  rcases bad with low|high
  · have a : 3 ≤ 8-d := by omega
    have b : 4 ≤ 9-d := by omega
    have c := Nat.mul_le_mul a b
    change (d-8)*(d-9)+(8-d)*(9-d) ≤ 7 at small
    change 12 ≤ (8-d)*(9-d) at c
    omega
  · have a : 4 ≤ d-8 := by omega
    have b : 3 ≤ d-9 := by omega
    have c := Nat.mul_le_mul a b
    change (d-8)*(d-9)+(8-d)*(9-d) ≤ 7 at small
    change 12 ≤ (d-8)*(d-9) at c
    omega

def num (ds : List Nat) (d : Nat) : Nat := ds.countP (fun x => x == d)

theorem profile_sums (ds : List Nat)
    (range : ∀ d ∈ ds, 6 ≤ d ∧ d ≤ 11) :
    ds.length = num ds 6+num ds 7+num ds 8+num ds 9+num ds 10+num ds 11 ∧
    ds.sum = 6*num ds 6+7*num ds 7+8*num ds 8+9*num ds 9+10*num ds 10+11*num ds 11 ∧
    (ds.map (fun d => OddPage.degreeDefect d 8)).sum =
      6*num ds 6+2*num ds 7+2*num ds 10+6*num ds 11 := by
  induction ds with
  | nil => decide
  | cons d ds ih =>
    have r := range d (by simp)
    obtain ⟨l,s,v⟩ := ih (fun x xh => range x (by simp [xh]))
    have cases : d=6 ∨ d=7 ∨ d=8 ∨ d=9 ∨ d=10 ∨ d=11 := by omega
    rcases cases with h|h|h|h|h|h <;> subst d <;>
      simp [num,List.countP_cons,OddPage.degreeDefect] at l s v ⊢ <;>
      omega

/-- The exact graph degree profile transport. All hypotheses are inherited from
the same graph's certified 17-vertex budget, not a freely chosen count tuple. -/
theorem graph_profile {G : V → V → Prop} {L : List V}
    (len : L.length=17) (sym : ∀ {x y}, G x y → G y x) (nd : L.Nodup)
    (old : ∀ x y, G x y → Book G 3 x y) (edges : arcs G L=146) :
    let ds := L.map (deg G L)
    let a := num ds 6
    let b := num ds 7
    let c := num ds 8
    let d := num ds 9
    let e := num ds 10
    let f := num ds 11
    a+b+c+d+e+f=17 ∧ 6*a+7*b+8*c+9*d+10*e+11*f=146 ∧
      18*(6*a+2*b+2*e+6*f) + 3*Lower.loss G L 3 + 2*Lower.fourSlack G L ≤ 132 := by
  let ds := L.map (deg G L)
  have bd := OddPage.seventeen_four_variance (G := G) len sym nd old edges
  have total : (ds.map (fun x => OddPage.degreeDefect x 8)).sum = OddPage.degreeLoss G L 8 := by
    simp [ds,OddPage.degreeLoss,List.map_map,Function.comp_def]
  have range (d : Nat) (mem : d ∈ ds) : 6 ≤ d ∧ d ≤ 11 := by
    have h := defect_le_sum ds d mem
    rw [total] at h
    exact defect_range d (by omega)
  obtain ⟨a,b,c⟩ := profile_sums ds range
  have size : ds.length = 17 := by simp [ds,len]
  have mass : ds.sum = 146 := edges
  rw [size] at a
  rw [mass] at b
  rw [total] at c
  try dsimp only
  change num ds 6+num ds 7+num ds 8+num ds 9+num ds 10+num ds 11=17 ∧
    6*num ds 6+7*num ds 7+8*num ds 8+9*num ds 9+10*num ds 10+11*num ds 11=146 ∧
    18*(6*num ds 6+2*num ds 7+2*num ds 10+6*num ds 11)+3*Lower.loss G L 3+2*Lower.fourSlack G L ≤132
  omega

/-- High-side vertex count and degree sum computed directly from the
degree-list profile. -/
theorem high_stats (L : List V) (f : V → Nat)
    (range : ∀ x ∈ L, 6 ≤ f x ∧ f x ≤ 11) :
    (part L (fun x => 9 ≤ f x)).length =
      num (L.map f) 9+num (L.map f) 10+num (L.map f) 11 ∧
    sumOn (part L (fun x => 9 ≤ f x)) f =
      9*num (L.map f) 9+10*num (L.map f) 10+11*num (L.map f) 11 := by
  induction L with
  | nil => simp [part,num,sumOn]
  | cons x L ih =>
    have r := range x (by simp)
    obtain ⟨a,b⟩ := ih (fun y hy => range y (by simp [hy]))
    have cases : f x=6 ∨ f x=7 ∨ f x=8 ∨ f x=9 ∨ f x=10 ∨ f x=11 := by omega
    rcases cases with h|h|h|h|h|h <;>
      simp [part,num,sumOn,List.filter_cons,List.countP_cons,h] at a b ⊢ <;> omega

theorem deg_congr {G F : V → V → Prop} (L : List V) (x : V)
    (h : ∀ y ∈ L, G x y ↔ F x y) : deg G L x = deg F L x := by
  induction L with
  | nil => rfl
  | cons y L ih =>
    have a := h y (by simp)
    have b := ih (fun z hz => h z (by simp [hz]))
    simp only [deg,List.countP_cons,decide_eq_true_eq] at b ⊢
    rw [a,b]

theorem sumOn_congr (L : List V) (f g : V → Nat)
    (h : ∀ x ∈ L, f x = g x) : sumOn L f = sumOn L g := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    have a := h x (by simp)
    have b := ih (fun y hy => h y (by simp [hy]))
    simp [sumOn] at b ⊢
    rw [a,b]

/-- Actual high-side arc bound; the graph restrictions are derived from the
original degree labels and cap-three triangle identity. -/
theorem high_mantel {G : V → V → Prop} {L : List V}
    (len : L.length=17) (nd : L.Nodup)
    (sym : ∀ {x y}, G x y → G y x)
    (old : ∀ x y, G x y → Book G 3 x y)
    (H : List V) (defH : H = part L (fun x => 9 ≤ deg G L x))
    (hn : 0 < H.length) : 2*arcs G H ≤ H.length*H.length := by
  have s {x y : V} (e : highGraph G L x y) : highGraph G L y x :=
    ⟨sym e.1,e.2.2,e.2.1⟩
  have h := mantel (G := highGraph G L) s (high_free len nd sym old) hn
  have a : arcs G H = arcs (highGraph G L) H := by
    apply sumOn_congr
    intro x hx
    apply deg_congr
    intro y hy
    rw [defH] at hx hy
    have dx := (part_mem.mp hx).2
    have dy := (part_mem.mp hy).2
    simp [highGraph,dx,dy]
  rwa [← a] at h

/-- One of the twelve real graph profiles is impossible solely by the
triangle-free high core and the cut balance. -/
theorem no_three_sevens {G : V → V → Prop} {L : List V}
    (len : L.length=17) (sym : ∀ {x y}, G x y → G y x) (nd : L.Nodup)
    (old : ∀ x y, G x y → Book G 3 x y) (edges : arcs G L=146)
    (three : num (L.map (deg G L)) 7 = 3) : False := by
  let ds := L.map (deg G L)
  have bd := OddPage.seventeen_four_variance (G := G) len sym nd old edges
  have total : (ds.map (fun x => OddPage.degreeDefect x 8)).sum = OddPage.degreeLoss G L 8 := by
    simp [ds,OddPage.degreeLoss,List.map_map,Function.comp_def]
  have range (d : Nat) (mem : d ∈ ds) : 6 ≤ d ∧ d ≤ 11 := by
    have h := defect_le_sum ds d mem
    rw [total] at h
    exact defect_range d (by omega)
  have rg (x : V) (hx : x ∈ L) := range (deg G L x) (List.mem_map.mpr ⟨x,hx,rfl⟩)
  have p := graph_profile len sym nd old edges
  change num ds 6+num ds 7+num ds 8+num ds 9+num ds 10+num ds 11=17 ∧
    6*num ds 6+7*num ds 7+8*num ds 8+9*num ds 9+10*num ds 10+11*num ds 11=146 ∧
    18*(6*num ds 6+2*num ds 7+2*num ds 10+6*num ds 11)+3*Lower.loss G L 3+2*Lower.fourSlack G L ≤132 at p
  let H := part L (fun x => 9 ≤ deg G L x)
  have st := high_stats L (deg G L) rg
  change H.length = num ds 9+num ds 10+num ds 11 ∧
    sumOn H (deg G L) = 9*num ds 9+10*num ds 10+11*num ds 11 at st
  change num ds 7=3 at three
  have hl : H.length=13 := by omega
  have hd : sumOn H (deg G L)=117 := by omega
  have lower := (cut_balance G L (fun x => 9 ≤ deg G L x) sym).2.2
  change 2*sumOn H (deg G L) ≤ arcs G L+arcs G H at lower
  have upper := high_mantel (G := G) len nd sym old H rfl (by omega)
  rw [hl] at upper
  rw [hd,edges] at lower
  omega

theorem graph_degree_range {G : V → V → Prop} {L : List V}
    (len : L.length=17) (sym : ∀ {x y}, G x y → G y x) (nd : L.Nodup)
    (old : ∀ x y, G x y → Book G 3 x y) (edges : arcs G L=146)
    (x : V) (hx : x ∈ L) : 6 ≤ deg G L x ∧ deg G L x ≤ 11 := by
  let ds := L.map (deg G L)
  have bd := OddPage.seventeen_four_variance (G := G) len sym nd old edges
  have total : (ds.map (fun x => OddPage.degreeDefect x 8)).sum = OddPage.degreeLoss G L 8 := by
    simp [ds,OddPage.degreeLoss,List.map_map,Function.comp_def]
  have d := defect_le_sum ds (deg G L x) (List.mem_map.mpr ⟨x,hx,rfl⟩)
  rw [total] at d
  exact defect_range _ (by omega)

theorem num_member (ds : List Nat) (k : Nat) : 0 < num ds k ↔ k ∈ ds := by
  induction ds with
  | nil => simp [num]
  | cons d ds ih =>
    by_cases a : d=k
    · subst d
      simp [num,List.countP_cons]
    have b : k ≠ d := fun h => a h.symm
    simp [num,List.countP_cons,a,b] at ih ⊢

theorem profile_witness (L : List V) (f : V → Nat) (k : Nat)
    (nonzero : 0 < num (L.map f) k) : ∃ x ∈ L, f x = k := by
  have h := (num_member (L.map f) k).mp nonzero
  exact List.mem_map.mp h

theorem profile_nonzero {L : List V} {f : V → Nat} {x : V}
    (hx : x ∈ L) : 0 < num (L.map f) (f x) :=
  (num_member (L.map f) (f x)).mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)

theorem neighbor_witness (G : V → V → Prop) (L : List V) (x : V)
    (nonzero : 0 < deg G L x) : ∃ y ∈ L, G x y := by
  induction L with
  | nil => simp [deg] at nonzero
  | cons y L ih =>
    by_cases h : G x y
    · exact ⟨y,by simp,h⟩
    have a : 0 < deg G L x := by
      simp [deg,List.countP_cons,h] at nonzero ⊢ <;> assumption
    obtain ⟨z,hz,e⟩ := ih a
    exact ⟨z,by simp [hz],e⟩

theorem degree_le_profile (G : V → V → Prop) (L : List V) (x : V)
    (f : V → Nat) (k : Nat) (h : ∀ y ∈ L, G x y → f y=k) :
    deg G L x ≤ num (L.map f) k := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons y L ih =>
    have tail := ih (fun z hz => h z (by simp [hz]))
    by_cases e : G x y
    · have hy := h y (by simp) e
      simp [deg,num,List.countP_cons,e,hy] at tail ⊢
      omega
    by_cases c : f y=k <;>
      simp [deg,num,List.countP_cons,e,c] at tail ⊢ <;> omega

/-- Degree 11 is impossible in the real 17-vertex graph: the defect budget
leaves no smaller off-band vertex, and any triangle would exceed degree 26. -/
theorem no_elevens {G : V → V → Prop} {L : List V}
    (len : L.length=17) (sym : ∀ {x y}, G x y → G y x) (nd : L.Nodup)
    (all : ∀ x, x ∈ L) (old : ∀ x y, G x y → Book G 3 x y)
    (edges : arcs G L=146) (eleven : 0 < num (L.map (deg G L)) 11) : False := by
  let ds := L.map (deg G L)
  have pp := graph_profile len sym nd old edges
  change num ds 6+num ds 7+num ds 8+num ds 9+num ds 10+num ds 11=17 ∧
    6*num ds 6+7*num ds 7+8*num ds 8+9*num ds 9+10*num ds 10+11*num ds 11=146 ∧
    18*(6*num ds 6+2*num ds 7+2*num ds 10+6*num ds 11)+3*Lower.loss G L 3+2*Lower.fourSlack G L ≤132 at pp
  change 0 < num ds 11 at eleven
  obtain ⟨x,_,dx⟩ := profile_witness L (deg G L) 11 eleven
  have low (y : V) : 8 ≤ deg G L y := by
    have h := graph_degree_range (G := G) len sym nd old edges y (all y)
    have mem := profile_nonzero (f := deg G L) (all y)
    by_cases a : deg G L y=6
    · change 0 < num ds (deg G L y) at mem
      rw [a] at mem
      omega
    by_cases a : deg G L y=7
    · change 0 < num ds (deg G L y) at mem
      rw [a] at mem
      omega
    omega
  obtain ⟨y,_,e⟩ := neighbor_witness G L x (by omega)
  obtain ⟨z,p⟩ := (old x y e).1
  have h := (triangle_cap (G := G) len nd old e p.2 (sym p.1)).1
  have hy := low y
  have hz := low z
  omega

/-- The one- or two-tens profile with no degree7 or degree6 cannot supply
the ten distinct lower-degree neighbors each degree10 vertex needs. -/
theorem no_small_tens {G : V → V → Prop} {L : List V}
    (len : L.length=17) (sym : ∀ {x y}, G x y → G y x) (nd : L.Nodup)
    (all : ∀ x, x ∈ L) (old : ∀ x y, G x y → Book G 3 x y)
    (edges : arcs G L=146)
    (no6 : num (L.map (deg G L)) 6 = 0)
    (no7 : num (L.map (deg G L)) 7 = 0)
    (some10 : 0 < num (L.map (deg G L)) 10)
    (few8 : num (L.map (deg G L)) 8 < 10) : False := by
  let ds := L.map (deg G L)
  obtain ⟨x,_,dx⟩ := profile_witness L (deg G L) 10 some10
  have low (y : V) : 8 ≤ deg G L y := by
    have h := graph_degree_range (G := G) len sym nd old edges y (all y)
    have mem := profile_nonzero (f := deg G L) (all y)
    by_cases a : deg G L y=6
    · rw [a] at mem
      omega
    by_cases a : deg G L y=7
    · rw [a] at mem
      omega
    omega
  have adj (y : V) (_ : y ∈ L) (e : G x y) : deg G L y=8 := by
    obtain ⟨z,p⟩ := (old x y e).1
    have h := (triangle_cap (G := G) len nd old e p.2 (sym p.1)).1
    have hy := low y
    have hz := low z
    omega
  have cap := degree_le_profile G L x (deg G L) 8 adj
  omega

/-- Every page count is an actual sum over common-neighbor incidences. -/
theorem page_sumOn (G : V → V → Prop) (L : List V) (x y : V) :
    Lower.pg G L x y = sumOn L (fun z => if Page G x y z then 1 else 0) := by
  exact deg_sumOn (fun (_ : V) (z : V) => Page G x y z) L x

theorem page_partition (G : V → V → Prop) (L : List V) (p : V → Prop)
    (x y : V) :
    Lower.pg G (part L p) x y + Lower.pg G (part L (fun z => ¬p z)) x y =
      Lower.pg G L x y := by
  simp only [page_sumOn]
  exact sumOn_partition L p _

theorem sumOn_zero (L : List V) : sumOn L (fun _ => 0) = 0 := by
  rw [sumOn_const,Nat.mul_zero]

theorem sumOn_if (L : List V) (p : Prop) (f : V → Nat) :
    (if p then sumOn L f else 0) = sumOn L (fun x => if p then f x else 0) := by
  by_cases h : p <;> simp [h,sumOn_zero]

/-- At one fixed vertex, the same middle-edge triangular incidence can be
counted through either of two classes. This is the actual crown seam. -/
theorem local_cross_pages (G : V → V → Prop) (H K : List V) (v : V)
    (sym : ∀ {x y}, G x y → G y x) :
    sumOn H (fun w => if G v w then Lower.pg G K v w else 0) =
      sumOn K (fun u => if G v u then Lower.pg G H v u else 0) := by
  simp only [page_sumOn,sumOn_if]
  rw [sumOn_swap]
  apply congrArg (sumOn K)
  funext u
  apply congrArg (sumOn H)
  funext w
  have same : G u w ↔ G w u := ⟨sym,sym⟩
  by_cases a : G v u <;> by_cases b : G v w <;> simp [Page,a,b,same]

/-- Exact-zero degree loss forces the two consecutive degree values. -/
theorem defect_zero_range (d : Nat) (h : OddPage.degreeDefect d 8 = 0) :
    d=8 ∨ d=9 := by
  by_cases low : d ≤ 7
  · have a : 1 ≤ 8-d := by omega
    have b : 2 ≤ 9-d := by omega
    have c := Nat.mul_le_mul a b
    change 2 ≤ (8-d)*(9-d) at c
    change (d-8)*(d-9)+(8-d)*(9-d)=0 at h
    omega
  by_cases high : 10 ≤ d
  · have a : 2 ≤ d-8 := by omega
    have b : 1 ≤ d-9 := by omega
    have c := Nat.mul_le_mul a b
    change 2 ≤ (d-8)*(d-9) at c
    change (d-8)*(d-9)+(8-d)*(9-d)=0 at h
    omega
  omega

theorem perfect_degree {G : V → V → Prop} {L : List V}
    (loss : OddPage.degreeLoss G L 8=0) {x : V} (hx : x ∈ L) :
    deg G L x=8 ∨ deg G L x=9 := by
  let ds := L.map (deg G L)
  have t := defect_le_sum ds (deg G L x) (List.mem_map.mpr ⟨x,hx,rfl⟩)
  have eq : (ds.map (fun d => OddPage.degreeDefect d 8)).sum = OddPage.degreeLoss G L 8 := by
    simp [ds,OddPage.degreeLoss,List.map_map,Function.comp_def]
  rw [eq,loss] at t
  exact defect_zero_range _ (by omega)

theorem zero_pages_on {G : V → V → Prop} (L : List V) (x y : V)
    (h : ∀ z ∈ L, ¬ Page G x y z) : Lower.pg G L x y=0 := by
  induction L with
  | nil => rfl
  | cons z L ih =>
    have a := h z (by simp)
    have b := ih (fun w hw => h w (by simp [hw]))
    simp [Lower.pg,Lower.cnt,List.countP_cons,a] at b ⊢ <;> assumption

theorem indicator_sum (G : V → V → Prop) (L : List V) (x : V) (c : Nat) :
    sumOn L (fun y => if G x y then c else 0) = c*deg G L x := by
  induction L with
  | nil => simp [sumOn,deg]
  | cons y L ih =>
    by_cases h : G x y <;> simp [sumOn,deg,List.countP_cons,h,Nat.mul_add] at ih ⊢ <;> omega

/-- In the degree-perfect graph every high-high edge has precisely three
low pages and no high page. -/
theorem perfect_high_edge_pages {G : V → V → Prop} {L : List V}
    (len : L.length=17) (sym : ∀ {x y}, G x y → G y x) (nd : L.Nodup)
    (all : ∀ x, x ∈ L) (old : ∀ x y, G x y → Book G 3 x y)
    (loss : OddPage.degreeLoss G L 8=0) {v w : V}
    (hv : 9 ≤ deg G L v) (hw : 9 ≤ deg G L w) (e : G v w) :
    Lower.pg G (part L (fun x => ¬9 ≤ deg G L x)) v w=3 ∧
      Lower.pg G (part L (fun x => 9 ≤ deg G L x)) v w=0 := by
  let H := part L (fun x => 9 ≤ deg G L x)
  let K := part L (fun x => ¬9 ≤ deg G L x)
  have dv : deg G L v=9 := by
    have h := perfect_degree (G := G) loss (all v)
    omega
  have dw : deg G L w=9 := by
    have h := perfect_degree (G := G) loss (all w)
    omega
  obtain ⟨z,p⟩ := (old v w e).1
  have tr := triangle_cap (G := G) len nd old e p.2 (sym p.1)
  have dz : deg G L z=8 := by
    have h := perfect_degree (G := G) loss (all z)
    omega
  have full := (tr.2 (by omega)).1
  have zero : Lower.pg G H v w=0 := by
    apply zero_pages_on H v w
    intro u hu pu
    have r := (part_mem.mp hu).2
    have h := perfect_degree (G := G) loss (all u)
    have du : deg G L u=9 := by omega
    have t := (triangle_cap (G := G) len nd old e pu.2 (sym pu.1)).1
    omega
  have split := page_partition G L (fun x => 9 ≤ deg G L x) v w
  change Lower.pg G H v w+Lower.pg G K v w=Lower.pg G L v w at split
  change Lower.pg G K v w=3 ∧ Lower.pg G H v w=0
  omega

/-- In the degree-perfect regime the high-side induced maximum degree is four.
This actual graph theorem is the core reverse restriction beneath the crown. -/
theorem perfect_high_degree {G : V → V → Prop} {L : List V}
    (len : L.length=17) (sym : ∀ {x y}, G x y → G y x) (nd : L.Nodup)
    (all : ∀ x, x ∈ L) (old : ∀ x y, G x y → Book G 3 x y)
    (loss : OddPage.degreeLoss G L 8=0)
    (v : V) (high : 9 ≤ deg G L v) :
    deg G (part L (fun x => 9 ≤ deg G L x)) v ≤ 4 := by
  let H := part L (fun x => 9 ≤ deg G L x)
  let K := part L (fun x => ¬9 ≤ deg G L x)
  have dv : deg G L v=9 := by
    have h := perfect_degree (G := G) loss (all v)
    omega
  have degreeH (w : V) (hw : w ∈ H) : deg G L w=9 := by
    have r := (part_mem.mp hw).2
    have h := perfect_degree (G := G) loss (all w)
    omega
  have p3 (w : V) (hw : w ∈ H) (e : G v w) : Lower.pg G K v w=3 :=
    (perfect_high_edge_pages (G := G) len sym nd all old loss high (part_mem.mp hw).2 e).1
  have a : sumOn H (fun w => if G v w then Lower.pg G K v w else 0) =
      3*deg G H v := by
    calc
      _ = sumOn H (fun w => if G v w then 3 else 0) := by
        apply sumOn_congr
        intro w hw
        by_cases e : G v w
        · rw [ite_eq_left e,ite_eq_left e,p3 w hw e]
        simp [e]
      _ = _ := indicator_sum G H v 3
  have b : sumOn K (fun u => if G v u then Lower.pg G H v u else 0) ≤
      3*deg G K v := by
    rw [← indicator_sum G K v 3]
    apply sumOn_mono
    intro u _
    by_cases e : G v u
    · rw [ite_eq_left e,ite_eq_left e]
      have cap := page_cap (G := G) nd old e
      have split := page_partition G L (fun x => 9 ≤ deg G L x) v u
      change Lower.pg G H v u+Lower.pg G K v u=Lower.pg G L v u at split
      omega
    simp [e]
  have swap := local_cross_pages G H K v sym
  have split := deg_partition G L (fun x => 9 ≤ deg G L x) v
  change deg G H v+deg G K v=deg G L v at split
  rw [a] at swap
  change deg G H v ≤4
  omega

theorem sumOn_scale (L : List V) (f : V → Nat) (a : Nat) :
    sumOn L (fun x => a*f x) = a*sumOn L f := by
  induction L with
  | nil => simp [sumOn]
  | cons x L ih =>
    simp only [sumOn,List.map_cons,List.sum_cons,Nat.mul_add] at ih ⊢
    rw [ih]

/-- The same-side part of the actual graph's page mass is priced by the
arcs of the two complementary induced subgraphs. -/
theorem same_mass_bound {G : V → V → Prop} {L : List V}
    (nd : L.Nodup) (old : ∀ x y, G x y → Book G 3 x y) (p : V → Prop) :
    Lower.mass G L (fun x y => (if p x ↔ p y then 1 else 0)*Lower.pg G L x y) ≤
      3*(arcs G (part L p)+arcs G (part L (fun x => ¬p x))) := by
  let H := part L p
  let K := part L (fun x => ¬p x)
  let w := fun x y => if G x y then (if p x ↔ p y then 1 else 0)*Lower.pg G L x y else 0
  have part_row (x : V) : sumOn H (w x)+sumOn K (w x)=sumOn L (w x) :=
    sumOn_partition L p (w x)
  have cap (A : List V) (x : V) : sumOn A (w x) ≤ 3*deg G A x := by
    rw [← indicator_sum G A x 3]
    apply sumOn_mono
    intro y _
    by_cases e : G x y
    · have h := page_cap (G := G) nd old e
      by_cases q : p x ↔ p y <;> simp [w,e,q] <;> omega
    simp [w,e]
  have rowH (x : V) (hx : x ∈ H) : sumOn L (w x) ≤ 3*deg G H x := by
    have px := (part_mem.mp hx).2
    have zero : sumOn K (w x)=0 := by
      calc
        _ = sumOn K (fun _ => 0) := by
          apply sumOn_congr
          intro y hy
          have py := (part_mem.mp hy).2
          simp [w,px,py]
        _ = 0 := sumOn_zero K
    have h := part_row x
    rw [zero,Nat.add_zero] at h
    rw [← h]
    exact cap H x
  have rowK (x : V) (hx : x ∈ K) : sumOn L (w x) ≤ 3*deg G K x := by
    have px := (part_mem.mp hx).2
    have zero : sumOn H (w x)=0 := by
      calc
        _ = sumOn H (fun _ => 0) := by
          apply sumOn_congr
          intro y hy
          have py := (part_mem.mp hy).2
          simp [w,px,py]
        _ = 0 := sumOn_zero H
    have h := part_row x
    rw [zero,Nat.zero_add] at h
    rw [← h]
    exact cap K x
  have a := sumOn_mono H (fun x => sumOn L (w x)) (fun x => 3*deg G H x) rowH
  have b := sumOn_mono K (fun x => sumOn L (w x)) (fun x => 3*deg G K x) rowK
  rw [sumOn_scale] at a b
  have z := sumOn_partition L p (fun x => sumOn L (w x))
  change sumOn H (fun x => sumOn L (w x))+sumOn K (fun x => sumOn L (w x)) =
    Lower.mass G L (fun x y => (if p x ↔ p y then 1 else 0)*Lower.pg G L x y) at z
  change sumOn H (fun x => sumOn L (w x)) ≤ 3*arcs G H at a
  change sumOn K (fun x => sumOn L (w x)) ≤ 3*arcs G K at b
  change _ ≤ 3*(arcs G H+arcs G K)
  omega

theorem seventeen_page_floor {G : V → V → Prop} {L : List V}
    (len : L.length=17) (sym : ∀ {x y}, G x y → G y x) (nd : L.Nodup)
    (all : ∀ x, x ∈ L) (old : ∀ x y, G x y → Book G 3 x y)
    (edges : arcs G L=146) : 405 ≤ Lower.mass G L (Lower.pg G L) := by
  have a := OddPage.odd_degree_four_budget (G := G) sym nd old (h := 8)
    (by omega) (by omega)
  rw [len,edges] at a
  have b := Lower.loss_covers_missing (G := G) nd all old
  rw [edges] at b
  omega

theorem flat_upper (L : List V) (f : V → Nat) (c : Nat)
    (le : ∀ x ∈ L, f x≤c) (eq : sumOn L f=L.length*c)
    (x : V) (hx : x ∈ L) : f x=c := by
  induction L with
  | nil => simp at hx
  | cons y L ih =>
    have a := le y (by simp)
    have ll (z : V) (hz : z ∈ L) := le z (by simp [hz])
    have b := sumOn_mono L f (fun _ => c) ll
    rw [sumOn_const] at b
    change f y+sumOn L f=(L.length+1)*c at eq
    rw [Nat.add_mul,Nat.one_mul] at eq
    have dy : f y=c := by omega
    have tail : sumOn L f=L.length*c := by omega
    rcases List.mem_cons.mp hx with rfl|h
    · exact dy
    exact ih ll tail h

/-- The degree-perfect graph has exactly the regular ten-node high core and
an isolated low vertex required by the crown classification. -/
theorem perfect_core_shape {G : V → V → Prop} {L : List V}
    (len : L.length=17) (sym : ∀ {x y}, G x y → G y x) (nd : L.Nodup)
    (all : ∀ x, x ∈ L) (old : ∀ x y, G x y → Book G 3 x y)
    (edges : arcs G L=146) (loss : OddPage.degreeLoss G L 8=0) :
    let H := part L (fun x => 9 ≤ deg G L x)
    let K := part L (fun x => ¬9 ≤ deg G L x)
    H.length=10 ∧ K.length=7 ∧ arcs G H=40 ∧ arcs G K=6 ∧
      (∀ x ∈ H, deg G H x=4) ∧ ∃ u ∈ K, deg G K u=0 := by
  let H := part L (fun x => 9 ≤ deg G L x)
  let K := part L (fun x => ¬9 ≤ deg G L x)
  have hd (x : V) (hx : x ∈ H) : deg G L x=9 := by
    have r := (part_mem.mp hx).2
    have h := perfect_degree (G := G) loss (all x)
    omega
  have kd (x : V) (hx : x ∈ K) : deg G L x=8 := by
    have r := (part_mem.mp hx).2
    have h := perfect_degree (G := G) loss (all x)
    omega
  have cH : sumOn H (deg G L)=H.length*9 := by
    rw [← sumOn_const H 9]
    exact sumOn_congr H _ _ hd
  have cK : sumOn K (deg G L)=K.length*8 := by
    rw [← sumOn_const K 8]
    exact sumOn_congr K _ _ kd
  have ee := sumOn_partition L (fun x => 9 ≤ deg G L x) (deg G L)
  change sumOn H (deg G L)+sumOn K (deg G L)=arcs G L at ee
  rw [cH,cK,edges] at ee
  have ll := sumOn_partition L (fun x => 9 ≤ deg G L x) (fun _ => 1)
  change sumOn H (fun _ => 1)+sumOn K (fun _ => 1)=sumOn L (fun _ => 1) at ll
  rw [sumOn_const,sumOn_const,sumOn_const,len] at ll
  have hlen : H.length=10 := by omega
  have klen : K.length=7 := by omega
  have h4 (x : V) (hx : x ∈ H) : deg G H x≤4 :=
    perfect_high_degree (G := G) len sym nd all old loss x (part_mem.mp hx).2
  have hm := sumOn_mono H (deg G H) (fun _ => 4) h4
  rw [sumOn_const,hlen] at hm
  change arcs G H≤40 at hm
  have cut := cut_balance G L (fun x => 9 ≤ deg G L x) sym
  change sumOn H (deg G L)=arcs G H+sumOn H (deg G K) ∧
    sumOn K (deg G L)=arcs G K+sumOn H (deg G K) ∧
    2*sumOn H (deg G L)≤arcs G L+arcs G H at cut
  rw [cH,cK,hlen,klen] at cut
  have t := seventeen_page_floor (G := G) len sym nd all old edges
  have ch := Lower.triangle_binary_charge G L sym (fun x => 9 ≤ deg G L x)
  have sb := same_mass_bound (G := G) nd old (fun x => 9 ≤ deg G L x)
  change _ ≤ 3*(arcs G H+arcs G K) at sb
  have eh : arcs G H=40 := by omega
  have ek : arcs G K=6 := by omega
  have reg (x : V) (hx : x ∈ H) : deg G H x=4 :=
    flat_upper H (deg G H) 4 h4 (by change arcs G H=H.length*4; rw [eh,hlen]) x hx
  have iso : ∃ u ∈ K, deg G K u=0 := by
    apply Classical.byContradiction
    intro neg
    have z (u : V) (hu : u ∈ K) : 1 ≤ deg G K u := by
      by_cases q : deg G K u=0
      · exact False.elim (neg ⟨u,hu,q⟩)
      omega
    have v := sumOn_mono K (fun _ => 1) (deg G K) z
    change sumOn K (fun _ => 1)≤arcs G K at v
    rw [sumOn_const,klen,ek] at v
    omega
  exact ⟨hlen,klen,eh,ek,reg,iso⟩

theorem part_length (L : List V) (p : V → Prop) :
    (part L p).length=Lower.cnt L p := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    by_cases h : p x <;> simp [part,Lower.cnt,List.filter_cons,List.countP_cons,h] at ih ⊢ <;> omega

theorem part_nodup {L : List V} (nd : L.Nodup) (p : V → Prop) :
    (part L p).Nodup := by
  induction L with
  | nil => simp [part]
  | cons x L ih =>
    obtain ⟨ne,tail⟩ := List.nodup_cons.mp nd
    have a := ih tail
    by_cases h : p x
    · have n : x ∉ part L p := fun m => ne (part_mem.mp m).1
      change (part (x::L) p).Nodup
      unfold part at a n ⊢
      simp [List.filter_cons,h,a,n]
    simpa [part,List.filter_cons,h] using a

theorem subset_length {A B : List V} (nd : A.Nodup)
    (sub : ∀ x ∈ A, x ∈ B) : A.length≤B.length := by
  have h := Lower.cover (p := fun _ => True) A B nd (fun x hx _ => sub x hx)
  have one (T : List V) : Lower.cnt T (fun _ => True)=T.length := by
    induction T with
    | nil => rfl
    | cons x T ih => simp [Lower.cnt,List.countP_cons] at ih ⊢ <;> omega
  rw [one A] at h
  exact h

theorem filter_degree_length (G : V → V → Prop) (L : List V) (x : V) :
    (part L (G x)).length=deg G L x := part_length L (G x)

theorem part_lengths (L : List V) (p : V → Prop) :
    (part L p).length+(part L (fun x => ¬p x)).length=L.length := by
  have h := sumOn_partition L p (fun _ => 1)
  rw [sumOn_const,sumOn_const,sumOn_const] at h
  simp at h ⊢ <;> assumption

theorem indep_dom_missing {G : V → V → Prop} {L : List V}
    (len : L.length=17) (sym : ∀ {x y}, G x y → G y x) (nd : L.Nodup)
    (all : ∀ x, x ∈ L) (old : ∀ x y, G x y → Book G 3 x y)
    (edges : arcs G L=146) (loss : OddPage.degreeLoss G L 8=0)
    (u : V) (low : deg G L u≤8) :
    let H := part L (fun x => 9 ≤ deg G L x)
    let K := part L (fun x => ¬9 ≤ deg G L x)
    let M := part H (fun x => ¬G u x)
    M.length=2+deg G K u ∧
      (∀ x ∈ M, ∀ y ∈ M, ¬G x y) ∧
      (∀ x ∈ H, x ∉ M → ∃ y ∈ M, G x y) := by
  let H := part L (fun x => 9 ≤ deg G L x)
  let K := part L (fun x => ¬9 ≤ deg G L x)
  let M := part H (fun x => ¬G u x)
  obtain ⟨hl,kl,_,_,reg,_⟩ := perfect_core_shape (G := G) len sym nd all old edges loss
  change H.length=10 at hl
  change K.length=7 at kl
  change ∀ x ∈ H, deg G H x=4 at reg
  have hu : u ∈ K := part_mem.mpr ⟨all u,by omega⟩
  have du : deg G L u=8 := by
    have h := perfect_degree (G := G) loss (all u)
    omega
  have hkdeg (x : V) (hx : x ∈ H) : deg G K x=5 := by
    have a := deg_partition G L (fun x => 9 ≤ deg G L x) x
    change deg G H x+deg G K x=deg G L x at a
    have b := reg x hx
    have r := (part_mem.mp hx).2
    have h := perfect_degree (G := G) loss (all x)
    omega
  have size : M.length=2+deg G K u := by
    have a := part_lengths H (G u)
    rw [filter_degree_length] at a
    change deg G H u+M.length=H.length at a
    have b := deg_partition G L (fun x => 9 ≤ deg G L x) u
    change deg G H u+deg G K u=deg G L u at b
    omega
  refine ⟨size,?_,?_⟩
  · intro x hx y hy e
    obtain ⟨xh,xu⟩ := part_mem.mp hx
    obtain ⟨yh,yu⟩ := part_mem.mp hy
    have xhigh := (part_mem.mp xh).2
    have yhigh := (part_mem.mp yh).2
    have p := (perfect_high_edge_pages (G := G) len sym nd all old loss xhigh yhigh e).1
    change Lower.pg G K x y=3 at p
    have a := degree_pair_eq G K x y
    rw [hkdeg x xh,hkdeg y yh,kl,p] at a
    have z : Lower.slack G K x y=0 := by omega
    have bad : ¬G x u ∧ ¬G y u := ⟨fun r => xu (sym r),fun r => yu (sym r)⟩
    let C := part K (fun t => ¬G x t ∧ ¬G y t)
    have cl : C.length=0 := by
      change (part K (fun t => ¬G x t ∧ ¬G y t)).length=0
      rw [part_length]
      exact z
    have mem : u ∈ C := part_mem.mpr ⟨hu,bad⟩
    have emp : C=[] := by simpa using cl
    rw [emp] at mem
    simp at mem
  · intro x hx missing
    have ux : G u x := by
      apply Classical.byContradiction
      intro h
      exact missing (part_mem.mpr ⟨hx,h⟩)
    apply Classical.byContradiction
    intro no
    have support (y : V) (hy : y ∈ H) (e : G x y) : G u y := by
      apply Classical.byContradiction
      intro h
      exact no ⟨y,part_mem.mpr ⟨hy,h⟩,e⟩
    have a : Lower.pg G H u x=deg G H x := by
      rw [page_sumOn,deg_sumOn]
      apply sumOn_congr
      intro y hy
      by_cases e : G x y
      · simp [Page,e,support y hy e]
      simp [Page,e]
    have cap := page_cap (G := G) nd old ux
    have b := page_partition G L (fun x => 9 ≤ deg G L x) u x
    change Lower.pg G H u x+Lower.pg G K u x=Lower.pg G L u x at b
    have r := reg x hx
    omega

theorem part_length_congr (L : List V) {p q : V → Prop}
    (h : ∀ x ∈ L, p x ↔ q x) : (part L p).length=(part L q).length := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    have a := h x (by simp)
    have b := ih (fun y hy => h y (by simp [hy]))
    by_cases e : p x
    · have f := a.mp e
      simp [part,List.filter_cons,e,f] at b ⊢ <;> omega
    have f : ¬q x := fun t => e (a.mpr t)
    simp [part,List.filter_cons,e,f] at b ⊢ <;> omega

theorem part_or_length (L : List V) (p q : V → Prop)
    (dis : ∀ x ∈ L, ¬(p x ∧ q x)) :
    (part L (fun x => p x ∨ q x)).length=(part L p).length+(part L q).length := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    have a := dis x (by simp)
    have b := ih (fun y hy => dis y (by simp [hy]))
    by_cases hp : p x
    · have hq : ¬q x := fun t => a ⟨hp,t⟩
      simp [part,List.filter_cons,hp,hq] at b ⊢ <;> omega
    by_cases hq : q x <;>
      simp [part,List.filter_cons,hp,hq] at b ⊢ <;> omega

theorem member_length_pos {A : List V} {x : V} (hx : x ∈ A) : 0<A.length := by
  cases A with
  | nil => simp at hx
  | cons y A => simp

theorem member_of_length_pos {A : List V} (h : 0<A.length) : ∃ x, x ∈ A := by
  cases A with
  | nil => simp at h
  | cons x A => exact ⟨x,by simp⟩

theorem singleton_part_length {H : List V} (nd : H.Nodup) {x : V}
    (hx : x ∈ H) : (part H (fun y => y=x)).length=1 := by
  have a : (part H (fun y => y=x)).length≤[x].length :=
    subset_length (part_nodup nd _) (fun y hy => by simp [(part_mem.mp hy).2])
  have m : x ∈ part H (fun y => y=x) := part_mem.mpr ⟨hx,rfl⟩
  have b := member_length_pos m
  simp at a
  omega

theorem pair_part_length {H : List V} (nd : H.Nodup) {x y : V}
    (hx : x ∈ H) (hy : y ∈ H) (ne : x≠y) :
    (part H (fun z => z=x ∨ z=y)).length=2 := by
  rw [part_or_length H (fun z => z=x) (fun z => z=y)]
  · rw [singleton_part_length nd hx,singleton_part_length nd hy]
  intro z _ both
  exact ne (both.1.symm.trans both.2)

theorem deg_zero_on {G : V → V → Prop} (A : List V) (x : V)
    (h : ∀ y ∈ A, ¬G x y) : deg G A x=0 := by
  rw [deg_sumOn]
  calc
    _ = sumOn A (fun _ => 0) := by
      apply sumOn_congr
      intro y hy
      simp [h y hy]
    _ = _ := sumOn_zero A

/-- An intrinsic crown partition: a 4-regular triangle-free graph on ten
vertices with a dominating nonadjacent pair is K5,5 minus a perfect matching,
expressed here by its two independent sides and one missing cross neighbor. -/
theorem crown_partition {G : V → V → Prop} {H : List V} {x y : V}
    (nd : H.Nodup) (hlen : H.length=10)
    (irr : ∀ z, ¬G z z) (sym : ∀ {a b}, G a b → G b a)
    (reg : ∀ z ∈ H, deg G H z=4)
    (free : ∀ a ∈ H, ∀ b ∈ H, ∀ c ∈ H, G a b → G b c → ¬G c a)
    (hx : x ∈ H) (hy : y ∈ H) (ne : x≠y) (no : ¬G x y)
    (dom : ∀ z ∈ H, z≠x → z≠y → G z x ∨ G z y) :
    let p := fun z => z=x ∨ G y z
    let A := part H p
    let B := part H (fun z => ¬p z)
    A.length=5 ∧ B.length=5 ∧
      (∀ a ∈ A, ∀ b ∈ A, ¬G a b) ∧ (∀ a ∈ B, ∀ b ∈ B, ¬G a b) ∧
      (∀ a ∈ A, (part B (fun b => ¬G a b)).length=1) ∧
      (∀ b ∈ B, (part A (fun a => ¬G b a)).length=1) := by
  let p := fun z => z=x ∨ G y z
  let A := part H p
  let B := part H (fun z => ¬p z)
  have nyx : ¬G y x := fun e => no (sym e)
  have slack : Lower.slack G H x y=2 := by
    unfold Lower.slack
    rw [←part_length]
    calc
      _ = (part H (fun z => z=x ∨ z=y)).length := by
        apply part_length_congr
        intro z hz
        constructor
        · intro a
          by_cases xx : z=x
          · exact Or.inl xx
          by_cases yy : z=y
          · exact Or.inr yy
          rcases dom z hz xx yy with e|e
          · exact False.elim (a.1 (sym e))
          exact False.elim (a.2 (sym e))
        intro a
        rcases a with rfl|rfl
        · exact ⟨irr _,nyx⟩
        exact ⟨no,irr _⟩
      _ = 2 := pair_part_length nd hx hy ne
  have page : Lower.pg G H x y=0 := by
    have a := degree_pair_eq G H x y
    rw [reg x hx,reg y hy,hlen,slack] at a
    omega
  have dis (z : V) (hz : z ∈ H) : ¬(G x z ∧ G y z) := by
    have k := List.countP_eq_zero.mp (show H.countP (fun t => decide (Page G x y t))=0 from page)
    intro both
    have e : Page G x y z := both
    simpa [e] using k z hz
  have al : A.length=5 := by
    change (part H (fun z => z=x ∨ G y z)).length=5
    rw [part_or_length H (fun z => z=x) (G y)]
    · rw [singleton_part_length nd hx,filter_degree_length,reg y hy]
    intro z _ both
    exact nyx (both.1 ▸ both.2)
  have bl : B.length=5 := by
    have h := part_lengths H p
    change A.length+B.length=H.length at h
    omega
  have bmem (z : V) (hz : z ∈ H) : z ∈ B ↔ z=y ∨ G x z := by
    constructor
    · intro hzB
      have q := (part_mem.mp hzB).2
      by_cases zy : z=y
      · exact Or.inl zy
      have zx : z≠x := fun e => q (Or.inl e)
      rcases dom z hz zx zy with e|e
      · exact Or.inr (sym e)
      exact False.elim (q (Or.inr (sym e)))
    intro h
    apply part_mem.mpr
    refine ⟨hz,?_⟩
    intro q
    rcases h with hyz|e
    · subst z
      rcases q with q|q
      · exact ne q.symm
      exact irr _ q
    rcases q with q|q
    · subst z
      exact irr _ e
    exact dis z hz ⟨e,q⟩
  have indepA (a : V) (ha : a ∈ A) (b : V) (hb : b ∈ A) : ¬G a b := by
    obtain ⟨ha,ap⟩ := part_mem.mp ha
    obtain ⟨hb,bp⟩ := part_mem.mp hb
    intro e
    rcases ap with ap|ap
    · subst a
      rcases bp with bp|bp
      · subst b
        exact irr _ e
      exact dis b hb ⟨e,bp⟩
    rcases bp with bp|bp
    · subst b
      exact dis a ha ⟨sym e,ap⟩
    exact free y hy a ha b hb ap e (sym bp)
  have indepB (a : V) (ha : a ∈ B) (b : V) (hb : b ∈ B) : ¬G a b := by
    have ah := (part_mem.mp ha).1
    have bh := (part_mem.mp hb).1
    have ap := (bmem a ah).mp ha
    have bp := (bmem b bh).mp hb
    intro e
    rcases ap with ap|ap
    · subst a
      rcases bp with bp|bp
      · subst b
        exact irr _ e
      exact dis b bh ⟨bp,e⟩
    rcases bp with bp|bp
    · subst b
      exact dis a ah ⟨ap,sym e⟩
    exact free x hx a ah b bh ap e (sym bp)
  have missA (a : V) (ha : a ∈ A) : (part B (fun b => ¬G a b)).length=1 := by
    have zero := deg_zero_on A a (indepA a ha)
    have split := deg_partition G H p a
    change deg G A a+deg G B a=deg G H a at split
    have r := reg a (part_mem.mp ha).1
    have k := part_lengths B (G a)
    rw [filter_degree_length] at k
    omega
  have missB (b : V) (hb : b ∈ B) : (part A (fun a => ¬G b a)).length=1 := by
    have zero := deg_zero_on B b (indepB b hb)
    have split := deg_partition G H p b
    change deg G A b+deg G B b=deg G H b at split
    have r := reg b (part_mem.mp hb).1
    have k := part_lengths A (G b)
    rw [filter_degree_length] at k
    omega
  exact ⟨al,bl,indepA,indepB,missA,missB⟩

/-- Boundary equality signatures of the crown: independent dominating
sets are precisely of cardinality two or five. -/
theorem crown_signature {G : V → V → Prop} {H M : List V} (p : V → Prop)
    (ndH : H.Nodup) (ndM : M.Nodup) (sub : ∀ x ∈ M, x ∈ H)
    (indep : ∀ x ∈ M, ∀ y ∈ M, ¬G x y)
    (dom : ∀ x ∈ H, x ∉ M → ∃ y ∈ M, G x y)
    (a5 : (part H p).length=5) (b5 : (part H (fun x => ¬p x)).length=5)
    (ia : ∀ a ∈ part H p, ∀ b ∈ part H p, ¬G a b)
    (ib : ∀ a ∈ part H (fun x => ¬p x), ∀ b ∈ part H (fun x => ¬p x), ¬G a b)
    (ma : ∀ a ∈ part H p, (part (part H (fun x => ¬p x)) (fun b => ¬G a b)).length=1)
    (mb : ∀ b ∈ part H (fun x => ¬p x), (part (part H p) (fun a => ¬G b a)).length=1) :
    M.length=2 ∨ M.length=5 := by
  let A := part H p
  let B := part H (fun x => ¬p x)
  let MA := part M p
  let MB := part M (fun x => ¬p x)
  change A.length=5 at a5
  change B.length=5 at b5
  have lengths := part_lengths M p
  change MA.length+MB.length=M.length at lengths
  by_cases aa : 0<MA.length
  · by_cases bb : 0<MB.length
    · obtain ⟨a,ha⟩ := member_of_length_pos aa
      obtain ⟨b,hb⟩ := member_of_length_pos bb
      have am := (part_mem.mp ha).1
      have bm := (part_mem.mp hb).1
      have aA : a ∈ A := part_mem.mpr ⟨sub a am,(part_mem.mp ha).2⟩
      have bB : b ∈ B := part_mem.mpr ⟨sub b bm,(part_mem.mp hb).2⟩
      have a1 : MA.length≤1 := by
        have q : MA.length≤(part A (fun x => ¬G b x)).length :=
          subset_length (part_nodup ndM _) (fun z hz => by
            obtain ⟨zm,zp⟩ := part_mem.mp hz
            exact part_mem.mpr ⟨part_mem.mpr ⟨sub z zm,zp⟩,indep b bm z zm⟩)
        rw [mb b bB] at q
        exact q
      have b1 : MB.length≤1 := by
        have q : MB.length≤(part B (fun x => ¬G a x)).length :=
          subset_length (part_nodup ndM _) (fun z hz => by
            obtain ⟨zm,zp⟩ := part_mem.mp hz
            exact part_mem.mpr ⟨part_mem.mpr ⟨sub z zm,zp⟩,indep a am z zm⟩)
        rw [ma a aA] at q
        exact q
      exact Or.inl (by omega)
    · have inA (z : V) (hz : z ∈ M) : z ∈ A := by
        apply part_mem.mpr
        refine ⟨sub z hz,?_⟩
        apply Classical.byContradiction
        intro h
        have q : z ∈ MB := part_mem.mpr ⟨hz,h⟩
        exact bb (member_length_pos q)
      have subMA (z : V) (hz : z ∈ A) : z ∈ M := by
        apply Classical.byContradiction
        intro h
        obtain ⟨w,wm,e⟩ := dom z (part_mem.mp hz).1 h
        exact ia z hz w (inA w wm) e
      have c := subset_length ndM inA
      have d := subset_length (part_nodup ndH _) subMA
      change M.length≤A.length at c
      change A.length≤M.length at d
      rw [a5] at c d
      exact Or.inr (by omega)
  · have inB (z : V) (hz : z ∈ M) : z ∈ B := by
      apply part_mem.mpr
      refine ⟨sub z hz,?_⟩
      intro h
      have q : z ∈ MA := part_mem.mpr ⟨hz,h⟩
      exact aa (member_length_pos q)
    have subMB (z : V) (hz : z ∈ B) : z ∈ M := by
      apply Classical.byContradiction
      intro h
      obtain ⟨w,wm,e⟩ := dom z (part_mem.mp hz).1 h
      exact ib z hz w (inB w wm) e
    have c := subset_length ndM inB
    have d := subset_length (part_nodup ndH _) subMB
    change M.length≤B.length at c
    change B.length≤M.length at d
    rw [b5] at c d
    exact Or.inr (by omega)

theorem length_two_list {A : List V} (h : A.length=2) :
    ∃ x y, A=[x,y] := by
  cases A with
  | nil => simp at h
  | cons x A =>
    cases A with
    | nil => simp at h
    | cons y A =>
      cases A with
      | nil => exact ⟨x,y,rfl⟩
      | cons z A => simp at h

/-- Full graph-derived exclusion of the degree-perfect profile at n=17. -/
theorem no_perfect_profile {G : V → V → Prop} {L : List V}
    (len : L.length=17) (sym : ∀ {x y}, G x y → G y x) (nd : L.Nodup)
    (all : ∀ x, x ∈ L) (irr : ∀ x, ¬G x x)
    (old : ∀ x y, G x y → Book G 3 x y)
    (edges : arcs G L=146) (loss : OddPage.degreeLoss G L 8=0) : False := by
  let H := part L (fun x => 9 ≤ deg G L x)
  let K := part L (fun x => ¬9 ≤ deg G L x)
  obtain ⟨hl,kl,_,ek,reg,u0,hu0,iso⟩ :=
    perfect_core_shape (G := G) len sym nd all old edges loss
  change H.length=10 at hl
  change K.length=7 at kl
  change arcs G K=6 at ek
  change ∀ x ∈ H, deg G H x=4 at reg
  change u0 ∈ K at hu0
  change deg G K u0=0 at iso
  have low0 : deg G L u0≤8 := by
    have a := (part_mem.mp hu0).2
    omega
  let M0 := part H (fun x => ¬G u0 x)
  obtain ⟨ml,mi,md⟩ := indep_dom_missing (G := G) len sym nd all old edges loss u0 low0
  change M0.length=2+deg G K u0 at ml
  change ∀ x ∈ M0, ∀ y ∈ M0, ¬G x y at mi
  change ∀ x ∈ H, x ∉ M0 → ∃ y ∈ M0, G x y at md
  have ndH : H.Nodup := part_nodup nd _
  have ndK : K.Nodup := part_nodup nd _
  have ndM : M0.Nodup := part_nodup ndH _
  obtain ⟨x,y,xy⟩ := length_two_list (show M0.length=2 by omega)
  have xm : x ∈ M0 := by rw [xy]; simp
  have ym : y ∈ M0 := by rw [xy]; simp
  have xh := (part_mem.mp xm).1
  have yh := (part_mem.mp ym).1
  have ne : x≠y := by rw [xy] at ndM; simpa using ndM
  have no := mi x xm y ym
  have free (a : V) (ha : a ∈ H) (b : V) (hb : b ∈ H) (c : V) (hc : c ∈ H)
      (e : G a b) (f : G b c) : ¬G c a := by
    intro g
    have a := (part_mem.mp ha).2
    have b := (part_mem.mp hb).2
    have c := (part_mem.mp hc).2
    have t := (triangle_cap (G := G) len nd old e f g).1
    omega
  have dom (z : V) (hz : z ∈ H) (zx : z≠x) (zy : z≠y) : G z x ∨ G z y := by
    have zm : z ∉ M0 := by rw [xy]; simp [zx,zy]
    obtain ⟨w,wm,e⟩ := md z hz zm
    rw [xy] at wm
    simp at wm
    rcases wm with rfl|rfl
    · exact Or.inl e
    exact Or.inr e
  have crown := crown_partition (G := G) ndH hl irr sym reg free xh yh ne no dom
  let p := fun z => z=x ∨ G y z
  let A := part H p
  let B := part H (fun z => ¬p z)
  change A.length=5 ∧ B.length=5 ∧
      (∀ a ∈ A, ∀ b ∈ A, ¬G a b) ∧ (∀ a ∈ B, ∀ b ∈ B, ¬G a b) ∧
      (∀ a ∈ A, (part B (fun b => ¬G a b)).length=1) ∧
      (∀ b ∈ B, (part A (fun a => ¬G b a)).length=1) at crown
  obtain ⟨a5,b5,ia,ib,ma,mb⟩ := crown
  have kdeg (u : V) (hu : u ∈ K) : deg G K u=0 ∨ deg G K u=3 := by
    let M := part H (fun z => ¬G u z)
    have low : deg G L u≤8 := by
      have a := (part_mem.mp hu).2
      omega
    obtain ⟨ml,mi,md⟩ := indep_dom_missing (G := G) len sym nd all old edges loss u low
    change M.length=2+deg G K u at ml
    change ∀ a ∈ M, ∀ b ∈ M, ¬G a b at mi
    change ∀ a ∈ H, a ∉ M → ∃ b ∈ M, G a b at md
    have sub (z : V) (hz : z ∈ M) : z ∈ H := (part_mem.mp hz).1
    have c := crown_signature (G := G) p ndH (part_nodup ndH _) sub mi md a5 b5 ia ib ma mb
    change M.length=2 ∨ M.length=5 at c
    omega
  let P := part K (fun u => deg G K u=3)
  let Q := part K (fun u => ¬deg G K u=3)
  have split := sumOn_partition K (fun u => deg G K u=3) (deg G K)
  change sumOn P (deg G K)+sumOn Q (deg G K)=arcs G K at split
  have pp : sumOn P (deg G K)=P.length*3 := by
    rw [←sumOn_const P 3]
    apply sumOn_congr
    intro z hz
    exact (part_mem.mp hz).2
  have qq : sumOn Q (deg G K)=0 := by
    rw [←sumOn_zero Q]
    apply sumOn_congr
    intro z hz
    have h := kdeg z (part_mem.mp hz).1
    have n := (part_mem.mp hz).2
    omega
  rw [pp,qq,ek] at split
  have size : P.length=2 := by omega
  obtain ⟨u,up⟩ := member_of_length_pos (show 0<P.length by omega)
  have uk := (part_mem.mp up).1
  have du := (part_mem.mp up).2
  have support (v : V) (vk : v ∈ K) (e : G u v) : v ∈ P := by
    have yes : deg G K v≠0 := by
      intro h
      have no := List.countP_eq_zero.mp (show K.countP (fun z => decide (G v z))=0 from h)
      simpa [sym e] using no u uk
    have d := kdeg v vk
    exact part_mem.mpr ⟨vk,by omega⟩
  have c := Lower.cover K P ndK support
  change deg G K u≤P.length at c
  omega

theorem degree_part_count (L : List V) (f : V → Nat) (k : Nat) :
    (part L (fun x => f x=k)).length=num (L.map f) k := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    by_cases h : f x=k <;>
      simp [part,num,List.filter_cons,List.countP_cons,h] at ih ⊢ <;> omega

theorem page_comm (G : V → V → Prop) (L : List V) (x y : V) :
    Lower.pg G L x y=Lower.pg G L y x := by
  rw [page_sumOn,page_sumOn]
  apply sumOn_congr
  intro z _
  simp [Page,and_comm]

theorem page_positive {G : V → V → Prop} {L : List V}
    (all : ∀ x, x ∈ L) {x y : V} {b : Nat} (book : Book G b x y) :
    0<Lower.pg G L x y := by
  obtain ⟨⟨z,hz⟩,_,_,_⟩ := book
  apply Nat.pos_of_ne_zero
  intro he
  have no := List.countP_eq_zero.mp (show L.countP (fun t => decide (Page G x y t))=0 from he)
  simpa [hz] using no z (all z)

theorem sumOn_part_le (L : List V) (p : V → Prop) (f : V → Nat) :
    sumOn (part L p) f≤sumOn L f := by
  have h := sumOn_partition L p f
  omega

theorem sumOn_disjoint (L : List V) (p q : V → Prop) (f : V → Nat)
    (dis : ∀ x ∈ L, ¬(p x ∧ q x)) :
    sumOn (part L p) f+sumOn (part L q) f≤sumOn L f := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons x L ih =>
    have a := dis x (by simp)
    have b := ih (fun y hy => dis y (by simp [hy]))
    by_cases e : p x
    · have f : ¬q x := fun t => a ⟨e,t⟩
      simp [part,sumOn,List.filter_cons,e,f] at b ⊢ <;> omega
    by_cases h : q x <;> simp [part,sumOn,List.filter_cons,e,h] at b ⊢ <;> omega

/-- Each edge between two disjoint classes with one or two pages spends four
units of the oriented cap-three page loss (two in each orientation). -/
theorem loss_ge_cross {G : V → V → Prop} {L : List V}
    (sym : ∀ {x y}, G x y → G y x) (p q : V → Prop)
    (dis : ∀ x ∈ L, ¬(p x ∧ q x))
    (cap : ∀ x ∈ part L p, ∀ y ∈ part L q, G x y →
      1≤Lower.pg G L x y ∧ Lower.pg G L x y≤2) :
    4*sumOn (part L p) (deg G (part L q)) ≤ Lower.loss G L 3 := by
  let A := part L p
  let B := part L q
  let w := fun x y => if G x y then (3-Lower.pg G L x y)*Lower.pg G L x y else 0
  have price (k : Nat) (lo : 1≤k) (hi : k≤2) : 2≤(3-k)*k := by
    have h : k=1 ∨ k=2 := by omega
    rcases h with rfl|rfl <;> decide
  have rowA (x : V) (hx : x ∈ A) : 2*deg G B x≤sumOn L (w x) := by
    rw [←indicator_sum G B x 2]
    apply Nat.le_trans _ (sumOn_part_le L q (w x))
    apply sumOn_mono
    intro y hy
    by_cases e : G x y
    · have c := cap x hx y hy e
      simp only [w,e,ite_true]
      exact price _ c.1 c.2
    simp [w,e]
  have rowB (x : V) (hx : x ∈ B) : 2*deg G A x≤sumOn L (w x) := by
    rw [←indicator_sum G A x 2]
    apply Nat.le_trans _ (sumOn_part_le L p (w x))
    apply sumOn_mono
    intro y hy
    by_cases e : G x y
    · have c := cap y hy x hx (sym e)
      rw [page_comm G L y x] at c
      simp only [w,e,ite_true]
      exact price _ c.1 c.2
    simp [w,e]
  have a := sumOn_mono A (fun x => 2*deg G B x) (fun x => sumOn L (w x)) rowA
  have b := sumOn_mono B (fun x => 2*deg G A x) (fun x => sumOn L (w x)) rowB
  rw [sumOn_scale] at a b
  have swap := cross_swap G B A sym
  rw [swap] at b
  have t := sumOn_disjoint L p q (fun x => sumOn L (w x)) dis
  change sumOn A (fun x => sumOn L (w x))+sumOn B (fun x => sumOn L (w x))≤
    Lower.loss G L 3 at t
  change 4*sumOn A (deg G B)≤Lower.loss G L 3
  omega

/-- Actual mixed 7/10 profile price. Degree-ten vertices must pay for their
degree-nine neighbors because their triangles have third degree at most seven. -/
theorem mixed_ten_loss {G : V → V → Prop} {L : List V}
    (len : L.length=17) (sym : ∀ {x y}, G x y → G y x) (nd : L.Nodup)
    (all : ∀ x, x ∈ L) (old : ∀ x y, G x y → Book G 3 x y)
    (edges : arcs G L=146)
    (no6 : num (L.map (deg G L)) 6=0)
    (no11 : num (L.map (deg G L)) 11=0)
    (few7 : num (L.map (deg G L)) 7≤2) :
    let ds := L.map (deg G L)
    4*(num ds 10*(10-(num ds 7+num ds 8))) ≤ Lower.loss G L 3 := by
  let d := deg G L
  let ds := L.map d
  let A := part L (fun x => d x=10)
  let B := part L (fun x => d x=9)
  let C := part L (fun x => d x≤8)
  let D := part L (fun x => ¬d x=9)
  have range (x : V) : 7≤d x ∧ d x≤10 := by
    have h := graph_degree_range (G := G) len sym nd old edges x (all x)
    change 6≤d x ∧ d x≤11 at h
    have mem := profile_nonzero (f := d) (all x)
    by_cases a : d x=6
    · rw [a] at mem
      change num ds 6=0 at no6
      change 0<num ds 6 at mem
      omega
    by_cases a : d x=11
    · rw [a] at mem
      change num ds 11=0 at no11
      change 0<num ds 11 at mem
      omega
    omega
  have cl : C.length=num ds 7+num ds 8 := by
    change (part L (fun x => d x≤8)).length=_
    calc
      _ = (part L (fun x => d x=7 ∨ d x=8)).length := by
        apply part_length_congr
        intro x _
        have h := range x
        omega
      _ = (part L (fun x => d x=7)).length+(part L (fun x => d x=8)).length :=
        part_or_length L _ _ (fun x _ hh => by omega)
      _ = _ := by rw [degree_part_count,degree_part_count]
  have al : A.length=num ds 10 := degree_part_count L d 10
  have noheavy (x y : V) (dx : d x=10) (dy : d y=10) : ¬G x y := by
    intro e
    obtain ⟨z,p⟩ := (old x y e).1
    have h := (heavy_pair_page (G := G) len nd sym old e p).2
    change 10 ≤ d x → 10 ≤ d y → deg G L z≤6 at h
    have v := h (by omega) (by omega)
    have r := range z
    change 7≤deg G L z ∧ deg G L z≤10 at r
    omega
  have cap (x : V) (hx : x ∈ A) (y : V) (hy : y ∈ B) (e : G x y) :
      1≤Lower.pg G L x y ∧ Lower.pg G L x y≤2 := by
    have dx := (part_mem.mp hx).2
    have dy := (part_mem.mp hy).2
    have pos := page_positive all (old x y e)
    have sub (z : V) (_ : z ∈ L) (pz : Page G x y z) :
        z ∈ part L (fun v => d v=7) := by
      have h := (heavy_pair_page (G := G) len nd sym old e pz).1
      change 10 ≤ d x → 9 ≤ d y → deg G L z≤7 at h
      have v := h (by omega) (by omega)
      change d z≤7 at v
      have r := range z
      exact part_mem.mpr ⟨all z,by omega⟩
    have n := Lower.cover L (part L (fun v => d v=7)) nd sub
    change Lower.pg G L x y≤_ at n
    rw [degree_part_count] at n
    change Lower.pg G L x y≤num ds 7 at n
    change num ds 7≤2 at few7
    omega
  have lower (x : V) (hx : x ∈ A) : 10-(num ds 7+num ds 8) ≤ deg G B x := by
    have dx := (part_mem.mp hx).2
    have sub (y : V) (hy : y ∈ D) (e : G x y) : y ∈ C := by
      have dy := (part_mem.mp hy).2
      have r := range y
      have ne : d y≠10 := fun h => noheavy x y dx h e
      exact part_mem.mpr ⟨all y,by omega⟩
    have a := Lower.cover D C (part_nodup nd _) sub
    change deg G D x≤C.length at a
    have b := deg_partition G L (fun y => d y=9) x
    change deg G B x+deg G D x=d x at b
    omega
  have sum := sumOn_mono A (fun _ => 10-(num ds 7+num ds 8)) (deg G B) lower
  rw [sumOn_const,al] at sum
  have p := loss_ge_cross (G := G) sym (fun x => d x=10) (fun x => d x=9)
    (fun x _ hh => by omega) cap
  change 4*sumOn A (deg G B)≤Lower.loss G L 3 at p
  exact Nat.le_trans (Nat.mul_le_mul_left 4 sum) p

/-- The two defect-six mixed profiles are excluded with a single actual
cross-page bound. -/
theorem no_mixed_six {G : V → V → Prop} {L : List V}
    (len : L.length=17) (sym : ∀ {x y}, G x y → G y x) (nd : L.Nodup)
    (all : ∀ x, x ∈ L) (old : ∀ x y, G x y → Book G 3 x y)
    (edges : arcs G L=146)
    (no6 : num (L.map (deg G L)) 6=0)
    (no11 : num (L.map (deg G L)) 11=0)
    (mix : (num (L.map (deg G L)) 7=1 ∧ num (L.map (deg G L)) 10=2) ∨
      (num (L.map (deg G L)) 7=2 ∧ num (L.map (deg G L)) 10=1)) : False := by
  let ds := L.map (deg G L)
  have pp := graph_profile (G := G) len sym nd old edges
  change num ds 6+num ds 7+num ds 8+num ds 9+num ds 10+num ds 11=17 ∧
    6*num ds 6+7*num ds 7+8*num ds 8+9*num ds 9+10*num ds 10+11*num ds 11=146 ∧
    18*(6*num ds 6+2*num ds 7+2*num ds 10+6*num ds 11)+3*Lower.loss G L 3+2*Lower.fourSlack G L ≤132 at pp
  change num ds 6=0 at no6
  change num ds 11=0 at no11
  change (num ds 7=1 ∧ num ds 10=2) ∨ (num ds 7=2 ∧ num ds 10=1) at mix
  have few7 : num ds 7≤2 := by omega
  have cost := mixed_ten_loss (G := G) len sym nd all old edges no6 no11 few7
  change 4*(num ds 10*(10-(num ds 7+num ds 8)))≤Lower.loss G L 3 at cost
  rcases mix with ⟨a,b⟩|⟨a,b⟩
  · have c : num ds 8=7 := by omega
    rw [a,b,c] at cost
    omega
  have c : num ds 8=4 := by omega
  rw [a,b,c] at cost
  omega

theorem singleton_of_length_one {A : List V} (h : A.length=1) :
    ∃ x, A=[x] := by
  cases A with
  | nil => simp at h
  | cons x A =>
    cases A with
    | nil => exact ⟨x,rfl⟩
    | cons y A => simp at h

/-- One exceptional low degree seven cannot supply eight high-degree
excesses. This is a direct, graph-counted repair of the saturated crown
bound, not an invocation of an extremal classification. -/
theorem no_single_seven {G : V → V → Prop} {L : List V}
    (len : L.length=17) (sym : ∀ {x y}, G x y → G y x) (nd : L.Nodup)
    (all : ∀ x, x ∈ L) (old : ∀ x y, G x y → Book G 3 x y)
    (edges : arcs G L=146)
    (no6 : num (L.map (deg G L)) 6=0)
    (one7 : num (L.map (deg G L)) 7=1)
    (no10 : num (L.map (deg G L)) 10=0)
    (no11 : num (L.map (deg G L)) 11=0) : False := by
  let d := deg G L
  let ds := L.map d
  let H := part L (fun x => 9≤d x)
  let K := part L (fun x => ¬9≤d x)
  let S := part L (fun x => d x=7)
  have pp := graph_profile (G := G) len sym nd old edges
  change num ds 6+num ds 7+num ds 8+num ds 9+num ds 10+num ds 11=17 ∧
    6*num ds 6+7*num ds 7+8*num ds 8+9*num ds 9+10*num ds 10+11*num ds 11=146 ∧
    18*(6*num ds 6+2*num ds 7+2*num ds 10+6*num ds 11)+3*Lower.loss G L 3+2*Lower.fourSlack G L ≤132 at pp
  change num ds 6=0 at no6
  change num ds 7=1 at one7
  change num ds 10=0 at no10
  change num ds 11=0 at no11
  have c9 : num ds 9=11 := by omega
  have r (x : V) : 7≤d x ∧ d x≤9 := by
    have h := graph_degree_range (G := G) len sym nd old edges x (all x)
    change 6≤d x ∧ d x≤11 at h
    have mem := profile_nonzero (f := d) (all x)
    change 0<num ds (d x) at mem
    by_cases a : d x=6
    · rw [a] at mem
      omega
    by_cases a : d x=10
    · rw [a] at mem
      omega
    by_cases a : d x=11
    · rw [a] at mem
      omega
    omega
  have stats := high_stats L d (fun x _ => by have h := r x; omega)
  change H.length=num ds 9+num ds 10+num ds 11 ∧
    sumOn H d=9*num ds 9+10*num ds 10+11*num ds 11 at stats
  have hl : H.length=11 := by omega
  have hs : sumOn H d=99 := by omega
  have sl : S.length=1 := by
    change (part L (fun x => d x=7)).length=1
    rwa [degree_part_count]
  obtain ⟨t,st⟩ := singleton_of_length_one sl
  have tm : t ∈ S := by rw [st]; simp
  have dt := (part_mem.mp tm).2
  have td : d t=7 := dt
  have seven_unique (z : V) (hz : d z=7) : z=t := by
    have zm : z ∈ S := part_mem.mpr ⟨all z,hz⟩
    rw [st] at zm
    simpa using zm
  have dh (v : V) (hv : v ∈ H) : d v=9 := by
    have a := (part_mem.mp hv).2
    have b := r v
    omega
  have local_bound (v : V) (hv : v ∈ H) :
      deg G H v≤4+(if G t v then 1 else 0) := by
    let w := fun z => if G v z then Lower.pg G K v z else 0
    let c := fun z => if G v t ∧ G v z ∧ G t z then 2 else 0
    have low (z : V) (hz : z ∈ H) (e : G v z) :
        3≤Lower.pg G K v z+c z := by
      have dv := dh v hv
      have dz := dh z hz
      have zero : Lower.pg G H v z=0 := by
        apply zero_pages_on H v z
        intro a ha p
        have h := (triangle_cap (G := G) len nd old e p.2 (sym p.1)).1
        have da := dh a ha
        change d v+d z+d a≤26 at h
        omega
      have sp := page_partition G L (fun x => 9≤d x) v z
      change Lower.pg G H v z+Lower.pg G K v z=Lower.pg G L v z at sp
      obtain ⟨a,p⟩ := (old v z e).1
      have h := triangle_cap (G := G) len nd old e p.2 (sym p.1)
      have dd := r a
      have hh := h.1
      change d v+d z+d a≤26 at hh
      have da : d a=7 ∨ d a=8 := by omega
      rcases da with a7|a8
      · have aeq := seven_unique a a7
        subst a
        have pos := page_positive all (old v z e)
        have add : c z=2 := by simp [c,p.1,e,sym p.2]
        omega
      have sat : d v+d z+d a=26 := by omega
      have full := (h.2 sat).1
      omega
    have a : 3*deg G H v≤sumOn H w+sumOn H c := by
      rw [← indicator_sum G H v 3,←sumOn_add]
      apply sumOn_mono
      intro z hz
      by_cases e : G v z
      · have a := low z hz e
        simpa [w,e] using a
      simp [w,e]
    have b : sumOn K (fun u => if G v u then Lower.pg G H v u else 0)≤
        3*deg G K v := by
      rw [← indicator_sum G K v 3]
      apply sumOn_mono
      intro u _
      by_cases e : G v u
      · rw [ite_eq_left e,ite_eq_left e]
        have cap := page_cap (G := G) nd old e
        have split := page_partition G L (fun x => 9≤d x) v u
        change Lower.pg G H v u+Lower.pg G K v u=Lower.pg G L v u at split
        omega
      simp [e]
    have sw := local_cross_pages G H K v sym
    change sumOn H w = _ at sw
    have sp := deg_partition G L (fun x => 9≤d x) v
    change deg G H v+deg G K v=d v at sp
    have dv := dh v hv
    by_cases e : G t v
    · have vt := sym e
      have cj : sumOn H c=2*Lower.pg G H v t := by
        rw [page_sumOn,←sumOn_scale]
        apply sumOn_congr
        intro z _
        by_cases a : G v z <;> by_cases b : G t z <;> simp [c,Page,vt,a,b]
      have cap := page_cap (G := G) nd old vt
      have split := page_partition G L (fun x => 9≤d x) v t
      change Lower.pg G H v t+Lower.pg G K v t=Lower.pg G L v t at split
      rw [cj] at a
      rw [ite_eq_left e]
      omega
    have ne : ¬G v t := fun h => e (sym h)
    have zero : sumOn H c=0 := by
      rw [←sumOn_zero H]
      apply sumOn_congr
      intro z _
      simp [c,ne]
    rw [zero] at a
    rw [ite_eq_right e]
    omega
  have sum := sumOn_mono H (deg G H) (fun x => 4+(if G t x then 1 else 0)) local_bound
  rw [sumOn_add,sumOn_const,←deg_sumOn,hl] at sum
  change arcs G H≤11*4+deg G H t at sum
  have td7 : deg G H t≤7 := by
    have sp := deg_partition G L (fun x => 9≤d x) t
    change deg G H t+deg G K t=d t at sp
    omega
  have cut := (cut_balance G L (fun x => 9≤d x) sym).2.2
  change 2*sumOn H d≤arcs G L+arcs G H at cut
  rw [hs,edges] at cut
  omega

theorem degree_on_all {G : V → V → Prop} (A : List V) (x : V)
    (h : ∀ y ∈ A, G x y) : deg G A x=A.length := by
  rw [deg_sumOn,←Nat.mul_one A.length,←sumOn_const]
  apply sumOn_congr
  intro y hy
  simp [h y hy]

theorem four_degree_partition (G : V → V → Prop) (L : List V)
    (f : V → Nat) (x : V) (r : ∀ y ∈ L, 7≤f y ∧ f y≤10) :
    deg G L x=
      deg G (part L (fun y => f y=7)) x+deg G (part L (fun y => f y=8)) x+
      deg G (part L (fun y => f y=9)) x+deg G (part L (fun y => f y=10)) x := by
  induction L with
  | nil => rfl
  | cons y L ih =>
    have a := r y (by simp)
    have b := ih (fun z hz => r z (by simp [hz]))
    have cases : f y=7 ∨ f y=8 ∨ f y=9 ∨ f y=10 := by omega
    rcases cases with e|e|e|e <;> by_cases h : G x y <;>
      simp [part,deg,List.filter_cons,List.countP_cons,e,h] at b ⊢ <;> omega

theorem degree_mono_part (G : V → V → Prop) (L : List V) (p : V → Prop) (x : V) :
    deg G (part L p) x≤deg G L x := by
  have a := deg_partition G L p x
  omega

theorem page_mono_part (G : V → V → Prop) (L : List V) (p : V → Prop) (x y : V) :
    Lower.pg G (part L p) x y≤Lower.pg G L x y := by
  have a := page_partition G L p x y
  omega

/-- Every list wholly in the high class inherits Mantel's bound; the list
may be a single exact degree class rather than the entire high core. -/
theorem mantel_on_high {G : V → V → Prop} {L A : List V}
    (len : L.length=17) (sym : ∀ {x y}, G x y → G y x) (nd : L.Nodup)
    (old : ∀ x y, G x y → Book G 3 x y)
    (high : ∀ x ∈ A, 9≤deg G L x) (nonempty : 0<A.length) :
    2*arcs G A≤A.length*A.length := by
  have s {x y : V} (e : highGraph G L x y) : highGraph G L y x :=
    ⟨sym e.1,e.2.2,e.2.1⟩
  have h := mantel (G := highGraph G L) s (high_free len nd sym old) nonempty
  have a : arcs G A=arcs (highGraph G L) A := by
    apply sumOn_congr
    intro x hx
    apply deg_congr
    intro y hy
    simp [highGraph,high x hx,high y hy]
  rwa [←a] at h

/-- A saturated list support with matching cardinality is the whole class;
there is no missing neighbor. -/
theorem degree_full_support {G : V → V → Prop} {L : List V}
    (p : V → Prop) (x : V)
    (sub : ∀ y ∈ L, G x y → p y)
    (size : deg G L x=(part L p).length)
    (y : V) (hy : y ∈ part L p) : G x y := by
  let A := part L p
  let B := part L (fun z => ¬p z)
  have split := deg_partition G L p x
  change deg G A x+deg G B x=deg G L x at split
  have zb : deg G B x=0 := by
    apply deg_zero_on
    intro z hz e
    have h := part_mem.mp hz
    exact h.2 (sub z h.1 e)
  apply Classical.byContradiction
  intro no
  have miss : y ∈ part A (fun z => ¬G x z) := part_mem.mpr ⟨hy,no⟩
  have pos := member_length_pos miss
  have a := part_lengths A (G x)
  rw [filter_degree_length] at a
  change deg G L x=A.length at size
  omega

theorem profile_range_7_10 {G : V → V → Prop} {L : List V}
    (len : L.length=17) (sym : ∀ {x y}, G x y → G y x) (nd : L.Nodup)
    (all : ∀ x, x ∈ L) (old : ∀ x y, G x y → Book G 3 x y)
    (edges : arcs G L=146)
    (no6 : num (L.map (deg G L)) 6=0)
    (no11 : num (L.map (deg G L)) 11=0) (x : V) :
    7≤deg G L x ∧ deg G L x≤10 := by
  have h := graph_degree_range (G := G) len sym nd old edges x (all x)
  have mem := profile_nonzero (f := deg G L) (all x)
  by_cases a : deg G L x=6
  · rw [a] at mem
    omega
  by_cases a : deg G L x=11
  · rw [a] at mem
    omega
  omega

/-- All three degree-ten vertices would join all ten degree-eight vertices,
forcing a page-saturated cubic low core and too many degree-nine edges. -/
theorem no_three_tens {G : V → V → Prop} {L : List V}
    (len : L.length=17) (sym : ∀ {x y}, G x y → G y x) (nd : L.Nodup)
    (all : ∀ x, x ∈ L) (old : ∀ x y, G x y → Book G 3 x y)
    (edges : arcs G L=146)
    (no6 : num (L.map (deg G L)) 6=0)
    (no7 : num (L.map (deg G L)) 7=0)
    (no11 : num (L.map (deg G L)) 11=0)
    (three : num (L.map (deg G L)) 10=3) : False := by
  let d := deg G L
  let ds := L.map d
  let A := part L (fun x => d x=10)
  let B := part L (fun x => d x=9)
  let C := part L (fun x => d x=8)
  let D := part L (fun x => d x=7)
  have pp := graph_profile (G := G) len sym nd old edges
  change num ds 6+num ds 7+num ds 8+num ds 9+num ds 10+num ds 11=17 ∧
    6*num ds 6+7*num ds 7+8*num ds 8+9*num ds 9+10*num ds 10+11*num ds 11=146 ∧
    18*(6*num ds 6+2*num ds 7+2*num ds 10+6*num ds 11)+3*Lower.loss G L 3+2*Lower.fourSlack G L ≤132 at pp
  change num ds 6=0 at no6
  change num ds 7=0 at no7
  change num ds 11=0 at no11
  change num ds 10=3 at three
  have al : A.length=3 := by rw [degree_part_count,three]
  have bl : B.length=4 := by
    rw [degree_part_count]
    change num ds 9=4
    omega
  have cl : C.length=10 := by
    rw [degree_part_count]
    change num ds 8=10
    omega
  have dl : D.length=0 := by rw [degree_part_count,no7]
  have r (x : V) : 8≤d x ∧ d x≤10 := by
    have h := profile_range_7_10 (G := G) len sym nd all old edges no6 no11 x
    change 7≤d x ∧ d x≤10 at h
    have m := profile_nonzero (f := d) (all x)
    change 0<num ds (d x) at m
    by_cases a : d x=7
    · rw [a] at m
      omega
    omega
  have support (x : V) (hx : x ∈ A) (y : V) (e : G x y) : d y=8 := by
    have dx := (part_mem.mp hx).2
    obtain ⟨z,p⟩ := (old x y e).1
    have h := (triangle_cap (G := G) len nd old e p.2 (sym p.1)).1
    change d x+d y+d z≤26 at h
    have a := r y
    have b := r z
    omega
  have full (x : V) (hx : x ∈ A) (y : V) (hy : y ∈ C) : G x y := by
    have dx := (part_mem.mp hx).2
    exact degree_full_support (G := G) (fun y => d y=8) x
      (fun y _ e => support x hx y e) (by change d x=C.length; omega) y hy
  obtain ⟨t,ht⟩ := member_of_length_pos (show 0<A.length by omega)
  have dt := (part_mem.mp ht).2
  have cubic (u : V) (hu : u ∈ C) : deg G C u=3 := by
    have du := (part_mem.mp hu).2
    have e := full t ht u hu
    obtain ⟨z,p⟩ := (old t u e).1
    have dz := support t ht z p.1
    have tr := triangle_cap (G := G) len nd old e p.2 (sym p.1)
    have sat := (tr.2 (by change d t+d u+d z=26; omega)).1
    have a : Lower.pg G L t u=deg G C u := by
      rw [page_sumOn]
      have row : sumOn L (fun z => if Page G t u z then 1 else 0)=
        sumOn C (fun z => if Page G t u z then 1 else 0) := by
        have h := sumOn_partition L (fun x => d x=8) (fun z => if Page G t u z then 1 else 0)
        let R := part L (fun x => ¬d x=8)
        have zero : sumOn R (fun z => if Page G t u z then 1 else 0)=0 := by
          calc
            _ = sumOn R (fun _ => 0) := by
              apply sumOn_congr
              intro z hz
              have n := (part_mem.mp hz).2
              have np : ¬Page G t u z := fun p => n (support t ht z p.1)
              simp [np]
            _ = _ := sumOn_zero R
        change sumOn C _+sumOn R _=sumOn L _ at h
        rw [zero,Nat.add_zero] at h
        exact h.symm
      rw [row,deg_sumOn]
      apply sumOn_congr
      intro z hz
      simp [Page,full t ht z hz]
    omega
  have cross2 (u : V) (hu : u ∈ C) : deg G B u=2 := by
    have du := (part_mem.mp hu).2
    have a := degree_on_all A u (fun y hy => sym (full y hy u hu))
    have b := cubic u hu
    have z : deg G D u=0 := by
      apply deg_zero_on
      intro y hy _
      have h := member_length_pos hy
      omega
    have sp := four_degree_partition G L d u (fun y _ => by have h := r y; omega)
    change d u=deg G D u+deg G C u+deg G B u+deg G A u at sp
    omega
  have sumC : sumOn C (deg G B)=20 := by
    have a := sumOn_congr C (deg G B) (fun _ => 2) cross2
    rw [sumOn_const,cl] at a
    exact a
  have bdeg (u : V) (hu : u ∈ B) :
      d u=deg G B u+deg G C u := by
    have du := (part_mem.mp hu).2
    have za : deg G A u=0 := by
      apply deg_zero_on
      intro y hy e
      have c := support y hy u (sym e)
      omega
    have zd : deg G D u=0 := by
      apply deg_zero_on
      intro y hy _
      have h := member_length_pos hy
      omega
    have sp := four_degree_partition G L d u (fun y _ => by have h := r y; omega)
    change d u=deg G D u+deg G C u+deg G B u+deg G A u at sp
    omega
  have sB : sumOn B d=36 := by
    have r := sumOn_congr B d (fun _ => 9) (fun u hu => (part_mem.mp hu).2)
    rw [sumOn_const,bl] at r
    exact r
  have j := sumOn_congr B d (fun u => deg G B u+deg G C u) bdeg
  rw [sumOn_add,cross_swap G B C sym,sumC,sB] at j
  change 36=arcs G B+20 at j
  have upper := mantel_on_high (G := G) len sym nd old
    (A := B) (fun x hx => by have h := (part_mem.mp hx).2; change 9≤d x; omega) (by omega)
  rw [bl] at upper
  omega

theorem degree_le_length (G : V → V → Prop) (A : List V) (x : V) :
    deg G A x≤A.length := by
  rw [deg_sumOn,←Nat.mul_one A.length,←sumOn_const]
  apply sumOn_mono
  intro y _
  by_cases h : G x y <;> simp [h]

theorem max_on (A : List V) (f : V → Nat) (nonempty : 0<A.length) :
    ∃ x ∈ A, ∀ y ∈ A, f y≤f x := by
  induction A with
  | nil => simp at nonempty
  | cons x A ih =>
    by_cases h : 0<A.length
    · obtain ⟨z,hz,largest⟩ := ih h
      by_cases t : f z≤f x
      · refine ⟨x,by simp,?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl|hy
        · exact Nat.le_refl _
        exact Nat.le_trans (largest y hy) t
      refine ⟨z,by simp [hz],?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · omega
      exact largest y hy
    have nil : A=[] := by
      cases A with
      | nil => rfl
      | cons z A => simp at h
    subst A
    exact ⟨x,by simp,by intro y hy; simp at hy; subst y; exact Nat.le_refl _⟩

theorem sumOn_one_le (A : List V) (f : V → Nat) {x : V} (hx : x ∈ A) :
    f x≤sumOn A f := by
  induction A with
  | nil => simp at hx
  | cons y A ih =>
    change f x≤f y+sumOn A f
    rcases List.mem_cons.mp hx with rfl|h
    · omega
    have b := ih h
    omega

theorem sumOn_two_le (A : List V) (f : V → Nat) {x y : V}
    (hx : x ∈ A) (hy : y ∈ A) (ne : x≠y) :
    f x+f y≤sumOn A f := by
  induction A with
  | nil => simp at hx
  | cons z A ih =>
    change f x+f y≤f z+sumOn A f
    by_cases xz : x=z
    · subst z
      have h : y ∈ A := by simpa [Ne.symm ne] using hy
      have t := sumOn_one_le A f h
      omega
    by_cases yz : y=z
    · subst z
      have h : x ∈ A := by simpa [ne] using hx
      have t := sumOn_one_le A f h
      omega
    have hx' : x ∈ A := by simpa [xz] using hx
    have hy' : y ∈ A := by simpa [yz] using hy
    have t := ih hx' hy'
    omega

theorem degree_complement (G : V → V → Prop) (A : List V) (x : V) :
    deg G A x+deg (fun x y => ¬G x y) A x=A.length := by
  have t := part_lengths A (G x)
  rw [filter_degree_length] at t
  have q := filter_degree_length (fun x y => ¬G x y) A x
  change (part A (fun y => ¬G x y)).length=deg (fun x y => ¬G x y) A x at q
  rw [q] at t
  exact t

/-- Triangle-free graphs on twelve vertices with at least 35 edges are
bipartite with both sides at most seven and at most a single missing
cross-edge. An elementary max-neighborhood proof suffices. -/
theorem near_bipartite {G : V → V → Prop} {H : List V}
    (hlen : H.length=12) (irr : ∀ x, ¬G x x)
    (sym : ∀ {x y}, G x y → G y x)
    (free : ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, G x y → G y z → ¬G z x)
    (dense : 70≤arcs G H) :
    ∃ p : V → Prop,
      let A := part H p
      let B := part H (fun x => ¬p x)
      A.length≤7 ∧ B.length≤7 ∧
        (∀ a ∈ A, ∀ b ∈ A, ¬G a b) ∧ (∀ a ∈ B, ∀ b ∈ B, ¬G a b) ∧
        sumOn A (deg (fun x y => ¬G x y) B)≤1 := by
  obtain ⟨v,hv,max⟩ := max_on H (deg G H) (by omega)
  let d := deg G H v
  let p := G v
  let A := part H p
  let B := part H (fun x => ¬p x)
  have al : A.length=d := filter_degree_length G H v
  have bl : A.length+B.length=12 := by
    have a := part_lengths H p
    change A.length+B.length=H.length at a
    omega
  have deg6 : 6≤d := by
    have a := sumOn_mono H (deg G H) (fun _ => d) max
    rw [sumOn_const,hlen] at a
    change arcs G H≤12*d at a
    omega
  have degu : d≤12 := by
    have a := degree_le_length G H v
    omega
  have indepA (a : V) (ha : a ∈ A) (b : V) (hb : b ∈ A) : ¬G a b := by
    obtain ⟨ha,ea⟩ := part_mem.mp ha
    obtain ⟨hb,eb⟩ := part_mem.mp hb
    intro e
    exact free v hv a ha b hb ea e (sym eb)
  have za : arcs G A=0 := by
    change sumOn A (deg G A)=0
    calc
      _ = sumOn A (fun _ => 0) := by
        apply sumOn_congr
        intro x hx
        exact deg_zero_on A x (indepA x hx)
      _ = _ := sumOn_zero A
  have cuts := cut_balance G H p sym
  change sumOn A (deg G H)=arcs G A+sumOn A (deg G B) ∧
    sumOn B (deg G H)=arcs G B+sumOn A (deg G B) ∧ _ at cuts
  have total := sumOn_partition H p (deg G H)
  change sumOn A (deg G H)+sumOn B (deg G H)=arcs G H at total
  have bm := sumOn_mono B (deg G H) (fun _ => d) (fun x hx => max x (part_mem.mp hx).1)
  rw [sumOn_const] at bm
  have e_bound : arcs G H+arcs G B≤2*(B.length*d) := by omega
  have caseD : d=6 ∨ d=7 := by
    have c : d=6 ∨ d=7 ∨ d=8 ∨ d=9 ∨ d=10 ∨ d=11 ∨ d=12 := by omega
    rcases c with h|h|h|h|h|h|h
    · exact Or.inl h
    · exact Or.inr h
    all_goals
      have q : B.length=12-d := by omega
      rw [q,h] at e_bound
      omega
  have ab : A.length≤7 := by omega
  have bb : B.length≤7 := by omega
  have indepB (x : V) (hx : x ∈ B) (y : V) (hy : y ∈ B) : ¬G x y := by
    intro e
    have ne : x≠y := fun h => irr x (h ▸ e)
    rcases caseD with h|h
    · have b6 : B.length=6 := by omega
      have a6 : A.length=6 := by omega
      rw [b6,h] at e_bound
      have zp : Lower.pg G A x y=0 := by
        apply zero_pages_on A x y
        intro z hz p
        exact free x (part_mem.mp hx).1 y (part_mem.mp hy).1 z (part_mem.mp hz).1
          e p.2 (sym p.1)
      have pair := degree_pair_eq G A x y
      rw [zp,a6] at pair
      let f := fun z => 6-deg G A z
      have two := sumOn_two_le B f hx hy ne
      have all6 (z : V) : deg G A z≤6 := by
        have h := degree_le_length G A z
        omega
      have df : sumOn B (deg G A)+sumOn B f=6*6 := by
        rw [←sumOn_add]
        have t := sumOn_congr B (fun z => deg G A z+f z) (fun _ => 6)
          (fun z _ => by have h := all6 z; change deg G A z+(6-deg G A z)=6; omega)
        rw [sumOn_const,b6] at t
        exact t
      change (6-deg G A x)+(6-deg G A y)≤sumOn B f at two
      have dx := all6 x
      have dy := all6 y
      have cross := cross_swap G B A sym
      omega
    have b5 : B.length=5 := by omega
    rw [b5,h] at e_bound
    have pos : 0<deg G B x := by
      apply Nat.pos_of_ne_zero
      intro h
      have no := List.countP_eq_zero.mp (show B.countP (fun z => decide (G x z))=0 from h)
      simpa [e] using no y hy
    have a := sumOn_one_le B (deg G B) hx
    change deg G B x≤arcs G B at a
    omega
  have zb : arcs G B=0 := by
    change sumOn B (deg G B)=0
    calc
      _ = sumOn B (fun _ => 0) := by
        apply sumOn_congr
        intro x hx
        exact deg_zero_on B x (indepB x hx)
      _ = _ := sumOn_zero B
  have hc : 35≤sumOn A (deg G B) := by omega
  have hole_eq : sumOn A (deg G B)+sumOn A (deg (fun x y => ¬G x y) B)=A.length*B.length := by
    rw [←sumOn_add]
    have h := sumOn_congr A
      (fun x => deg G B x+deg (fun x y => ¬G x y) B x)
      (fun _ => B.length) (fun x _ => degree_complement G B x)
    rw [sumOn_const] at h
    exact h
  have hole : sumOn A (deg (fun x y => ¬G x y) B)≤1 := by
    rcases caseD with h|h
    · have a6 : A.length=6 := by omega
      have b6 : B.length=6 := by omega
      rw [a6,b6] at hole_eq
      omega
    have a7 : A.length=7 := by omega
    have b5 : B.length=5 := by omega
    rw [a7,b5] at hole_eq
    omega
  exact ⟨p,ab,bb,indepA,indepB,hole⟩

/-- A low vertex's support in a nearly complete bipartite high core has
at most seven vertices under the page-three cap. -/
theorem near_core_support {G : V → V → Prop} {L H : List V}
    (ndH : H.Nodup) (_nd : L.Nodup) (sym : ∀ {x y}, G x y → G y x)
    (old : ∀ x y, G x y → Book G 3 x y)
    (p : V → Prop)
    (ab : (part H p).length≤7) (bb : (part H (fun x => ¬p x)).length≤7)
    (hole : sumOn (part H p) (deg (fun x y => ¬G x y) (part H (fun x => ¬p x)))≤1)
    (u : V) : deg G H u≤7 := by
  let A := part H p
  let B := part H (fun x => ¬p x)
  let SA := part A (G u)
  let SB := part B (G u)
  let N := fun x y => ¬G x y
  have sa : SA.length=deg G A u := filter_degree_length G A u
  have sb : SB.length=deg G B u := filter_degree_length G B u
  have split := deg_partition G H p u
  change deg G A u+deg G B u=deg G H u at split
  have ndA := part_nodup ndH p
  have ndB := part_nodup ndH (fun x => ¬p x)
  have nla : SA.length≤A.length := subset_length (part_nodup ndA _) (fun z hz => (part_mem.mp hz).1)
  have nlb : SB.length≤B.length := subset_length (part_nodup ndB _) (fun z hz => (part_mem.mp hz).1)
  change A.length≤7 at ab
  change B.length≤7 at bb
  change sumOn A (deg N B)≤1 at hole
  by_cases pa : 0<SA.length
  · by_cases pb : 0<SB.length
    · let a := Classical.choose (member_of_length_pos pa)
      have am : a ∈ SA := Classical.choose_spec (member_of_length_pos pa)
      let b := Classical.choose (member_of_length_pos pb)
      have bm : b ∈ SB := Classical.choose_spec (member_of_length_pos pb)
      have holeB : sumOn B (deg N A)≤1 := by
        have sy {x y : V} (h : N x y) : N y x := fun e => h (sym e)
        rw [cross_swap N B A sy]
        exact hole
      have capB (x : V) (hx : x ∈ SA) : deg G SB x≤3 := by
        have ux := (part_mem.mp hx).2
        obtain ⟨_,T,t,sub⟩ := old u x ux
        have s (z : V) (hz : z ∈ SB) (xz : G x z) : z ∈ T :=
          sub z ⟨(part_mem.mp hz).2,xz⟩
        exact Nat.le_trans (Lower.cover SB T (part_nodup ndB _) s) t
      have capA (x : V) (hx : x ∈ SB) : deg G SA x≤3 := by
        have ux := (part_mem.mp hx).2
        obtain ⟨_,T,t,sub⟩ := old u x ux
        have s (z : V) (hz : z ∈ SA) (xz : G x z) : z ∈ T :=
          sub z ⟨(part_mem.mp hz).2,xz⟩
        exact Nat.le_trans (Lower.cover SA T (part_nodup ndA _) s) t
      have sal : SA.length≤4 := by
        have c := capA b bm
        have t := sumOn_one_le B (deg N A) (part_mem.mp bm).1
        have m := degree_mono_part N A (G u) b
        change deg N SA b≤deg N A b at m
        have eq := degree_complement G SA b
        change deg G SA b+deg N SA b=SA.length at eq
        omega
      have sbl : SB.length≤4 := by
        have c := capB a am
        have t := sumOn_one_le A (deg N B) (part_mem.mp am).1
        have m := degree_mono_part N B (G u) a
        change deg N SB a≤deg N B a at m
        have eq := degree_complement G SB a
        change deg G SB a+deg N SB a=SB.length at eq
        omega
      by_cases h : SB.length=4
      · have missing (x : V) (hx : x ∈ SA) : 1≤deg N B x := by
          have c := capB x hx
          have m := degree_mono_part N B (G u) x
          change deg N SB x≤deg N B x at m
          have eq := degree_complement G SB x
          change deg G SB x+deg N SB x=SB.length at eq
          omega
        have s := sumOn_mono SA (fun _ => 1) (deg N B) missing
        have t := sumOn_part_le A (G u) (deg N B)
        change sumOn SA (deg N B)≤sumOn A (deg N B) at t
        rw [sumOn_const] at s
        omega
      omega
    omega
  omega

/-- All profiles with twelve degree-nine vertices and no higher degree are
excluded by max-neighborhood rigidity and the actual page cap. -/
theorem no_twelve_nines {G : V → V → Prop} {L : List V}
    (len : L.length=17) (sym : ∀ {x y}, G x y → G y x) (nd : L.Nodup)
    (_all : ∀ x, x ∈ L) (irr : ∀ x, ¬G x x)
    (old : ∀ x y, G x y → Book G 3 x y)
    (edges : arcs G L=146)
    (twelve : num (L.map (deg G L)) 9=12)
    (no10 : num (L.map (deg G L)) 10=0)
    (no11 : num (L.map (deg G L)) 11=0) : False := by
  let d := deg G L
  let ds := L.map d
  let H := part L (fun x => 9≤d x)
  let K := part L (fun x => ¬9≤d x)
  have stats := high_stats L d (fun x hx => graph_degree_range (G := G) len sym nd old edges x hx)
  change H.length=num ds 9+num ds 10+num ds 11 ∧
    sumOn H d=9*num ds 9+10*num ds 10+11*num ds 11 at stats
  change num ds 9=12 at twelve
  change num ds 10=0 at no10
  change num ds 11=0 at no11
  have hl : H.length=12 := by omega
  have hs : sumOn H d=108 := by omega
  have kl : K.length=5 := by
    have a := part_lengths L (fun x => 9≤d x)
    change H.length+K.length=L.length at a
    omega
  have free (x : V) (hx : x ∈ H) (y : V) (hy : y ∈ H) (z : V) (hz : z ∈ H)
      (a : G x y) (b : G y z) : ¬G z x := by
    intro c
    have dx := (part_mem.mp hx).2
    have dy := (part_mem.mp hy).2
    have dz := (part_mem.mp hz).2
    have t := (triangle_cap (G := G) len nd old a b c).1
    change d x+d y+d z≤26 at t
    omega
  have cut := cut_balance G L (fun x => 9≤d x) sym
  change sumOn H d=arcs G H+sumOn H (deg G K) ∧
    sumOn K d=arcs G K+sumOn H (deg G K) ∧ 2*sumOn H d≤arcs G L+arcs G H at cut
  have lower : 70≤arcs G H := by omega
  have upper := mantel_on_high (G := G) (A := H) len sym nd old
    (fun x hx => (part_mem.mp hx).2) (by omega)
  rw [hl] at upper
  obtain ⟨p,ab,bb,_,_,hole⟩ := near_bipartite (G := G) hl irr sym free lower
  have support (u : V) (_ : u ∈ K) : deg G H u≤7 :=
    near_core_support (G := G) (part_nodup nd _) nd sym old p ab bb hole u
  have sum := sumOn_mono K (deg G H) (fun _ => 7) support
  rw [sumOn_const,kl,cross_swap G K H sym] at sum
  omega

theorem degree_full_on {G : V → V → Prop} {A : List V} {x : V}
    (size : deg G A x=A.length) {y : V} (hy : y ∈ A) : G x y := by
  apply Classical.byContradiction
  intro ne
  have a := degree_complement G A x
  have h : y ∈ part A (fun z => ¬G x z) := part_mem.mpr ⟨hy,ne⟩
  have b := member_length_pos h
  have eq := filter_degree_length (fun x y => ¬G x y) A x
  change (part A (fun z => ¬G x z)).length=deg (fun x y => ¬G x y) A x at eq
  rw [eq] at b
  omega

theorem page_support_eq_degree {G : V → V → Prop} {L : List V}
    (p : V → Prop) (x y : V)
    (support : ∀ z ∈ L, Page G x y z → p z)
    (full : ∀ z ∈ part L p, G x z) :
    Lower.pg G L x y=deg G (part L p) y := by
  let A := part L p
  let B := part L (fun z => ¬p z)
  have split := page_partition G L p x y
  change Lower.pg G A x y+Lower.pg G B x y=Lower.pg G L x y at split
  have zero : Lower.pg G B x y=0 := by
    apply zero_pages_on
    intro z hz pp
    have m := part_mem.mp hz
    exact m.2 (support z m.1 pp)
  have eq : Lower.pg G A x y=deg G A y := by
    rw [page_sumOn,deg_sumOn]
    apply sumOn_congr
    intro z hz
    simp [Page,full z hz]
  rw [zero,Nat.add_zero,eq] at split
  exact split.symm

/-- The last mixed profile has one degree seven and one ten. The sole
10–7 edge is saturated by exactly three nine-degree vertices, forcing
the six eight-degree vertices into a cubic graph and overloading the nines. -/
theorem no_mixed_four {G : V → V → Prop} {L : List V}
    (len : L.length=17) (sym : ∀ {x y}, G x y → G y x) (nd : L.Nodup)
    (all : ∀ x, x ∈ L) (irr : ∀ x, ¬G x x)
    (old : ∀ x y, G x y → Book G 3 x y)
    (edges : arcs G L=146)
    (no6 : num (L.map (deg G L)) 6=0)
    (one7 : num (L.map (deg G L)) 7=1)
    (one10 : num (L.map (deg G L)) 10=1)
    (no11 : num (L.map (deg G L)) 11=0) : False := by
  let d := deg G L
  let ds := L.map d
  let A := part L (fun x => d x=10)
  let B := part L (fun x => d x=9)
  let C := part L (fun x => d x=8)
  let D := part L (fun x => d x=7)
  have pp := graph_profile (G := G) len sym nd old edges
  change num ds 6+num ds 7+num ds 8+num ds 9+num ds 10+num ds 11=17 ∧
    6*num ds 6+7*num ds 7+8*num ds 8+9*num ds 9+10*num ds 10+11*num ds 11=146 ∧
    18*(6*num ds 6+2*num ds 7+2*num ds 10+6*num ds 11)+3*Lower.loss G L 3+2*Lower.fourSlack G L ≤132 at pp
  change num ds 6=0 at no6
  change num ds 7=1 at one7
  change num ds 10=1 at one10
  change num ds 11=0 at no11
  have al : A.length=1 := by rw [degree_part_count,one10]
  have dl : D.length=1 := by rw [degree_part_count,one7]
  have bl : B.length=9 := by rw [degree_part_count]; change num ds 9=9; omega
  have cl : C.length=6 := by rw [degree_part_count]; change num ds 8=6; omega
  have r (x : V) : 7≤d x ∧ d x≤10 :=
    profile_range_7_10 (G := G) len sym nd all old edges no6 no11 x
  obtain ⟨t,ta⟩ := singleton_of_length_one al
  obtain ⟨s,sd⟩ := singleton_of_length_one dl
  have tm : t ∈ A := by rw [ta]; simp
  have sm : s ∈ D := by rw [sd]; simp
  have dt := (part_mem.mp tm).2
  have d7 := (part_mem.mp sm).2
  have unique7 (z : V) (hz : d z=7) : z=s := by
    have h : z ∈ D := part_mem.mpr ⟨all z,hz⟩
    rw [sd] at h
    simpa using h
  have tA : deg G A t=0 := by rw [ta]; simp [deg,List.countP_cons,irr]
  have tC := degree_le_length G C t
  have tD := degree_le_length G D t
  have tp := four_degree_partition G L d t (fun y _ => r y)
  change d t=deg G D t+deg G C t+deg G B t+deg G A t at tp
  have lower : 3≤deg G B t := by omega
  have page7 (y : V) (hy : y ∈ B) (e : G t y) : G t s ∧ G s y := by
    have dy := (part_mem.mp hy).2
    obtain ⟨z,p⟩ := (old t y e).1
    have h := (heavy_pair_page (G := G) len nd sym old e p).1
    change 10≤d t →9≤d y →d z≤7 at h
    have dz := h (by omega) (by omega)
    have a := r z
    have eq := unique7 z (by omega)
    subst z
    exact ⟨p.1,sym p.2⟩
  obtain ⟨y,hy,ty⟩ := neighbor_witness G B t (by omega)
  have ts := (page7 y hy ty).1
  have bpage : Lower.pg G B t s=deg G B t := by
    rw [page_sumOn,deg_sumOn]
    apply sumOn_congr
    intro z hz
    by_cases e : G t z
    · simp [Page,e,(page7 z hz e).2]
    simp [Page,e]
  have upper := page_cap (G := G) nd old ts
  have m := page_mono_part G L (fun y => d y=9) t s
  change Lower.pg G B t s≤Lower.pg G L t s at m
  have b3 : deg G B t=3 := by omega
  have c6 : deg G C t=6 := by omega
  have full (z : V) (hz : z ∈ C) : G t z := degree_full_on (by omega) hz
  have noSC (z : V) (hz : z ∈ C) : ¬G s z := by
    intro e
    let R := part L (fun y => ¬d y=9)
    have rz : z ∈ R := by
      have dz := (part_mem.mp hz).2
      exact part_mem.mpr ⟨all z,by omega⟩
    have pp : Page G t s z := ⟨full z hz,e⟩
    have a := sumOn_one_le R (fun w => if Page G t s w then 1 else 0) rz
    rw [←page_sumOn] at a
    simp [pp] at a
    have sp := page_partition G L (fun y => d y=9) t s
    change Lower.pg G B t s+Lower.pg G R t s=Lower.pg G L t s at sp
    omega
  have cubic (u : V) (hu : u ∈ C) : deg G C u=3 := by
    have du := (part_mem.mp hu).2
    have e := full u hu
    have clean (z : V) (_ : z ∈ L) (p : Page G t u z) : d z=8 := by
      have h := (triangle_cap (G := G) len nd old e p.2 (sym p.1)).1
      change d t+d u+d z≤26 at h
      have a := r z
      by_cases z7 : d z=7
      · have eq := unique7 z z7
        subst z
        exact False.elim (noSC u hu (sym p.2))
      omega
    obtain ⟨z,p⟩ := (old t u e).1
    have dz := clean z (all z) p
    have tr := triangle_cap (G := G) len nd old e p.2 (sym p.1)
    have sat := (tr.2 (by change d t+d u+d z=26; omega)).1
    have eq := page_support_eq_degree (G := G) (fun z => d z=8) t u clean full
    change Lower.pg G L t u=deg G C u at eq
    omega
  have crossC (u : V) (hu : u ∈ C) : deg G B u=4 := by
    have du := (part_mem.mp hu).2
    have a : deg G A u=1 := by rw [ta]; simp [deg,List.countP_cons,sym (full u hu)]
    have b : deg G D u=0 := by
      rw [sd]
      have q : ¬G u s := fun h => noSC u hu (sym h)
      simp [deg,List.countP_cons,q]
    have c := cubic u hu
    have sp := four_degree_partition G L d u (fun x _ => r x)
    change d u=deg G D u+deg G C u+deg G B u+deg G A u at sp
    omega
  have sB : deg G B s=6 := by
    have a : deg G A s=1 := by rw [ta]; simp [deg,List.countP_cons,sym ts]
    have b : deg G D s=0 := by rw [sd]; simp [deg,List.countP_cons,irr]
    have c : deg G C s=0 := deg_zero_on C s noSC
    have sp := four_degree_partition G L d s (fun x _ => r x)
    change d s=deg G D s+deg G C s+deg G B s+deg G A s at sp
    omega
  have taB : sumOn A (deg G B)=3 := by rw [ta]; simpa [sumOn] using b3
  have sdB : sumOn D (deg G B)=6 := by rw [sd]; simpa [sumOn] using sB
  have ccB : sumOn C (deg G B)=24 := by
    have h := sumOn_congr C (deg G B) (fun _ => 4) crossC
    rw [sumOn_const,cl] at h
    exact h
  have bbD : sumOn B d=81 := by
    have h := sumOn_congr B d (fun _ => 9) (fun x hx => (part_mem.mp hx).2)
    rw [sumOn_const,bl] at h
    exact h
  have q := sumOn_congr B d
    (fun x => deg G D x+deg G C x+deg G B x+deg G A x)
    (fun x _ => four_degree_partition G L d x (fun y _ => r y))
  rw [sumOn_add,sumOn_add,sumOn_add,cross_swap G B D sym,cross_swap G B C sym,
    cross_swap G B A sym,sdB,ccB,taB,bbD] at q
  change 81=6+24+arcs G B+3 at q
  have upper := mantel_on_high (G := G) (A := B) len sym nd old
    (fun x hx => by have h := (part_mem.mp hx).2; change 9≤d x; omega) (by omega)
  rw [bl] at upper
  omega

/-- Every actual cap-three triangle-covered graph on 17 vertices has fewer
than 73 edges. All twelve degree profiles are discharged by structural lemmas. -/
theorem seventeen_no_realized {m : Nat} (gr : Realized 17 4 m)
    (dense : 289≤2*m) : False := by
  have em := OddPage.seventeen_edges gr dense
  obtain ⟨V,L,G,len,nd,all,irr,sym,old,rfl⟩ := gr
  change ∀ x y, G x y → Book G 3 x y at old
  let ds := L.map (deg G L)
  have pp := graph_profile (G := G) len sym nd old em
  change num ds 6+num ds 7+num ds 8+num ds 9+num ds 10+num ds 11=17 ∧
    6*num ds 6+7*num ds 7+8*num ds 8+9*num ds 9+10*num ds 10+11*num ds 11=146 ∧
    18*(6*num ds 6+2*num ds 7+2*num ds 10+6*num ds 11)+3*Lower.loss G L 3+2*Lower.fourSlack G L ≤132 at pp
  have no11 : num ds 11=0 := by
    by_cases h : 0<num ds 11
    · exact False.elim (no_elevens (G := G) len sym nd all old em h)
    omega
  have no6 : num ds 6=0 := by
    by_cases h : 0<num ds 6
    · have twelve : num ds 9=12 := by omega
      have no10 : num ds 10=0 := by omega
      exact False.elim (no_twelve_nines (G := G) len sym nd all irr old em twelve no10 no11)
    omega
  by_cases three7 : num ds 7=3
  · exact no_three_sevens (G := G) len sym nd old em three7
  by_cases two7 : num ds 7=2
  · by_cases one10 : num ds 10=1
    · exact no_mixed_six (G := G) len sym nd all old em no6 no11 (Or.inr ⟨two7,one10⟩)
    have twelve : num ds 9=12 := by omega
    have no10 : num ds 10=0 := by omega
    exact no_twelve_nines (G := G) len sym nd all irr old em twelve no10 no11
  by_cases one7 : num ds 7=1
  · by_cases two10 : num ds 10=2
    · exact no_mixed_six (G := G) len sym nd all old em no6 no11 (Or.inl ⟨one7,two10⟩)
    by_cases one10 : num ds 10=1
    · exact no_mixed_four (G := G) len sym nd all irr old em no6 one7 one10 no11
    have no10 : num ds 10=0 := by omega
    exact no_single_seven (G := G) len sym nd all old em no6 one7 no10 no11
  have no7 : num ds 7=0 := by omega
  by_cases three10 : num ds 10=3
  · exact no_three_tens (G := G) len sym nd all old em no6 no7 no11 three10
  by_cases some10 : 0<num ds 10
  · have few8 : num ds 8<10 := by omega
    exact no_small_tens (G := G) len sym nd all old em no6 no7 some10 few8
  have no10 : num ds 10=0 := by omega
  have range (d : Nat) (mem : d ∈ ds) : 6≤d ∧ d≤11 := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    exact graph_degree_range (G := G) len sym nd old em x hx
  have h := (profile_sums ds range).2.2
  have total : (ds.map (fun d => OddPage.degreeDefect d 8)).sum=OddPage.degreeLoss G L 8 := by
    simp [ds,OddPage.degreeLoss,List.map_map,Function.comp_def]
  rw [total,no6,no7,no10,no11] at h
  have loss : OddPage.degreeLoss G L 8=0 := by omega
  exact no_perfect_profile (G := G) len sym nd all irr old em loss

end
end Seventeen

/-- Exact book optimum at order 17 in the quarter-density triangle-covered
model. LeastLevel uses one plus maximum page count, so level 5 is cap 4. -/
theorem quarter_seventeen_exact : LeastLevel 1 4 17 5 := by
  obtain ⟨r,h,lo,up,_⟩ := grid_upper 17 (by decide)
  have hr : r=5 := by
    by_cases a : r=4
    · subst r
      have dense := h.2.1
      exact False.elim (Seventeen.seventeen_no_realized (maximum_A 4 17).1 (by omega))
    omega
  rwa [hr] at h

#print axioms Seventeen.triangle_degree_eq
#print axioms Seventeen.triangle_cap
#print axioms Seventeen.graph_profile
#print axioms Seventeen.mantel
#print axioms Seventeen.high_free
#print axioms Seventeen.heavy_pair_page
#print axioms Seventeen.cut_balance
#print axioms Seventeen.high_mantel
#print axioms Seventeen.no_three_sevens
#print axioms Seventeen.no_elevens
#print axioms Seventeen.no_small_tens
#print axioms Seventeen.local_cross_pages
#print axioms Seventeen.perfect_degree
#print axioms Seventeen.perfect_high_degree
#print axioms Seventeen.same_mass_bound
#print axioms Seventeen.seventeen_page_floor
#print axioms Seventeen.perfect_core_shape
#print axioms Seventeen.perfect_high_edge_pages
#print axioms Seventeen.indep_dom_missing
#print axioms Seventeen.crown_partition
#print axioms Seventeen.crown_signature
#print axioms Seventeen.no_perfect_profile
#print axioms Seventeen.loss_ge_cross
#print axioms Seventeen.mixed_ten_loss
#print axioms Seventeen.no_mixed_six
#print axioms Seventeen.no_single_seven
#print axioms Seventeen.no_three_tens
#print axioms Seventeen.near_bipartite
#print axioms Seventeen.near_core_support
#print axioms Seventeen.no_twelve_nines
#print axioms Seventeen.no_mixed_four
#print axioms Seventeen.seventeen_no_realized
#print axioms quarter_seventeen_exact
end Erdos600
