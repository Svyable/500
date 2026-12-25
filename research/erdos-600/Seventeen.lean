import OddPage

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
  dsimp only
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
  have p3 (w : V) (hw : w ∈ H) (e : G v w) : Lower.pg G K v w=3 := by
    have dw := degreeH w hw
    obtain ⟨z,p⟩ := (old v w e).1
    have tr := triangle_cap (G := G) len nd old e p.2 (sym p.1)
    have dz : deg G L z=8 := by
      have h := perfect_degree (G := G) loss (all z)
      omega
    have full := (tr.2 (by omega)).1
    have zero : Lower.pg G H v w=0 := by
      apply zero_pages_on H v w
      intro u hu pu
      have du := degreeH u hu
      have t := (triangle_cap (G := G) len nd old e pu.2 (sym pu.1)).1
      omega
    have split := page_partition G L (fun x => 9 ≤ deg G L x) v w
    change Lower.pg G H v w+Lower.pg G K v w=Lower.pg G L v w at split
    omega
  have a : sumOn H (fun w => if G v w then Lower.pg G K v w else 0) =
      3*deg G H v := by
    calc
      _ = sumOn H (fun w => if G v w then 3 else 0) := by
        apply sumOn_congr
        intro w hw
        by_cases e : G v w
        · rw [if_pos e,if_pos e,p3 w hw e]
        simp [e]
      _ = _ := indicator_sum G H v 3
  have b : sumOn K (fun u => if G v u then Lower.pg G H v u else 0) ≤
      3*deg G K v := by
    rw [← indicator_sum G K v 3]
    apply sumOn_mono
    intro u _
    by_cases e : G v u
    · rw [if_pos e,if_pos e]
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

end
#print axioms triangle_degree_eq
#print axioms triangle_cap
#print axioms graph_profile
#print axioms mantel
#print axioms high_free
#print axioms heavy_pair_page
#print axioms cut_balance
#print axioms high_mantel
#print axioms no_three_sevens
#print axioms no_elevens
#print axioms no_small_tens
#print axioms local_cross_pages
#print axioms perfect_degree
#print axioms perfect_high_degree
#print axioms same_mass_bound
#print axioms seventeen_page_floor
#print axioms perfect_core_shape
end Seventeen
end Erdos600
