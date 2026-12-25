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
  have pa := page_cap nd old a
  have pb := page_cap nd old b
  have pc := page_cap nd old c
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
  have h := (triangle_cap len nd old a c (sym b)).1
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
  have h := (triangle_cap len nd old e p.2 (sym p.1)).1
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
  | nil => rfl
  | cons x L ih =>
    have a := h x (by simp)
    have b := ih (fun y hy => h y (by simp [hy]))
    simp [sumOn] at b ⊢
    omega

theorem sumOn_const (L : List V) (c : Nat) :
    sumOn L (fun _ => c) = L.length*c := by
  induction L with
  | nil => rfl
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
  simp only [deg_sumOn]
  rw [sumOn_swap]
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
    simp only [h,sumOn_add]
    rfl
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
  | nil => decide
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
  have upper := high_mantel len nd sym old H rfl (by omega)
  rw [hl] at upper
  rw [hd,edges] at lower
  omega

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
end Seventeen
end Erdos600
