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
    unfold OddPage.degreeDefect at small
    omega
  · have a : 4 ≤ d-8 := by omega
    have b : 3 ≤ d-9 := by omega
    have c := Nat.mul_le_mul a b
    unfold OddPage.degreeDefect at small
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

end
#print axioms triangle_degree_eq
#print axioms triangle_cap
#print axioms graph_profile
end Seventeen
end Erdos600
