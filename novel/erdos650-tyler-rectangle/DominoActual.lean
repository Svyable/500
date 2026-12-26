import DominoCoreReplay

/-! # Actual shared-edge domino consumer
All seven labels are full common-origin window rows with exactly the two
specified middle marks. The actual adapter retains both start phases. -/
namespace Tyler650.Domino
open Finset Tyler650.WindowSymmetry Tyler650.ThreeMiddle

def DoubleRow (S : Finset ℕ) (N d : ℕ) (k : ℤ) (t : Bool) (a b : ℤ) : Prop :=
  d∈S ∧ 0<d ∧ d≤N ∧
  a∈middlePool S N k (phaseLength N t) ∧ b∈middlePool S N k (phaseLength N t) ∧
  a∈row d k (phaseLength N t) ∧ b∈row d k (phaseLength N t) ∧
  b=a+(d:ℤ) ∧ ∀ y∈middlePool S N k (phaseLength N t),
    y∈row d k (phaseLength N t) → y=a ∨ y=b

theorem double_corner {S : Finset ℕ} {N d : ℕ} {k : ℤ} {t : Bool} {a b : ℤ}
    (h : DoubleRow S N d k t a b) :
    2*a-b∈leftPool S N k (phaseLength N t) ∧
      2*b-a∈rightPool S N k (phaseLength N t) := by
  obtain ⟨hd,dp,du,ha,hb,haR,hbR,hgap,honly⟩ := h
  have dn : 0<(d:ℤ) := by exact_mod_cast dp
  have dN : (d:ℤ)≤N := by exact_mod_cast du
  have ha1 := (mem_filter.mp ha).2.1
  have hb2 := (mem_filter.mp hb).2.2
  have hL := phaseLength_ge N t
  have hprev : a-(d:ℤ)∈row d k (phaseLength N t) := row_prev haR (by omega) (by omega)
  have hprevN : a-(d:ℤ)≤(N:ℤ) := by
    by_contra! hn
    have hm : a-(d:ℤ)∈middlePool S N k (phaseLength N t) := mem_filter.mpr
      ⟨row_mem_pool hd hprev,hn,by omega⟩
    rcases honly _ hm hprev with hh|hh <;> omega
  have hnext : b+(d:ℤ)∈row d k (phaseLength N t) := row_next hbR (by omega) (by omega)
  have hnextN : 2*(N:ℤ)<b+(d:ℤ) := by
    by_contra! hn
    have hm : b+(d:ℤ)∈middlePool S N k (phaseLength N t) := mem_filter.mpr
      ⟨row_mem_pool hd hnext,by omega,hn⟩
    rcases honly _ hm hnext with hh|hh <;> omega
  rw [show 2*a-b=a-(d:ℤ) by omega,show 2*b-a=b+(d:ℤ) by omega]
  exact ⟨mem_filter.mpr ⟨row_mem_pool hd hprev,hprevN⟩,
    mem_filter.mpr ⟨row_mem_pool hd hnext,hnextN⟩⟩

theorem edge_injective : Function.Injective edge := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [edge]

def actualCoordinates (a b : Fin 3→ℤ) : V :=
  (a 1-a 0,a 2-a 0,b 1-b 0,b 2-b 0)

theorem coord_D (a b : Fin 3→ℤ) (i : Fin 7) :
    ev (D i) (actualCoordinates a b)=b (edge i).2-a (edge i).1-(b 0-a 0) := by
  fin_cases i <;> simp [actualCoordinates,D,A,B,af,bf,edge,vs,va,vm,ev] <;> ring
theorem coord_L (a b : Fin 3→ℤ) (i : Fin 7) :
    ev (L i) (actualCoordinates a b)=2*a (edge i).1-b (edge i).2-(2*a 0-b 0) := by
  fin_cases i <;> simp [actualCoordinates,L,A,B,af,bf,edge,vs,va,vm,ev] <;> ring
theorem coord_R (a b : Fin 3→ℤ) (i : Fin 7) :
    ev (R i) (actualCoordinates a b)=2*b (edge i).2-a (edge i).1-(2*b 0-a 0) := by
  fin_cases i <;> simp [actualCoordinates,R,A,B,af,bf,edge,vs,va,vm,ev] <;> ring

/-- Seven full rows arranged as two rectangles sharing a middle edge require
at least sixteen marks, irrespective of phase and absolute origin. -/
theorem normalized_domino_ge16 {S : Finset ℕ} {N : ℕ} {k : ℤ} {t : Bool}
    (hN : 0<N) (a b : Fin 3→ℤ)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hab : ∀ i j : Fin 3, a i≠b j)
    (hEdges : ∀ i : Fin 7, ∃ d : ℕ, DoubleRow S N d k t (a (edge i).1) (b (edge i).2)) :
    16≤(pool S k (phaseLength N t)).card := by
  classical
  let d : Fin 7→ℕ := fun i => Classical.choose (hEdges i)
  have hD (i : Fin 7) : DoubleRow S N (d i) k t (a (edge i).1) (b (edge i).2) :=
    Classical.choose_spec (hEdges i)
  have hdInj : Function.Injective d := by
    intro i j he
    obtain ⟨_,_,_,_,_,_,_,_,hiOnly⟩ := hD i
    obtain ⟨_,_,_,hjA,hjB,hjAR,hjBR,_,_⟩ := hD j
    rw [←he] at hjAR hjBR
    have hiA : a (edge j).1=a (edge i).1 := (hiOnly _ hjA hjAR).resolve_right (hab _ _)
    have hiB : b (edge j).2=b (edge i).2 :=
      (hiOnly _ hjB hjBR).resolve_left (fun h => hab _ _ h.symm)
    exact edge_injective (Prod.ext (ha hiA.symm) (hb hiB.symm))
  let x := actualCoordinates a b
  have hdEval : Function.Injective (fun i : Fin 7 => ev (D i) x) := by
    intro i j he
    have hi := (hD i).2.2.2.2.2.2.2.1
    have hj := (hD j).2.2.2.2.2.2.2.1
    change ev (D i) (actualCoordinates a b)=ev (D j) (actualCoordinates a b) at he
    rw [coord_D,coord_D] at he
    exact hdInj (by omega)
  have hout := domino_outer_bound x hdEval
  let LP := leftPool S N k (phaseLength N t)
  let MP := middlePool S N k (phaseLength N t)
  let RP := rightPool S N k (phaseLength N t)
  have hL : (univ.image fun i : Fin 7 => ev (L i) x).card≤LP.card := by
    refine card_le_card_of_injOn (fun z => z+(2*a 0-b 0)) ?_ ?_
    · intro z hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      have h := (double_corner (hD i)).1
      change ev (L i) (actualCoordinates a b)+(2*a 0-b 0)∈LP
      rw [coord_L,show 2*a (edge i).1-b (edge i).2-(2*a 0-b 0)+(2*a 0-b 0)=
        2*a (edge i).1-b (edge i).2 by ring]
      exact h
    · intro y hy z hz he
      change y+(2*a 0-b 0)=z+(2*a 0-b 0) at he
      omega
  have hR : (univ.image fun i : Fin 7 => ev (R i) x).card≤RP.card := by
    refine card_le_card_of_injOn (fun z => z+(2*b 0-a 0)) ?_ ?_
    · intro z hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      have h := (double_corner (hD i)).2
      change ev (R i) (actualCoordinates a b)+(2*b 0-a 0)∈RP
      rw [coord_R,show 2*b (edge i).2-a (edge i).1-(2*b 0-a 0)+(2*b 0-a 0)=
        2*b (edge i).2-a (edge i).1 by ring]
      exact h
    · intro y hy z hz he
      change y+(2*b 0-a 0)=z+(2*b 0-a 0) at he
      omega
  let AC := (univ : Finset (Fin 3)).image a
  let BC := (univ : Finset (Fin 3)).image b
  have hAC : AC.card=3 := by simp [AC,card_image_of_injective _ ha]
  have hBC : BC.card=3 := by simp [BC,card_image_of_injective _ hb]
  have hDis : Disjoint AC BC := disjoint_left.mpr (by
    intro y hy hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    obtain ⟨j,_,he⟩ := mem_image.mp hz
    exact hab i j he.symm)
  have hACsub : AC⊆MP := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    fin_cases i
    · exact (hD 0).2.2.2.1
    · exact (hD 1).2.2.2.1
    · exact (hD 4).2.2.2.1
  have hBCsub : BC⊆MP := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    fin_cases i
    · exact (hD 0).2.2.2.2.1
    · exact (hD 2).2.2.2.2.1
    · exact (hD 5).2.2.2.2.1
  have hM : 6≤MP.card := by
    have hh := card_le_card (union_subset hACsub hBCsub)
    rw [card_union_of_disjoint hDis,hAC,hBC] at hh
    omega
  have hSum := split_pool_card (S:=S) (N:=N) (k:=k) (L:=phaseLength N t) hN
  change LP.card+MP.card+RP.card=(pool S k (phaseLength N t)).card at hSum
  omega

/-- Exact natural-window consumer, using the phase adapter for the original
common-origin open interval and its actual union of multiples. -/
theorem actual_domino_ge16 {S M : Finset ℕ} {N : ℕ} {x : ℝ} {k : ℤ} {t : Bool}
    (hx : 1≤x) (hN : 0<N) (hphase : Phase x k t)
    (marks : ∀ m : ℕ, m∈M ↔ x<(m:ℝ) ∧ (m:ℝ)<x+3*(N:ℝ) ∧ ∃ d∈S, d∣m)
    (a b : Fin 3→ℤ) (ha : Function.Injective a) (hb : Function.Injective b)
    (hab : ∀ i j : Fin 3, a i≠b j)
    (edges : ∀ i : Fin 7, ∃ d : ℕ, DoubleRow S N d k t (a (edge i).1) (b (edge i).2)) :
    16≤M.card := by
  rw [actual_pool_card hx hphase marks]
  exact normalized_domino_ge16 hN a b ha hb hab edges

/-- The sixteen-mark bound is attained in a genuine common-origin window. -/
def sharpS : Finset ℕ := {47,59,45,57,43,53,49}
def sharpK : ℤ := 7212528506
def sharpA : Fin 3→ℤ := ![79,67,83]
def sharpB : Fin 3→ℤ := ![126,124,132]
def sharpD : Fin 7→ℕ := ![47,59,45,57,43,53,49]
def sharpMarks : Finset ℤ := {8,10,26,32,34,40,67,79,83,124,126,132,169,173,181,185}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem sharp_pool : pool sharpS sharpK (phaseLength 66 false)=sharpMarks ∧
    (pool sharpS sharpK (phaseLength 66 false)).card=16 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem sharp_rows : ∀ i : Fin 7,
    DoubleRow sharpS 66 (sharpD i) sharpK false (sharpA (edge i).1) (sharpB (edge i).2) := by
  intro i
  fin_cases i <;> unfold DoubleRow <;> decide +kernel

#print axioms sharp_pool
#print axioms sharp_rows
#print axioms double_corner
#print axioms normalized_domino_ge16
#print axioms actual_domino_ge16
end Tyler650.Domino
