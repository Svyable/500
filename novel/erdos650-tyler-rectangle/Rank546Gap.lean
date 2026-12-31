import Rank447Replay

/-! # Rank-window slack for the twelve residual 546 shapes
The rank-only and positive-order tests leave these shapes feasible.
Their exact signed equations imply excess span over four middle diameters.
The full-window endpoint gap then excludes any twice-middle-hit row.
Coverage of all other 546 assignments is a separate obligation. -/
namespace Tyler650.Rank546
open Finset
open Tyler650.Rank447 (atom atom_dot)

structure GapCert where
  ranks : List ℕ
  weights : List ℤ
  gaps : List ℕ
  extreme : ℕ
  deriving DecidableEq

def certificates : List GapCert := [
  ⟨[6,6,0,1,6,0,2,3,0,1,3,4,2,3,6,5,3,4,5,6],[0,0,0,0,0,0,0,0,-2,0,0,0,0,0,0,1,0,0,0,0],[1,2,0,0,0,0,0,0,2,0,0,0,0,0],18⟩,
  ⟨[6,6,0,1,0,1,2,3,1,6,3,4,2,3,6,5,3,4,5,6],[0,0,-1,0,1,0,1,1,0,0,0,0,-1,0,0,1,-1,0,0,0],[0,0,0,3,2,0,0,0,0,0,0,0,0,0],18⟩,
  ⟨[6,6,0,2,6,0,1,3,0,2,3,4,1,3,6,5,3,4,5,6],[0,0,0,0,0,0,0,0,-2,0,0,0,0,0,0,1,0,0,0,0],[1,2,0,0,0,0,0,0,2,0,0,0,0,0],18⟩,
  ⟨[6,0,6,2,0,1,2,3,1,6,3,4,2,3,6,5,3,4,5,6],[0,-1,0,3,1,1,0,-2,-1,0,0,0,-3,0,0,1,2,0,0,0],[3,1,0,0,2,0,0,0,0,0,0,0,0,0],18⟩,
  ⟨[6,0,1,2,6,1,6,3,0,6,2,4,1,2,3,5,2,4,5,6],[0,0,1,1,0,0,0,0,0,0,-1,0,-1,0,0,1,0,0,0,0],[1,1,0,0,2,0,0,0,0,0,0,0,0,0],18⟩,
  ⟨[6,0,1,2,0,6,2,3,6,1,6,4,1,2,4,5,2,3,5,6],[0,-1,2,1,1,0,-1,0,0,0,0,0,-2,0,0,1,0,0,0,0],[1,0,0,0,2,0,2,0,0,0,0,0,0,0],18⟩,
  ⟨[6,0,1,2,0,6,2,3,1,2,6,4,2,3,4,5,3,6,5,6],[0,0,-1,3,0,0,1,-2,1,0,0,0,-4,0,0,1,2,0,0,0],[3,0,1,0,2,0,0,0,0,0,0,0,0,0],18⟩,
  ⟨[6,0,1,2,0,6,2,3,1,2,6,4,2,3,4,5,4,5,6,6],[0,0,-2,2,-2,0,2,0,2,0,0,-2,-4,0,0,1,2,0,0,0],[3,0,0,0,0,0,0,0,2,0,0,0,0,0],17⟩,
  ⟨[6,0,1,2,0,6,2,3,1,2,4,5,2,3,5,6,4,5,6,6],[0,0,1,1,0,0,0,0,-1,0,-1,1,-1,0,0,0,1,0,0,0],[2,1,0,0,2,0,0,0,0,0,0,0,0,0],17⟩,
  ⟨[6,0,1,2,0,6,2,4,1,2,3,5,2,4,5,6,3,5,6,6],[0,0,1,1,0,0,0,0,-1,0,-1,1,-1,0,0,0,1,0,0,0],[2,1,0,0,2,0,0,0,0,0,0,0,0,0],17⟩,
  ⟨[6,0,1,3,0,2,3,4,1,3,6,5,2,6,4,6,3,4,5,6],[0,-1,1,1,1,1,-1,0,-1,0,0,1,-1,0,0,0,0,0,0,0],[1,0,0,1,2,0,0,0,0,0,0,0,0,0],18⟩,
  ⟨[6,0,2,3,0,1,3,4,1,6,4,6,2,3,6,5,3,4,5,6],[0,-1,2,1,1,0,-1,0,0,0,0,0,-2,0,0,1,0,0,0,0],[1,0,0,0,2,0,2,0,0,0,0,0,0,0],18⟩
]


def atRank (c : GapCert) (p : ℕ) : ℕ := (c.ranks[p]?).getD 6
def weight (c : GapCert) (p : ℕ) : ℤ := (c.weights[p]?).getD 0
def gapWeight (c : GapCert) (i : ℕ) : ℕ := (c.gaps[i]?).getD 0

def rowCoeff (c : GapCert) (p j : ℕ) : ℤ :=
  if atRank c p=6 then 0
  else atom (4-p/4) j-2*atom (5+p%4) j+atom (9+atRank c p) j

def targetCoeff (c : GapCert) (j : ℕ) : ℤ :=
  atom 14 j-atom 0 j-4*(atom 8 j-atom 5 j)-
    ∑ i∈range 14, (gapWeight c i:ℤ)*(atom (i+1) j-atom i j)

def GapCert.Valid (c : GapCert) : Prop :=
  c.extreme < 20 ∧ c.extreme/4=4 ∧ atRank c c.extreme=5 ∧
  (∃ i : Fin 14, 0 < gapWeight c i) ∧
  ∀ z : Fin 15, (∑ p∈range 20, weight c p*rowCoeff c p z)=targetCoeff c z

instance (c : GapCert) : Decidable c.Valid := by
  unfold GapCert.Valid
  infer_instance

set_option maxHeartbeats 1000000 in
theorem gap_table_valid : certificates.all (fun c => decide c.Valid)=true := by decide +kernel

theorem row_dot (c : GapCert) (x : ℕ→ℝ) {p : ℕ} (hp : p < 20)
    (hr : atRank c p < 6 ∨ atRank c p=6)
    (hAP : atRank c p≠6 → x (4-p/4)-2*x (5+p%4)+x (9+atRank c p)=0) :
    (∑ j∈range 15, (rowCoeff c p j:ℝ)*x j)=0 := by
  by_cases h : atRank c p=6
  · simp [rowCoeff,h]
  · have hlt : atRank c p < 6 := hr.resolve_right h
    simp only [rowCoeff,if_neg h,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,
      add_mul,sub_mul,mul_assoc,sum_add_distrib,sum_sub_distrib,←mul_sum]
    rw [atom_dot x (i:=4-p/4) (by omega),atom_dot x (i:=5+p%4) (by omega),
      atom_dot x (i:=9+atRank c p) (by omega)]
    exact hAP h

theorem gap_dot (c : GapCert) (x : ℕ→ℝ) :
    (∑ j∈range 15, (targetCoeff c j:ℝ)*x j)=
      x 14-x 0-4*(x 8-x 5)-
        ∑ i∈range 14, (gapWeight c i:ℝ)*(x (i+1)-x i) := by
  have hg (i : ℕ) (hi : i∈range 14) :
      (∑ j∈range 15, ((atom (i+1) j:ℝ)*x j-(atom i j:ℝ)*x j))=x (i+1)-x i := by
    rw [sum_sub_distrib,atom_dot x (i:=i+1) (by have h := mem_range.mp hi; omega),atom_dot x (i:=i) (by have h := mem_range.mp hi; omega)]
  have hsum :
      (∑ j∈range 15, (∑ i∈range 14, (gapWeight c i:ℝ)*
        ((atom (i+1) j:ℝ)-(atom i j:ℝ)))*x j)=
        ∑ i∈range 14, (gapWeight c i:ℝ)*(x (i+1)-x i) := by
    calc
      _ = ∑ j∈range 15, ∑ i∈range 14, (gapWeight c i:ℝ)*
          ((atom (i+1) j:ℝ)*x j-(atom i j:ℝ)*x j) := by
        apply sum_congr rfl
        intro j hj
        rw [sum_mul]
        apply sum_congr rfl
        intro i hi
        ring
      _ = ∑ i∈range 14, ∑ j∈range 15, (gapWeight c i:ℝ)*
          ((atom (i+1) j:ℝ)*x j-(atom i j:ℝ)*x j) := sum_comm
      _ = ∑ i∈range 14, (gapWeight c i:ℝ)*
          (∑ j∈range 15, ((atom (i+1) j:ℝ)*x j-(atom i j:ℝ)*x j)) := by
        apply sum_congr rfl
        intro i hi
        rw [mul_sum]
      _ = _ := by
        apply sum_congr rfl
        intro i hi
        rw [hg i hi]
  simp only [targetCoeff,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_sum,Int.cast_natCast,
    sub_mul,mul_assoc,sum_sub_distrib,←mul_sum]
  rw [atom_dot x (i:=14) (by decide),atom_dot x (i:=0) (by decide),
    atom_dot x (i:=8) (by decide),atom_dot x (i:=5) (by decide)]
  rw [hsum]

theorem gap_certificate_sound (c : GapCert) (x : ℕ→ℝ) (hc : c.Valid)
    (hr : ∀ p < 20, atRank c p < 6 ∨ atRank c p=6)
    (hAP : ∀ p < 20, atRank c p≠6 →
      x (4-p/4)-2*x (5+p%4)+x (9+atRank c p)=0)
    (ordered : ∀ i < 14, x i < x (i+1)) :
    4*(x 8-x 5) < x 14-x 0 ∧
      x 0-2*x (5+c.extreme%4)+x 14=0 := by
  have hzero : ∀ p∈range 20,
      (∑ z∈range 15, (rowCoeff c p z:ℝ)*x z)=0 := by
    intro p hp
    exact row_dot _ x (mem_range.mp hp) (hr p (mem_range.mp hp)) (hAP p (mem_range.mp hp))
  have heq (z : ℕ) (hz : z∈range 15) :
      (∑ p∈range 20, (weight c p:ℝ)*(rowCoeff c p z:ℝ))=(targetCoeff c z:ℝ) := by
    have h := congrArg (fun z : ℤ => (z:ℝ)) (hc.2.2.2.2 ⟨z,mem_range.mp hz⟩)
    push_cast at h
    exact h
  have hs : (∑ z∈range 15, (targetCoeff c z:ℝ)*x z)=0 := by
    calc
      _ = ∑ z∈range 15, (∑ p∈range 20, (weight c p:ℝ)*(rowCoeff c p z:ℝ))*x z := by
        apply sum_congr rfl
        intro z hz
        rw [heq z hz]
      _ = ∑ p∈range 20, (weight c p:ℝ)*(∑ z∈range 15, (rowCoeff c p z:ℝ)*x z) := by
        simp only [sum_mul,mul_sum,mul_assoc]
        exact sum_comm
      _ = 0 := by
        apply sum_eq_zero
        intro p hp
        rw [hzero p hp,mul_zero]
  rw [gap_dot c x] at hs
  have hpos : 0 < ∑ i∈range 14, (gapWeight c i:ℝ)*(x (i+1)-x i) := by
    apply sum_pos'
    · intro i hi
      exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (ordered i (mem_range.mp hi)).le)
    · obtain ⟨i,hi⟩ := hc.2.2.2.1
      exact ⟨i.val,mem_range.mpr i.isLt,mul_pos (by exact_mod_cast hi) (sub_pos.mpr (ordered _ i.isLt))⟩
  refine ⟨by linarith,?_⟩
  have he := hAP c.extreme hc.1 (by rw [hc.2.2.1]; decide)
  rw [hc.2.1,hc.2.2.1] at he
  norm_num at he
  exact he

/-- A full interval of length at least 3N and a row spanning its global
minimum and maximum forbid a middle-repeat row when the proven span is
greater than four middle diameters. Both endpoint gaps are charged. -/
theorem endpoint_gap_exclusion {lo hi ml mr start finish N d : ℝ}
    (hWidth : 3*N ≤ finish-start)
    (hSpan : 4*(mr-ml) < hi-lo)
    (hExtreme : hi-lo ≤ 2*N)
    (hLeft : lo-start ≤ d)
    (hRight : finish-hi ≤ d)
    (hDouble : d ≤ mr-ml) : False := by
  linarith

theorem survivor_no_double (c : GapCert) (x : ℕ→ℝ)
    (hc : c∈certificates)
    (hr : ∀ p < 20, atRank c p < 6 ∨ atRank c p=6)
    (hAP : ∀ p < 20, atRank c p≠6 →
      x (4-p/4)-2*x (5+p%4)+x (9+atRank c p)=0)
    (ordered : ∀ i < 14, x i < x (i+1))
    {start finish N d : ℝ} (hWidth : 3*N ≤ finish-start)
    (hSteps : ∀ p < 20, atRank c p≠6 → x (5+p%4)-x (4-p/4) ≤ N)
    (hLeft : x 0-start ≤ d) (hRight : finish-x 14 ≤ d)
    (hDouble : d ≤ x 8-x 5) : False := by
  have hV : c.Valid := of_decide_eq_true (List.all_eq_true.mp gap_table_valid c hc)
  obtain ⟨hspan,hextreme⟩ := gap_certificate_sound c x hV hr hAP ordered
  have hstep := hSteps c.extreme hV.1 (by rw [hV.2.2.1]; decide)
  rw [hV.2.1] at hstep
  norm_num at hstep
  exact endpoint_gap_exclusion hWidth hspan (by linarith) hLeft hRight hDouble


open Tyler650.WindowSymmetry

/-- Each full row hits within one of its steps of each normalized open
endpoint. This applies also to the fractional phase, whose integer
normalization has length 3N+1. -/
theorem full_row_gap_bounds {S : Finset ℕ} {N d : ℕ} {k L lo hi : ℤ}
    (hL : 3*(N:ℤ) ≤ L) (hd : d∈S) (dp : 0 < d) (du : d ≤ N)
    (hMin : ∀ y∈pool S k L, lo ≤ y) (hMax : ∀ y∈pool S k L, y ≤ hi) :
    lo ≤ (d:ℤ) ∧ L-hi ≤ (d:ℤ) := by
  have dn : 0 < (d:ℤ) := by exact_mod_cast dp
  have dN : (d:ℤ) ≤ N := by exact_mod_cast du
  let f := (d:ℤ)-k%(d:ℤ)
  let l := L-1-(k+L-1)%(d:ℤ)
  have hfr := Int.emod_nonneg k dn.ne'
  have hfu := Int.emod_lt_of_pos k dn
  have hlr := Int.emod_nonneg (k+L-1) dn.ne'
  have hlu := Int.emod_lt_of_pos (k+L-1) dn
  have fwin : 0 < f ∧ f ≤ (d:ℤ) := by dsimp [f]; omega
  have lwin : L-(d:ℤ) ≤ l ∧ l < L := by dsimp [l]; omega
  have fdiv : (d:ℤ)∣k+f := by
    refine ⟨k/(d:ℤ)+1,?_⟩
    have h := Int.emod_add_mul_ediv k (d:ℤ)
    dsimp [f]
    rw [mul_add,mul_one]
    omega
  have ldiv : (d:ℤ)∣k+l := by
    refine ⟨(k+L-1)/(d:ℤ),?_⟩
    have h := Int.emod_add_mul_ediv (k+L-1) (d:ℤ)
    dsimp [l]
    omega
  have fpool : f∈pool S k L := mem_pool.mpr ⟨fwin.1,by omega,d,hd,fdiv⟩
  have lpool : l∈pool S k L := mem_pool.mpr ⟨by omega,lwin.2,d,hd,ldiv⟩
  exact ⟨(hMin f fpool).trans fwin.2,by have h := hMax l lpool; omega⟩

theorem normalized_survivor_no_double (c : GapCert) (z : ℕ→ℤ)
    {S : Finset ℕ} {N d : ℕ} {k : ℤ} {t : Bool}
    (hc : c∈certificates)
    (hr : ∀ p < 20, atRank c p < 6 ∨ atRank c p=6)
    (hAP : ∀ p < 20, atRank c p≠6 →
      z (4-p/4)-2*z (5+p%4)+z (9+atRank c p)=0)
    (ordered : ∀ i < 14, z i < z (i+1))
    (hSteps : ∀ p < 20, atRank c p≠6 → z (5+p%4)-z (4-p/4) ≤ (N:ℤ))
    (hMin : ∀ y∈pool S k (phaseLength N t), z 0 ≤ y)
    (hMax : ∀ y∈pool S k (phaseLength N t), y ≤ z 14)
    (hd : d∈S) (dp : 0 < d) (du : d ≤ N)
    (hDouble : ∃ a∈row d k (phaseLength N t), ∃ b∈row d k (phaseLength N t),
      a < b ∧ z 5 ≤ a ∧ b ≤ z 8) : False := by
  have hL : 3*(N:ℤ) ≤ phaseLength N t := by cases t <;> simp [phaseLength]
  obtain ⟨hl,hu⟩ := full_row_gap_bounds hL hd dp du hMin hMax
  obtain ⟨a,ha,b,hb,hab,ha',hb'⟩ := hDouble
  have hdiv := dvd_sub (mem_row.mp hb).2.2 (mem_row.mp ha).2.2
  obtain ⟨q,hq⟩ := hdiv
  have hdiff : b-a=(d:ℤ)*q := by
    calc
      _ = (k+b)-(k+a) := by ring
      _ = _ := hq
  have dn : 0 < (d:ℤ) := by exact_mod_cast dp
  have hqPos : 1 ≤ q := by
    by_contra! h
    have hh := mul_nonpos_of_nonneg_of_nonpos dn.le (show q ≤ 0 by omega)
    omega
  have hstep := mul_le_mul_of_nonneg_left hqPos dn.le
  rw [mul_one] at hstep
  have hmid : (d:ℤ) ≤ z 8-z 5 := by omega
  apply survivor_no_double c (fun i => (z i:ℝ)) hc hr
    (start:=0) (finish:=(phaseLength N t:ℝ)) (N:=(N:ℝ)) (d:=(d:ℝ))
  · intro p hp hne
    exact_mod_cast hAP p hp hne
  · intro i hi
    exact_mod_cast ordered i hi
  · rw [sub_zero]
    exact_mod_cast hL
  · intro p hp hne
    exact_mod_cast hSteps p hp hne
  · rw [sub_zero]
    exact_mod_cast hl
  · exact (by exact_mod_cast hu : (phaseLength N t:ℝ)-(z 14:ℝ) ≤ (d:ℝ))
  · exact (by exact_mod_cast hmid : (d:ℝ) ≤ (z 8:ℝ)-(z 5:ℝ))


/-- Actual CRT-positive sharp 15-single control. These arithmetic
conditions give every row exactly three hits in the common open window,
with one middle hit, and all listed marks in the declared inventory.
It refutes rank-only or order-only exclusion of the twelve residuals. -/
def controlRows : List (ℕ×ℤ×ℤ×ℤ) := [
  (71,71,142,213),
  (73,71,144,217),
  (76,71,147,223),
  (75,67,142,217),
  (80,67,147,227),
  (74,65,139,213),
  (79,65,144,223),
  (82,65,147,229),
  (78,61,139,217),
  (81,61,142,223),
  (83,61,144,227),
  (86,61,147,233),
  (84,55,139,223),
  (87,55,142,229),
  (89,55,144,233)
]

def controlMarks : List ℤ := [55,61,65,67,71,139,142,144,147,213,217,223,227,229,233]

theorem crt_positive_control :
    controlRows.length=15 ∧ (controlRows.map Prod.fst).Nodup ∧ controlMarks.length=15 ∧
    controlRows.all (fun (d,a,b,c) => decide (0 < d ∧ d ≤ 89 ∧
      0 < a ∧ a ≤ 89 ∧ 89 < b ∧ b ≤ 178 ∧ 178 < c ∧ c < 267 ∧
      b-a=(d:ℤ) ∧ c-b=(d:ℤ) ∧ (d:ℤ)∣(202031695581934794975533:ℤ)+a ∧
      a-(d:ℤ) ≤ 0 ∧ 267 ≤ c+(d:ℤ) ∧ a∈controlMarks ∧ b∈controlMarks ∧ c∈controlMarks))=true := by decide +kernel

#print axioms gap_table_valid
#print axioms gap_certificate_sound
#print axioms endpoint_gap_exclusion
#print axioms survivor_no_double
#print axioms full_row_gap_bounds
#print axioms normalized_survivor_no_double
#print axioms crt_positive_control
end Tyler650.Rank546
