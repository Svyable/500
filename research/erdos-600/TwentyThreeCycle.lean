import Std

namespace Erdos600
namespace TwentyThreeCycle

def rowPairs : List Nat := [3,5,6,9,10,12,17,18,20,24,33,34,36,40,48]
def canonical : List (List Nat) := [[3,6,12,24,48,33],[3,6,12,9,48,48],[3,6,5,24,48,40],[3,3,12,12,48,48]]
def bit (m i : Nat) : Nat := m / 2^i % 2

def withinCap (rs : List Nat) (cap : Nat → Nat) : Bool :=
  (List.range 6).all fun j => decide ((rs.map fun r => bit r j).sum ≤ cap j)

def chooseRows : Nat → List Nat → (Nat → Nat) → List (List Nat)
  | 0, _, _ => [[]]
  | n+1, allowed, cap => allowed.flatMap fun r =>
      if withinCap [r] cap then
        (chooseRows n (allowed.filter fun x => decide (r≤x)) (fun j => cap j-bit r j)).map (r::·)
      else []

def legal (rs : List Nat) : Bool :=
  (List.range 6).all fun j => ((rs.map fun r => bit r j).sum == 2)

def validMatrices : List (List Nat) := (chooseRows 6 rowPairs (fun _ => 2)).filter legal

/-- The full finite table of sorted missing matrices, column permutations,
and the resulting canonical cycle type. Row relabeling is represented by
equality of multiplicities. -/
def certificates : List (List Nat × List Nat × Nat) := [
  ([3,3,12,12,48,48], [0,1,2,3,4,5], 3),
  ([3,3,12,20,40,48], [4,5,0,1,3,2], 1),
  ([3,3,12,24,36,48], [4,5,0,1,2,3], 1),
  ([3,3,20,20,40,40], [0,1,2,4,3,5], 3),
  ([3,3,20,24,36,40], [4,5,0,2,1,3], 1),
  ([3,3,24,24,36,36], [0,1,2,4,5,3], 3),
  ([3,5,6,24,40,48], [0,1,2,3,4,5], 2),
  ([3,5,10,12,48,48], [0,1,3,2,4,5], 1),
  ([3,5,10,20,40,48], [0,1,5,2,4,3], 0),
  ([3,5,10,24,36,48], [0,1,5,2,3,4], 0),
  ([3,5,12,18,40,48], [0,1,5,4,2,3], 0),
  ([3,5,12,24,34,48], [0,1,5,4,3,2], 0),
  ([3,5,18,20,40,40], [0,1,3,4,2,5], 1),
  ([3,5,18,24,36,40], [0,1,5,3,2,4], 0),
  ([3,5,20,24,34,40], [0,1,5,3,4,2], 0),
  ([3,5,24,24,34,36], [0,1,3,4,5,2], 1),
  ([3,6,9,12,48,48], [0,1,2,3,4,5], 1),
  ([3,6,9,20,40,48], [0,1,2,5,3,4], 0),
  ([3,6,9,24,36,48], [0,1,2,5,4,3], 0),
  ([3,6,12,17,40,48], [0,1,2,3,5,4], 0),
  ([3,6,12,24,33,48], [0,1,2,3,4,5], 0),
  ([3,6,17,20,40,40], [0,1,2,4,3,5], 1),
  ([3,6,17,24,36,40], [0,1,2,4,5,3], 0),
  ([3,6,20,24,33,40], [0,1,2,4,3,5], 0),
  ([3,6,24,24,33,36], [0,1,2,4,5,3], 1),
  ([3,9,10,20,36,48], [0,1,3,2,4,5], 2),
  ([3,9,12,18,36,48], [0,1,4,5,2,3], 0),
  ([3,9,12,20,34,48], [0,1,4,5,3,2], 0),
  ([3,9,18,20,36,40], [0,1,3,5,2,4], 0),
  ([3,9,18,24,36,36], [0,1,4,3,2,5], 1),
  ([3,9,20,20,34,40], [0,1,4,3,5,2], 1),
  ([3,9,20,24,34,36], [0,1,3,5,4,2], 0),
  ([3,10,12,17,36,48], [0,1,3,2,5,4], 0),
  ([3,10,12,20,33,48], [0,1,3,2,4,5], 0),
  ([3,10,17,20,36,40], [0,1,4,2,5,3], 0),
  ([3,10,17,24,36,36], [0,1,4,2,3,5], 1),
  ([3,10,20,20,33,40], [0,1,4,2,5,3], 1),
  ([3,10,20,24,33,36], [0,1,4,2,3,5], 0),
  ([3,12,12,17,34,48], [0,1,4,5,3,2], 1),
  ([3,12,12,18,33,48], [0,1,4,5,2,3], 1),
  ([3,12,17,18,36,40], [0,1,3,4,2,5], 2),
  ([3,12,17,20,34,40], [0,1,4,3,5,2], 0),
  ([3,12,17,24,34,36], [0,1,3,4,5,2], 0),
  ([3,12,18,20,33,40], [0,1,3,4,2,5], 0),
  ([3,12,18,24,33,36], [0,1,4,3,2,5], 0),
  ([3,12,20,24,33,34], [0,1,3,4,5,2], 2),
  ([5,5,10,10,48,48], [0,2,1,3,4,5], 3),
  ([5,5,10,18,40,48], [4,0,5,1,3,2], 1),
  ([5,5,10,24,34,48], [4,0,5,1,2,3], 1),
  ([5,5,18,18,40,40], [0,2,1,4,3,5], 3),
  ([5,5,18,24,34,40], [4,0,5,2,1,3], 1),
  ([5,5,24,24,34,34], [0,2,1,4,5,3], 3),
  ([5,6,9,10,48,48], [0,2,1,3,4,5], 1),
  ([5,6,9,18,40,48], [0,2,1,5,3,4], 0),
  ([5,6,9,24,34,48], [0,2,1,5,4,3], 0),
  ([5,6,10,17,40,48], [0,2,1,3,5,4], 0),
  ([5,6,10,24,33,48], [0,2,1,3,4,5], 0),
  ([5,6,17,18,40,40], [0,2,1,4,3,5], 1),
  ([5,6,17,24,34,40], [0,2,1,4,5,3], 0),
  ([5,6,18,24,33,40], [0,2,1,4,3,5], 0),
  ([5,6,24,24,33,34], [0,2,1,4,5,3], 1),
  ([5,9,10,18,36,48], [0,2,5,1,3,4], 0),
  ([5,9,10,20,34,48], [0,2,5,1,4,3], 0),
  ([5,9,12,18,34,48], [0,3,1,2,4,5], 2),
  ([5,9,18,18,36,40], [0,4,1,3,5,2], 1),
  ([5,9,18,20,34,40], [0,3,1,5,2,4], 0),
  ([5,9,18,24,34,36], [0,3,1,5,4,2], 0),
  ([5,9,20,24,34,34], [0,4,1,3,2,5], 1),
  ([5,10,10,17,36,48], [0,4,1,5,3,2], 1),
  ([5,10,10,20,33,48], [0,4,1,5,2,3], 1),
  ([5,10,12,17,34,48], [0,3,1,2,5,4], 0),
  ([5,10,12,18,33,48], [0,3,1,2,4,5], 0),
  ([5,10,17,18,36,40], [0,2,5,3,1,4], 0),
  ([5,10,17,20,34,40], [0,3,1,4,2,5], 2),
  ([5,10,17,24,34,36], [0,3,1,4,5,2], 0),
  ([5,10,18,20,33,40], [0,3,1,4,2,5], 0),
  ([5,10,18,24,33,36], [0,3,1,4,5,2], 2),
  ([5,10,20,24,33,34], [0,2,5,3,4,1], 0),
  ([5,12,17,18,34,40], [0,2,5,4,1,3], 0),
  ([5,12,17,24,34,34], [0,4,1,2,3,5], 1),
  ([5,12,18,18,33,40], [0,4,1,2,5,3], 1),
  ([5,12,18,24,33,34], [0,2,5,4,3,1], 0),
  ([6,6,9,9,48,48], [0,2,3,1,4,5], 3),
  ([6,6,9,17,40,48], [0,4,5,1,3,2], 1),
  ([6,6,9,24,33,48], [0,4,5,1,2,3], 1),
  ([6,6,17,17,40,40], [0,2,3,4,1,5], 3),
  ([6,6,17,24,33,40], [0,4,5,2,1,3], 1),
  ([6,6,24,24,33,33], [0,2,3,4,5,1], 3),
  ([6,9,9,18,36,48], [4,0,1,5,3,2], 1),
  ([6,9,9,20,34,48], [4,0,1,5,2,3], 1),
  ([6,9,10,17,36,48], [0,2,3,1,5,4], 0),
  ([6,9,10,20,33,48], [0,2,3,1,4,5], 0),
  ([6,9,12,17,34,48], [0,3,2,1,5,4], 0),
  ([6,9,12,18,33,48], [0,3,2,1,4,5], 0),
  ([6,9,17,18,36,40], [0,2,3,5,1,4], 0),
  ([6,9,17,20,34,40], [0,3,2,5,1,4], 0),
  ([6,9,17,24,34,36], [0,3,4,1,2,5], 2),
  ([6,9,18,20,33,40], [0,3,4,1,5,2], 2),
  ([6,9,18,24,33,36], [0,3,2,5,4,1], 0),
  ([6,9,20,24,33,34], [0,2,3,5,4,1], 0),
  ([6,10,12,17,33,48], [0,3,4,5,1,2], 2),
  ([6,10,17,17,36,40], [4,0,1,3,5,2], 1),
  ([6,10,17,20,33,40], [0,3,2,4,1,5], 0),
  ([6,10,17,24,33,36], [0,3,2,4,5,1], 0),
  ([6,10,20,24,33,33], [4,0,1,3,2,5], 1),
  ([6,12,17,17,34,40], [4,0,1,2,5,3], 1),
  ([6,12,17,18,33,40], [0,2,3,4,1,5], 0),
  ([6,12,17,24,33,34], [0,2,3,4,5,1], 0),
  ([6,12,18,24,33,33], [4,0,1,2,3,5], 1),
  ([9,9,18,18,36,36], [0,2,4,1,3,5], 3),
  ([9,9,18,20,34,36], [4,0,2,5,1,3], 1),
  ([9,9,20,20,34,34], [0,2,4,1,5,3], 3),
  ([9,10,17,18,36,36], [0,2,4,1,3,5], 1),
  ([9,10,17,20,34,36], [0,2,4,1,5,3], 0),
  ([9,10,18,20,33,36], [0,2,4,1,3,5], 0),
  ([9,10,20,20,33,34], [0,2,4,1,5,3], 1),
  ([9,12,17,18,34,36], [0,2,4,5,1,3], 0),
  ([9,12,17,20,34,34], [0,4,2,1,3,5], 1),
  ([9,12,18,18,33,36], [0,4,2,1,5,3], 1),
  ([9,12,18,20,33,34], [0,2,4,5,3,1], 0),
  ([10,10,17,17,36,36], [0,2,4,3,1,5], 3),
  ([10,10,17,20,33,36], [0,4,2,5,1,3], 1),
  ([10,10,20,20,33,33], [0,2,4,3,5,1], 3),
  ([10,12,17,17,34,36], [4,0,2,1,5,3], 1),
  ([10,12,17,18,33,36], [0,2,4,3,1,5], 0),
  ([10,12,17,20,33,34], [0,2,4,3,5,1], 0),
  ([10,12,18,20,33,33], [4,0,2,1,3,5], 1),
  ([12,12,17,17,34,34], [0,2,4,5,1,3], 3),
  ([12,12,17,18,33,34], [0,2,4,5,1,3], 1),
  ([12,12,18,18,33,33], [0,2,4,5,3,1], 3)
]

def permuteMaskAux (m i : Nat) : List Nat → Nat
  | [] => 0
  | j::p => bit m i * 2^j + permuteMaskAux m (i+1) p

def permuteMask (m : Nat) (p : List Nat) := permuteMaskAux m 0 p

def countMask (l : List Nat) (m : Nat) : Nat := l.countP (fun x => x == m)

def permutationCheck (p : List Nat) : Bool :=
  (p.length == 6) && p.all (fun j=>decide (j<6)) &&
    (List.range 6).all (fun j => countMask p j == 1)

def certificateOK (rs : List Nat) (c : List Nat × List Nat × Nat) : Bool :=
  let t := rs.map (fun m => permuteMask m c.2.1)
  let dst := (canonical[c.2.2]?).getD []
  (rs == c.1) && permutationCheck c.2.1 && decide (c.2.2 < 4) &&
    t.all (fun m => rowPairs.contains m) &&
    rowPairs.all (fun m => countMask t m == countMask dst m)

def hasCertificate (rs : List Nat) : Bool := certificates.any (certificateOK rs)

private theorem all_member {A : Type} (l : List A) (f : A → Bool)
    (h : l.all f=true) {x : A} (hx : x ∈ l) : f x=true := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with e|e
    · subst x
      exact h.1
    exact ih h.2 e

private theorem all_of_point {A : Type} (l : List A) (f : A → Bool)
    (h : ∀ x∈l, f x=true) : l.all f=true := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.all_cons,Bool.and_eq_true]
    exact ⟨h a (by simp),ih (fun x hx => h x (by simp [hx]))⟩

private theorem within_head (r : Nat) (rs : List Nat) (cap : Nat → Nat)
    (h : withinCap (r::rs) cap=true) : withinCap [r] cap=true := by
  unfold withinCap at h ⊢
  apply all_of_point
  intro j hj
  have a := all_member (List.range 6)
    (fun j => decide ((((r::rs).map fun q => bit q j)).sum≤cap j)) h hj
  have b := decide_eq_true_eq.mp a
  simp only [List.map_cons,List.sum_cons] at b
  apply decide_eq_true_eq.mpr
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
  omega

private theorem within_tail (r : Nat) (rs : List Nat) (cap : Nat → Nat)
    (h : withinCap (r::rs) cap=true) : withinCap rs (fun j => cap j-bit r j)=true := by
  unfold withinCap at h ⊢
  apply all_of_point
  intro j hj
  have a := all_member (List.range 6)
    (fun j => decide ((((r::rs).map fun q => bit q j)).sum≤cap j)) h hj
  have b := decide_eq_true_eq.mp a
  simp only [List.map_cons,List.sum_cons] at b
  change decide ((rs.map fun q => bit q j).sum≤cap j-bit r j)=true
  exact decide_eq_true_eq.mpr (by omega)

private theorem legal_within (rs : List Nat) (h : legal rs=true) :
    withinCap rs (fun _ => 2)=true := by
  unfold withinCap
  apply all_of_point
  intro j hj
  have a := all_member (List.range 6) (fun j => ((rs.map fun r => bit r j).sum==2)) h hj
  have b : (rs.map fun r => bit r j).sum=2 := by simpa using a
  change decide ((rs.map fun r => bit r j).sum≤2)=true
  exact decide_eq_true_eq.mpr (by omega)

theorem choose_complete (rs allowed : List Nat) (cap : Nat → Nat)
    (sorted : rs.Pairwise (fun a b => a≤b))
    (each : ∀ r ∈ rs, r ∈ allowed) (fits : withinCap rs cap=true) :
    rs ∈ chooseRows rs.length allowed cap := by
  induction rs generalizing allowed cap with
  | nil => simp [chooseRows]
  | cons r rs ih =>
    change r::rs ∈ chooseRows (rs.length+1) allowed cap
    rw [chooseRows]
    apply List.mem_flatMap.mpr
    refine ⟨r,each r (by simp),?_⟩
    have head := within_head r rs cap fits
    simp only [head,if_true]
    apply List.mem_map.mpr
    have tail := List.pairwise_cons.mp sorted
    refine ⟨rs,?_,rfl⟩
    apply ih _ _ tail.2 _ (within_tail r rs cap fits)
    intro z hz
    apply List.mem_filter.mpr
    exact ⟨each z (by simp [hz]), by simpa using tail.1 z hz⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem matrix_count : validMatrices.length=130 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalization_table : validMatrices.all hasCertificate=true := by decide

/-- Exact finite normalization coverage for every sorted six-row mask
matrix with the stipulated row pairs and column totals. -/
theorem normalized_missing_matrix (rs : List Nat) (len : rs.length=6)
    (sorted : rs.Pairwise (fun a b => a≤b))
    (each : ∀ r ∈ rs, r ∈ rowPairs) (cols : legal rs=true) :
    hasCertificate rs=true := by
  have mem := choose_complete rs rowPairs (fun _ => 2) sorted each (legal_within rs cols)
  rw [len] at mem
  have valid : rs ∈ validMatrices := List.mem_filter.mpr ⟨mem,cols⟩
  exact all_member validMatrices hasCertificate normalization_table valid

private theorem any_witness {A : Type} (l : List A) (f : A → Bool)
    (h : l.any f=true) : ∃ a∈l, f a=true := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    simp only [List.any_cons,Bool.or_eq_true] at h
    rcases h with h|h
    · exact ⟨a,by simp,h⟩
    obtain ⟨b,hb,q⟩ := ih h
    exact ⟨b,by simp [hb],q⟩

private theorem countRangeSix : ∀ j : Fin 6, countMask (List.range 6) j.val=1 := by decide

private theorem canonical_pairs : ∀ k : Fin 4,
    ((canonical[k.val]?).getD []).all (fun m=>rowPairs.contains m)=true := by decide

/-- The checked certificate carries actual permutations, not only a
numerical or row-count match. The first relabels the six low columns;
the second identifies the row multiset after that relabeling. -/
theorem certificate_witness_permutations (rs : List Nat) (h : hasCertificate rs=true) :
    ∃ (p : List Nat) (k : Fin 4),
      (∃ c∈certificates,p=c.2.1) ∧
      List.Perm p (List.range 6) ∧
        List.Perm (rs.map (fun m=>permuteMask m p)) ((canonical[k.val]?).getD []) := by
  obtain ⟨c,hc,v⟩ := any_witness certificates (certificateOK rs) h
  let p := c.2.1
  let t := rs.map (fun m=>permuteMask m p)
  let dst := (canonical[c.2.2]?).getD []
  unfold certificateOK at v
  change ((rs == c.1) && permutationCheck p && decide (c.2.2<4) &&
    t.all (fun m=>rowPairs.contains m) &&
    rowPairs.all (fun m=>countMask t m==countMask dst m))=true at v
  simp only [Bool.and_eq_true,and_assoc,decide_eq_true_eq] at v
  obtain ⟨_,hp,hk,ht,hcount⟩ := v
  unfold permutationCheck at hp
  simp only [Bool.and_eq_true,and_assoc] at hp
  obtain ⟨_,hrange,hcounts⟩ := hp
  let k : Fin 4 := ⟨c.2.2,hk⟩
  refine ⟨p,k,⟨c,hc,rfl⟩,?_,?_⟩
  · apply List.perm_iff_count.mpr
    intro m
    change countMask p m=countMask (List.range 6) m
    by_cases small : m<6
    · have mem : m∈List.range 6 := List.mem_range.mpr small
      have a := all_member (List.range 6) (fun j=>countMask p j==1) hcounts mem
      have b : countMask p m=1 := by simpa using a
      rw [b,countRangeSix ⟨m,small⟩]
    have noP : m∉p := by
      intro h
      have a := all_member p (fun j=>decide (j<6)) hrange h
      exact small (decide_eq_true_eq.mp a)
    have noR : m∉List.range 6 := fun h=>small (List.mem_range.mp h)
    change List.count m p=List.count m (List.range 6)
    rw [List.count_eq_zero_of_not_mem noP,List.count_eq_zero_of_not_mem noR]
  · change List.Perm t dst
    apply List.perm_iff_count.mpr
    intro m
    change countMask t m=countMask dst m
    by_cases mem : m∈rowPairs
    · have a := all_member rowPairs (fun m=>countMask t m==countMask dst m) hcount mem
      simpa using a
    have noT : m∉t := by
      intro h
      have a := all_member t (fun m=>rowPairs.contains m) ht h
      exact mem (by simpa using a)
    have destValid := canonical_pairs k
    change dst.all (fun m=>rowPairs.contains m)=true at destValid
    have noDst : m∉dst := by
      intro h
      have a := all_member dst (fun m=>rowPairs.contains m) destValid h
      exact mem (by simpa using a)
    change List.count m t=List.count m dst
    rw [List.count_eq_zero_of_not_mem noT,List.count_eq_zero_of_not_mem noDst]

theorem certificate_permutations (rs : List Nat) (h : hasCertificate rs=true) :
    ∃ (p : List Nat) (k : Fin 4),
      List.Perm p (List.range 6) ∧
        List.Perm (rs.map (fun m=>permuteMask m p)) ((canonical[k.val]?).getD []) := by
  obtain ⟨p,k,_,hp,hr⟩ := certificate_witness_permutations rs h
  exact ⟨p,k,hp,hr⟩

#print axioms certificate_witness_permutations
#print axioms certificate_permutations
#print axioms choose_complete
#print axioms matrix_count
#print axioms normalization_table
#print axioms normalized_missing_matrix
end TwentyThreeCycle
end Erdos600
