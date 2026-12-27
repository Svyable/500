import MomentCertificates
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

/-!
# Exact support and error-correction distance for moment tomography

The support product argument is the classical product-code distance
mechanism (Peter Elias, 1954), here for binary row/column moment fibres
and ternary signed differences, not assuming a linear code over the
ternary alphabet. See also Hajdu and Tijdeman, discrete tomography,
on integer switching configurations. The endpoint switches are the
classical height-one vectors already credited in the parent modules.

The extra finite certificate uses the same structural signed-key
enumerator and permutation-preserving sort from MomentCertificates.
Each half list is checked to be injective. After excluding 0 and the
two keys of the known switch, the combined reflected list is checked
to have no duplicate. This identifies every endpoint signed vector,
not just the existence of one.
-/

namespace MomentTomography

open Finset
open scoped BigOperators

/-- Nonzero support size of a signed axis. -/
def axisSupport {n : ℕ} (v : Fin n → ℤ) : ℕ :=
  (univ.filter fun i => v i ≠ 0).card

/-- The exact differing-cell set measured on a full binary grid. -/
def differing {m n : ℕ} (P Q : Grid m n) : Finset (Fin m × Fin n) :=
  univ.filter fun p => P p.1 p.2 ≠ Q p.1 p.2

/-- Ordinary Hamming distance on the full cell readout. -/
def gridDistance {m n : ℕ} (P Q : Grid m n) : ℕ :=
  (differing P Q).card

theorem distance_columns {m n : ℕ} (P Q : Grid m n) :
    gridDistance P Q = ∑ j, axisSupport (fun i => diff P Q i j) := by
  classical
  unfold gridDistance differing axisSupport
  simp only [card_eq_sum_ones, sum_filter]
  rw [← Finset.univ_product_univ, Finset.sum_product, Finset.sum_comm]
  simp [diff_cell_zero]

theorem distance_comm {m n : ℕ} (P Q : Grid m n) :
    gridDistance P Q = gridDistance Q P := by
  unfold gridDistance
  congr 1
  ext e
  simp [differing, ne_comm]

theorem distance_triangle {m n : ℕ} (P Q R : Grid m n) :
    gridDistance P Q ≤ gridDistance P R + gridDistance R Q := by
  classical
  have hs : differing P Q ⊆ differing P R ∪ differing R Q := by
    intro e he
    have h := (mem_filter.mp he).2
    by_cases hPR : P e.1 e.2 = R e.1 e.2
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, fun hRQ => h (hPR.trans hRQ)⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hPR⟩)
  unfold gridDistance
  exact (card_le_card hs).trans (card_union_le _ _)

theorem distance_zero_iff {m n : ℕ} (P Q : Grid m n) :
    gridDistance P Q = 0 ↔ P = Q := by
  constructor
  · intro h
    funext i j
    by_contra hne
    have hm : (i,j) ∈ differing P Q := mem_filter.mpr ⟨mem_univ _,hne⟩
    have hp := card_pos.mpr ⟨_,hm⟩
    exact (Nat.ne_of_gt hp) h
  · rintro rfl
    simp [gridDistance, differing]

/-- Lower support bound on every nonzero ternary vector in an axis moment
nullspace. The empty nullspace case is allowed. -/
def AxisSupportBound (k n d : ℕ) : Prop :=
  ∀ v : Fin n → ℤ, Ternary v → LowVanish k v → v ≠ 0 → d ≤ axisSupport v

/-- One nonzero row produces at least dCol nonzero columns, each carrying
at least dRow cells. No assumption that the ternary set is a linear space. -/
theorem distance_product_lower {k m n dRow dCol : ℕ}
    (hm : AxisSupportBound k m dRow) (hn : AxisSupportBound k n dCol)
    {P Q : Grid m n} (hne : P ≠ Q) (h : SameLowReports k P Q) :
    dRow*dCol ≤ gridDistance P Q := by
  classical
  have hex : ∃ i j, diff P Q i j ≠ 0 := by
    by_contra hx
    apply hne ((diff_zero_iff P Q).1 ?_)
    funext i j
    by_contra hz
    exact hx ⟨i,j,hz⟩
  obtain ⟨i,j,hij⟩ := hex
  let J : Finset (Fin n) := univ.filter fun j => diff P Q i j ≠ 0
  have hJ : dCol ≤ J.card := hn (diff P Q i) (diff_ternary P Q i) (h.1 i)
    (fun hz => hij (congrFun hz j))
  have hcolumn (a : Fin n) (ha : a ∈ J) :
      dRow ≤ axisSupport (fun i => diff P Q i a) := by
    exact hm _ (fun x => diff_ternary P Q x a) (h.2 a)
      (fun e => (mem_filter.mp ha).2 (congrFun e i))
  calc
    _ ≤ J.card*dRow := by rw [mul_comm dRow dCol]; exact Nat.mul_le_mul_right _ hJ
    _ = ∑ _j ∈ J, dRow := by simp
    _ ≤ ∑ j ∈ J, axisSupport (fun i => diff P Q i j) :=
      sum_le_sum fun j hj => hcolumn j hj
    _ ≤ ∑ j, axisSupport (fun i => diff P Q i j) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ = _ := (distance_columns P Q).symm

/-- The actual positive and negative outer-product grids attain the product
of the axis supports, with no additional slack. -/
theorem outer_distance {m n : ℕ} (u : Fin m → ℤ) (v : Fin n → ℤ)
    (hu : Ternary u) (hv : Ternary v) :
    gridDistance (positiveGrid u v) (negativeGrid u v) = axisSupport u * axisSupport v := by
  classical
  rw [distance_columns, diff_witness u v hu hv]
  have hcol (j : Fin n) : axisSupport (fun i => outer u v i j) =
      if v j ≠ 0 then axisSupport u else 0 := by
    by_cases h : v j = 0
    · simp [axisSupport, outer, h]
    · simp [axisSupport, outer, h, mul_eq_zero]
  simp only [hcol]
  rw [← sum_filter]
  simp [axisSupport, mul_comm]

/-- The true Hamming midpoint: from the differing-cell set choose at most
t cells and flip them to the second grid. Thus every pair at distance at
most 2t has a common corrupted readout at radius t. -/
theorem midpoint {m n : ℕ} (P Q : Grid m n) (t : ℕ)
    (h : gridDistance P Q ≤ 2*t) :
    ∃ C : Grid m n, gridDistance P C ≤ t ∧ gridDistance Q C ≤ t := by
  classical
  let D := differing P Q
  let u := min t D.card
  obtain ⟨S, hS, hs⟩ := exists_subset_card_eq (s := D) (n := u) (min_le_right _ _)
  let C : Grid m n := fun i j => if (i,j) ∈ S then Q i j else P i j
  have hPC : differing P C = S := by
    ext e
    obtain ⟨i,j⟩ := e
    by_cases he : (i,j) ∈ S
    · have hd := (mem_filter.mp (hS he)).2
      simp [differing,C,he,hd]
    · simp [differing,C,he]
  have hQC : differing Q C = D \ S := by
    ext e
    obtain ⟨i,j⟩ := e
    by_cases he : (i,j) ∈ S
    · simp [differing,C,he]
    · simp [D,differing,C,he, ne_comm]
  refine ⟨C, ?_, ?_⟩
  · unfold gridDistance
    rw [hPC,hs]
    exact min_le_left _ _
  · unfold gridDistance
    rw [hQC, card_sdiff_of_subset hS, hs]
    change D.card ≤ 2*t at h
    dsimp [u]
    omega

/-- Full-grid error correction with exact row/column moment reports. -/
def Corrects (k m n t : ℕ) : Prop :=
  ∀ C P Q : Grid m n, SameLowReports k P Q →
    gridDistance C P ≤ t → gridDistance C Q ≤ t → P = Q

/-- An attained nonzero minimum distance gives the sharp worst-case unique
correction radius. The corrupted readout itself need not have exact reports. -/
theorem corrects_iff {k m n D t : ℕ}
    (hmin : ∀ P Q : Grid m n, P ≠ Q → SameLowReports k P Q → D ≤ gridDistance P Q)
    (hatt : ∃ P Q : Grid m n, P ≠ Q ∧ SameLowReports k P Q ∧ gridDistance P Q = D) :
    Corrects k m n t ↔ 2*t < D := by
  constructor
  · intro hc
    by_contra hn
    obtain ⟨P,Q,hne,hrep,hd⟩ := hatt
    obtain ⟨C,hPC,hQC⟩ := midpoint P Q t (by omega)
    exact hne (hc C P Q hrep (distance_comm C P ▸ hPC) (distance_comm C Q ▸ hQC))
  · intro h C P Q hrep hCP hCQ
    by_contra hne
    have hD := hmin P Q hne hrep
    have ht := distance_triangle P Q C
    rw [distance_comm P C] at ht
    omega

/-! ## Endpoint signed-key classification -/

private theorem trit_cases (x : ℤ) (h : -1 ≤ x ∧ x ≤ 1) :
    x = -1 ∨ x = 0 ∨ x = 1 := by omega

/-- If the structural half enumerator has no repeated key, weighted sums
identify all actual ternary vectors on that half. -/
theorem weighted_injective_of_nodup (w : ℕ → ℤ) (s n : ℕ)
    (hN : (signedSums w n s).Nodup)
    (u v : Fin n → ℤ) (hu : Ternary u) (hv : Ternary v)
    (he : weightedSum w s u = weightedSum w s v) : u = v := by
  induction n generalizing s with
  | zero =>
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    let rest := signedSums w n (s+1)
    let L := rest.map (fun z => -w s + z)
    let R := rest.map (fun z => w s + z)
    have hN' : (L ++ (rest ++ R)).Nodup := hN
    have hD1 := List.disjoint_left.mp (List.disjoint_of_nodup_append hN')
    have hD2 := List.disjoint_left.mp (List.disjoint_of_nodup_append hN'.of_append_right)
    have hrest : rest.Nodup := hN'.of_append_right.of_append_left
    have hL (a : Fin (n+1) → ℤ) (ha : Ternary a) (h0 : a 0 = -1) :
        weightedSum w s a ∈ L := by
      rw [weighted_succ]
      exact List.mem_map.mpr ⟨_, weighted_mem w (s+1) n _ (fun i => ha i.succ), by simp [h0]⟩
    have hM (a : Fin (n+1) → ℤ) (ha : Ternary a) (h0 : a 0 = 0) :
        weightedSum w s a ∈ rest := by
      rw [weighted_succ,h0,zero_mul,zero_add]
      exact weighted_mem w (s+1) n _ (fun i => ha i.succ)
    have hR (a : Fin (n+1) → ℤ) (ha : Ternary a) (h0 : a 0 = 1) :
        weightedSum w s a ∈ R := by
      rw [weighted_succ]
      exact List.mem_map.mpr ⟨_, weighted_mem w (s+1) n _ (fun i => ha i.succ), by simp [h0]⟩
    have hh : u 0 = v 0 := by
      rcases trit_cases (u 0) (hu 0) with h1 | h1 | h1 <;>
        rcases trit_cases (v 0) (hv 0) with h2 | h2 | h2 <;> try omega
      · exact (hD1 (hL u hu h1) (List.mem_append.mpr (Or.inl (by rw [he]; exact hM v hv h2)))).elim
      · exact (hD1 (hL u hu h1) (List.mem_append.mpr (Or.inr (by rw [he]; exact hR v hv h2)))).elim
      · exact (hD1 (hL v hv h2) (List.mem_append.mpr (Or.inl (by rw [← he]; exact hM u hu h1)))).elim
      · exact (hD2 (hM u hu h1) (by rw [he]; exact hR v hv h2)).elim
      · exact (hD1 (hL v hv h2) (List.mem_append.mpr (Or.inr (by rw [← he]; exact hR u hu h1)))).elim
      · exact (hD2 (hM v hv h2) (by rw [← he]; exact hR u hu h1)).elim
    have ht : weightedSum w (s+1) (fun i : Fin n => u i.succ) =
        weightedSum w (s+1) (fun i : Fin n => v i.succ) := by
      rw [weighted_succ, weighted_succ, hh] at he
      exact add_left_cancel he
    have htail := ih (s+1) hrest _ _ (fun i => hu i.succ) (fun i => hv i.succ) ht
    funext i
    refine Fin.cases hh (fun j => congrFun htail j) i

private def uniqueKeys (xs : List ℤ) : Bool :=
  increasing (sortFuel 16 xs)

private theorem uniqueKeys_sound (xs : List ℤ) (h : uniqueKeys xs = true) : xs.Nodup :=
  (sortFuel_perm _ _).nodup_iff.mp ((increasing_pairwise _ h).imp fun hlt => ne_of_lt hlt)

/-- Each half has distinct keys, and after excluding the three known shared
keys the reflected union also has distinct keys. -/
def classifyCert (w : ℕ → ℤ) (l r : ℕ) (q : ℤ) : Bool :=
  let L := signedSums w l 0
  let R := signedSums w r l
  (uniqueKeys L && uniqueKeys R) &&
    uniqueKeys ((L ++ R.map (fun z => -z)).filter fun z =>
      decide (z ≠ 0 ∧ z ≠ q ∧ z ≠ -q))

private theorem weighted_neg {n : ℕ} (w : ℕ → ℤ) (s : ℕ) (v : Fin n → ℤ) :
    weightedSum w s (-v) = - weightedSum w s v := by
  simp [weightedSum, neg_mul, sum_neg_distrib]

/-- The certificate classifies zero-weight ternary vectors exactly up to the
known switch and its negative. Moment vanishing is a sufficient condition
for zero weight; no converse about mixed-radix encodings is needed. -/
theorem classify_zero_weight (w : ℕ → ℤ) (l r : ℕ)
    (a : Fin (l+r) → ℤ) (ha : Ternary a) (ha0 : weightedSum w 0 a = 0)
    (hcert : classifyCert w l r (weightedSum w 0 (fun i : Fin l => a (i.castAdd r))) = true)
    (v : Fin (l+r) → ℤ) (hv : Ternary v) (hv0 : weightedSum w 0 v = 0) :
    v = 0 ∨ v = a ∨ v = -a := by
  classical
  let q := weightedSum w 0 (fun i : Fin l => a (i.castAdd r))
  let L := signedSums w l 0
  let R := signedSums w r l
  let f (z : ℤ) := decide (z ≠ 0 ∧ z ≠ q ∧ z ≠ -q)
  have hc : (uniqueKeys L && uniqueKeys R) &&
      uniqueKeys ((L ++ R.map (fun z => -z)).filter f) = true := hcert
  simp only [Bool.and_eq_true] at hc
  have hL := uniqueKeys_sound L hc.1.1
  have hR := uniqueKeys_sound R hc.1.2
  have hM := uniqueKeys_sound _ hc.2
  let u := fun i : Fin l => v (i.castAdd r)
  let t := fun i : Fin r => v (Fin.natAdd l i)
  have huv : Ternary u := fun i => hv (i.castAdd r)
  have htv : Ternary t := fun i => hv (Fin.natAdd l i)
  have hsum : weightedSum w 0 u + weightedSum w l t = 0 :=
    (weighted_append w v).symm.trans hv0
  have hcase : weightedSum w 0 u = 0 ∨ weightedSum w 0 u = q ∨
      weightedSum w 0 u = -q := by
    by_contra hn
    push Not at hn
    have hmemL : weightedSum w 0 u ∈ L.filter f :=
      List.mem_filter.mpr ⟨weighted_mem w 0 l u huv, by simp [f,hn]⟩
    have hmemR : weightedSum w 0 u ∈ (R.map (fun z => -z)).filter f :=
      List.mem_filter.mpr ⟨List.mem_map.mpr
        ⟨_, weighted_mem w l r t htv, by omega⟩, by simp [f,hn]⟩
    rw [List.filter_append] at hM
    exact (List.disjoint_left.mp (List.disjoint_of_nodup_append hM)) hmemL hmemR
  have same (b : Fin (l+r) → ℤ) (hb : Ternary b) (hb0 : weightedSum w 0 b = 0)
      (hk : weightedSum w 0 u = weightedSum w 0 (fun i : Fin l => b (i.castAdd r))) :
      v = b := by
    let bL := fun i : Fin l => b (i.castAdd r)
    let bR := fun i : Fin r => b (Fin.natAdd l i)
    have hbL : u = bL := weighted_injective_of_nodup w 0 l hL u bL huv
      (fun i => hb (i.castAdd r)) hk
    have hsumB : weightedSum w 0 bL + weightedSum w l bR = 0 :=
      (weighted_append w b).symm.trans hb0
    have hr : weightedSum w l t = weightedSum w l bR := by change _ = weightedSum w 0 bL at hk; omega
    have hbR : t = bR := weighted_injective_of_nodup w l r hR t bR htv
      (fun i => hb (Fin.natAdd l i)) hr
    funext i
    exact Fin.addCases (fun j => congrFun hbL j) (fun j => congrFun hbR j) i
  rcases hcase with hz | hp | hn
  · left
    apply same 0 (fun _ => by simp) (weighted_zero w 0 _)
    change weightedSum w 0 u = weightedSum w 0 (0 : Fin l → ℤ)
    rw [weighted_zero]
    exact hz
  · exact Or.inr (Or.inl (same a ha ha0 hp))
  · right; right
    apply same (-a) (fun i => by have := ha i; simp only [Pi.neg_apply]; omega)
      (by rw [weighted_neg,ha0,neg_zero])
    change weightedSum w 0 u = weightedSum w 0 (-(fun i : Fin l => a (i.castAdd r)))
    rw [weighted_neg]
    exact hn

private theorem a4T : Ternary a4 := by unfold Ternary; decide
private theorem a4V : LowVanish 4 a4 := by
  intro d hd
  have he : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
  rcases he with rfl|rfl|rfl|rfl <;> decide

private theorem a5T : Ternary a5 := by unfold Ternary; decide
private theorem a5V : LowVanish 5 a5 := by
  intro d hd
  have he : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 := by omega
  rcases he with rfl|rfl|rfl|rfl|rfl <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem classification4_cert :
    classifyCert (keyWeight 4) 6 6 (weightedSum (keyWeight 4) 0
      (fun i : Fin 6 => a4 (i.castAdd 6))) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem classification5_cert :
    classifyCert (keyWeight 5) 8 8 (weightedSum (keyWeight 5) 0
      (fun i : Fin 8 => a5 (i.castAdd 8))) = true := by decide +kernel

theorem classify4 (v : Fin 12 → ℤ) (hv : Ternary v) (h : LowVanish 4 v) :
    v = 0 ∨ v = a4 ∨ v = -a4 :=
  classify_zero_weight (keyWeight 4) 6 6 a4 a4T (key_zero_of_vanish a4 a4V)
    classification4_cert v hv (key_zero_of_vanish v h)

theorem classify5 (v : Fin 16 → ℤ) (hv : Ternary v) (h : LowVanish 5 v) :
    v = 0 ∨ v = a5 ∨ v = -a5 :=
  classify_zero_weight (keyWeight 5) 8 8 a5 a5T (key_zero_of_vanish a5 a5V)
    classification5_cert v hv (key_zero_of_vanish v h)

theorem axis_support3 : AxisSupportBound 3 7 6 := by
  intro v hv hz hn
  obtain h | h | h := (classify7 v hv).1 ⟨hz 0 (by decide),hz 1 (by decide),hz 2 (by decide)⟩
  · exact (hn h).elim
  · rw [h]; decide
  · rw [h]; decide

theorem axis_support4 : AxisSupportBound 4 12 8 := by
  intro v hv hz hn
  obtain h | h | h := classify4 v hv hz
  · exact (hn h).elim
  · rw [h]; decide
  · rw [h]; decide

theorem axis_support5 : AxisSupportBound 5 16 12 := by
  intro v hv hz hn
  obtain h | h | h := classify5 v hv hz
  · exact (hn h).elim
  · rw [h]; decide
  · rw [h]; decide

/-- Lower bound and attaining pair at orders three, four and five. -/
theorem first_distance3 :
    (∀ P Q : Grid 7 7, P ≠ Q → SameLowReports 3 P Q → 36 ≤ gridDistance P Q) ∧
    ∃ P Q : Grid 7 7, P ≠ Q ∧ SameLowReports 3 P Q ∧ gridDistance P Q = 36 := by
  refine ⟨fun P Q hn h => distance_product_lower axis_support3 axis_support3 hn h, ?_⟩
  have hA : LowVanish 3 a := by
    intro d hd
    have he : d=0 ∨ d=1 ∨ d=2 := by omega
    rcases he with rfl|rfl|rfl <;> decide
  refine ⟨positiveGrid a a,negativeGrid a a,witness7_distinct,
    low_witness_reports a a a_ternary a_ternary hA hA,?_⟩
  rw [outer_distance a a a_ternary a_ternary]
  decide

theorem first_distance4 :
    (∀ P Q : Grid 12 12, P ≠ Q → SameLowReports 4 P Q → 64 ≤ gridDistance P Q) ∧
    ∃ P Q : Grid 12 12, P ≠ Q ∧ SameLowReports 4 P Q ∧ gridDistance P Q = 64 := by
  refine ⟨fun P Q hn h => distance_product_lower axis_support4 axis_support4 hn h, ?_⟩
  have hd : gridDistance (positiveGrid a4 a4) (negativeGrid a4 a4) = 64 := by
    rw [outer_distance a4 a4 a4T a4T]
    decide
  refine ⟨positiveGrid a4 a4,negativeGrid a4 a4,?_,
    low_witness_reports a4 a4 a4T a4T a4V a4V,hd⟩
  intro h
  have hz := (distance_zero_iff _ _).2 h
  omega

theorem first_distance5 :
    (∀ P Q : Grid 16 16, P ≠ Q → SameLowReports 5 P Q → 144 ≤ gridDistance P Q) ∧
    ∃ P Q : Grid 16 16, P ≠ Q ∧ SameLowReports 5 P Q ∧ gridDistance P Q = 144 := by
  refine ⟨fun P Q hn h => distance_product_lower axis_support5 axis_support5 hn h, ?_⟩
  have hd : gridDistance (positiveGrid a5 a5) (negativeGrid a5 a5) = 144 := by
    rw [outer_distance a5 a5 a5T a5T]
    decide
  refine ⟨positiveGrid a5 a5,negativeGrid a5 a5,?_,
    low_witness_reports a5 a5 a5T a5T a5V a5V,hd⟩
  intro h
  have hz := (distance_zero_iff _ _).2 h
  omega

theorem first_correct3 (t : ℕ) : Corrects 3 7 7 t ↔ t ≤ 17 := by
  rw [corrects_iff first_distance3.1 first_distance3.2]
  omega

theorem first_correct4 (t : ℕ) : Corrects 4 12 12 t ↔ t ≤ 31 := by
  rw [corrects_iff first_distance4.1 first_distance4.2]
  omega

theorem first_correct5 (t : ℕ) : Corrects 5 16 16 t ↔ t ≤ 71 := by
  rw [corrects_iff first_distance5.1 first_distance5.2]
  omega

#print axioms distance_columns
#print axioms distance_comm
#print axioms distance_triangle
#print axioms distance_zero_iff
#print axioms distance_product_lower
#print axioms outer_distance
#print axioms midpoint
#print axioms corrects_iff
#print axioms weighted_injective_of_nodup
#print axioms classify_zero_weight
#print axioms classification4_cert
#print axioms classification5_cert
#print axioms classify4
#print axioms classify5
#print axioms axis_support3
#print axioms axis_support4
#print axioms axis_support5
#print axioms first_distance3
#print axioms first_distance4
#print axioms first_distance5
#print axioms first_correct3
#print axioms first_correct4
#print axioms first_correct5

end MomentTomography
