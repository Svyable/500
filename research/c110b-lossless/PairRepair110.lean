module
public import PairData110
public import SignedFarkas110

@[expose] public section
namespace Slice8Local.PairRepair

open Slice8Local
open SignedFarkas110
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def spec (p : Fin 15) : PairSpec := pairData[p.val]!
def edgeAt (i : Nat) : Edge := edgeData[i]!
def targetSize (p : Fin 15) : Nat := (spec p).targetIds.length
def fixedCovered (p : Fin 15) (e : Edge) : Bool :=
  (List.range 6).any (fun r => r != (spec p).a.val && r != (spec p).b.val && oldSliced r e)
def computedTarget (p : Fin 15) : List Nat :=
  (List.range 1024).filter (fun i => !fixedCovered p (edgeAt i))
def originalMask (r : Fin 6) : Nat :=
  ((List.range 8).map fun i => if (0 : Int) < (rows[r.val]!)[i]! then 2^i else 0).sum

theorem edges_exact : edgeData.toList = edges := by decide
theorem edge_valid : ∀ i : Fin 1024, validEdge (edgeAt i.val) := by decide
theorem pairs_complete : ∀ a b : Fin 6, a < b →
    ∃ p : Fin 15, (spec p).a = a ∧ (spec p).b = b := by decide

theorem data_exact (p : Fin 15) :
    (spec p).a < (spec p).b ∧
    (spec p).sa.val = originalMask (spec p).a ∧
    (spec p).sb.val = originalMask (spec p).b ∧
    (spec p).targetIds = computedTarget p ∧
    6 ≤ targetSize p ∧ targetSize p ≤ 1024 := by
  fin_cases p <;> decide

theorem original_pair_baseline (p : Fin 15) :
    1024 - targetSize p + ((spec p).targetIds.filter (fun i =>
      oldSliced (spec p).a.val (edgeAt i) || oldSliced (spec p).b.val (edgeAt i))).length = 1018 := by
  fin_cases p <;> decide

def labIdx (r v : Nat) : Nat := 1024 + 256*r + v
def maskAt (p : Fin 15) (r : Nat) : Fin 256 :=
  if r = 0 then (spec p).sa else (spec p).sb

noncomputable def label (f : Nat → Bool) (v : Nat) : ℝ := if f v then 1 else 0
def cut (s : Fin 256) (f : Nat → Bool) (e : Edge) : Bool :=
  !f (negativeEndpoint s e) && f (positiveEndpoint s e)
def covered (p : Fin 15) (f g : Nat → Bool) (i : Nat) : Bool :=
  cut (spec p).sa f (edgeAt i) || cut (spec p).sb g (edgeAt i)
noncomputable def coverVal (p : Fin 15) (f g : Nat → Bool) (i : Nat) : ℝ :=
  if covered p f g i then 1 else 0

def MonoLabel (s : Fin 256) (f : Nat → Bool) : Prop :=
  ∀ i : Nat, i < 1024 →
    label f (negativeEndpoint s (edgeAt i)) ≤ label f (positiveEndpoint s (edgeAt i))

noncomputable def vars (p : Fin 15) (f g : Nat → Bool) (i : Nat) : ℝ :=
  if i < 1024 then coverVal p f g i
  else if i < 1280 then label f (i-1024) else label g (i-1280)

def ValidTerm (p : Fin 15) (t : Term) : Prop :=
  (t.tag = 0 ∧ t.a < 1024 ∧ t.a ∈ (spec p).targetIds) ∨
  (t.tag = 1 ∧ t.a < 1024 ∧ t.b < 2) ∨
  (t.tag = 2 ∧ t.a < 1536) ∨
  (t.tag = 3 ∧ t.a < 1536) ∨ t.tag = 4
instance (p : Fin 15) (t : Term) : Decidable (ValidTerm p t) := by
  unfold ValidTerm; infer_instance

def toWeighted (p : Fin 15) (t : Term) : Weighted :=
  let e := edgeAt t.a
  let loA := labIdx 0 (negativeEndpoint (spec p).sa e)
  let hiA := labIdx 0 (positiveEndpoint (spec p).sa e)
  let loB := labIdx 1 (negativeEndpoint (spec p).sb e)
  let hiB := labIdx 1 (positiveEndpoint (spec p).sb e)
  let lo := labIdx t.b (negativeEndpoint (maskAt p t.b) e)
  let hi := labIdx t.b (positiveEndpoint (maskAt p t.b) e)
  ⟨if t.tag = 0 then ⟨[t.a,loA,loB],[hiA,hiB],0⟩
    else if t.tag = 1 then ⟨[lo],[hi],0⟩
    else if t.tag = 2 then ⟨[t.a],[],1⟩
    else if t.tag = 3 then ⟨[],[t.a],0⟩
    else ⟨[],(spec p).targetIds,-((targetSize p - 5 : Nat) : Int)⟩,
    t.weight⟩

def certificate (p : Fin 15) : List Weighted := (spec p).terms.map (toWeighted p)

def CertOK (p : Fin 15) : Prop :=
  (spec p).terms.all (fun t => decide (ValidTerm p t)) = true ∧ Check (certificate p)
instance (p : Fin 15) : Decidable (CertOK p) := by unfold CertOK; infer_instance

theorem checked_pairs (p : Fin 15) : CertOK p := by
  fin_cases p <;> decide

def corrupt : List Weighted :=
  match certificate 0 with
  | [] => []
  | t::ts => {t with weight := t.weight+1} :: ts

theorem corrupt_rejected : ¬ Check corrupt := by decide
theorem zero_rhs_rejected :
    ¬ Check ((certificate 0).map fun t => {t with row := {t.row with rhs := 0}}) := by decide

theorem endpoint_bounds (s : Fin 256) (i : Nat) (hi : i < 1024) :
    negativeEndpoint s (edgeAt i) < 256 ∧ positiveEndpoint s (edgeAt i) < 256 := by
  have hv := edge_valid ⟨i,hi⟩
  cases h : signFn s (axis (edgeAt i)) with
  | false =>
    simpa [negativeEndpoint,positiveEndpoint,h] using And.intro hv.2.1 hv.1
  | true =>
    simpa [negativeEndpoint,positiveEndpoint,h] using And.intro hv.1 hv.2.1

theorem vars_z (p : Fin 15) (f g : Nat → Bool) (i : Nat) (hi : i < 1024) :
    vars p f g i = coverVal p f g i := by simp [vars,hi]

theorem vars_label0 (p : Fin 15) (f g : Nat → Bool) (v : Nat) (hv : v < 256) :
    vars p f g (labIdx 0 v) = label f v := by
  have h1 : ¬ 1024+v < 1024 := by omega
  have h2 : 1024+v < 1280 := by omega
  simp [vars,labIdx,h1,h2]

theorem vars_label1 (p : Fin 15) (f g : Nat → Bool) (v : Nat) :
    vars p f g (labIdx 1 v) = label g v := by
  have h1 : ¬ 1280+v < 1024 := by omega
  have h2 : ¬ 1280+v < 1280 := by omega
  simp [vars,labIdx,h1,h2]

theorem label_bounds (f : Nat → Bool) (v : Nat) : 0 ≤ label f v ∧ label f v ≤ 1 := by
  cases h : f v <;> norm_num [label,h]

theorem vars_bounds (p : Fin 15) (f g : Nat → Bool) (i : Nat) :
    0 ≤ vars p f g i ∧ vars p f g i ≤ 1 := by
  unfold vars
  split
  · cases h : covered p f g i <;> norm_num [coverVal,h]
  · split <;> exact label_bounds _ _

theorem edge_cover_inequality (p : Fin 15) (f g : Nat → Bool) (i : Nat) (hi : i < 1024)
    (hf : MonoLabel (spec p).sa f) (hg : MonoLabel (spec p).sb g) :
    coverVal p f g i +
      label f (negativeEndpoint (spec p).sa (edgeAt i)) +
      label g (negativeEndpoint (spec p).sb (edgeAt i)) ≤
      label f (positiveEndpoint (spec p).sa (edgeAt i)) +
      label g (positiveEndpoint (spec p).sb (edgeAt i)) := by
  have h1 := hf i hi
  have h2 := hg i hi
  cases ha : f (negativeEndpoint (spec p).sa (edgeAt i)) <;>
    cases hb : f (positiveEndpoint (spec p).sa (edgeAt i)) <;>
    cases hc : g (negativeEndpoint (spec p).sb (edgeAt i)) <;>
    cases hd : g (positiveEndpoint (spec p).sb (edgeAt i)) <;>
    norm_num [label,coverVal,covered,cut,ha,hb,hc,hd] at h1 <;>
    norm_num [label,coverVal,covered,cut,ha,hb,hc,hd] at h2 <;>
    norm_num [label,coverVal,covered,cut,ha,hb,hc,hd]

theorem target_index (p : Fin 15) (i : Nat) (hi : i ∈ (spec p).targetIds) : i < 1024 := by
  rw [(data_exact p).2.2.2.1] at hi
  exact List.mem_range.mp (List.mem_filter.mp hi).1

def coveredTarget (p : Fin 15) (f g : Nat → Bool) : Nat :=
  ((spec p).targetIds.filter (covered p f g)).length

theorem value_target (p : Fin 15) (f g : Nat → Bool) (l : List Nat)
    (hl : ∀ i ∈ l, i < 1024) :
    value (vars p f g) l = ((l.filter (covered p f g)).length : ℝ) := by
  induction l with
  | nil => simp [value]
  | cons i l ih =>
    have hi := hl i (by simp)
    have htail := ih (fun j hj => hl j (by simp [hj]))
    rw [show value (vars p f g) (i::l) =
      vars p f g i + value (vars p f g) l by rfl,vars_z p f g i hi,htail]
    cases h : covered p f g i <;> simp [List.filter,coverVal,h,Nat.cast_add,add_comm]

theorem term_sound (p : Fin 15) (f g : Nat → Bool)
    (hf : MonoLabel (spec p).sa f) (hg : MonoLabel (spec p).sb g)
    (hbudget : targetSize p - 5 ≤ coveredTarget p f g)
    (t : Term) (ht : ValidTerm p t) :
    value (vars p f g) (toWeighted p t).row.pos -
      value (vars p f g) (toWeighted p t).row.neg ≤ ((toWeighted p t).row.rhs : ℝ) := by
  rcases ht with ⟨h0,hi,_⟩ | ⟨h1,hi,hr⟩ | ⟨h2,_⟩ | ⟨h3,_⟩ | h4
  · have ha := endpoint_bounds (spec p).sa t.a hi
    have hb := endpoint_bounds (spec p).sb t.a hi
    have hc := edge_cover_inequality p f g t.a hi hf hg
    simp [toWeighted,h0,value,vars_z p f g t.a hi,
      vars_label0 p f g _ ha.1,vars_label0 p f g _ ha.2,vars_label1]
    linarith
  · have hr' : t.b = 0 ∨ t.b = 1 := by omega
    rcases hr' with hr' | hr'
    · have hb := endpoint_bounds (spec p).sa t.a hi
      have hc := hf t.a hi
      simp [toWeighted,h1,hr',maskAt,value,
        vars_label0 p f g _ hb.1,vars_label0 p f g _ hb.2]
      linarith
    · have hc := hg t.a hi
      simp [toWeighted,h1,hr',maskAt,value,vars_label1]
      linarith
  · simpa [toWeighted,h2,value] using (vars_bounds p f g t.a).2
  · have h := (vars_bounds p f g t.a).1
    simp [toWeighted,h3,value]
    linarith
  · have hs : value (vars p f g) (spec p).targetIds = (coveredTarget p f g : ℝ) :=
      value_target p f g (spec p).targetIds (target_index p)
    have hb : ((targetSize p - 5 : Nat) : ℝ) ≤ (coveredTarget p f g : ℝ) := by exact_mod_cast hbudget
    have hw : (toWeighted p t).row =
        ⟨[],(spec p).targetIds,-((targetSize p - 5 : Nat) : Int)⟩ := by simp [toWeighted,h4]
    have hvnil : value (vars p f g) [] = 0 := by simp [value]
    simpa [hw,hvnil,hs] using neg_le_neg hb
    
/-- No two cuts with the two published coordinate orientations can improve 1018,
    even if their sign functions are arbitrary monotone Boolean functions. -/
theorem fixed_orientation_pair_bound (p : Fin 15) (f g : Nat → Bool)
    (hf : MonoLabel (spec p).sa f) (hg : MonoLabel (spec p).sb g) :
    coveredTarget p f g ≤ targetSize p - 6 := by
  have hn := (data_exact p).2.2.2.2.1
  by_contra hbad
  have hb : targetSize p - 5 ≤ coveredTarget p f g := by omega
  have hc := checked_pairs p
  apply SignedFarkas110.sound (vars p f g) (certificate p) hc.2
  intro u hu
  change u ∈ (spec p).terms.map (toWeighted p) at hu
  rcases List.mem_map.mp hu with ⟨t,ht,rfl⟩
  have hv : ValidTerm p t := by simpa using (List.all_eq_true.mp hc.1 t ht)
  exact term_sound p f g hf hg hb t hv

theorem fixed_orientation_total_bound (p : Fin 15) (f g : Nat → Bool)
    (hf : MonoLabel (spec p).sa f) (hg : MonoLabel (spec p).sb g) :
    1024 - targetSize p + coveredTarget p f g ≤ 1018 := by
  have h := fixed_orientation_pair_bound p f g hf hg
  have hn := (data_exact p).2.2.2.2
  omega


noncomputable def affineLabel (w : Weights) (b : ℝ) (v : Nat) : Bool :=
  decide (0 < affine w b v)

theorem affine_label_mono (s : Fin 256) (w : Weights) (b : ℝ)
    (hs : Weighted.Compatible w s) : MonoLabel s (affineLabel w b) := by
  intro i hi
  have hv := edge_valid ⟨i,hi⟩
  have hd := edge_difference w b (edgeAt i) hv
  have hord : affine w b (negativeEndpoint s (edgeAt i)) ≤
      affine w b (positiveEndpoint s (edgeAt i)) := by
    have h := hs (axis (edgeAt i))
    cases q : signFn s (axis (edgeAt i)) <;>
      simp [negativeEndpoint,positiveEndpoint,q] at h ⊢ <;> linarith
  by_cases h : 0 < affine w b (negativeEndpoint s (edgeAt i))
  · have h' := lt_of_lt_of_le h hord
    simp [label,affineLabel,h,h']
  · have hz : label (affineLabel w b) (negativeEndpoint s (edgeAt i)) = 0 := by
      simp [label,affineLabel,h]
    rw [hz]
    exact (label_bounds _ _).1

theorem slice_cut (s : Fin 256) (w : Weights) (b : ℝ)
    (hs : Weighted.Compatible w s) (i : Nat) (hi : i < 1024)
    (h : slices w b (edgeAt i)) : cut s (affineLabel w b) (edgeAt i) = true := by
  have h' := Weighted.weak_labels w b (edgeAt i) (edge_valid ⟨i,hi⟩) s hs h
  have hn : ¬ 0 < affine w b (negativeEndpoint s (edgeAt i)) := not_lt.mpr (le_of_lt h'.2)
  simp [cut,affineLabel,h'.1,hn]

private theorem filter_length_mono (l : List Nat) (f g : Nat → Bool)
    (h : ∀ i ∈ l, f i = true → g i = true) : (l.filter f).length ≤ (l.filter g).length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have ht := ih (fun j hj => h j (by simp [hj]))
    cases hf : f i <;> cases hg : g i
    · simpa [List.filter,hf,hg] using ht
    · simp [List.filter,hf,hg]; omega
    · have hbad := h i (by simp) hf
      simp [hg] at hbad
    · simpa [List.filter,hf,hg] using ht

noncomputable def actualTarget (p : Fin 15) (w₁ w₂ : Weights) (b₁ b₂ : ℝ) : Nat := by
  classical
  exact ((spec p).targetIds.filter (fun i =>
    decide (slices w₁ b₁ (edgeAt i) ∨ slices w₂ b₂ (edgeAt i)))).length

/-- Real-affine corollary: with original coefficient orientations retained, even
    jointly replacing two planes cannot improve the published arrangement. -/
theorem affine_pair_bound (p : Fin 15) (w₁ w₂ : Weights) (b₁ b₂ : ℝ)
    (h₁ : Weighted.Compatible w₁ (spec p).sa) (h₂ : Weighted.Compatible w₂ (spec p).sb) :
    1024 - targetSize p + actualTarget p w₁ w₂ b₁ b₂ ≤ 1018 := by
  classical
  have hmono₁ := affine_label_mono (spec p).sa w₁ b₁ h₁
  have hmono₂ := affine_label_mono (spec p).sb w₂ b₂ h₂
  have hle : actualTarget p w₁ w₂ b₁ b₂ ≤ coveredTarget p (affineLabel w₁ b₁) (affineLabel w₂ b₂) := by
    unfold actualTarget coveredTarget
    apply filter_length_mono
    intro i hi h
    have hi' := target_index p i hi
    have hs : slices w₁ b₁ (edgeAt i) ∨ slices w₂ b₂ (edgeAt i) := of_decide_eq_true h
    rcases hs with h | h
    · simp [covered,slice_cut (spec p).sa w₁ b₁ h₁ i hi' h]
    · simp [covered,slice_cut (spec p).sb w₂ b₂ h₂ i hi' h]
  have hb := fixed_orientation_total_bound p _ _ hmono₁ hmono₂
  omega

#print axioms checked_pairs
#print axioms original_pair_baseline
#print axioms fixed_orientation_pair_bound
#print axioms fixed_orientation_total_bound
#print axioms affine_pair_bound

end Slice8Local.PairRepair
