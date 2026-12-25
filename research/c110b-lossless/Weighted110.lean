module
public import WeightedData110

@[expose] public section
namespace Slice8Local.Weighted
open Slice8Local
open scoped BigOperators

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def idxEdge (r : Fin 6) (i : Nat) : Edge := (unique r)[i]!
def labelAt (r : Fin 6) (i : Nat) : Label := (labels[r.val]!)[i]!
def nodeAt (r : Fin 6) (i : Nat) : Node := (nodes[r.val]!)[i-1]!
def gateAt (r : Fin 6) (s : Fin 256) : List GatePair := (gates[r.val]!)[s.val/2]!
def pairAt (r : Fin 6) (s : Fin 256) (i : Fin 6) : GatePair := (gateAt r s)[i.val]!
def rootAt (r : Fin 6) (s : Fin 256) (g : Fin 64) : Nat :=
  ((roots[r.val]!)[s.val/2]!)[g.val-1]!

def gainSet (g : Fin 64) : Finset (Fin 6) :=
  Finset.univ.filter (fun j => g.val.testBit j.val)
def gainCount (g : Fin 64) : Nat := (gainSet g).card

def toGain (s : Fin 6 → Bool) : Fin 64 :=
  ⟨((if s 0 then 1 else 0) + (if s 1 then 2 else 0) +
    (if s 2 then 4 else 0) + (if s 3 then 8 else 0) +
    (if s 4 then 16 else 0) + (if s 5 then 32 else 0)) % 64,
    Nat.mod_lt _ (by decide)⟩

theorem gain_spec : ∀ (s : Fin 6 → Bool) (j : Fin 6),
    (toGain s).val.testBit j.val = s j := by decide

theorem gainCount_le (g : Fin 64) : gainCount g ≤ 6 := by
  unfold gainCount gainSet
  calc
    _ ≤ (Finset.univ : Finset (Fin 6)).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    _ = 6 := by simp

def endpoint (s : Fin 256) (p : Bool) (e : Edge) : Nat :=
  if p then positiveEndpoint s e else negativeEndpoint s e

def GatePairOK (r : Fin 6) (s : Fin 256) (a : GatePair) : Prop :=
  a.p < (unique r).length ∧ a.n < (unique r).length ∧
  validEdge (idxEdge r a.p) ∧ validEdge (idxEdge r a.n) ∧
  a.v = positiveEndpoint s (idxEdge r a.p) ∧
  a.v = negativeEndpoint s (idxEdge r a.n)

instance (r : Fin 6) (s : Fin 256) (a : GatePair) :
    Decidable (GatePairOK r s a) := by unfold GatePairOK; infer_instance

def GateOK (r : Fin 6) (s : Fin 256) : Prop :=
  (gateAt r s).length = 6 ∧
  (∀ i : Fin 6, GatePairOK r s (pairAt r s i)) ∧
  (∀ i j : Fin 6, i ≠ j →
    (pairAt r s i).p ≠ (pairAt r s j).p ∧
    (pairAt r s i).p ≠ (pairAt r s j).n ∧
    (pairAt r s i).n ≠ (pairAt r s j).p ∧
    (pairAt r s i).n ≠ (pairAt r s j).n)

instance (r : Fin 6) (s : Fin 256) : Decidable (GateOK r s) := by
  unfold GateOK; infer_instance

def SupportOK (r : Fin 6) (s : Fin 256) (p : Bool) (a : Label) (i : Nat) : Prop :=
  i < (unique r).length ∧ validEdge (idxEdge r i) ∧
  a.v = endpoint s p (idxEdge r i)
instance (r : Fin 6) (s : Fin 256) (p : Bool) (a : Label) (i : Nat) :
    Decidable (SupportOK r s p a i) := by unfold SupportOK; infer_instance

def LabelOK (r : Fin 6) (s : Fin 256) (g : Fin 64) (p : Bool) (a : Label) : Prop :=
  match a.hard with
  | some j => j ∈ gainSet g ∧ validEdge (missed j) ∧ a.v = endpoint s p (missed j)
  | none => a.support ≠ [] ∧ a.support.all (fun i => decide (SupportOK r s p a i)) = true
instance (r : Fin 6) (s : Fin 256) (g : Fin 64) (p : Bool) (a : Label) :
    Decidable (LabelOK r s g p a) := by unfold LabelOK; split <;> infer_instance

def projected (r : Fin 6) (l : List (Nat × Nat)) : List Ref :=
  l.map fun z => ⟨(labelAt r z.1).v, (0,0)⟩

def project (r : Fin 6) (n : Node) : Conflict := ⟨projected r n.pos, projected r n.neg⟩

def NodeOK (r : Fin 6) (s : Fin 256) (g : Fin 64) (id : Nat) : Prop :=
  let n := nodeAt r id
  let c := project r n
  0 < id ∧ id ≤ (nodes[r.val]!).size ∧
  c.pos ≠ [] ∧ c.pos.length = c.neg.length ∧
  (∀ i : Axis, sumCoord c.pos i = sumCoord c.neg i) ∧
  n.pos.all (fun z => decide (z.1 < (labels[r.val]!).size ∧ LabelOK r s g true (labelAt r z.1))) = true ∧
  n.neg.all (fun z => decide (z.1 < (labels[r.val]!).size ∧ LabelOK r s g false (labelAt r z.1))) = true
instance (r : Fin 6) (s : Fin 256) (g : Fin 64) (id : Nat) :
    Decidable (NodeOK r s g id) := by unfold NodeOK; infer_instance

-- Fuel is bounded by the six potential gains. Every soft branch adds the entire support.
def checkTree : Nat → Fin 6 → Fin 256 → Fin 64 → List Nat → Nat → Bool
  | 0, _, _, g, known, _ => decide (gainCount g ≤ known.length ∧ known.Nodup)
  | fuel+1, r, s, g, known, id =>
    if gainCount g ≤ known.length then decide known.Nodup
    else
      let n := nodeAt r id
      let branch := fun z : Nat × Nat =>
        if (labelAt r z.1).hard.isSome then true
        else checkTree fuel r s g (known ++ (labelAt r z.1).support) z.2
      decide (known.Nodup ∧ NodeOK r s g id) && (n.pos.all branch && n.neg.all branch)

def OrientOK (r : Fin 6) (s : Fin 256) : Prop :=
  signFn s 0 = false →
    GateOK r s ∨ (∀ g : Fin 64, g.val ≠ 0 → checkTree 6 r s g [] (rootAt r s g) = true)
instance (r : Fin 6) (s : Fin 256) : Decidable (OrientOK r s) := by
  unfold OrientOK; infer_instance

theorem checked_weighted (r : Fin 6) : ∀ s : Fin 256, OrientOK r s := by
  fin_cases r <;> decide

-- The weighted semantics use the existing signed affine and conflict lemmas.
noncomputable def lostIndices (r : Fin 6) (w : Weights) (b : ℝ) : Finset Nat := by
  classical
  exact (Finset.range (unique r).length).filter (fun i => ¬ slices w b (idxEdge r i))

theorem mem_lost (r : Fin 6) (w : Weights) (b : ℝ) (i : Nat) :
    i ∈ lostIndices r w b ↔ i < (unique r).length ∧ ¬ slices w b (idxEdge r i) := by
  classical
  simp [lostIndices]

def Compatible (w : Weights) (s : Fin 256) : Prop :=
  ∀ i : Axis, if signFn s i then 0 ≤ w i else w i ≤ 0

theorem weak_labels (w : Weights) (b : ℝ) (e : Edge) (h : validEdge e)
    (s : Fin 256) (hs : Compatible w s) (hsl : slices w b e) :
    0 < affine w b (positiveEndpoint s e) ∧ affine w b (negativeEndpoint s e) < 0 := by
  have hd := edge_difference w b e h
  have hz : w (axis e) ≠ 0 := by
    intro hz
    have eq : affine w b (upper e) = affine w b e.1 := by linarith
    unfold slices at hsl
    rw [eq] at hsl
    nlinarith [sq_nonneg (affine w b e.1)]
  let t := toMask (fun i => decide (0 ≤ w i))
  have ht (i : Axis) : signFn t i = decide (0 ≤ w i) := mask_spec _ _
  have hb : signFn s (axis e) = signFn t (axis e) := by
    have hc := hs (axis e)
    cases he : signFn s (axis e) with
    | false =>
      have hle : w (axis e) ≤ 0 := by simpa [he] using hc
      have hlt : w (axis e) < 0 := lt_of_le_of_ne hle hz
      simp [ht, not_le.mpr hlt]
    | true =>
      have hle : 0 ≤ w (axis e) := by simpa [he] using hc
      simp [ht, hle]
  simpa [positiveEndpoint, negativeEndpoint, hb] using slice_labels w b e h t ht hsl

def signGoal (p : Bool) (w : Weights) (b : ℝ) (v : Nat) : Prop :=
  if p then 0 < affine w b v else affine w b v < 0

theorem endpoint_sign (w : Weights) (b : ℝ) (e : Edge) (hv : validEdge e)
    (s : Fin 256) (hs : Compatible w s) (hsl : slices w b e)
    (p : Bool) (v : Nat) (heq : v = endpoint s p e) : signGoal p w b v := by
  have h := weak_labels w b e hv s hs hsl
  rw [heq]
  cases p
  · exact h.2
  · exact h.1

theorem gate_sound (r : Fin 6) (s : Fin 256) (w : Weights) (b : ℝ)
    (hs : Compatible w s) (hg : GateOK r s) : 6 ≤ (lostIndices r w b).card := by
  classical
  have hpair (i : Fin 6) :
      (pairAt r s i).p ∈ lostIndices r w b ∨ (pairAt r s i).n ∈ lostIndices r w b := by
    rcases hg.2.1 i with ⟨hp,hn,hvp,hvn,hpEq,hnEq⟩
    by_cases hpLost : (pairAt r s i).p ∈ lostIndices r w b
    · exact Or.inl hpLost
    · right
      by_contra hnLost
      have hps : slices w b (idxEdge r (pairAt r s i).p) := by
        by_contra hbad
        exact hpLost ((mem_lost r w b _).mpr ⟨hp,hbad⟩)
      have hns : slices w b (idxEdge r (pairAt r s i).n) := by
        by_contra hbad
        exact hnLost ((mem_lost r w b _).mpr ⟨hn,hbad⟩)
      have hpos := (weak_labels w b _ hvp s hs hps).1
      have hneg := (weak_labels w b _ hvn s hs hns).2
      rw [← hpEq] at hpos
      rw [← hnEq] at hneg
      linarith
  let pick := fun i : Fin 6 =>
    if (pairAt r s i).p ∈ lostIndices r w b then (pairAt r s i).p else (pairAt r s i).n
  have hpick (i : Fin 6) : pick i ∈ lostIndices r w b := by
    dsimp [pick]
    split
    · assumption
    · exact (hpair i).resolve_left (by assumption)
  have hinj : Set.InjOn pick (Finset.univ : Finset (Fin 6)) := by
    intro i _ j _ hij
    by_contra hne
    rcases hg.2.2 i j hne with ⟨h1,h2,h3,h4⟩
    by_cases hi : (pairAt r s i).p ∈ lostIndices r w b <;>
      by_cases hj : (pairAt r s j).p ∈ lostIndices r w b
    · exact h1 (by simpa [pick,hi,hj] using hij)
    · exact h2 (by simpa [pick,hi,hj] using hij)
    · exact h3 (by simpa [pick,hi,hj] using hij)
    · exact h4 (by simpa [pick,hi,hj] using hij)
  have hc := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin 6)))
    (t := lostIndices r w b) pick (fun i _ => hpick i) hinj
  simpa using hc

theorem label_or_loss (r : Fin 6) (s : Fin 256) (g : Fin 64) (w : Weights) (b : ℝ)
    (hs : Compatible w s) (hg : ∀ j ∈ gainSet g, slices w b (missed j))
    (p : Bool) (a : Label) (ha : LabelOK r s g p a) :
    signGoal p w b a.v ∨ (a.hard = none ∧ ∀ i ∈ a.support, i ∈ lostIndices r w b) := by
  classical
  cases hh : a.hard with
  | some j =>
    have h : j ∈ gainSet g ∧ validEdge (missed j) ∧ a.v = endpoint s p (missed j) := by
      simpa only [LabelOK,hh] using ha
    exact Or.inl (endpoint_sign w b _ h.2.1 s hs (hg j h.1) p a.v h.2.2)
  | none =>
    have h : a.support ≠ [] ∧
        a.support.all (fun i => decide (SupportOK r s p a i)) = true := by
      simpa only [LabelOK,hh] using ha
    by_cases hall : ∀ i ∈ a.support, i ∈ lostIndices r w b
    · exact Or.inr ⟨by simp [hh],hall⟩
    · push_neg at hall
      rcases hall with ⟨i,hi,hn⟩
      have hsup : SupportOK r s p a i := by
        simpa using (List.all_eq_true.mp h.2 i hi)
      rcases hsup with ⟨hbound,hvalid,heq⟩
      have hsl : slices w b (idxEdge r i) := by
        by_contra hbad
        exact hn ((mem_lost r w b i).mpr ⟨hbound,hbad⟩)
      exact Or.inl (endpoint_sign w b _ hvalid s hs hsl p a.v heq)

private theorem leaf_sound (r : Fin 6) (g : Fin 64) (w : Weights) (b : ℝ)
    (known : List Nat) (hknown : ∀ i ∈ known, i ∈ lostIndices r w b)
    (hn : known.Nodup) (h : gainCount g ≤ known.length) :
    gainCount g ≤ (lostIndices r w b).card := by
  classical
  have hsub : known.toFinset ⊆ lostIndices r w b := by
    intro i hi
    exact hknown i (by simpa using hi)
  calc
    gainCount g ≤ known.length := h
    _ = known.toFinset.card := (List.toFinset_card_of_nodup hn).symm
    _ ≤ _ := Finset.card_le_card hsub

theorem tree_sound (r : Fin 6) (s : Fin 256) (g : Fin 64) (w : Weights) (b : ℝ)
    (hs : Compatible w s) (hg : ∀ j ∈ gainSet g, slices w b (missed j))
    (fuel : Nat) (known : List Nat) (id : Nat)
    (hknown : ∀ i ∈ known, i ∈ lostIndices r w b)
    (hcheck : checkTree fuel r s g known id = true) :
    gainCount g ≤ (lostIndices r w b).card := by
  classical
  induction fuel generalizing known id with
  | zero =>
    have h : gainCount g ≤ known.length ∧ known.Nodup := by
      simpa [checkTree] using hcheck
    exact leaf_sound r g w b known hknown h.2 h.1
  | succ fuel ih =>
    by_cases hstop : gainCount g ≤ known.length
    · have hn : known.Nodup := by simpa [checkTree,hstop] using hcheck
      exact leaf_sound r g w b known hknown hn hstop
    · let n := nodeAt r id
      let c := project r n
      let branch := fun z : Nat × Nat =>
        if (labelAt r z.1).hard.isSome then true
        else checkTree fuel r s g (known ++ (labelAt r z.1).support) z.2
      have hh : (known.Nodup ∧ NodeOK r s g id) ∧
          n.pos.all branch = true ∧ n.neg.all branch = true := by
        simpa [checkTree,hstop,n,branch] using hcheck
      have ho := hh.1.2
      change 0 < id ∧ id ≤ (nodes[r.val]!).size ∧
        c.pos ≠ [] ∧ c.pos.length = c.neg.length ∧
        (∀ i : Axis, sumCoord c.pos i = sumCoord c.neg i) ∧
        n.pos.all (fun z => decide (z.1 < (labels[r.val]!).size ∧ LabelOK r s g true (labelAt r z.1))) = true ∧
        n.neg.all (fun z => decide (z.1 < (labels[r.val]!).size ∧ LabelOK r s g false (labelAt r z.1))) = true at ho
      rcases ho with ⟨_,_,hne,hcard,hmom,hpos,hneg⟩
      by_contra hgoal
      have hbranch (z : Nat × Nat) (hnone : (labelAt r z.1).hard = none)
          (hlost : ∀ i ∈ (labelAt r z.1).support, i ∈ lostIndices r w b)
          (hbr : branch z = true) : False := by
        have hc : checkTree fuel r s g (known ++ (labelAt r z.1).support) z.2 = true := by
          simpa [branch,hnone] using hbr
        have hk : ∀ i ∈ known ++ (labelAt r z.1).support, i ∈ lostIndices r w b := by
          intro i hi
          rcases List.mem_append.mp hi with h | h
          · exact hknown i h
          · exact hlost i h
        exact hgoal (ih _ _ hk hc)
      have hp (z : Nat × Nat) (hz : z ∈ n.pos) : 0 < affine w b (labelAt r z.1).v := by
        have hl : z.1 < (labels[r.val]!).size ∧ LabelOK r s g true (labelAt r z.1) := by
          simpa using (List.all_eq_true.mp hpos z hz)
        rcases label_or_loss r s g w b hs hg true _ hl.2 with h | ⟨h,l⟩
        · exact h
        · exact (hbranch z h l (List.all_eq_true.mp hh.2.1 z hz)).elim
      have hn (z : Nat × Nat) (hz : z ∈ n.neg) : affine w b (labelAt r z.1).v < 0 := by
        have hl : z.1 < (labels[r.val]!).size ∧ LabelOK r s g false (labelAt r z.1) := by
          simpa using (List.all_eq_true.mp hneg z hz)
        rcases label_or_loss r s g w b hs hg false _ hl.2 with h | ⟨h,l⟩
        · exact h
        · exact (hbranch z h l (List.all_eq_true.mp hh.2.2 z hz)).elim
      apply conflict_impossible w b c hne hcard hmom
      · intro x hx
        change x ∈ n.pos.map (fun z => ⟨(labelAt r z.1).v,(0,0)⟩) at hx
        rcases List.mem_map.mp hx with ⟨z,hz,rfl⟩
        exact hp z hz
      · intro x hx
        change x ∈ n.neg.map (fun z => ⟨(labelAt r z.1).v,(0,0)⟩) at hx
        rcases List.mem_map.mp hx with ⟨z,hz,rfl⟩
        exact hn z hz

theorem weighted_normalized (r : Fin 6) (w : Weights) (b : ℝ) (h0 : w 0 ≤ 0)
    (G : Finset (Fin 6)) (hG : ∀ j ∈ G, slices w b (missed j)) :
    G.card ≤ (lostIndices r w b).card := by
  classical
  let s := toMask (fun i => decide (0 < w i))
  have hs : Compatible w s := by
    intro i
    by_cases hi : 0 < w i
    · simp [s,mask_spec,hi,le_of_lt hi]
    · simp [s,mask_spec,hi,le_of_not_gt hi]
  have hs0 : signFn s 0 = false := by simp [s,mask_spec,not_lt.mpr h0]
  let g := toGain (fun j => decide (j ∈ G))
  have hGset : gainSet g = G := by
    ext j
    simp [gainSet,g,gain_spec]
  have hG' : ∀ j ∈ gainSet g, slices w b (missed j) := by
    simpa [hGset] using hG
  rcases checked_weighted r s hs0 with gate | tree
  · calc
      G.card = gainCount g := by simp [gainCount,hGset]
      _ ≤ 6 := gainCount_le g
      _ ≤ _ := gate_sound r s w b hs gate
  · by_cases hz : g.val = 0
    · have hempty : gainSet g = ∅ := by
        ext j
        simp [gainSet,hz]
      simp [← hGset,hempty]
    · have h := tree_sound r s g w b hs hG' 6 [] (rootAt r s g) (by simp) (tree g hz)
      simpa [gainCount,hGset] using h

theorem affine_neg (w : Weights) (b : ℝ) (v : Nat) :
    affine (fun i => - w i) (-b) v = -affine w b v := by
  simp only [affine,neg_mul,Finset.sum_neg_distrib]
  ring

theorem slices_neg (w : Weights) (b : ℝ) (e : Edge) :
    slices (fun i => -w i) (-b) e ↔ slices w b e := by
  simp [slices,affine_neg]

/-- Every recovered subset of the six missed edges forces at least as many lost
    uniquely sliced edges, with no restriction on a replacement's coefficients. -/
theorem weighted_replacement (r : Fin 6) (w : Weights) (b : ℝ)
    (G : Finset (Fin 6)) (hG : ∀ j ∈ G, slices w b (missed j)) :
    G.card ≤ (lostIndices r w b).card := by
  classical
  by_cases h0 : w 0 ≤ 0
  · exact weighted_normalized r w b h0 G hG
  · have h0' : (fun i : Axis => -w i) 0 ≤ 0 := by
      dsimp
      linarith
    have hG' : ∀ j ∈ G, slices (fun i => -w i) (-b) (missed j) :=
      fun j hj => (slices_neg w b _).mpr (hG j hj)
    have h := weighted_normalized r (fun i => -w i) (-b) h0' G hG'
    have heq : lostIndices r (fun i => -w i) (-b) = lostIndices r w b := by
      ext i
      simp [mem_lost,slices_neg]
    simpa [heq] using h

noncomputable def actualGains (w : Weights) (b : ℝ) : Finset (Fin 6) := by
  classical
  exact Finset.univ.filter (fun j => slices w b (missed j))

theorem no_net_single_plane_improvement (r : Fin 6) (w : Weights) (b : ℝ) :
    (actualGains w b).card ≤ (lostIndices r w b).card := by
  classical
  apply weighted_replacement r w b
  intro j hj
  have hj' : j ∈ (Finset.univ.filter (fun j => slices w b (missed j)) : Finset (Fin 6)) := by
    simpa [actualGains] using hj
  exact (Finset.mem_filter.mp hj').2

#print axioms checked_weighted
#print axioms weighted_replacement
#print axioms no_net_single_plane_improvement

end Slice8Local.Weighted
