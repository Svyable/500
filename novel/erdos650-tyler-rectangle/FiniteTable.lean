import Tyler650Replay

namespace Tyler650
open Finset
set_option maxHeartbeats 400000

/-! The six-row rectangle normalization. Affine coordinates are integer pairs
(s,c), interpreted at t as s*t+c. The only exceptional t are exact rational
roots of the affine three-term progression equation. -/

abbrev Aff := ℤ × ℤ
abbrev APTriple := Aff × Aff × Aff

def affinePoints (v w : ℤ) : Finset Aff :=
  {(0,0), (0,2), (1,0), (1,v), (1,v+w),
   (-1,0), (-1,-v), (-1,-v-w), (-1,4), (-1,4-v), (-1,4-v-w),
   (2,0), (2,-2), (2,2*v), (2,2*v-2), (2,2*(v+w)), (2,2*(v+w)-2)}

def affineTriples (F : Finset Aff) : Finset APTriple :=
  (F).product ((F).product (F))

def apDen (p : APTriple) : ℤ := 2*p.2.1.1-p.1.1-p.2.2.1
def apNum (p : APTriple) : ℤ := p.1.2+p.2.2.2-2*p.2.1.2
def affineGap (p : APTriple) : Aff := (p.2.1.1-p.1.1,p.2.1.2-p.1.2)

def canonGap (g : Aff) : Aff :=
  if 0 < g.1 ∨ (g.1 = 0 ∧ 0 < g.2) then g else (-g.1,-g.2)

def genericGaps (F : Finset Aff) : Finset Aff :=
  ((affineTriples F).filter fun p => p.1 ≠ p.2.1 ∧ apDen p = 0 ∧ apNum p = 0).image
    (fun p => canonGap (affineGap p))

def apRoot (p : APTriple) : ℚ := (apNum p : ℚ)/(apDen p : ℚ)

def exceptionalRoots (F : Finset Aff) (B : ℤ) : Finset ℚ :=
  (((affineTriples F).filter fun p => apDen p ≠ 0).image apRoot).filter
    (fun t => B < t)

def valQ (t : ℚ) (p : Aff) : ℚ := p.1*t+p.2

noncomputable def valR (t : ℝ) (p : Aff) : ℝ := p.1*t+p.2

def rationalGaps (F : Finset Aff) (t : ℚ) : Finset ℚ :=
  ((affineTriples F).filter fun p =>
    valQ t p.1 < valQ t p.2.1 ∧ 2*valQ t p.2.1 = valQ t p.1+valQ t p.2.2).image
    (fun p => valQ t p.2.1-valQ t p.1)

noncomputable def realGaps (F : Finset Aff) (t : ℝ) : Finset ℝ :=
  ((affineTriples F).filter fun p =>
    valR t p.1 < valR t p.2.1 ∧ 2*valR t p.2.1 = valR t p.1+valR t p.2.2).image
    (fun p => valR t p.2.1-valR t p.1)



/-- Pair-indexed table: the third point is determined, so the checker avoids
re-evaluating the full triple cube at every exceptional parameter. -/
def rationalPool (F : Finset Aff) (t : ℚ) : Finset ℚ :=
  (F).image (valQ t)

def quickRationalGaps (F : Finset Aff) (t : ℚ) : Finset ℚ :=
  (((rationalPool F t).product (rationalPool F t)).filter
    fun p => p.1<p.2 ∧ 2*p.2-p.1 ∈ rationalPool F t).image (fun p => p.2-p.1)

theorem rationalGaps_sub_quick (F : Finset Aff) (t : ℚ) :
    rationalGaps F t ⊆ quickRationalGaps F t := by
  intro y hy
  change y ∈ ((affineTriples F).filter fun p => valQ t p.1 < valQ t p.2.1 ∧ 2*valQ t p.2.1 = valQ t p.1+valQ t p.2.2).image (fun p => valQ t p.2.1-valQ t p.1) at hy
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
  obtain ⟨hpt,hl,he⟩ := mem_filter.mp hp
  obtain ⟨ha,hbc⟩ := mem_product.mp hpt
  obtain ⟨hb,hc⟩ := mem_product.mp hbc
  unfold quickRationalGaps
  refine mem_image.mpr ⟨(valQ t p.1,valQ t p.2.1),mem_filter.mpr ⟨?_,hl,?_⟩,rfl⟩
  · exact mem_product.mpr ⟨mem_image.mpr ⟨p.1,ha,rfl⟩,mem_image.mpr ⟨p.2.1,hb,rfl⟩⟩
  · have e : 2*valQ t p.2.1-valQ t p.1 = valQ t p.2.2 := by linarith
    rw [e]
    exact mem_image.mpr ⟨p.2.2,hc,rfl⟩

private theorem val_cast (t : ℚ) (p : Aff) :
    valR (t:ℝ) p = (valQ t p : ℝ) := by
  simp only [valR,valQ]
  push_cast
  rfl

private theorem realGaps_cast (F : Finset Aff) (t : ℚ) :
    realGaps F (t:ℝ) =
      (rationalGaps F t).image (fun q : ℚ => (q:ℝ)) := by
  classical
  unfold realGaps rationalGaps
  ext y
  constructor
  · intro hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    obtain ⟨hpt,hl,he⟩ := mem_filter.mp hp
    have hqL : valQ t p.1 < valQ t p.2.1 := by
      rw [val_cast,val_cast] at hl
      exact_mod_cast hl
    have hqE : 2*valQ t p.2.1 = valQ t p.1+valQ t p.2.2 := by
      rw [val_cast,val_cast,val_cast] at he
      exact_mod_cast he
    refine mem_image.mpr ⟨valQ t p.2.1-valQ t p.1, ?_, ?_⟩
    · exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hpt,hqL,hqE⟩,rfl⟩
    · simp only [val_cast,Rat.cast_sub]
  · intro hy
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    obtain ⟨hpt,hl,he⟩ := mem_filter.mp hp
    refine mem_image.mpr ⟨p,mem_filter.mpr ⟨hpt,?_,?_⟩,?_⟩
    · rw [val_cast,val_cast]
      exact_mod_cast hl
    · rw [val_cast,val_cast,val_cast]
      exact_mod_cast he
    · simp only [val_cast,Rat.cast_sub]

private theorem root_of_AP {p : APTriple} {t : ℝ}
    (h : 2*valR t p.2.1 = valR t p.1+valR t p.2.2)
    (hd : apDen p ≠ 0) : t = (apRoot p : ℝ) := by
  have h0 : (apDen p : ℝ) ≠ 0 := by exact_mod_cast hd
  have he : (apDen p : ℝ)*t = (apNum p : ℝ) := by
    simp only [apDen,apNum]
    push_cast
    simp only [valR] at h
    linarith
  unfold apRoot
  push_cast
  apply (eq_div_iff h0).mpr
  linarith

private theorem gap_eval (t : ℝ) (p : APTriple) :
    valR t (affineGap p) = valR t p.2.1-valR t p.1 := by
  simp only [valR,affineGap]
  push_cast
  ring

private theorem canonical_abs (t : ℝ) (g : Aff) :
    |valR t (canonGap g)| = |valR t g| := by
  unfold canonGap
  split_ifs
  · rfl
  · have he : valR t (-g.1,-g.2) = -(valR t g) := by
      simp only [valR]
      push_cast
      ring
    rw [he,abs_neg]

/-- Exact transfer from the five finite rational tables to arbitrary real t.
The proof distinguishes an exceptional affine root from the identity class. -/
theorem normalized_gap_bound (F : Finset Aff) (B : ℤ)
    (hgeneric : (genericGaps F).card ≤ 8)
    (hexceptional : ∀ q ∈ exceptionalRoots F B, (rationalGaps F q).card ≤ 12)
    (t : ℝ) (ht : (B : ℝ) < t) : (realGaps F t).card ≤ 12 := by
  classical
  by_cases hex : ∃ q ∈ exceptionalRoots F B, t = (q:ℝ)
  · obtain ⟨q,hq,rfl⟩ := hex
    rw [realGaps_cast F]
    have hle : ((rationalGaps F q).image (fun q : ℚ => (q:ℝ))).card ≤ (rationalGaps F q).card := Finset.card_image_le
    exact hle.trans (hexceptional q hq)
  · have hsub : realGaps F t ⊆
        (genericGaps F).image (fun g => |valR t g|) := by
      intro y hy
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hpt,hl,he⟩ := Finset.mem_filter.mp hp
      have hd : apDen p = 0 := by
        by_contra hd
        have heq := root_of_AP he hd
        apply hex
        refine ⟨apRoot p,mem_filter.mpr ⟨mem_image.mpr ⟨p,mem_filter.mpr ⟨hpt,hd⟩,rfl⟩,?_⟩,heq⟩
        rw [heq] at ht
        exact_mod_cast ht
      have hn : apNum p = 0 := by
        have hc : (apDen p:ℝ) = 0 := by exact_mod_cast hd
        have h0 : (apNum p:ℝ) = 0 := by
          simp only [apDen,apNum] at hc ⊢
          push_cast at hc ⊢
          simp only [valR] at he
          have hh := congrArg (fun r : ℝ => r*t) hc
          linarith
        exact_mod_cast h0
      have hne : p.1 ≠ p.2.1 := by
        intro e
        rw [e] at hl
        exact (lt_irrefl _ hl)
      refine mem_image.mpr ⟨canonGap (affineGap p),mem_image.mpr
        ⟨p,mem_filter.mpr ⟨hpt,hne,hd,hn⟩,rfl⟩,?_⟩
      rw [canonical_abs,gap_eval,abs_of_pos (sub_pos.mpr hl)]
    exact (card_le_card hsub).trans (Finset.card_image_le.trans (hgeneric.trans (by omega)))

end Tyler650


namespace Tyler650
open Finset

theorem normalized_pool_image (t : ℝ) (v w : ℤ) :
    normalizedPool t v w = (affinePoints v w).image (valR t) := by
  classical
  ext y
  simp only [normalizedPool,lowerMarks,middleMarks,upperMarks,affinePoints,
    mem_union,Finset.image_insert,Finset.image_singleton,mem_insert,mem_singleton,valR]
  push_cast
  ring_nf; tauto

attribute [irreducible] affinePoints

private theorem step_gap_of_members (F : Finset Aff) (t : ℝ) {a b c : ℝ}
    (ha : a∈F.image (valR t)) (hb : b∈F.image (valR t))
    (hc : c∈F.image (valR t)) (hab : a<b) (he : 2*b=a+c) :
    b-a∈realGaps F t := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hc
  unfold realGaps
  apply mem_image.mpr
  refine ⟨(i,j,k),mem_filter.mpr ⟨?_,hab,he⟩,rfl⟩
  exact mem_product.mpr ⟨hi,mem_product.mpr ⟨hj,hk⟩⟩

theorem normalized_step_gap (t : ℝ) (v w : ℤ) {a b c : ℝ}
    (ha : a∈normalizedPool t v w) (hb : b∈normalizedPool t v w)
    (hc : c∈normalizedPool t v w)
    (hab : a<b) (he : 2*b=a+c) :
    b-a∈realGaps (affinePoints v w) t := by
  rw [normalized_pool_image] at ha hb hc
  exact step_gap_of_members (affinePoints v w) t ha hb hc hab he

/-- A saturated normalized six-row rectangle permits at most thirteen distinct
candidate step labels, including one possibly aligned exceptional label.
The full rows enter the normalized certificate through their contained triples. -/
theorem normalized_rectangle_label_bound {P D : Finset ℝ} {t v w aligned : ℝ}
    (hv : 0<v) (hw : 0<w) (hL : 4<t) (hR : v+w+2<t)
    (hnvw : v+w≠2)
    (hpool : normalizedPool t v w ⊆ P) (hcard : P.card ≤ 15)
    (htable : ∀ i j : ℤ, SpacingPattern i j → (genericGaps (affinePoints i j)).card ≤ 8 ∧
      ∀ q ∈ exceptionalRoots (affinePoints i j) (i+j+2), (rationalGaps (affinePoints i j) q).card ≤ 12)
    (hlabels : ∀ d∈D, d=aligned ∨
      ∃ a∈P, ∃ b∈P, ∃ c∈P, a<b ∧ 2*b=a+c ∧ d=b-a) :
    D.card ≤ 13 := by
  classical
  have hg := normalized_pool_ge_fifteen t v w hv hw hL hR
  have hle := card_le_card hpool
  have hEq : normalizedPool t v w = P :=
    Finset.eq_of_subset_of_card_le hpool (by omega)
  have hc := normalized_pool_card_exact t v w hv hw hL hR
  have htwo : 2 ≤ overlapCount 1 v w + overlapCount 4 v w := by omega
  obtain ⟨i,j,hi,hj,hpat⟩ := normalized_overlap_patterns v w hv hw hnvw htwo
  rw [hi,hj] at hR hEq
  have hR' : ((i+j+2:ℤ):ℝ) < t := by push_cast; exact hR
  have hp := htable i j hpat
  have hgap := normalized_gap_bound (affinePoints i j) (i+j+2) hp.1 hp.2 t hR'
  have hsub : D ⊆ insert aligned (realGaps (affinePoints i j) t) := by
    intro d hd
    rcases hlabels d hd with h | h
    · rw [h]; exact mem_insert_self _ _
    · obtain ⟨a,ha,b,hb,c,hc,hab,he,rfl⟩ := h
      rw [←hEq] at ha hb hc
      exact mem_insert_of_mem (normalized_step_gap t i j ha hb hc hab he)
  have hbound := card_le_card hsub
  by_cases ha : aligned∈realGaps (affinePoints i j) t
  · rw [Finset.insert_eq_of_mem ha] at hbound
    omega
  · rw [Finset.card_insert_of_notMem ha] at hbound
    omega

end Tyler650

#print axioms Tyler650.normalized_pool_image
#print axioms Tyler650.normalized_step_gap
#print axioms Tyler650.normalized_rectangle_label_bound

namespace Tyler650
open Finset
set_option maxHeartbeats 400000
attribute [semireducible] affinePoints

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem generic_table (v w : ℤ) (h : SpacingPattern v w) :
    (genericGaps (affinePoints v w)).card ≤ 8 := by
  rcases h with h | h | h | h | h <;> obtain ⟨rfl,rfl⟩ := h <;> decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem quick_exceptional_table (v w : ℤ) (h : SpacingPattern v w) :
    ∀ t ∈ exceptionalRoots (affinePoints v w) (v+w+2), (quickRationalGaps (affinePoints v w) t).card ≤ 12 := by
  rcases h with h | h | h | h | h <;> obtain ⟨rfl,rfl⟩ := h <;> decide +kernel

attribute [irreducible] affinePoints

theorem exceptional_table (v w : ℤ) (h : SpacingPattern v w) :
    ∀ t ∈ exceptionalRoots (affinePoints v w) (v+w+2), (rationalGaps (affinePoints v w) t).card ≤ 12 := by
  intro t ht
  exact (card_le_card (rationalGaps_sub_quick (affinePoints v w) t)).trans (quick_exceptional_table v w h t ht)



theorem normalized_gap_bound_closed (v w : ℤ) (h : SpacingPattern v w)
    (t : ℝ) (ht : (v+w+2 : ℤ) < t) : (realGaps (affinePoints v w) t).card ≤ 12 :=
  normalized_gap_bound (affinePoints v w) (v+w+2) (generic_table v w h) (exceptional_table v w h) t ht

theorem normalized_rectangle_label_bound_closed {P D : Finset ℝ} {t v w aligned : ℝ}
    (hv : 0<v) (hw : 0<w) (hL : 4<t) (hR : v+w+2<t)
    (hnvw : v+w≠2)
    (hpool : normalizedPool t v w ⊆ P) (hcard : P.card ≤ 15)
    (hlabels : ∀ d∈D, d=aligned ∨
      ∃ a∈P, ∃ b∈P, ∃ c∈P, a<b ∧ 2*b=a+c ∧ d=b-a) : D.card ≤ 13 :=
  normalized_rectangle_label_bound hv hw hL hR hnvw hpool hcard
    (fun i j hpat => ⟨generic_table i j hpat,exceptional_table i j hpat⟩) hlabels

#print axioms generic_table
#print axioms exceptional_table
#print axioms normalized_gap_bound_closed
#print axioms normalized_rectangle_label_bound_closed
end Tyler650

#print axioms Tyler650.rationalGaps_sub_quick

#print axioms Tyler650.normalized_gap_bound
