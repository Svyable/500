import MarginalShadow

/-! Joint orientation feasibility. Separate degree orientation and paired
absolute-gap matching do not imply joint integral feasibility. Strictly
increasing canonical support represents non-loop integer edges; a loop
of gap zero, if present, is fixed and must be charged separately.
Use the existing actual finite graph histogram and signed-difference API. -/

open Finset MarginalShadow
namespace PairedGapOrientation

def canonical (e : Edge) : Edge := if e.1≤e.2 then e else e.swap
def gap (e : Edge) : ℤ := e.2-e.1
def ordered (S : Finset Edge) : Prop := ∀ e∈S,e.1<e.2
def signedEdge (σ : Edge→Bool) (e : Edge) : Edge := if σ e then e else e.swap
def oriented (S : Finset Edge) (σ : Edge→Bool) : Finset Edge := S.image (signedEdge σ)

/-- A directed graph bears exactly one orientation of each unordered edge. -/
def Orients (S G : Finset Edge) : Prop :=
  G.image canonical=S ∧ Set.InjOn canonical (G:Set Edge)

theorem canonical_eq_of_lt {e : Edge} (he : e.1<e.2) : canonical e=e := by
  simp [canonical,he.le]

theorem canonical_signed {e : Edge} (he : e.1<e.2) (σ : Edge→Bool) :
    canonical (signedEdge σ e)=e := by
  cases h : σ e <;> simp [signedEdge,h,canonical,he.le,not_le.mpr he]

theorem signed_injective (S : Finset Edge) (hS : ordered S) (σ : Edge→Bool) :
    Set.InjOn (signedEdge σ) (S:Set Edge) := by
  intro e he d hd h
  exact (canonical_signed (hS e he) σ).symm.trans
    ((congrArg canonical h).trans (canonical_signed (hS d hd) σ))

theorem orientation_construct (S : Finset Edge) (hS : ordered S) (σ : Edge→Bool) :
    Orients S (oriented S σ) := by
  refine ⟨?_,?_⟩
  · unfold oriented
    rw [image_image]
    ext e
    constructor
    · intro he
      obtain ⟨d,hd,h⟩ := mem_image.mp he
      change canonical (signedEdge σ d)=e at h
      rw [canonical_signed (hS d hd) σ] at h
      exact h ▸ hd
    · intro he
      exact mem_image.mpr ⟨e,he,canonical_signed (hS e he) σ⟩
  · intro e he d hd h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hd
    rw [canonical_signed (hS a ha) σ,canonical_signed (hS b hb) σ] at h
    exact congrArg (signedEdge σ) h

theorem canonical_cases (p : Edge) : canonical p=p ∨ canonical p=p.swap := by
  unfold canonical
  split <;> simp

/-- No orientation is lost by the finite binary encoding. -/
theorem orientation_complete (S G : Finset Edge) (hS : ordered S) (hG : Orients S G) :
    ∃ σ : Edge→Bool, oriented S σ=G := by
  classical
  let σ (e : Edge) : Bool := decide (e∈G)
  refine ⟨σ,?_⟩
  ext p
  constructor
  · intro hp
    obtain ⟨e,he,rfl⟩ := mem_image.mp hp
    have he' : e∈G.image canonical := hG.1.symm ▸ he
    obtain ⟨q,hq,hEq⟩ := mem_image.mp he'
    by_cases h : e∈G
    · simp [signedEdge,σ,h]
    · have e' : q=e.swap := by
        rcases canonical_cases q with h1 | h2
        · rw [h1] at hEq
          exact (h (hEq ▸ hq)).elim
        · rw [h2] at hEq
          simpa only [Prod.swap_swap] using congrArg Prod.swap hEq
      simpa [signedEdge,σ,h,← e'] using hq
  · intro hp
    let e := canonical p
    have he : e∈S := hG.1 ▸ mem_image_of_mem canonical hp
    refine mem_image.mpr ⟨e,he,?_⟩
    by_cases h : e∈G
    · have heq : e=p := hG.2 h hp (canonical_eq_of_lt (hS e he))
      simp [signedEdge,σ,hp,heq]
    · have heq : e.swap=p := by
        rcases canonical_cases p with h1 | h2
        · exact (h (show e∈G by simpa [e,h1] using hp)).elim
        · change canonical p = p.swap at h2
          change (canonical p).swap = p
          rw [h2]
          rfl
      simp [signedEdge,σ,h,heq]

/-- The sign of an oriented difference and its positive absolute gap
determine equality exactly. -/
theorem signed_diff_eq {e d : Edge} (he : e.1<e.2) (hd : d.1<d.2)
    (σ : Edge→Bool) :
    diffProj (signedEdge σ e)=diffProj (signedEdge σ d) ↔
      gap e=gap d ∧ σ e=σ d := by
  cases h : σ e <;> cases h' : σ d <;>
    simp [signedEdge,h,h',gap,diffProj] <;> omega

theorem gap_constraint_iff (S : Finset Edge) (hS : ordered S) (σ : Edge→Bool) :
    Set.InjOn diffProj (oriented S σ:Set Edge) ↔
      ∀ e∈S, ∀ d∈S, e≠d → gap e=gap d → σ e≠σ d := by
  constructor
  · intro hi e he d hd hne hgap hbit
    have heq := hi (mem_image_of_mem (signedEdge σ) he)
      (mem_image_of_mem (signedEdge σ) hd) ((signed_diff_eq (hS e he) (hS d hd) σ).mpr ⟨hgap,hbit⟩)
    exact hne (signed_injective S hS σ he hd heq)
  · intro h e he d hd heq
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hd
    have hh := (signed_diff_eq (hS a ha) (hS b hb) σ).mp heq
    by_cases hab : a=b
    · exact congrArg (signedEdge σ) hab
    · exact (h a ha b hb hab hh.1 hh.2).elim

def bit (σ : Edge→Bool) (e : Edge) : ℚ := if σ e then 1 else 0

/-- Linear incidence equations; x_e=1 means low-to-high, x_e=0 high-to-low. -/
def outInc (S : Finset Edge) (x : Edge→ℚ) (v : ℤ) : ℚ :=
  ∑ e∈S, ((if e.1=v then x e else 0)+(if e.2=v then 1-x e else 0))

def inInc (S : Finset Edge) (x : Edge→ℚ) (v : ℤ) : ℚ :=
  ∑ e∈S, ((if e.2=v then x e else 0)+(if e.1=v then 1-x e else 0))

theorem degree_formula (S : Finset Edge) (hS : ordered S) (σ : Edge→Bool) (v : ℤ) :
    (hist (oriented S σ) fstProj v : ℚ)=outInc S (bit σ) v ∧
      (hist (oriented S σ) sndProj v : ℚ)=inInc S (bit σ) v := by
  rw [oriented,image_hist_eq _ _ _ (signed_injective S hS σ),
    image_hist_eq _ _ _ (signed_injective S hS σ)]
  constructor
  · unfold hist outInc
    rw [Finset.card_eq_sum_ones,Finset.sum_filter,Nat.cast_sum]
    apply sum_congr rfl
    intro e he
    cases h : σ e <;> simp [bit,h,signedEdge,fstProj]
  · unfold hist inInc
    rw [Finset.card_eq_sum_ones,Finset.sum_filter,Nat.cast_sum]
    apply sum_congr rfl
    intro e he
    cases h : σ e <;> simp [bit,h,signedEdge,sndProj]

theorem bit_pair_iff (σ : Edge→Bool) (e d : Edge) :
    bit σ e+bit σ d=1 ↔ σ e≠σ d := by
  cases h : σ e <;> cases h' : σ d <;> simp [bit,h,h']

/-- Exact actual graph feasibility is equivalent to the signed binary
incidence equations plus paired equal-gap constraints. -/
theorem binary_feasible_iff (S : Finset Edge) (hS : ordered S) (r s : ℤ→ℕ) :
    (∃ G : Finset Edge, Orients S G ∧
      (∀ v,hist G fstProj v=r v ∧ hist G sndProj v=s v) ∧
      Set.InjOn diffProj (G:Set Edge)) ↔
    (∃ x : Edge→ℚ, (∀ e∈S,x e=0∨x e=1) ∧
      (∀ v,outInc S x v=r v ∧ inInc S x v=s v) ∧
      (∀ e∈S,∀ d∈S,e≠d→gap e=gap d→x e+x d=1)) := by
  classical
  constructor
  · rintro ⟨G,hG,hdeg,hi⟩
    obtain ⟨σ,rfl⟩ := orientation_complete S G hS hG
    refine ⟨bit σ,fun e _=>by cases h : σ e <;> simp [bit,h],?_,?_⟩
    · intro v
      have h := degree_formula S hS σ v
      rw [(hdeg v).1,(hdeg v).2] at h
      exact ⟨h.1.symm,h.2.symm⟩
    · intro e he d hd hne hgap
      exact (bit_pair_iff σ e d).mpr ((gap_constraint_iff S hS σ).mp hi e he d hd hne hgap)
  · rintro ⟨x,hx,hdeg,hgap⟩
    let σ (e : Edge) : Bool := decide (x e=1)
    have hbit (e : Edge) (he : e∈S) : bit σ e=x e := by
      rcases hx e he with h | h <;> simp [bit,σ,h]
    have hout (v : ℤ) : outInc S (bit σ) v=outInc S x v := by
      unfold outInc
      apply sum_congr rfl
      intro e he
      rw [hbit e he]
    have hin (v : ℤ) : inInc S (bit σ) v=inInc S x v := by
      unfold inInc
      apply sum_congr rfl
      intro e he
      rw [hbit e he]
    refine ⟨oriented S σ,orientation_construct S hS σ,?_,
      (gap_constraint_iff S hS σ).mpr ?_⟩
    · intro v
      have h := degree_formula S hS σ v
      rw [hout v,hin v,(hdeg v).1,(hdeg v).2] at h
      exact ⟨by exact_mod_cast h.1,by exact_mod_cast h.2⟩
    · intro e he d hd hne heq
      apply (bit_pair_iff σ e d).mp
      rw [hbit e he,hbit d hd]
      exact hgap e he d hd hne heq

#print axioms canonical_eq_of_lt
#print axioms canonical_signed
#print axioms signed_injective
#print axioms orientation_construct
#print axioms canonical_cases
#print axioms orientation_complete
#print axioms signed_diff_eq
#print axioms gap_constraint_iff
#print axioms degree_formula
#print axioms bit_pair_iff
#print axioms binary_feasible_iff
end PairedGapOrientation

namespace PairedGapOrientation

def triangle : Finset Edge := {(0,1),(1,2),(0,2)}
def target (v : ℤ) : ℕ := if v=0 ∨ v=1 ∨ v=2 then 1 else 0

theorem triangle_ordered : ordered triangle := by
  intro e he
  simp [triangle] at he
  rcases he with rfl | rfl | rfl <;> decide

theorem triangle_gap_capacity : ∀ d : ℤ, hist triangle gap d≤2 := by
  intro d
  by_cases h1 : d=1
  · subst d
    decide
  · by_cases h2 : d=2
    · subst d
      decide
    · have he : triangle.filter (fun e=>gap e=d)=∅ := by
        apply filter_eq_empty_iff.mpr
        intro e he hh
        simp [triangle] at he
        rcases he with rfl | rfl | rfl <;> norm_num [gap] at hh <;> omega
      rw [hist,he]
      simp

def cycleBits (e : Edge) : ℚ := if e=(0,2) then 0 else 1
def reverseCycleBits (e : Edge) : ℚ := 1-cycleBits e

/-- Both directed cycles obey the very same margins. On each edge these
solutions provide both signs, so no individual orientation is forbidden. -/
theorem triangle_degree_available :
    (∀ e∈triangle, cycleBits e=0∨cycleBits e=1) ∧
      (∀ e∈triangle, reverseCycleBits e=0∨reverseCycleBits e=1) ∧
      (∀ v,outInc triangle cycleBits v=target v ∧ inInc triangle cycleBits v=target v) ∧
      (∀ v,outInc triangle reverseCycleBits v=target v ∧ inInc triangle reverseCycleBits v=target v) ∧
      (∀ e∈triangle, cycleBits e+reverseCycleBits e=1) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro e _
    by_cases he : e=(0,2) <;> simp [cycleBits,he]
  · intro e _
    by_cases he : e=(0,2) <;> simp [cycleBits,reverseCycleBits,he]
  · intro v
    by_cases h0 : v=0 <;> by_cases h1 : v=1 <;> by_cases h2 : v=2 <;>
      norm_num [outInc,inInc,triangle,target,cycleBits,eq_comm, *]
  · intro v
    by_cases h0 : v=0 <;> by_cases h1 : v=1 <;> by_cases h2 : v=2 <;>
      norm_num [outInc,inInc,triangle,target,cycleBits,reverseCycleBits,eq_comm, *]
  · intro e _
    unfold reverseCycleBits
    ring

/-- Paired equal-gap constraints alone are also integrally feasible. -/
theorem triangle_gap_available :
    ∃ x : Edge→ℚ,(∀ e∈triangle,x e=0∨x e=1) ∧
      (∀ e∈triangle,∀ d∈triangle,e≠d→gap e=gap d→x e+x d=1) := by
  let x (e : Edge) : ℚ := if e=(0,1) then 1 else 0
  refine ⟨x,?_,?_⟩
  · intro e _
    by_cases he : e=(0,1) <;> simp [x,he]
  · intro e he d hd hne heq
    simp [triangle] at he hd
    rcases he with rfl|rfl|rfl <;> rcases hd with rfl|rfl|rfl <;>
      norm_num [x,gap] at *

/-- The actual linear capacity and equal-gap equations all accept x=1/2. -/
theorem triangle_fractional :
    ∃ x : Edge→ℚ, (∀ e∈triangle,0≤x e ∧ x e≤1) ∧
      (∀ v,outInc triangle x v=target v ∧ inInc triangle x v=target v) ∧
      (∀ e∈triangle,∀ d∈triangle,e≠d→gap e=gap d→x e+x d=1) := by
  refine ⟨fun _=>1/2,?_,?_,?_⟩
  · intro e _; norm_num
  · intro v
    by_cases h0 : v=0 <;> by_cases h1 : v=1 <;> by_cases h2 : v=2 <;>
      norm_num [outInc,inInc,triangle,target,eq_comm, *]
  · intro e _ d _ _ _; norm_num

/-- A three-edge parity obstruction: the degree row at vertex 1
and the paired unit-gap row force 2*x(0,1)=1. -/
theorem triangle_parity {x : Edge→ℚ}
    (hd : ∀ v,outInc triangle x v=target v ∧ inInc triangle x v=target v)
    (hg : ∀ e∈triangle,∀ d∈triangle,e≠d→gap e=gap d→x e+x d=1) :
    2*x (0,1)=1 := by
  have hm := (hd 1).1
  norm_num [outInc,triangle,target] at hm
  have hp := hg (0,1) (by decide) (1,2) (by decide) (by decide) (by decide)
  linarith

theorem triangle_no_integer :
    ¬∃ G : Finset Edge, Orients triangle G ∧
      (∀ v,hist G fstProj v=target v ∧ hist G sndProj v=target v) ∧
      Set.InjOn diffProj (G:Set Edge) := by
  intro h
  obtain ⟨x,hb,hd,hg⟩ := (binary_feasible_iff triangle triangle_ordered target target).mp h
  have hp := triangle_parity hd hg
  rcases hb (0,1) (by decide) with h | h <;> rw [h] at hp <;> norm_num at hp

/-- #558's actual shadow pair also shares an unoriented support; its
degree constraints alone cannot select the correct signed-gap orientation. -/
theorem shadow_orientation_control :
    graphG.image canonical=graphH.image canonical ∧
      Orients (graphG.image canonical) graphG ∧
      Orients (graphG.image canonical) graphH := by
  refine ⟨by decide,⟨rfl,?_⟩,⟨by decide,?_⟩⟩ <;>
    apply card_image_iff.mp <;> decide

#print axioms triangle_ordered
#print axioms triangle_gap_capacity
#print axioms triangle_degree_available
#print axioms triangle_gap_available
#print axioms triangle_fractional
#print axioms triangle_parity
#print axioms triangle_no_integer
#print axioms shadow_orientation_control
end PairedGapOrientation
