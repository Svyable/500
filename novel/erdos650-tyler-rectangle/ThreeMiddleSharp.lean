import ThreeMiddleReplay
import WindowSymmetryReplay

/-! # Sharp three-middle cap: thirteen center-single rows

The new finite coverage uses the same rank generator and actual-band extraction as the
fifteen-single cut. Fourteen occupied cells force a domino or one of nine local signed
right-rank identity patterns. Every pattern forces two distinct steps equal; no mark
collision oracle or real feasibility solver is trusted. An actual common-origin window
attains thirteen rows on exactly fifteen marks with three in the middle band. -/
namespace Tyler650.ThreeMiddle
open Finset

structure Clash where
  pairs : List (ℕ×ℕ)
  p : ℕ
  q : ℕ
  deriving DecidableEq

def clashes : List Clash := [
  ⟨[(4,9),(5,7),(8,10)],7,9⟩,
  ⟨[(7,9),(10,12),(8,13)],8,10⟩,
  ⟨[(1,3),(4,6),(2,7)],2,4⟩,
  ⟨[(7,12),(8,10),(11,13)],10,12⟩,
  ⟨[(1,6),(2,4),(5,7)],4,6⟩,
  ⟨[(1,9),(2,4),(5,7),(8,10)],5,9⟩,
  ⟨[(1,3),(4,6),(7,9),(2,10)],2,6⟩,
  ⟨[(1,6),(2,4),(5,12),(8,15),(14,16)],4,6⟩,
  ⟨[(1,3),(4,6),(2,9),(8,15),(11,16)],2,4⟩
]

def MatchF (N c : ℕ) (f : ℕ→ℕ) (P : Clash) : Prop :=
  P.p<N ∧ P.q<N ∧ f P.p<c ∧ f P.q<c ∧ P.p≠P.q ∧
    ∀ ab ∈ P.pairs, ab.1<N ∧ ab.2<N ∧ f ab.1<c ∧ f ab.2<c ∧ f ab.1=f ab.2

instance (N c : ℕ) (f : ℕ→ℕ) (P : Clash) : Decidable (MatchF N c f P) := by
  unfold MatchF
  infer_instance

def Good14 (a c : ℕ) (xs : List ℕ) : Prop :=
  Good a c xs ∨ ∃ P∈clashes, MatchF (3*a) c (atRank c xs) P

instance (a c : ℕ) (xs : List ℕ) : Decidable (Good14 a c xs) := by
  unfold Good14
  infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem coverage14_537 : ∀ H ∈ (range 15).powersetCard 1,
    (enumerate 15 7 H 15).all (fun xs => decide (Good14 5 7 xs))=true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem coverage14_633 : ∀ H ∈ (range 18).powersetCard 4,
    (enumerate 18 6 H 18).all (fun xs => decide (Good14 6 6 xs))=true := by decide +kernel

/-- Each pair of equal right ranks gives one exact AP difference. The nine patterns
are verified by adding at most five such differences to obtain a step collision. -/
theorem clash_sound (N c : ℕ) (f : ℕ→ℕ) (left mid right : ℕ→ℝ) {P : Clash}
    (hP : P∈clashes) (hMatch : MatchF N c f P)
    (ap : ∀ p<N, f p<c → left (p/3)-2*mid (p%3)+right (f p)=0)
    (stepInj : ∀ p<N, ∀ q<N, f p<c → f q<c →
      mid (p%3)-left (p/3)=mid (q%3)-left (q/3) → p=q) : False := by
  obtain ⟨hp,hq,hfp,hfq,hne,hPairs⟩ := hMatch
  apply hne
  apply stepInj P.p hp P.q hq hfp hfq
  have pairEq (u v : ℕ) (hmem : (u,v) ∈ P.pairs) :
      left (u/3)-2*mid (u%3)=left (v/3)-2*mid (v%3) := by
    obtain ⟨hu,hv,hfu,hfv,he⟩ := hPairs (u,v) hmem
    have h1 := ap u hu hfu
    have h2 := ap v hv hfv
    rw [he] at h1
    linarith
  simp only [clashes,List.mem_cons,List.mem_singleton] at hP
  rcases hP with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have e0 := pairEq 4 9 (by decide)
    have e1 := pairEq 5 7 (by decide)
    have e2 := pairEq 8 10 (by decide)
    norm_num at e0 e1 e2 ⊢
    linarith
  · have e0 := pairEq 7 9 (by decide)
    have e1 := pairEq 10 12 (by decide)
    have e2 := pairEq 8 13 (by decide)
    norm_num at e0 e1 e2 ⊢
    linarith
  · have e0 := pairEq 1 3 (by decide)
    have e1 := pairEq 4 6 (by decide)
    have e2 := pairEq 2 7 (by decide)
    norm_num at e0 e1 e2 ⊢
    linarith
  · have e0 := pairEq 7 12 (by decide)
    have e1 := pairEq 8 10 (by decide)
    have e2 := pairEq 11 13 (by decide)
    norm_num at e0 e1 e2 ⊢
    linarith
  · have e0 := pairEq 1 6 (by decide)
    have e1 := pairEq 2 4 (by decide)
    have e2 := pairEq 5 7 (by decide)
    norm_num at e0 e1 e2 ⊢
    linarith
  · have e0 := pairEq 1 9 (by decide)
    have e1 := pairEq 2 4 (by decide)
    have e2 := pairEq 5 7 (by decide)
    have e3 := pairEq 8 10 (by decide)
    norm_num at e0 e1 e2 e3 ⊢
    linarith
  · have e0 := pairEq 1 3 (by decide)
    have e1 := pairEq 4 6 (by decide)
    have e2 := pairEq 7 9 (by decide)
    have e3 := pairEq 2 10 (by decide)
    norm_num at e0 e1 e2 e3 ⊢
    linarith
  · have e0 := pairEq 1 6 (by decide)
    have e1 := pairEq 2 4 (by decide)
    have e2 := pairEq 5 12 (by decide)
    have e3 := pairEq 8 15 (by decide)
    have e4 := pairEq 14 16 (by decide)
    norm_num at e0 e1 e2 e3 e4 ⊢
    linarith
  · have e0 := pairEq 1 3 (by decide)
    have e1 := pairEq 4 6 (by decide)
    have e2 := pairEq 2 9 (by decide)
    have e3 := pairEq 8 15 (by decide)
    have e4 := pairEq 11 16 (by decide)
    norm_num at e0 e1 e2 e3 e4 ⊢
    linarith

theorem rank_exclusion14 (a c : ℕ) (hcap : (a=5 ∧ c=7) ∨ (a=6 ∧ c=6))
    (H : Finset ℕ) (f : ℕ→ℕ) (left mid right : ℕ→ℝ)
    (hH : H⊆range (3*a)) (hCard : H.card=3*a-14)
    (hole : ∀ p<3*a, p∈H → f p=c)
    (rangeF : ∀ p<3*a, p∉H → f p<c)
    (mono : ∀ p q : ℕ, p<q → q<3*a → p∉H → q∉H →
      (p/3=q/3 ∨ p%3=q%3) → f p<f q)
    (ap : ∀ p<3*a, f p<c → left (p/3)-2*mid (p%3)+right (f p)=0)
    (stepInj : ∀ p<3*a, ∀ q<3*a, f p<c → f q<c →
      mid (p%3)-left (p/3)=mid (q%3)-left (q/3) → p=q) : False := by
  have henum := enumerate_complete (3*a) c H f hole rangeF mono (3*a) le_rfl
  have hGood : Good14 a c ((List.range (3*a)).map f) := by
    have hV : (enumerate (3*a) c H (3*a)).all (fun xs => decide (Good14 a c xs))=true := by
      rcases hcap with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact coverage14_537 H (mem_powersetCard.mpr ⟨hH,hCard⟩)
      · exact coverage14_633 H (mem_powersetCard.mpr ⟨hH,hCard⟩)
    exact of_decide_eq_true (List.all_eq_true.mp hV _ henum)
  rcases hGood with hg|⟨P,hP,hMatch⟩
  · exact good_excludes a c hcap f left mid right hg ap stepInj
  · apply clash_sound (3*a) c f left mid right hP _ ap stepInj
    obtain ⟨hp,hq,hfp,hfq,hne,hPairs⟩ := hMatch
    rw [prefix_at c f hp] at hfp
    rw [prefix_at c f hq] at hfq
    refine ⟨hp,hq,hfp,hfq,hne,?_⟩
    intro ab hab
    obtain ⟨hu,hv,hfu,hfv,he⟩ := hPairs ab hab
    rw [prefix_at c f hu] at hfu he
    rw [prefix_at c f hv] at hfv he
    exact ⟨hu,hv,hfu,hfv,he⟩

/-- At most thirteen distinct steps can realize centered triples on three middle marks
and at most twelve outer marks, even without an order hypothesis between bands. -/
theorem band_three_cap13 {L M R T : Finset ℝ}
    (hM : M.card=3) (hOuter : L.card+R.card≤12)
    (single : ∀ d∈T, ∃ b∈M, b-d∈L ∧ b+d∈R) : T.card≤13 := by
  classical
  by_contra! hn
  obtain ⟨U,hU,hUC⟩ := exists_subset_card_eq (show 14≤T.card by omega)
  apply band_three_reduce (L:=L) (M:=M) (R:=R) (T:=U) hM (by omega) hOuter
    (fun d hd => single d (hU hd))
  intro a c hcap L' M' R' hL' hM' hR' hs
  obtain ⟨H,f,left,mid,right,hH,hCard,hole,rangeF,mono,ap,stepInj⟩ :=
    band_cap_extract a c 14 hL' hM' hR' hUC hs
  exact rank_exclusion14 a c hcap H f left mid right hH hCard hole rangeF mono ap stepInj

/-- Actual 3N band inventory cap when the middle band contains exactly three marks. -/
theorem actual_three_middle_cap13 {x N : ℝ} {Pool T : Finset ℝ}
    (hPool : Pool.card≤15)
    (hM : (Pool.filter fun y => x+N<y ∧ y≤x+2*N).card=3)
    (hSingle : ∀ d∈T, ∃ b∈Pool, x+N<b ∧ b≤x+2*N ∧
      b-d∈Pool ∧ b-d≤x+N ∧ b+d∈Pool ∧ x+2*N<b+d) : T.card≤13 := by
  apply band_three_cap13 (L:=Pool.filter fun y => y≤x+N)
    (M:=Pool.filter fun y => x+N<y ∧ y≤x+2*N) (R:=Pool.filter fun y => x+2*N<y)
    hM (actual_three_middle_outer hPool hM)
  intro d hd
  obtain ⟨b,hb,h1,h2,h3,h4,h5,h6⟩ := hSingle d hd
  exact ⟨b,mem_filter.mpr ⟨hb,h1,h2⟩,mem_filter.mpr ⟨h3,h4⟩,mem_filter.mpr ⟨h5,h6⟩⟩

open Tyler650.WindowSymmetry

def sharpSteps : Finset ℕ := {61,62,63,64,65,67,69,71,73,74,75,76,77}
def sharpMarks : Finset ℤ := {32,34,36,44,46,48,103,108,109,170,172,174,182,184,186}
def sharpStart : ℤ := 112312947446030556116

def sharpRow (d : ℕ) : Finset ℤ :=
  (Ioo 0 (231:ℤ)).filter fun t => (d:ℤ)∣sharpStart+t

def sharpPool : Finset ℤ :=
  sharpSteps.biUnion sharpRow

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem sharp_arithmetic :
    sharpSteps.card=13 ∧ sharpPool=sharpMarks ∧ sharpPool.card=15 ∧
    (sharpPool.filter fun t => 77<t ∧ t≤154).card=3 ∧
    ∀ d∈sharpSteps, 0<d ∧ d≤77 ∧ (sharpRow d).card=3 ∧
      ((sharpRow d).filter fun t => t≤77).card=1 ∧
      ((sharpRow d).filter fun t => 77<t ∧ t≤154).card=1 ∧
      ((sharpRow d).filter fun t => 154<t).card=1 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem sharp_centered :
    ∀ d∈sharpSteps, ∃ b∈sharpPool, 77<b ∧ b≤154 ∧
      b-(d:ℤ)∈sharpPool ∧ b-(d:ℤ)≤77 ∧ b+(d:ℤ)∈sharpPool ∧ 154<b+(d:ℤ) := by
  decide +kernel

theorem sharpRow_eq (d : ℕ) : sharpRow d = row d sharpStart (phaseLength 77 false) := by
  ext t
  simp [sharpRow,mem_row,phaseLength]

theorem sharpPool_eq : sharpPool = pool sharpSteps sharpStart (phaseLength 77 false) := by
  ext t
  simp only [sharpPool,mem_biUnion,sharpRow_eq,mem_row,mem_pool]
  aesop

/-- A genuine common-origin lattice witness: thirteen full rows on exactly fifteen marks,
with exactly three in the middle band. -/
theorem sharp_actual_witness :
    sharpSteps.card=13 ∧ (pool sharpSteps sharpStart (phaseLength 77 false)).card=15 ∧
    ((pool sharpSteps sharpStart (phaseLength 77 false)).filter
      fun t => 77<t ∧ t≤154).card=3 ∧
    ∀ d∈sharpSteps, 0<d ∧ d≤77 ∧ (row d sharpStart (phaseLength 77 false)).card=3 ∧
      ((row d sharpStart (phaseLength 77 false)).filter fun t => t≤77).card=1 ∧
      ((row d sharpStart (phaseLength 77 false)).filter fun t => 77<t ∧ t≤154).card=1 ∧
      ((row d sharpStart (phaseLength 77 false)).filter fun t => 154<t).card=1 := by
  have h := sharp_arithmetic
  rw [←sharpPool_eq]
  refine ⟨h.1,h.2.2.1,h.2.2.2.1,?_⟩
  intro d hd
  rw [←sharpRow_eq]
  exact h.2.2.2.2 d hd

theorem sharp_centered_actual :
    ∀ d∈sharpSteps, ∃ b∈pool sharpSteps sharpStart (phaseLength 77 false),
      77<b ∧ b≤154 ∧
      b-(d:ℤ)∈pool sharpSteps sharpStart (phaseLength 77 false) ∧ b-(d:ℤ)≤77 ∧
      b+(d:ℤ)∈pool sharpSteps sharpStart (phaseLength 77 false) ∧ 154<b+(d:ℤ) := by
  rw [←sharpPool_eq]
  exact sharp_centered

#print axioms sharp_centered_actual
#print axioms coverage14_537
#print axioms coverage14_633
#print axioms clash_sound
#print axioms rank_exclusion14
#print axioms band_three_cap13
#print axioms actual_three_middle_cap13
#print axioms sharp_arithmetic
#print axioms sharp_actual_witness
#print axioms sharp_centered
end Tyler650.ThreeMiddle
