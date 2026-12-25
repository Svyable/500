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
  Domino a c xs ∨ ∃ P∈clashes, MatchF (3*a) c (atRank c xs) P

instance (a c : ℕ) (xs : List ℕ) : Decidable (Good14 a c xs) := by
  unfold Good14
  infer_instance

def chains18 : List (List ℕ) := [
  [0,1,2,5,8,11,14],
  [3,4,7,10,13,16,17],
  [0,3,6,9,12,15,16],
  [0,6,9,10,13,14,17],
  [3,6,7,8,11,14,17],
  [0,1,4,7,10,11,17],
  [0,3,4,5,8,14,17],
  [0,1,4,7,10,13,16],
  [3,6,9,12,13,16,17],
  [1,4,5,8,11,14,17],
  [0,1,2,5,8,11,17],
  [0,3,6,7,10,11,14],
  [0,3,9,12,13,14,17],
  [0,6,9,12,15,16,17],
  [0,3,6,12,15,16,17],
  [1,4,7,10,13,14,17],
  [0,1,2,5,11,14,17],
  [0,3,4,7,8,11,14],
  [0,3,6,9,10,13,16],
  [0,3,6,9,12,15,17],
  [0,3,9,12,15,16,17],
  [3,6,9,10,11,14,17],
  [0,2,5,8,11,14,17],
  [0,1,2,5,8,14,17],
  [0,1,2,8,11,14,17],
  [1,2,5,8,11,14,17],
  [3,6,9,12,15,16,17],
  [0,3,6,9,12,13,14],
  [0,3,6,9,15,16,17],
  [0,1,4,7,10,11,14],
  [0,6,7,10,13,16,17],
  [1,4,7,10,13,16,17],
  [0,3,4,7,10,13,14],
  [0,3,4,5,8,11,17],
  [1,4,7,10,11,14,17],
  [3,4,5,8,11,14,17],
  [3,6,7,10,13,14,17],
  [0,1,4,5,8,11,14],
  [0,1,4,7,10,16,17],
  [0,1,7,8,11,14,17],
  [0,3,6,7,10,13,16],
  [3,6,9,10,13,16,17],
  [3,6,9,12,13,14,17],
  [0,3,4,5,8,11,14],
  [1,4,7,8,11,14,17],
  [0,1,4,7,8,11,14],
  [0,1,4,7,10,13,14],
  [0,3,4,7,10,13,16],
  [0,3,6,9,12,13,16],
  [3,6,7,10,13,16,17]
]

def chainIndex18 (xs : List ℕ) (i : ℕ) : ℕ := (xs[i]?).getD 18

def chainValid18 (xs : List ℕ) : Prop :=
  (∀ i : Fin 7, chainIndex18 xs i.val<18) ∧
  ∀ i : Fin 6, chainIndex18 xs i.val<chainIndex18 xs (i.val+1) ∧
    (chainIndex18 xs i.val/3=chainIndex18 xs (i.val+1)/3 ∨
     chainIndex18 xs i.val%3=chainIndex18 xs (i.val+1)%3)

instance (xs : List ℕ) : Decidable (chainValid18 xs) := by unfold chainValid18; infer_instance

theorem chains18_valid : chains18.all (fun xs => decide (chainValid18 xs))=true := by decide +kernel

def maskOK18 (H : Finset ℕ) : Bool := chains18.all fun ch => ch.any fun p => decide (p∈H)

theorem maskOK18_sound (H : Finset ℕ) (f : ℕ→ℕ)
    (rangeF : ∀ p<18, p∉H → f p<6)
    (mono : ∀ p q : ℕ, p<q → q<18 → p∉H → q∉H →
      (p/3=q/3 ∨ p%3=q%3) → f p<f q) : maskOK18 H=true := by
  apply List.all_eq_true.mpr
  intro ch hc
  have hv := of_decide_eq_true (List.all_eq_true.mp chains18_valid ch hc)
  apply List.any_eq_true.mpr
  by_contra hn
  have noHole (i : ℕ) (hi : i<7) : chainIndex18 ch i∉H := by
    intro h
    have hIdx : ch[i]?=some (chainIndex18 ch i) := by
      cases he : ch[i]? with
      | none =>
        have hh := hv.1 ⟨i,hi⟩
        simp [chainIndex18,he] at hh
      | some v => simp [chainIndex18,he]
    have hMem : chainIndex18 ch i∈ch := List.mem_of_getElem? hIdx
    exact hn ⟨_,hMem,decide_eq_true h⟩
  have hstep (i : ℕ) (hi : i<6) :
      f (chainIndex18 ch i)<f (chainIndex18 ch (i+1)) := by
    have hv' := hv.2 ⟨i,hi⟩
    exact mono _ _ hv'.1 (hv.1 ⟨i+1,by omega⟩)
      (noHole i (by omega)) (noHole (i+1) (by omega)) hv'.2
  have h0 := hstep 0 (by decide)
  have h1 := hstep 1 (by decide)
  have h2 := hstep 2 (by decide)
  have h3 := hstep 3 (by decide)
  have h4 := hstep 4 (by decide)
  have h5 := hstep 5 (by decide)
  have h6 := rangeF (chainIndex18 ch 6) (hv.1 ⟨6,by decide⟩) (noHole 6 (by decide))
  norm_num at h0 h1 h2 h3 h4 h5
  omega


/-- The sentinel prevents a local occupied-cell clash from depending on an unread suffix. -/
theorem prefix_clash_persists (a c n : ℕ) (hn : n≤3*a) (f : ℕ→ℕ)
    (h : Good14 a c ((List.range n).map f)) :
    Good14 a c ((List.range (3*a)).map f) := by
  have he (p : ℕ) (hp : atRank c ((List.range n).map f) p<c) :
      atRank c ((List.range (3*a)).map f) p=atRank c ((List.range n).map f) p := by
    have hpn : p<n := by
      by_contra! hpn
      simp [atRank,not_lt_of_ge hpn] at hp
    rw [prefix_at c f hpn,prefix_at c f (by omega : p<3*a)]
  rcases h with hd|⟨P,hP,hM⟩
  · obtain ⟨i,hi,j,hj,hij,h1,h2,h3,h4,h5,h6⟩ := hd
    exact Or.inl ⟨i,hi,j,hj,hij,by rwa [he _ h1],by rwa [he _ h2],by rwa [he _ h3],
      by rwa [he _ h4],by rwa [he _ h1,he _ h3],by rwa [he _ h2,he _ h4]⟩
  · obtain ⟨hp,hq,hfp,hfq,hne,hPairs⟩ := hM
    refine Or.inr ⟨P,hP,hp,hq,by rwa [he _ hfp],by rwa [he _ hfq],hne,?_⟩
    intro ab hab
    obtain ⟨hu,hv,hfu,hfv,hh⟩ := hPairs ab hab
    exact ⟨hu,hv,by rwa [he _ hfu],by rwa [he _ hfv],by rwa [he _ hfu,he _ hfv]⟩

def pruneNext (a c : ℕ) (H : Finset ℕ) (n : ℕ) (xs : List ℕ) : List (List ℕ) :=
  (next (3*a) c H n xs).filter fun ys => decide (¬Good14 a c ys)

def pruneEnum (a c : ℕ) (H : Finset ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | n+1 => (pruneEnum a c H n).flatMap (pruneNext a c H n)

theorem prune_complete (a c : ℕ) (H : Finset ℕ) (f : ℕ→ℕ)
    (hole : ∀ p<3*a, p∈H → f p=c)
    (rangeF : ∀ p<3*a, p∉H → f p<c)
    (mono : ∀ p q : ℕ, p<q → q<3*a → p∉H → q∉H →
      (p/3=q/3 ∨ p%3=q%3) → f p<f q)
    (hnG : ¬Good14 a c ((List.range (3*a)).map f)) :
    ∀ n≤3*a, (List.range n).map f∈pruneEnum a c H n := by
  intro n
  induction n with
  | zero => simp [pruneEnum]
  | succ n ih =>
    intro hn
    have hSafe : ¬Good14 a c ((List.range (n+1)).map f) :=
      fun h => hnG (prefix_clash_persists a c (n+1) hn f h)
    rw [pruneEnum,List.range_succ,List.map_append,List.map_singleton]
    apply List.mem_flatMap.mpr
    refine ⟨(List.range n).map f,ih (by omega),?_⟩
    unfold pruneNext
    apply List.mem_filter.mpr
    refine ⟨?_,decide_eq_true (by simpa [List.range_succ] using hSafe)⟩
    unfold next
    by_cases h : n∈H
    · simp [h,hole n (by omega) h]
    · simp only [if_neg h,List.mem_map,List.mem_filter,List.mem_range]
      refine ⟨f n,⟨rangeF n (by omega) h,Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩,rfl⟩
      · unfold fits
        apply List.all_eq_true.mpr
        intro p hp
        have hp' := List.mem_range.mp hp
        rw [prefix_at c f hp']
        exact decide_eq_true (fun hc hcomp =>
          mono p n hp' (by omega) (by intro hpH; exact hc (hole p (by omega) hpH)) h hcomp)
      · exact decide_eq_true (suffix_bound (3*a) c H n f (by omega) h rangeF mono)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem coverage14_537 : ∀ H ∈ (range 15).powersetCard 1,
    pruneEnum 5 7 H 15=[] := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem coverage14_633 : ∀ H ∈ (range 18).powersetCard 4, maskOK18 H=true →
    pruneEnum 6 6 H 18=[] := by decide +kernel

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
  simp only [clashes,List.mem_cons,List.not_mem_nil,or_false] at hP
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
  have hGood : Good14 a c ((List.range (3*a)).map f) := by
    by_contra h
    have he := prune_complete a c H f hole rangeF mono h (3*a) le_rfl
    have hVoid : pruneEnum a c H (3*a)=[] := by
      rcases hcap with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact coverage14_537 H (mem_powersetCard.mpr ⟨hH,hCard⟩)
      · exact coverage14_633 H (mem_powersetCard.mpr ⟨hH,hCard⟩) (maskOK18_sound H f rangeF mono)
    rw [hVoid] at he
    simp at he
  rcases hGood with hg|⟨P,hP,hMatch⟩
  · exact good_excludes a c hcap f left mid right (Or.inl hg) ap stepInj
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

noncomputable def sharpRow (d : ℕ) : Finset ℤ :=
  (Ioo 0 (231:ℤ)).filter fun t => (d:ℤ)∣sharpStart+t

noncomputable def sharpPool : Finset ℤ :=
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
  simp [sharpRow,mem_row,phaseLength,and_assoc]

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
#print axioms chains18_valid
#print axioms maskOK18_sound
#print axioms prefix_clash_persists
#print axioms prune_complete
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
