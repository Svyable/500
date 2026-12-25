import Rank546SupportReplay

/-! # Monotone five-hole mask coverage
Every seven-cell comparable chain must meet a hole. Forward/reverse
rank-chain bounds and prefix-monotone exact signed supports prune the
finite monotone search. All choices in the chain and support tables are
untrusted and separately checked. -/
namespace Tyler650.Rank546Coverage
open Finset
open Tyler650.Rank546Support

def comparable (a b : ℕ) : Prop := a/4=b/4 ∨ a%4=b%4
instance (a b : ℕ) : Decidable (comparable a b) := by unfold comparable; infer_instance

def chains : List (List ℕ) := [
[0,1,2,3,7,11,15],
[4,5,6,10,14,18,19],
[0,4,8,9,13,17,18],
[0,8,12,13,14,15,19],
[1,5,9,10,11,15,19],
[4,8,12,16,17,18,19],
[0,1,2,6,10,14,18],
[0,4,5,6,7,11,15],
[0,1,5,9,13,17,19],
[0,4,8,9,10,11,19],
[1,2,6,7,11,15,19],
[0,4,5,9,10,14,15],
[1,5,9,13,14,18,19],
[0,4,12,13,17,18,19],
[0,8,12,16,17,18,19],
[4,8,9,13,14,15,19],
[0,1,2,3,7,11,19],
[0,2,6,10,11,15,19],
[0,1,2,3,7,15,19],
[0,4,8,12,16,17,18],
[0,1,5,9,13,17,18],
[0,4,8,12,13,14,15],
[0,4,8,12,16,17,19],
[0,4,8,12,16,18,19],
[1,2,6,10,14,18,19],
[0,1,5,6,10,11,15],
[4,5,9,13,17,18,19],
[0,4,8,16,17,18,19],
[4,5,6,7,11,15,19],
[0,1,3,7,11,15,19],
[1,2,3,7,11,15,19],
[0,2,3,7,11,15,19],
[1,5,6,10,14,15,19],
[0,8,9,10,14,18,19],
[0,1,2,3,11,15,19],
[0,4,5,9,13,14,18],
[0,4,5,9,17,18,19],
[0,1,5,6,10,11,19],
[0,4,8,9,10,11,15],
[4,8,12,13,14,18,19],
[4,8,9,10,11,15,19],
[0,1,5,9,13,14,15],
[0,2,6,10,14,18,19],
[0,1,9,10,14,15,19],
[0,4,5,6,10,14,18],
[0,4,5,9,13,15,19],
[1,5,9,13,17,18,19],
[0,4,5,6,7,11,19],
[0,1,2,6,10,14,15],
[0,1,5,9,10,14,18],
[4,8,12,13,14,15,19],
[0,8,9,13,17,18,19],
[4,5,9,10,14,15,19],
[0,1,2,10,11,15,19],
[1,2,6,10,11,15,19],
[0,4,8,12,13,14,18],
[4,8,9,13,17,18,19],
[0,1,5,6,10,18,19],
[0,4,6,10,14,15,19],
[1,5,9,10,14,18,19],
[0,1,2,6,7,11,15],
[1,5,9,13,14,15,19],
[0,4,5,9,13,17,19],
[0,1,2,6,10,11,19],
[0,1,9,10,14,18,19],
[0,4,5,9,13,17,18],
[0,8,9,10,11,15,19],
[0,2,6,10,14,15,19],
[1,2,6,10,14,15,19],
[1,5,6,7,11,15,19],
[0,1,2,6,10,11,15],
[0,1,5,6,7,11,15],
[0,1,5,6,10,14,18],
[0,4,8,9,13,17,19],
[0,4,8,12,13,17,18],
[4,8,12,13,17,18,19],
[0,1,5,9,13,14,18],
[0,2,6,7,11,15,19],
[0,4,8,12,13,17,19],
[0,8,9,13,14,18,19],
[1,5,6,10,14,18,19]
]


def chainIndex (ch : List ℕ) (i : ℕ) : ℕ := (ch[i]?).getD 20
def chainValid (c : List ℕ) : Prop :=
  (∀ i : Fin 7, chainIndex c i.val < 20) ∧
  ∀ i : Fin 6, chainIndex c i.val < chainIndex c (i.val+1) ∧
    comparable (chainIndex c i.val) (chainIndex c (i.val+1))

instance (c : List ℕ) : Decidable (chainValid c) := by unfold chainValid; infer_instance

theorem chains_valid : chains.all (fun c => decide (chainValid c))=true := by decide +kernel

def maskOK (H : Finset ℕ) : Bool :=
  chains.all fun c => c.any fun p => decide (p∈H)

theorem maskOK_sound (H : Finset ℕ) (f : ℕ→ℕ)
    (rangeF : ∀ p < 20, p∉H → f p < 6)
    (mono : ∀ p q : ℕ, p < q → q < 20 → p∉H → q∉H →
      comparable p q → f p < f q) : maskOK H=true := by
  apply List.all_eq_true.mpr
  intro ch hc
  have hv := of_decide_eq_true (List.all_eq_true.mp chains_valid ch hc)
  apply List.any_eq_true.mpr
  by_contra hn
  have noHole (i : ℕ) (hi : i < 7) : chainIndex ch i∉H := by
    intro h
    have hIdx : ch[i]?=some (chainIndex ch i) := by
      cases he : ch[i]? with
      | none =>
        have hh := hv.1 ⟨i,hi⟩
        simp [chainIndex,he] at hh
      | some v => simp [chainIndex,he]
    have hMem : chainIndex ch i∈ch := List.mem_of_getElem? hIdx
    exact hn ⟨_,hMem,decide_eq_true h⟩
  have hstep (i : ℕ) (hi : i < 6) :
      f (chainIndex ch i) < f (chainIndex ch (i+1)) := by
    have hv' := hv.2 ⟨i,hi⟩
    exact mono _ _ hv'.1 (hv.1 ⟨i+1,by omega⟩)
      (noHole i (by omega)) (noHole (i+1) (by omega)) hv'.2
  have h0 := hstep 0 (by decide)
  have h1 := hstep 1 (by decide)
  have h2 := hstep 2 (by decide)
  have h3 := hstep 3 (by decide)
  have h4 := hstep 4 (by decide)
  have h5 := hstep 5 (by decide)
  have h6 := rangeF (chainIndex ch 6) (hv.1 ⟨6,by decide⟩) (noHole 6 (by decide))
  norm_num at h0 h1 h2 h3 h4 h5
  omega

def getLow (xs : List ℕ) (p : ℕ) : ℕ := (xs[p]?).getD 0

def lowStep (H : Finset ℕ) (p : ℕ) (xs : List ℕ) : ℕ :=
  (List.range p).foldl (fun a q =>
    if q∉H ∧ comparable q p then max a (getLow xs q+1) else a) 0

def lows (H : Finset ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => let xs := lows H n
           xs++[if n∈H then 0 else lowStep H n xs]

theorem lows_length (H : Finset ℕ) (n : ℕ) : (lows H n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [lows,ih]

theorem lowStep_le (H : Finset ℕ) (p : ℕ) (xs : List ℕ) (f : ℕ→ℕ)
    (hxs : ∀ q < p, q∉H → getLow xs q ≤ f q)
    (hstep : ∀ q < p, q∉H → comparable q p → f q < f p) :
    lowStep H p xs ≤ f p := by
  have aux (ys : List ℕ) (hy : ∀ q∈ys, q < p) (a : ℕ) (ha : a ≤ f p) :
      ys.foldl (fun a q => if q∉H ∧ comparable q p then max a (getLow xs q+1) else a) a ≤ f p := by
    induction ys generalizing a with
    | nil => exact ha
    | cons q ys ih =>
      have hq := hy q (by simp)
      have hys : ∀ z∈ys, z < p := fun z hz => hy z (by simp [hz])
      rw [List.foldl_cons]
      apply ih hys
      by_cases h : q∉H ∧ comparable q p
      · simp only [if_pos h]
        exact max_le ha (by have h1 := hxs q hq h.1; have h2 := hstep q hq h.1 h.2; omega)
      · simpa [h] using ha
  exact aux (List.range p) (fun q hq => List.mem_range.mp hq) 0 (Nat.zero_le _)

theorem lows_sound (H : Finset ℕ) (f : ℕ→ℕ)
    (mono : ∀ p q : ℕ, p < q → q < 20 → p∉H → q∉H →
      comparable p q → f p < f q) :
    ∀ n ≤ 20, ∀ p < n, p∉H → getLow (lows H n) p ≤ f p := by
  intro n
  induction n with
  | zero => intro hn p hp; omega
  | succ n ih =>
    intro hn p hp hH
    by_cases hpn : p < n
    · have hlen : p < (lows H n).length := by rw [lows_length]; exact hpn
      simp only [lows,getLow,List.getElem?_append_left hlen]
      exact ih (by omega) p hpn hH
    · have he : p=n := by omega
      subst p
      have hlen : (lows H n).length ≤ n := by rw [lows_length]
      simp only [lows,if_neg hH,getLow,List.getElem?_append_right hlen,lows_length,Nat.sub_self,
        List.getElem?_singleton]
      exact lowStep_le H n (lows H n) f (fun q hq hqH => ih (by omega) q hq hqH)
        (fun q hq hqH hcomp => mono q n hq (by omega) hqH hH hcomp)

def reflMask (H : Finset ℕ) : Finset ℕ := H.image fun p => 19-p

theorem refl_notMem {H : Finset ℕ} (hH : H⊆range 20) {p : ℕ} (hp : p < 20) :
    p∉reflMask H ↔ 19-p∉H := by
  constructor
  · intro h hp'
    apply h
    exact mem_image.mpr ⟨19-p,hp',by omega⟩
  · intro h hp'
    obtain ⟨q,hq,he⟩ := mem_image.mp hp'
    have hq' := mem_range.mp (hH hq)
    exact h (by rw [show 19-p=q by omega]; exact hq)

theorem upper_sound (H : Finset ℕ) (hH : H⊆range 20) (f : ℕ→ℕ)
    (rangeF : ∀ p < 20, p∉H → f p < 6)
    (mono : ∀ p q : ℕ, p < q → q < 20 → p∉H → q∉H →
      comparable p q → f p < f q) {p : ℕ} (hp : p < 20) (hpH : p∉H) :
    getLow (lows (reflMask H) 20) (19-p)+f p ≤ 5 := by
  let revF (q : ℕ) := 5-f (19-q)
  have hm : ∀ a b : ℕ, a < b → b < 20 → a∉reflMask H → b∉reflMask H →
      comparable a b → revF a < revF b := by
    intro a b hab hb haH hbH hcomp
    have ha : a < 20 := by omega
    have ha' := (refl_notMem hH ha).mp haH
    have hb' := (refl_notMem hH hb).mp hbH
    have hcomp' : comparable (19-b) (19-a) := by
      unfold comparable at hcomp ⊢
      omega
    have hs := mono (19-b) (19-a) (by omega) (by omega) hb' ha' hcomp'
    have hf := rangeF (19-a) (by omega) ha'
    dsimp [revF]
    omega
  have hp' : 19-p < 20 := by omega
  have hpR : 19-p∉reflMask H := (refl_notMem hH hp').mpr (by rw [show 19-(19-p)=p by omega]; exact hpH)
  have hs := lows_sound (reflMask H) revF hm 20 le_rfl (19-p) hp' hpR
  dsimp [revF] at hs
  rw [show 19-(19-p)=p by omega] at hs
  have hf := rangeF p hp hpH
  omega

def fits (xs : List ℕ) (p k : ℕ) : Bool :=
  (List.range p).all fun q =>
    decide (atRank xs q≠6 → comparable q p → atRank xs q < k)

def prune (p : ℕ) (xs : List ℕ) : Bool :=
  (certsAt p).any fun c => matchPrefix c xs

def next (H : Finset ℕ) (lo rev : List ℕ) (p : ℕ) (xs : List ℕ) : List (List ℕ) :=
  let cand := if p∈H then [xs++[6]] else
    ((List.range 6).filter fun k => decide (getLow lo p ≤ k ∧ getLow rev (19-p)+k ≤ 5) && fits xs p k).map fun k => xs++[k]
  cand.filter fun ys => !(prune p ys)

def enumerate (H : Finset ℕ) (lo rev : List ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | p+1 => (enumerate H lo rev p).flatMap (next H lo rev p)

def runMask (H : Finset ℕ) : List (List ℕ) :=
  if maskOK H then enumerate H (lows H 20) (lows (reflMask H) 20) 20 else []

theorem prefix_at (f : ℕ→ℕ) {i n : ℕ} (hi : i < n) :
    atRank ((List.range n).map f) i=f i := by
  simp [atRank,List.getElem?_map,List.getElem?_range hi]

theorem enumerate_complete (H : Finset ℕ) (hH : H⊆range 20) (f : ℕ→ℕ)
    (hole : ∀ p < 20, p∈H → f p=6)
    (rangeF : ∀ p < 20, p∉H → f p < 6)
    (mono : ∀ p q : ℕ, p < q → q < 20 → p∉H → q∉H →
      comparable p q → f p < f q)
    (safe : ∀ p < 20, prune p ((List.range (p+1)).map f)=false) :
    ∀ n ≤ 20, (List.range n).map f∈enumerate H (lows H 20) (lows (reflMask H) 20) n := by
  intro n
  induction n with
  | zero => simp [enumerate]
  | succ n ih =>
    intro hn
    have hs := safe n (by omega)
    rw [List.range_succ,List.map_append,List.map_singleton] at hs
    rw [enumerate,List.range_succ,List.map_append,List.map_singleton]
    apply List.mem_flatMap.mpr
    refine ⟨(List.range n).map f,ih (by omega),?_⟩
    unfold next
    apply List.mem_filter.mpr
    refine ⟨?_,by simp [hs]⟩
    by_cases h : n∈H
    · simp [h,hole n (by omega) h]
    · simp only [if_neg h,List.mem_map,List.mem_filter,List.mem_range]
      refine ⟨f n,⟨rangeF n (by omega) h,Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩,rfl⟩
      · exact decide_eq_true ⟨lows_sound H f mono 20 le_rfl n (by omega) h,
          upper_sound H hH f rangeF mono (by omega) h⟩
      · unfold fits
        apply List.all_eq_true.mpr
        intro p hp
        have hp' := List.mem_range.mp hp
        rw [prefix_at f hp']
        exact decide_eq_true (fun h6 hcomp =>
          mono p n hp' (by omega) (by intro hpH; exact h6 (hole p (by omega) hpH)) h hcomp)

theorem safe_prefix (f : ℕ→ℕ) (x : ℕ→ℝ)
    (hAP : ∀ p < 20, f p < 6 → x (4-p/4)-2*x (5+p%4)+x (9+f p)=0)
    (hMark : ∀ i < 15, ∀ j < 15, x i=x j → i=j)
    (hStep : ∀ p < 20, ∀ q < 20, f p < 6 → f q < 6 →
      x (5+p%4)-x (4-p/4)=x (5+q%4)-x (4-q/4) → p=q) :
    ∀ p < 20, prune p ((List.range (p+1)).map f)=false := by
  intro p hp
  by_contra! hfalse
  have htrue : prune p ((List.range (p+1)).map f)=true := by
    cases he : prune p ((List.range (p+1)).map f) <;> simp_all
  obtain ⟨c,hc,hm⟩ := List.any_eq_true.mp htrue
  have hcV : c.Valid := of_decide_eq_true (List.all_eq_true.mp (bucket_valid ⟨p,hp⟩) c hc)
  let xs := (List.range 20).map f
  have hlist : List.range 20=List.range (p+1)++List.range' (p+1) (20-(p+1)) := by
    have h := (List.range'_append_1 (s:=0) (m:=p+1) (n:=20-(p+1))).symm
    rw [show p+1+(20-(p+1))=20 by omega] at h
    simpa [←List.range_eq_range'] using h
  have heq : xs=(List.range (p+1)).map f++(List.range' (p+1) (20-(p+1))).map f := by
    rw [←List.map_append,←hlist]
  have hmFull : matchPrefix c xs=true := by
    rw [heq]
    exact matches_append c hcV hm
  apply support_sound c hcV xs x hmFull
  · intro q hq h
    rw [show atRank xs q=f q from prefix_at f hq] at h ⊢
    exact hAP q hq h
  · exact hMark
  · intro a ha b hb h1 h2
    rw [show atRank xs a=f a from prefix_at f ha] at h1
    rw [show atRank xs b=f b from prefix_at f hb] at h2
    exact hStep a ha b hb h1 h2


/-- Canonical hitting-set search. Branch on the first uncovered chain;
earlier options become forbidden so a final five-hole set is not
visited repeatedly. Once all chains are hit, choose additional holes
from the remaining grid. -/
def firstUncovered (H : Finset ℕ) : Option (List ℕ) :=
  chains.find? fun c => !(c.any fun p => decide (p∈H))

def choices (H F : Finset ℕ) : List ℕ :=
  match firstUncovered H with
  | some c => c.filter fun p => decide (p∉F)
  | none => (List.range 20).filter fun p => decide (p∉H ∧ p∉F)

def branches (H F : Finset ℕ) : List ℕ → List (Finset ℕ × Finset ℕ)
  | [] => []
  | p::ps => (insert p H,F)::branches H (insert p F) ps

def searchMasks (H F : Finset ℕ) : ℕ → List (Finset ℕ)
  | 0 => if maskOK H then [H] else []
  | k+1 => (branches H F (choices H F)).flatMap fun hf => searchMasks hf.1 hf.2 k

theorem choices_outside (H F : Finset ℕ) (p : ℕ) (hp : p∈choices H F) : p∉H := by
  cases he : firstUncovered H with
  | none =>
    simp only [choices,he] at hp
    exact (of_decide_eq_true (List.mem_filter.mp hp).2).1
  | some c =>
    simp only [choices,he] at hp
    have hpc := (List.mem_filter.mp hp).1
    have hh := List.find?_some he
    intro hpH
    have htrue : c.any (fun q => decide (q∈H))=true :=
      List.any_eq_true.mpr ⟨p,hpc,decide_eq_true hpH⟩
    simp [htrue] at hh

theorem choices_hits (H F T : Finset ℕ) (hHT : H⊆T) (hFT : Disjoint F T)
    (hT : T⊆range 20) (hSmall : H.card < T.card) (hOK : maskOK T=true) :
    ∃ p∈choices H F, p∈T := by
  cases he : firstUncovered H with
  | some c =>
    simp only [choices,he]
    have hc := List.mem_of_find?_eq_some he
    obtain ⟨p,hp,hpT⟩ := List.any_eq_true.mp (List.all_eq_true.mp hOK c hc)
    have hpT' := of_decide_eq_true hpT
    have hpF : p∉F := fun h => disjoint_left.mp hFT h hpT'
    exact ⟨p,List.mem_filter.mpr ⟨hp,decide_eq_true hpF⟩,hpT'⟩
  | none =>
    simp only [choices,he]
    have hne : (T\H).Nonempty := by
      apply card_pos.mp
      have h := card_sdiff_add_card_eq_card hHT
      omega
    obtain ⟨p,hp⟩ := hne
    obtain ⟨hpT,hpH⟩ := mem_sdiff.mp hp
    have hpF : p∉F := fun h => disjoint_left.mp hFT h hpT
    exact ⟨p,List.mem_filter.mpr ⟨List.mem_range.mpr (mem_range.mp (hT hpT)),decide_eq_true ⟨hpH,hpF⟩⟩,hpT⟩

theorem branch_hits (H F T : Finset ℕ) (ps : List ℕ) (hHT : H⊆T) (hFT : Disjoint F T)
    (hout : ∀ p∈ps, p∉H) (hhit : ∃ p∈ps, p∈T) :
    ∃ hf∈branches H F ps, hf.1⊆T ∧ Disjoint hf.2 T ∧ hf.1.card=H.card+1 := by
  induction ps generalizing F with
  | nil => simp at hhit
  | cons p ps ih =>
    by_cases hp : p∈T
    · refine ⟨(insert p H,F),by simp [branches],?_,hFT,?_⟩
      · exact insert_subset hp hHT
      · exact card_insert_of_notMem (hout p (by simp))
    · have hh : ∃ q∈ps, q∈T := by
        obtain ⟨q,hq,hqT⟩ := hhit
        rcases List.mem_cons.mp hq with rfl|hq
        · exact (hp hqT).elim
        · exact ⟨q,hq,hqT⟩
      have hdisj : Disjoint (insert p F) T := disjoint_left.mpr (by
        intro q hq hqT
        rcases mem_insert.mp hq with rfl|hq
        · exact hp hqT
        · exact disjoint_left.mp hFT hq hqT)
      obtain ⟨hf,hfMem,hfSub,hfDisj,hfCard⟩ := ih (insert p F) hdisj
        (fun q hq => hout q (List.mem_cons.mpr (Or.inr hq))) hh
      exact ⟨hf,by simp [branches,hfMem],hfSub,hfDisj,hfCard⟩

theorem search_complete (T : Finset ℕ) (hT : T⊆range 20) (hcard : T.card=5)
    (hOK : maskOK T=true) :
    ∀ n (H F : Finset ℕ), H⊆T → Disjoint F T → H.card+n=5 →
      T∈searchMasks H F n := by
  intro n
  induction n with
  | zero =>
    intro H F hHT hFT h
    have he : H=T := eq_of_subset_of_card_le hHT (by omega)
    subst H
    simp [searchMasks,hOK]
  | succ n ih =>
    intro H F hHT hFT h
    have hSmall : H.card < T.card := by omega
    have hhit := choices_hits H F T hHT hFT hT hSmall hOK
    obtain ⟨hf,hfMem,hfSub,hfDisj,hfCard⟩ := branch_hits H F T (choices H F) hHT hFT
      (choices_outside H F) hhit
    exact List.mem_flatMap.mpr ⟨hf,hfMem,ih hf.1 hf.2 hfSub hfDisj (by omega)⟩

def secondStates : List (Finset ℕ × Finset ℕ) :=
  (branches ∅ ∅ (choices ∅ ∅)).flatMap fun hf => branches hf.1 hf.2 (choices hf.1 hf.2)

theorem secondStates_length : secondStates.length=49 := by decide +kernel

def shardState (i : Fin 49) : Finset ℕ × Finset ℕ :=
  secondStates[i.val]'(by rw [secondStates_length]; exact i.isLt)

def survivorRanks : List (List ℕ) := Tyler650.Rank546.certificates.map Tyler650.Rank546.GapCert.ranks

def shardOutputs (i : Fin 49) : List (List ℕ) :=
  let hf := shardState i
  (searchMasks hf.1 hf.2 3).flatMap runMask

def CoverageClosed : Prop := ∀ i : Fin 49, (shardOutputs i).all (fun a => decide (a∈survivorRanks))=true

theorem coverage_to_survivors (hClosed : CoverageClosed) (H : Finset ℕ) (hH : H⊆range 20) (hCard : H.card=5) (f : ℕ→ℕ)
    (hole : ∀ p < 20, p∈H → f p=6)
    (rangeF : ∀ p < 20, p∉H → f p < 6)
    (mono : ∀ p q : ℕ, p < q → q < 20 → p∉H → q∉H →
      comparable p q → f p < f q)
    (safe : ∀ p < 20, prune p ((List.range (p+1)).map f)=false) :
    (List.range 20).map f∈survivorRanks := by
  have hOK := maskOK_sound H f rangeF mono
  have hmask := search_complete H hH hCard hOK 5 ∅ ∅ (empty_subset _) (by simp) (by simp)
  change H∈((branches ∅ ∅ (choices ∅ ∅)).flatMap fun hf =>
    (branches hf.1 hf.2 (choices hf.1 hf.2)).flatMap fun hf' =>
      searchMasks hf'.1 hf'.2 3) at hmask
  obtain ⟨hf,hfMem,hf'⟩ := List.mem_flatMap.mp hmask
  obtain ⟨hf',hf'Mem,hMask'⟩ := List.mem_flatMap.mp hf'
  have hState : hf'∈secondStates := List.mem_flatMap.mpr ⟨hf,hfMem,hf'Mem⟩
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hState
  let j : Fin 49 := ⟨i,by rw [←secondStates_length]; exact hi⟩
  have hEq : shardState j=hf' := he
  have hRank : (List.range 20).map f∈runMask H := by
    simp only [runMask,hOK,if_true]
    exact enumerate_complete H hH f hole rangeF mono safe 20 le_rfl
  have hm : (List.range 20).map f∈shardOutputs j := by
    unfold shardOutputs
    rw [hEq]
    exact List.mem_flatMap.mpr ⟨H,hMask',hRank⟩
  exact of_decide_eq_true (List.all_eq_true.mp (hClosed j) _ hm)


/-- Complete rank-array consumer: the checked support coverage forces one
of the twelve slack shapes; the actual-window endpoint theorem then
excludes any twice-middle row. The sorted coordinate list and distinct
step labels are the exact band extraction interface. -/
theorem normalized_546_no_double (hClosed : CoverageClosed) (H : Finset ℕ) (f : ℕ→ℕ) (z : ℕ→ℤ)
    {S : Finset ℕ} {N d : ℕ} {k : ℤ} {t : Bool}
    (hH : H⊆range 20) (hCard : H.card=5)
    (hole : ∀ p < 20, p∈H → f p=6)
    (rangeF : ∀ p < 20, p∉H → f p < 6)
    (mono : ∀ p q : ℕ, p < q → q < 20 → p∉H → q∉H →
      comparable p q → f p < f q)
    (hAP : ∀ p < 20, f p < 6 →
      z (4-p/4)-2*z (5+p%4)+z (9+f p)=0)
    (ordered : ∀ i < 14, z i < z (i+1))
    (hMark : ∀ i < 15, ∀ j < 15, z i=z j → i=j)
    (hStep : ∀ p < 20, ∀ q < 20, f p < 6 → f q < 6 →
      z (5+p%4)-z (4-p/4)=z (5+q%4)-z (4-q/4) → p=q)
    (hSteps : ∀ p < 20, f p < 6 → z (5+p%4)-z (4-p/4) ≤ (N:ℤ))
    (hMin : ∀ y∈Tyler650.WindowSymmetry.pool S k (Tyler650.WindowSymmetry.phaseLength N t), z 0 ≤ y)
    (hMax : ∀ y∈Tyler650.WindowSymmetry.pool S k (Tyler650.WindowSymmetry.phaseLength N t), y ≤ z 14)
    (hd : d∈S) (dp : 0 < d) (du : d ≤ N)
    (hDouble : ∃ a∈Tyler650.WindowSymmetry.row d k (Tyler650.WindowSymmetry.phaseLength N t),
      ∃ b∈Tyler650.WindowSymmetry.row d k (Tyler650.WindowSymmetry.phaseLength N t),
       a < b ∧ z 5 ≤ a ∧ b ≤ z 8) : False := by
  have safe := safe_prefix f (fun i => (z i:ℝ))
    (fun p hp h => by exact_mod_cast hAP p hp h)
    (fun i hi j hj h => hMark i hi j hj (by exact_mod_cast h))
    (fun p hp q hq h1 h2 h => hStep p hp q hq h1 h2 (by exact_mod_cast h))
  have hc := coverage_to_survivors hClosed H hH hCard f hole rangeF mono safe
  obtain ⟨c,hc,he⟩ := List.mem_map.mp hc
  have he' (p : ℕ) (hp : p < 20) : Tyler650.Rank546.atRank c p=f p := by
    change atRank c.ranks p=f p
    rw [he]
    exact prefix_at f hp
  apply Tyler650.Rank546.normalized_survivor_no_double c z hc
  · intro p hp
    rw [he' p hp]
    by_cases h : p∈H
    · exact Or.inr (hole p hp h)
    · exact Or.inl (rangeF p hp h)
  · intro p hp hn
    rw [he' p hp] at hn ⊢
    exact hAP p hp (rangeF p hp (by intro h; exact hn (hole p hp h)))
  · exact ordered
  · intro p hp hn
    rw [he' p hp] at hn
    exact hSteps p hp (rangeF p hp (by intro h; exact hn (hole p hp h)))
  · exact hMin
  · exact hMax
  · exact hd
  · exact dp
  · exact du
  · exact hDouble

#print axioms normalized_546_no_double
#print axioms search_complete
#print axioms coverage_to_survivors
#print axioms chains_valid
#print axioms maskOK_sound
#print axioms lows_sound
#print axioms upper_sound
#print axioms enumerate_complete
#print axioms safe_prefix
end Tyler650.Rank546Coverage
