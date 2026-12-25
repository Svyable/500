import Mathlib

/-! # Three-middle-mark bound for fifteen distinct centered rows

All rank arrays for a near-full three-column grid on the two possible outer band caps
are ruled out by a local domino identity or one of two six-equation signed identities.
No rank oracle or externally trusted finite table is used. -/
namespace Tyler650.ThreeMiddle
open Finset

def atRank (c : ℕ) (xs : List ℕ) (i : ℕ) : ℕ := (xs[i]?).getD c

def fits (c : ℕ) (xs : List ℕ) (n k : ℕ) : Bool :=
  (List.range n).all fun i =>
    decide (atRank c xs i ≠ c → (i/3 = n/3 ∨ i%3 = n%3) → atRank c xs i < k)

def suffixRow (N : ℕ) (H : Finset ℕ) (p : ℕ) : Finset ℕ :=
  (range N).filter fun q => p < q ∧ q ∉ H ∧ p/3 = q/3

def suffixCol (N : ℕ) (H : Finset ℕ) (p : ℕ) : Finset ℕ :=
  (range N).filter fun q => p < q ∧ q ∉ H ∧ p%3 = q%3

def suffixFits (N c : ℕ) (H : Finset ℕ) (p k : ℕ) : Bool :=
  decide (k+(suffixRow N H p).card < c ∧ k+(suffixCol N H p).card < c)

theorem suffix_bound (N c : ℕ) (H : Finset ℕ) (p : ℕ) (f : ℕ→ℕ) (hp : p < N) (hp' : p∉H)
    (rangeF : ∀ q < N, q∉H → f q < c)
    (mono : ∀ a b : ℕ, a < b → b < N → a∉H → b∉H →
      (a/3=b/3 ∨ a%3=b%3) → f a < f b) :
    f p+(suffixRow N H p).card < c ∧ f p+(suffixCol N H p).card < c := by
  have hf := rangeF p hp hp'
  have bound (A : Finset ℕ)
      (hA : ∀ q∈A, p < q ∧ q < N ∧ q∉H ∧ (p/3=q/3 ∨ p%3=q%3))
      (hSame : ∀ a∈A, ∀ b∈A, a/3=b/3 ∨ a%3=b%3) :
      f p+A.card < c := by
    have hsub : A.image f⊆Ioo (f p) c := by
      intro v hv
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
      obtain ⟨h1,h2,h3,h4⟩ := hA q hq
      exact mem_Ioo.mpr ⟨mono p q h1 h2 hp' h3 h4,rangeF q h2 h3⟩
    have hinj : Set.InjOn f A := by
      intro a ha b hb he
      have ha' := hA a (mem_coe.mp ha)
      have hb' := hA b (mem_coe.mp hb)
      by_contra! hn
      rcases lt_or_gt_of_ne hn with hab|hab
      · have h := mono a b hab hb'.2.1 ha'.2.2.1 hb'.2.2.1 (hSame a (mem_coe.mp ha) b (mem_coe.mp hb))
        omega
      · have h := mono b a hab ha'.2.1 hb'.2.2.1 ha'.2.2.1 (hSame b (mem_coe.mp hb) a (mem_coe.mp ha))
        omega
    have hc := card_le_card hsub
    rw [card_image_of_injOn hinj,Nat.card_Ioo] at hc
    omega
  constructor
  · apply bound
    · intro q hq
      obtain ⟨hq,h1,h2,h3⟩ := mem_filter.mp hq
      exact ⟨h1,mem_range.mp hq,h2,Or.inl h3⟩
    · intro a ha b hb
      exact Or.inl ((mem_filter.mp ha).2.2.2.symm.trans (mem_filter.mp hb).2.2.2)
  · apply bound
    · intro q hq
      obtain ⟨hq,h1,h2,h3⟩ := mem_filter.mp hq
      exact ⟨h1,mem_range.mp hq,h2,Or.inr h3⟩
    · intro a ha b hb
      exact Or.inr ((mem_filter.mp ha).2.2.2.symm.trans (mem_filter.mp hb).2.2.2)

def next (N c : ℕ) (H : Finset ℕ) (n : ℕ) (xs : List ℕ) : List (List ℕ) :=
  if n∈H then [xs++[c]]
  else ((List.range c).filter (fun k => fits c xs n k && suffixFits N c H n k)).map fun k => xs++[k]

def enumerate (N c : ℕ) (H : Finset ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | n+1 => (enumerate N c H n).flatMap (next N c H n)

theorem prefix_at (c : ℕ) (f : ℕ→ℕ) {i n : ℕ} (hi : i < n) :
    atRank c ((List.range n).map f) i = f i := by
  simp [atRank,List.getElem?_map,List.getElem?_range hi]

theorem enumerate_complete (N c : ℕ) (H : Finset ℕ) (f : ℕ→ℕ)
    (hole : ∀ p < N, p∈H → f p=c)
    (rangeF : ∀ p < N, p∉H → f p < c)
    (mono : ∀ p q : ℕ, p < q → q < N → p∉H → q∉H →
      (p/3=q/3 ∨ p%3=q%3) → f p < f q) :
    ∀ n ≤ N, (List.range n).map f∈enumerate N c H n := by
  intro n
  induction n with
  | zero => simp [enumerate]
  | succ n ih =>
    intro hn
    rw [enumerate,List.range_succ,List.map_append,List.map_singleton]
    apply List.mem_flatMap.mpr
    refine ⟨(List.range n).map f,ih (by omega),?_⟩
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
      · exact decide_eq_true (suffix_bound N c H n f (by omega) h rangeF mono)

def Domino (a c : ℕ) (xs : List ℕ) : Prop :=
  ∃ i ∈ range a, ∃ j ∈ range a, i < j ∧
    atRank c xs (3*i+1) < c ∧ atRank c xs (3*i+2) < c ∧
    atRank c xs (3*j) < c ∧ atRank c xs (3*j+1) < c ∧
    atRank c xs (3*i+1) = atRank c xs (3*j) ∧
    atRank c xs (3*i+2) = atRank c xs (3*j+1)

instance (a c : ℕ) (xs : List ℕ) : Decidable (Domino a c xs) := by
  unfold Domino
  infer_instance

def ExceptionA (c : ℕ) (xs : List ℕ) : Prop :=
  atRank c xs 1=0 ∧ atRank c xs 2=1 ∧ atRank c xs 4=1 ∧
  atRank c xs 5=2 ∧ atRank c xs 6=0 ∧ atRank c xs 7=2

def ExceptionB (c : ℕ) (xs : List ℕ) : Prop :=
  atRank c xs 1=0 ∧ atRank c xs 2=2 ∧ atRank c xs 3=0 ∧
  atRank c xs 4=1 ∧ atRank c xs 6=1 ∧ atRank c xs 7=2

instance (c : ℕ) (xs : List ℕ) : Decidable (ExceptionA c xs) := by unfold ExceptionA; infer_instance
instance (c : ℕ) (xs : List ℕ) : Decidable (ExceptionB c xs) := by unfold ExceptionB; infer_instance

def Good (a c : ℕ) (xs : List ℕ) : Prop :=
  Domino a c xs ∨ ExceptionA c xs ∨ ExceptionB c xs

instance (a c : ℕ) (xs : List ℕ) : Decidable (Good a c xs) := by unfold Good; infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem coverage537 : ∀ H ∈ (range 15).powersetCard 0,
    (enumerate 15 7 H 15).all (fun xs => decide (Good 5 7 xs))=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem coverage633 : ∀ H ∈ (range 18).powersetCard 3,
    (enumerate 18 6 H 18).all (fun xs => decide (Good 6 6 xs))=true := by decide +kernel

theorem domino_algebra (l₀ l₁ m₀ m₁ m₂ r₀ r₁ : ℝ)
    (h01 : l₀-2*m₁+r₀=0) (h02 : l₀-2*m₂+r₁=0)
    (h10 : l₁-2*m₀+r₀=0) (h11 : l₁-2*m₁+r₁=0) :
    m₂-l₀=m₀-l₁ := by linarith

theorem exceptionA_algebra (l₀ l₁ l₂ m₀ m₁ m₂ r₀ r₁ r₂ : ℝ)
    (h1 : l₀-2*m₁+r₀=0) (h2 : l₀-2*m₂+r₁=0)
    (h4 : l₁-2*m₁+r₁=0) (h5 : l₁-2*m₂+r₂=0)
    (h6 : l₂-2*m₀+r₀=0) (h7 : l₂-2*m₁+r₂=0) :
    m₁-l₁=m₀-l₂ := by linarith

theorem exceptionB_algebra (l₀ l₁ l₂ m₀ m₁ m₂ r₀ r₁ r₂ : ℝ)
    (h1 : l₀-2*m₁+r₀=0) (h2 : l₀-2*m₂+r₂=0)
    (h3 : l₁-2*m₀+r₀=0) (h4 : l₁-2*m₁+r₁=0)
    (h6 : l₂-2*m₀+r₁=0) (h7 : l₂-2*m₁+r₂=0) :
    m₂-l₀=m₁-l₁ := by linarith

theorem good_excludes (a c : ℕ) (hcap : (a=5 ∧ c=7) ∨ (a=6 ∧ c=6))
    (f : ℕ→ℕ) (left mid right : ℕ→ℝ)
    (hGood : Good a c ((List.range (3*a)).map f))
    (ap : ∀ p < 3*a, f p < c → left (p/3)-2*mid (p%3)+right (f p)=0)
    (stepInj : ∀ p < 3*a, ∀ q < 3*a, f p < c → f q < c →
      mid (p%3)-left (p/3)=mid (q%3)-left (q/3) → p=q) : False := by
  have ac : 5 ≤ a ∧ 6 ≤ c := by rcases hcap with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  rcases hGood with hd|hA|hB
  · obtain ⟨i,hi,j,hj,hij,h1,h2,h3,h4,he1,he2⟩ := hd
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    rw [prefix_at c f (show 3*i+1 < 3*a by omega)] at h1 he1
    rw [prefix_at c f (show 3*i+2 < 3*a by omega)] at h2 he2
    rw [prefix_at c f (show 3*j < 3*a by omega)] at h3 he1
    rw [prefix_at c f (show 3*j+1 < 3*a by omega)] at h4 he2
    have h01 := ap (3*i+1) (by omega) h1
    have h02 := ap (3*i+2) (by omega) h2
    have h10 := ap (3*j) (by omega) h3
    have h11 := ap (3*j+1) (by omega) h4
    simp only [show (3*i+1)/3=i by omega,show (3*i+1)%3=1 by omega,
      show (3*i+2)/3=i by omega,show (3*i+2)%3=2 by omega,
      show (3*j)/3=j by omega,show (3*j)%3=0 by omega,
      show (3*j+1)/3=j by omega,show (3*j+1)%3=1 by omega] at h01 h02 h10 h11
    rw [←he1] at h10
    rw [←he2] at h11
    have he := domino_algebra _ _ _ _ _ _ _ h01 h02 h10 h11
    have heq := stepInj (3*i+2) (by omega) (3*j) (by omega) h2 h3
      (by simpa only [show (3*i+2)/3=i by omega,show (3*i+2)%3=2 by omega,
        show (3*j)/3=j by omega,show (3*j)%3=0 by omega] using he)
    omega
  · obtain ⟨h1,h2,h4,h5,h6,h7⟩ := hA
    rw [prefix_at c f (show 1 < 3*a by omega)] at h1
    rw [prefix_at c f (show 2 < 3*a by omega)] at h2
    rw [prefix_at c f (show 4 < 3*a by omega)] at h4
    rw [prefix_at c f (show 5 < 3*a by omega)] at h5
    rw [prefix_at c f (show 6 < 3*a by omega)] at h6
    rw [prefix_at c f (show 7 < 3*a by omega)] at h7
    have ha1 := ap 1 (by omega) (by omega)
    have ha2 := ap 2 (by omega) (by omega)
    have ha4 := ap 4 (by omega) (by omega)
    have ha5 := ap 5 (by omega) (by omega)
    have ha6 := ap 6 (by omega) (by omega)
    have ha7 := ap 7 (by omega) (by omega)
    norm_num [h1,h2,h4,h5,h6,h7] at ha1 ha2 ha4 ha5 ha6 ha7
    have he := exceptionA_algebra _ _ _ _ _ _ _ _ _ ha1 ha2 ha4 ha5 ha6 ha7
    have h := stepInj 4 (by omega) 6 (by omega) (by omega) (by omega) (by norm_num; exact he)
    omega
  · obtain ⟨h1,h2,h3,h4,h6,h7⟩ := hB
    rw [prefix_at c f (show 1 < 3*a by omega)] at h1
    rw [prefix_at c f (show 2 < 3*a by omega)] at h2
    rw [prefix_at c f (show 3 < 3*a by omega)] at h3
    rw [prefix_at c f (show 4 < 3*a by omega)] at h4
    rw [prefix_at c f (show 6 < 3*a by omega)] at h6
    rw [prefix_at c f (show 7 < 3*a by omega)] at h7
    have ha1 := ap 1 (by omega) (by omega)
    have ha2 := ap 2 (by omega) (by omega)
    have ha3 := ap 3 (by omega) (by omega)
    have ha4 := ap 4 (by omega) (by omega)
    have ha6 := ap 6 (by omega) (by omega)
    have ha7 := ap 7 (by omega) (by omega)
    norm_num [h1,h2,h3,h4,h6,h7] at ha1 ha2 ha3 ha4 ha6 ha7
    have he := exceptionB_algebra _ _ _ _ _ _ _ _ _ ha1 ha2 ha3 ha4 ha6 ha7
    have h := stepInj 2 (by omega) 4 (by omega) (by omega) (by omega) (by norm_num; exact he)
    omega

theorem rank_exclusion (a c : ℕ) (hcap : (a=5 ∧ c=7) ∨ (a=6 ∧ c=6))
    (H : Finset ℕ) (f : ℕ→ℕ) (left mid right : ℕ→ℝ)
    (hH : H⊆range (3*a)) (hCard : H.card=3*a-15)
    (hole : ∀ p < 3*a, p∈H → f p=c)
    (rangeF : ∀ p < 3*a, p∉H → f p < c)
    (mono : ∀ p q : ℕ, p < q → q < 3*a → p∉H → q∉H →
      (p/3=q/3 ∨ p%3=q%3) → f p < f q)
    (ap : ∀ p < 3*a, f p < c → left (p/3)-2*mid (p%3)+right (f p)=0)
    (stepInj : ∀ p < 3*a, ∀ q < 3*a, f p < c → f q < c →
      mid (p%3)-left (p/3)=mid (q%3)-left (q/3) → p=q) : False := by
  have henum := enumerate_complete (3*a) c H f hole rangeF mono (3*a) le_rfl
  have hGood : Good a c ((List.range (3*a)).map f) := by
    have hV : (enumerate (3*a) c H (3*a)).all (fun xs => decide (Good a c xs))=true := by
      rcases hcap with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact coverage537 H (mem_powersetCard.mpr ⟨hH,hCard⟩)
      · exact coverage633 H (mem_powersetCard.mpr ⟨hH,hCard⟩)
    exact of_decide_eq_true (List.all_eq_true.mp hV _ henum)
  exact good_excludes a c hcap f left mid right hGood ap stepInj

#print axioms coverage537
#print axioms coverage633
#print axioms rank_exclusion

/-- Extraction uses only exact AP triples and sorted finite bands; unused outer ranks are
permitted. Distinct steps identify the occupied left-middle cells. -/
theorem band_cap_extract (a c k : ℕ)
    {L M R T : Finset ℝ} (hL : L.card ≤ a) (hM : M.card=3) (hR : R.card ≤ c)
    (hT : T.card=k) (single : ∀ d∈T, ∃ b∈M, b-d∈L ∧ b+d∈R) :
    ∃ (H : Finset ℕ) (f : ℕ→ℕ) (left mid right : ℕ→ℝ),
      H⊆range (3*a) ∧ H.card=3*a-k ∧
      (∀ p < 3*a, p∈H → f p=c) ∧
      (∀ p < 3*a, p∉H → f p<c) ∧
      (∀ p q : ℕ, p<q → q<3*a → p∉H → q∉H →
        (p/3=q/3 ∨ p%3=q%3) → f p<f q) ∧
      (∀ p < 3*a, f p<c → left (p/3)-2*mid (p%3)+right (f p)=0) ∧
      (∀ p < 3*a, ∀ q < 3*a, f p<c → f q<c →
        mid (p%3)-left (p/3)=mid (q%3)-left (q/3) → p=q) := by
  classical
  let u := L.orderEmbOfFin rfl
  let v := M.orderEmbOfFin hM
  let w := R.orderEmbOfFin rfl
  let left (i : ℕ) : ℝ := if hi : i < L.card then u ⟨L.card-1-i,by omega⟩ else 0
  let mid (i : ℕ) : ℝ := if hi : i < 3 then v ⟨i,hi⟩ else 0
  let right (i : ℕ) : ℝ := if hi : i < R.card then w ⟨i,hi⟩ else 0
  have leftAnti (i j : ℕ) (hi : i < L.card) (hj : j < L.card) (hij : i<j) : left j<left i := by
    simp only [left,dif_pos hi,dif_pos hj]
    apply u.strictMono
    change L.card-1-j < L.card-1-i
    omega
  have midMono (i j : ℕ) (hi : i<3) (hj : j<3) (hij : i < j) : mid i < mid j := by
    simp only [mid,dif_pos hi,dif_pos hj]
    exact v.strictMono hij
  have rightMono (i j : ℕ) (hi : i<R.card) (hj : j<R.card) (hij : i < j) : right i < right j := by
    simp only [right,dif_pos hi,dif_pos hj]
    exact w.strictMono hij
  have leftPre (b : ℝ) (hb : b∈L) : ∃ i < L.card, left i=b := by
    rw [←image_orderEmbOfFin_univ L rfl] at hb
    obtain ⟨i,_,he⟩ := mem_image.mp hb
    refine ⟨L.card-1-i.val,by omega,?_⟩
    simp only [left,dif_pos (show L.card-1-i.val < L.card by omega)]
    have heq : (⟨L.card-1-(L.card-1-i.val),by omega⟩:Fin L.card)=i := by
      apply Fin.ext
      change L.card-1-(L.card-1-i.val)=i.val
      omega
    rw [heq]
    exact he
  have midPre (b : ℝ) (hb : b∈M) : ∃ i < 3, mid i=b := by
    rw [←image_orderEmbOfFin_univ M hM] at hb
    obtain ⟨i,_,he⟩ := mem_image.mp hb
    exact ⟨i.val,i.isLt,by simpa [mid,i.isLt] using he⟩
  have rightPre (b : ℝ) (hb : b∈R) : ∃ i<R.card, right i=b := by
    rw [←image_orderEmbOfFin_univ R rfl] at hb
    obtain ⟨i,_,he⟩ := mem_image.mp hb
    exact ⟨i.val,i.isLt,by simpa [right,i.isLt] using he⟩
  let b : ℝ→ℝ := fun d => if hd : d∈T then Classical.choose (single d hd) else 0
  have hb (d : ℝ) (hd : d∈T) : b d∈M ∧ b d-d∈L ∧ b d+d∈R := by
    simp only [b,dif_pos hd]
    exact Classical.choose_spec (single d hd)
  let il : ℝ→ℕ := fun d => if hd : d∈T then Classical.choose (leftPre (b d-d) (hb d hd).2.1) else 0
  let im : ℝ→ℕ := fun d => if hd : d∈T then Classical.choose (midPre (b d) (hb d hd).1) else 0
  let ir : ℝ→ℕ := fun d => if hd : d∈T then Classical.choose (rightPre (b d+d) (hb d hd).2.2) else 0
  have hil (d : ℝ) (hd : d∈T) : il d<L.card ∧ left (il d)=b d-d := by
    simp only [il,dif_pos hd]
    exact Classical.choose_spec (leftPre (b d-d) (hb d hd).2.1)
  have him (d : ℝ) (hd : d∈T) : im d<3 ∧ mid (im d)=b d := by
    simp only [im,dif_pos hd]
    exact Classical.choose_spec (midPre (b d) (hb d hd).1)
  have hir (d : ℝ) (hd : d∈T) : ir d<R.card ∧ right (ir d)=b d+d := by
    simp only [ir,dif_pos hd]
    exact Classical.choose_spec (rightPre (b d+d) (hb d hd).2.2)
  let cell (d : ℝ) : ℕ := 3*il d+im d
  have cellBound (d : ℝ) (hd : d∈T) :
      cell d < 3*a ∧ cell d/3=il d ∧ cell d%3=im d := by
    have h1 := (hil d hd).1
    have h2 := (him d hd).1
    dsimp [cell]
    omega
  have cellInj : Set.InjOn cell T := by
    intro d hd e he h
    have h1 := cellBound d (mem_coe.mp hd)
    have h2 := cellBound e (mem_coe.mp he)
    have hl : il d=il e := by omega
    have hm : im d=im e := by omega
    have hld := (hil d (mem_coe.mp hd)).2
    have hle := (hil e (mem_coe.mp he)).2
    have hmd := (him d (mem_coe.mp hd)).2
    have hme := (him e (mem_coe.mp he)).2
    rw [hl] at hld
    rw [hm] at hmd
    linarith
  let F := T.image cell
  have hFcard : F.card=k := by
    dsimp [F]
    rw [card_image_of_injOn cellInj,hT]
  have hFsub : F⊆range (3*a) := by
    intro p hp
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hp
    exact mem_range.mpr (cellBound d hd).1
  let H := range (3*a) \ F
  have hHcard : H.card=3*a-k := by
    have h := card_sdiff_add_card_eq_card hFsub
    change H.card+F.card=(range (3*a)).card at h
    rw [card_range,hFcard] at h
    omega
  have hHsub : H⊆range (3*a) := sdiff_subset
  have present (p : ℕ) (hp : p<3*a) (hne : p∉H) : p∈F := by
    by_contra! hn
    exact hne (mem_sdiff.mpr ⟨mem_range.mpr hp,hn⟩)
  let dAt : ℕ→ℝ := fun p => if hp : p∈F then Classical.choose (mem_image.mp hp) else 0
  have dSpec (p : ℕ) (hp : p∈F) : dAt p∈T ∧ cell (dAt p)=p := by
    simp only [dAt,dif_pos hp]
    exact Classical.choose_spec (mem_image.mp hp)
  let f : ℕ→ℕ := fun p => if p∈F then ir (dAt p) else c
  have fSpec (p : ℕ) (hp : p∈F) : f p=ir (dAt p) := by simp [f,hp]
  have coord (p : ℕ) (hp : p∈F) :
      left (p/3)=b (dAt p)-dAt p ∧ mid (p%3)=b (dAt p) ∧ right (f p)=b (dAt p)+dAt p := by
    have hs := dSpec p hp
    have hc := cellBound (dAt p) hs.1
    rw [hs.2] at hc
    rw [hc.2.1,hc.2.2,fSpec p hp]
    exact ⟨(hil _ hs.1).2,(him _ hs.1).2,(hir _ hs.1).2⟩
  have fBound (p : ℕ) (hp : p∈F) : f p<R.card := by
    rw [fSpec p hp]
    exact (hir _ (dSpec p hp).1).1
  have lBound (p : ℕ) (hp : p∈F) : p/3<L.card := by
    have h := cellBound _ (dSpec p hp).1
    rw [(dSpec p hp).2] at h
    rw [h.2.1]
    exact (hil _ (dSpec p hp).1).1
  have occupied (p : ℕ) (hp : p<3*a) (hf : f p<c) : p∈F := by
    by_contra! hn
    have he : f p=c := by simp [f,hn]
    omega
  refine ⟨H,f,left,mid,right,hHsub,hHcard,?_,?_,?_,?_,?_⟩
  · intro p hp hh
    simp [f,(mem_sdiff.mp hh).2]
  · intro p hp hh
    exact (fBound p (present p hp hh)).trans_le hR
  · intro p q hpq hq hp' hq' hsame
    have hp : p<3*a := by omega
    have hP := present p hp hp'
    have hQ := present q hq hq'
    have hcp := coord p hP
    have hcq := coord q hQ
    have hfp := fBound p hP
    have hfq := fBound q hQ
    have hrightlt : right (f p)<right (f q) := by
      rcases hsame with hrow|hcol
      · have hm := midMono (p%3) (q%3) (by omega) (by omega) (by omega)
        rw [hrow,hcq.1] at hcp
        linarith [hcp.1,hcp.2.1,hcp.2.2,hcq.2.1,hcq.2.2]
      · have hl := leftAnti (p/3) (q/3) (lBound p hP) (lBound q hQ) (by omega)
        rw [hcol,hcq.2.1] at hcp
        linarith [hcp.1,hcp.2.1,hcp.2.2,hcq.1,hcq.2.2]
    by_contra! hn
    rcases lt_or_eq_of_le hn with ht|ht
    · exact (lt_asymm hrightlt (rightMono _ _ hfq hfp ht))
    · rw [ht] at hrightlt
      exact lt_irrefl _ hrightlt
  · intro p hp hf
    have hc := coord p (occupied p hp hf)
    linarith [hc.1,hc.2.1,hc.2.2]
  · intro p hp q hq hf hf' he
    have hP := occupied p hp hf
    have hQ := occupied q hq hf'
    have hcp := coord p hP
    have hcq := coord q hQ
    have hde : dAt p=dAt q := by linarith [hcp.1,hcp.2.1,hcq.1,hcq.2.1]
    have h1 := (dSpec p hP).2
    have h2 := (dSpec q hQ).2
    rw [hde] at h1
    exact h1.symm.trans h2

/-- Fifteen-single rank exclusion after extracting an arbitrary real band. -/
theorem band_cap_three_fifteen_single (a c : ℕ) (hcap : (a=5 ∧ c=7) ∨ (a=6 ∧ c=6))
    {L M R T : Finset ℝ} (hL : L.card ≤ a) (hM : M.card=3) (hR : R.card ≤ c)
    (hT : T.card=15) (single : ∀ d∈T, ∃ b∈M, b-d∈L ∧ b+d∈R) : False := by
  obtain ⟨H,f,left,mid,right,hH,hCard,hole,rangeF,mono,ap,stepInj⟩ :=
    band_cap_extract a c 15 hL hM hR hT single
  exact rank_exclusion a c hcap H f left mid right hH hCard hole rangeF mono ap stepInj

/-- Three middle marks require at least thirteen outer marks if fifteen distinct steps
each realize a centered triple. Thus at least sixteen marks in the three bands are needed. -/
theorem band_three_reduce {L M R T : Finset ℝ}
    (hM : M.card=3) (hT : 13 ≤ T.card)
    (hOuter : L.card+R.card ≤ 12)
    (single : ∀ d∈T, ∃ b∈M, b-d∈L ∧ b+d∈R)
    (close : ∀ (a c : ℕ), ((a=5 ∧ c=7) ∨ (a=6 ∧ c=6)) →
      ∀ {L' M' R' : Finset ℝ}, L'.card≤a → M'.card=3 → R'.card≤c →
      (∀ d∈T, ∃ b∈M', b-d∈L' ∧ b+d∈R') → False) : False := by
  classical
  let b : ℝ→ℝ := fun d => if hd : d∈T then Classical.choose (single d hd) else 0
  have hb (d : ℝ) (hd : d∈T) : b d∈M ∧ b d-d∈L ∧ b d+d∈R := by
    simp only [b,dif_pos hd]
    exact Classical.choose_spec (single d hd)
  have hLP : T.card ≤ (L ×ˢ M).card := by
    refine card_le_card_of_injOn (fun d => (b d-d,b d)) ?_ ?_
    · intro d hd
      exact mem_product.mpr ⟨(hb d hd).2.1,(hb d hd).1⟩
    · intro d hd e he hh
      have h1 := congrArg Prod.fst hh
      have h2 := congrArg Prod.snd hh
      dsimp at h1 h2
      linarith
  have hRP : T.card ≤ (R ×ˢ M).card := by
    refine card_le_card_of_injOn (fun d => (b d+d,b d)) ?_ ?_
    · intro d hd
      exact mem_product.mpr ⟨(hb d hd).2.2,(hb d hd).1⟩
    · intro d hd e he hh
      have h1 := congrArg Prod.fst hh
      have h2 := congrArg Prod.snd hh
      dsimp at h1 h2
      linarith
  rw [card_product,hM] at hLP hRP
  have hLg : 5 ≤ L.card := by omega
  have hRg : 5 ≤ R.card := by omega
  by_cases hl : L.card≤5
  · exact close 5 7 (Or.inl ⟨rfl,rfl⟩) (L':=L) (M':=M) (R':=R) hl hM (by omega) single
  · by_cases hm : L.card≤6
    · exact close 6 6 (Or.inr ⟨rfl,rfl⟩) (L':=L) (M':=M) (R':=R) hm hM (by omega) single
    · let neg (S : Finset ℝ) := S.image (fun x => -x)
      have hNeg (S : Finset ℝ) : (neg S).card=S.card := by
        dsimp [neg]
        apply card_image_of_injective
        intro x y h
        linarith
      apply close 5 7 (Or.inl ⟨rfl,rfl⟩)
        (L':=neg R) (M':=neg M) (R':=neg L)
      · rw [hNeg]
        omega
      · rw [hNeg,hM]
      · rw [hNeg]
        omega
      · intro d hd
        obtain ⟨b,hb,hl',hr'⟩ := single d hd
        exact ⟨-b,mem_image.mpr ⟨b,hb,rfl⟩,
          mem_image.mpr ⟨b+d,hr',by ring⟩,mem_image.mpr ⟨b-d,hl',by ring⟩⟩

/-- Fifteen distinct center-single steps cannot fit in three middle and at most twelve
outer marks. -/
theorem band_three_fifteen_single {L M R T : Finset ℝ}
    (hM : M.card=3) (hT : T.card=15) (hOuter : L.card+R.card ≤ 12)
    (single : ∀ d∈T, ∃ b∈M, b-d∈L ∧ b+d∈R) : False := by
  apply band_three_reduce (L:=L) (M:=M) (R:=R) (T:=T) hM (by omega) hOuter single
  intro a c hcap L' M' R' hL' hM' hR' hs
  exact band_cap_three_fifteen_single a c hcap hL' hM' hR' hT hs

/-- Actual partition of the open 3N window by its two interior band cuts. Fifteen
single-middle triples on at most fifteen marks are impossible if the middle has exactly three. -/
theorem actual_three_middle_outer {x N : ℝ} {Pool : Finset ℝ}
    (hPool : Pool.card≤15)
    (hM : (Pool.filter fun y => x+N<y ∧ y≤x+2*N).card=3) :
    (Pool.filter fun y => y≤x+N).card+(Pool.filter fun y => x+2*N<y).card ≤ 12 := by
  classical
  let L := Pool.filter fun y => y≤x+N
  let M := Pool.filter fun y => x+N<y ∧ y≤x+2*N
  let R := Pool.filter fun y => x+2*N<y
  have hN : 0 < N := by
    have hc : M.card=3 := hM
    obtain ⟨b,hb⟩ := card_pos.mp (by omega : 0<M.card)
    obtain ⟨_,h1,h2⟩ := mem_filter.mp hb
    linarith
  have hLM : Disjoint L M := disjoint_left.mpr (by
    intro y hy hz
    have h1 := (mem_filter.mp hy).2
    have h2 := (mem_filter.mp hz).2.1
    exact (not_lt_of_ge h1) h2)
  have hLR : Disjoint (L∪M) R := disjoint_left.mpr (by
    intro y hy hz
    have h3 := (mem_filter.mp hz).2
    rcases mem_union.mp hy with hy|hy
    · have h1 := (mem_filter.mp hy).2
      linarith
    · have h2 := (mem_filter.mp hy).2.2
      linarith)
  have hUnion : (L∪M)∪R=Pool := by
    ext y
    simp only [L,M,R,mem_union,mem_filter]
    constructor
    · rintro ((⟨hy,_⟩|⟨hy,_,_⟩)|⟨hy,_⟩) <;> exact hy
    · intro hy
      by_cases hl : y≤x+N
      · exact Or.inl (Or.inl ⟨hy,hl⟩)
      · by_cases hm : y≤x+2*N
        · exact Or.inl (Or.inr ⟨hy,lt_of_not_ge hl,hm⟩)
        · exact Or.inr ⟨hy,lt_of_not_ge hm⟩
  have hCard : L.card+M.card+R.card=Pool.card := by
    rw [←card_union_of_disjoint hLM,←card_union_of_disjoint hLR,hUnion]
  have hM' : M.card=3 := hM
  change L.card+R.card ≤ 12
  omega

theorem actual_three_middle_fifteen_single {x N : ℝ} {Pool T : Finset ℝ}
    (hPool : Pool.card≤15)
    (hM : (Pool.filter fun y => x+N<y ∧ y≤x+2*N).card=3)
    (hT : T.card=15)
    (hSingle : ∀ d∈T, ∃ b∈Pool, x+N<b ∧ b≤x+2*N ∧
      b-d∈Pool ∧ b-d≤x+N ∧ b+d∈Pool ∧ x+2*N<b+d) : False := by
  apply band_three_fifteen_single (L:=Pool.filter fun y => y≤x+N)
    (M:=Pool.filter fun y => x+N<y ∧ y≤x+2*N) (R:=Pool.filter fun y => x+2*N<y)
    (T:=T) hM hT (actual_three_middle_outer hPool hM)
  intro d hd
  obtain ⟨b,hb,h1,h2,h3,h4,h5,h6⟩ := hSingle d hd
  exact ⟨b,mem_filter.mpr ⟨hb,h1,h2⟩,mem_filter.mpr ⟨h3,h4⟩,mem_filter.mpr ⟨h5,h6⟩⟩

#print axioms band_cap_three_fifteen_single
#print axioms band_three_fifteen_single
#print axioms actual_three_middle_fifteen_single

end Tyler650.ThreeMiddle
