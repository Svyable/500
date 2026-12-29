/- Copyright 2026 Sven Hardy Benson. AI-assisted. SPDX-License-Identifier: Apache-2.0 -/
module
public import ImprovedSolution
public import Bridge
@[expose] public section
namespace Erdos539
noncomputable section
open Real Finset Erdos539Sharp
open scoped Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
def numerators (A:Finset ℕ) : Finset ℕ :=
  (A ×ˢ A).image fun p => p.1 / p.1.gcd p.2

def ratios (A:Finset ℕ) : Finset (ℕ × ℕ) :=
  ((A.erase 0) ×ˢ (A.erase 0)).image fun p =>
    (p.1 / p.1.gcd p.2, p.2 / p.2.gcd p.1)

def score (A:Finset ℕ) : ℝ :=
  (log (numerators A).card - log A.card/2) / √(log A.card)

def rich (a:ℝ) (A:Finset ℕ) : Prop :=
  2*a*(log (numerators A).card-log A.card/2) ≤
    log (ratios A).card - log A.card + 2*log 9

local instance (priority := 10000) coreEq (I:Type) : DecidableEq (I→ℤ) := Classical.decEq _

lemma ratio_cost (A:Finset ℕ) :
    (Erdos539Upper.diffSet (expSet (A.erase 0))).card ≤ (ratios A).card := by
  let T := A.erase 0
  have hp : ∀ x∈T,0<x := fun _ hx => Nat.pos_of_ne_zero (mem_erase.mp hx).1
  let f := fun p:ℕ×ℕ => valuation T p.1 - valuation T p.2
  have hs : Erdos539Upper.diffSet (expSet T) ⊆ (ratios A).image f := by
    intro z hz
    obtain ⟨u,hu,v,hv,rfl⟩ := Erdos539Upper.mem_diffSet.mp hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    refine mem_image.mpr ⟨(x/x.gcd y,y/y.gcd x),
      mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩,?_⟩
    change valuation T (x/x.gcd y) - valuation T (y/y.gcd x) = _
    rw [gcd_valuation T (hp x hx) (hp y hy),gcd_valuation T (hp y hy) (hp x hx),zpd_sub_swap]
  exact (card_le_card hs).trans card_image_le

lemma ratio_upper (A:Finset ℕ) : (ratios A).card ≤ (numerators A).card^2 := by
  have hs : ratios A ⊆ numerators A ×ˢ numerators A := by
    intro z hz
    obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp h
    have hu := (mem_erase.mp hx).2
    have hv := (mem_erase.mp hy).2
    exact mem_product.mpr ⟨mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hu,hv⟩,rfl⟩,
      mem_image.mpr ⟨(y,x),mem_product.mpr ⟨hv,hu⟩,rfl⟩⟩
  simpa [pow_two] using card_le_card hs

lemma expand (A:Finset ℕ) (hn:2≤A.card) :
    0<(ratios A).card ∧ ∃ B:Finset ℕ, A.card^2 ≤ B.card ∧
      A.card^2*(numerators A).card^2 ≤ B.card*(ratios A).card ∧
      (numerators B).card ≤ 9*(numerators A).card^2 := by
  let T := A.erase 0
  let F := expSet T
  let q := (numerators A).card
  let r := (ratios A).card
  have ht : A.card≤2*T.card := by
    unfold T
    by_cases h:0∈A
    · rw [card_erase_of_mem h]; omega
    · rw [erase_eq_of_notMem h]; omega
  have he : T.Nonempty := card_pos.mp (by omega)
  have hr : 0<r := card_pos.mpr ((he.product he).image _)
  have hp : ∀ x∈T,0<x := fun _ hx => Nat.pos_of_ne_zero (mem_erase.mp hx).1
  have hf : F.card=T.card := expSet_card T hp
  have hq : (Erdos539Upper.posDiff F).card≤q := by
    have hh := (exp_posdiff_card_le T hp).trans (card_le_card (cofactors_mono (erase_subset 0 A)))
    have heq : Erdos539Upper.posDiff F = intPosDiff F := by
      ext z
      simp only [Erdos539Upper.posDiff,intPosDiff,mem_image]
      rfl
    rw [heq]
    exact hh
  have hd : (Erdos539Upper.diffSet F).card≤r := ratio_cost A
  let K := (4*q^2)/r+1
  have h₁ : (K-1)*r ≤ 4*q^2 := by
    unfold K
    rw [Nat.add_sub_cancel]
    exact Nat.div_mul_le_self _ _
  have h₂ : 4*q^2 ≤ K*r := (Nat.lt_mul_div_succ _ hr).le.trans_eq (Nat.mul_comm _ _)
  obtain ⟨M,hm⟩ := Erdos539Upper.exists_separation F
  obtain ⟨B,hb,hc,_⟩ := Erdos539Upper.exists_set_of_gadget (Erdos539Upper.suspSet K M F)
  rw [Erdos539Upper.suspSet_card,hf] at hb
  have hx : A.card^2*q^2 ≤ B.card*r := by
    rw [hb]
    calc
      _ ≤ (2*T.card)^2*q^2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ht _)
      _ = 4*q^2*T.card^2 := by ring
      _ ≤ K*r*T.card^2 := Nat.mul_le_mul_right _ h₂
      _ = _ := by ring
  refine ⟨hr,B,Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ (ratio_upper A)).trans hx) hr,hx,?_⟩
  have hu := hc.trans (Erdos539Upper.suspSet_posDiff_card_le hm)
  have hw := hu.trans (Nat.add_le_add (Nat.mul_le_mul hq hq) (Nat.mul_le_mul_left _ hd))
  change (Erdos539Upper.cofactors B).card ≤ 9*q^2
  linarith only [hw,h₁]

lemma big_card {n:ℕ} (h:BigS+1 ≤ log n) : 2≤n := by
  by_contra hh
  have : n=0 ∨ n=1 := by omega
  rcases this with rfl|rfl <;> norm_num at h <;> linarith [bigS_ge_one]

lemma big_mono {n m:ℕ} (h:BigS+1≤log n) (he:n≤m) : BigS+1≤log m :=
  h.trans (log_nat_le (by have := big_card h;omega) he)

lemma score_low (A:Finset ℕ) (ha:BigS+1≤log A.card) : 1/9≤score A := by
  have hp : 0<log A.card := by linarith [bigS_ge_one]
  unfold score
  rw [le_div_iff₀ (by positivity)]
  have hh : log A.card/2+√(log A.card)/9 ≤ log (numerators A).card :=
    zero_inclusive_log_nine A ha
  linarith

lemma num_pos (A:Finset ℕ) (h:BigS+1≤log A.card) : 0<(numerators A).card := by
  have hn := big_card h
  have he : A.Nonempty := card_pos.mp (by omega)
  exact card_pos.mpr ((he.product he).image _)

lemma descend (a:ℝ) (ha:0≤a) (A:Finset ℕ) (h:BigS+1≤log A.card) (hf:¬rich a A) :
    ∃ B:Finset ℕ, A.card^2≤B.card ∧ √2*score B≤(1+a)*score A := by
  have hn := big_card h
  obtain ⟨hr,B,hb,hx,hy⟩ := expand A hn
  have hm : A.card≤B.card := by nlinarith
  have ht := big_mono h hm
  have hp : 0<(A.card:ℝ) := by exact_mod_cast (by omega : 0<A.card)
  have hq : 0<((numerators A).card:ℝ) := by exact_mod_cast num_pos A h
  have hs : 0<(B.card:ℝ) := by exact_mod_cast (by omega : 0<B.card)
  have hv : 0<((ratios A).card:ℝ) := by exact_mod_cast hr
  have hu := log_nat_le (num_pos B ht) hy
  have hpq := num_pos A h
  have hw := log_nat_le (by positivity : 0<A.card^2*(numerators A).card^2) hx
  have hl := log_nat_le (by positivity : 0<A.card^2) hb
  push_cast at hu hw hl
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hu
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul hs.ne' hv.ne',Real.log_pow,Real.log_pow] at hw
  rw [Real.log_pow] at hl
  norm_num at hu hw hl
  have hla : 0<log A.card := by linarith [bigS_ge_one]
  have hlb : 0<log B.card := by linarith
  have hsq : √2*√(log A.card)≤√(log B.card) := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
    exact Real.sqrt_le_sqrt hl
  have hsg : 0≤score A := by linarith [score_low A h]
  refine ⟨B,hb,?_⟩
  have he : log (numerators B).card - log B.card/2 ≤
      (1+a)*(log (numerators A).card-log A.card/2) := by
    unfold rich at hf
    linarith only [hf,hw,hu]
  have he' : log (numerators A).card-log A.card/2 = score A * √(log A.card) :=
    (div_mul_cancel₀ _ (by positivity : √(log A.card)≠0)).symm
  rw [he'] at he
  unfold score at hsg ⊢
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
  have hz := mul_le_mul_of_nonneg_left hsq (show 0≤(1+a)*score A from mul_nonneg (by linarith) hsg)
  unfold score at hz he
  linarith only [hz,mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg 2)]

lemma find_rich (a:ℝ) (ha:0≤a) (hu:a<√2-1) (A:Finset ℕ) (h:BigS+1≤log A.card) :
    ∃ B:Finset ℕ, A.card≤B.card ∧ rich a B ∧ score B≤score A := by
  let δ := (√2-1-a)/9
  have hd : 0<δ := by unfold δ;linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (√2*score A/δ)
  rw [div_lt_iff₀ hd] at hk
  induction k generalizing A with
  | zero =>
    have hs : 0≤√2*score A := mul_nonneg (Real.sqrt_nonneg _) (by linarith [score_low A h])
    rw [Nat.cast_zero,zero_mul] at hk
    exact (not_lt.mpr hs hk).elim
  | succ k ih =>
    by_cases hr:rich a A
    · exact ⟨A,le_rfl,hr,le_rfl⟩
    obtain ⟨T,ht,he⟩ := descend a ha A h hr
    have ham : A.card≤T.card := by nlinarith [big_card h]
    have hh : √2*score T+δ ≤ √2*score A := by
      unfold δ
      linarith only [he,mul_le_mul_of_nonneg_left (score_low A h)
        (show 0≤√2-1-a by linarith)]
    rw [Nat.cast_succ] at hk
    obtain ⟨B,hb,hrb,hhb⟩ := ih T (big_mono h ham) (by linarith)
    exact ⟨B,ham.trans hb,hrb,hhb.trans (le_of_mul_le_mul_left (by linarith : √2*score T ≤ √2*score A)
      (by positivity))⟩

lemma threshold_witness (n:ℕ) : ∃ A:Finset ℕ,A.card=n ∧ (numerators A).card=cofactorThreshold n := by
  by_contra h
  have hb : BddAbove {m | IsCofactorLowerBound n m} :=
    ⟨(numerators (range n)).card,fun _ hm => hm _ (card_range n)⟩
  have hh : IsCofactorLowerBound n (cofactorThreshold n+1) := by
    intro A ha
    have ht : cofactorThreshold n ≤ (numerators A).card := Erdos539Upper.cofactorThreshold_le ha
    exact Nat.succ_le_iff.mpr (lt_of_le_of_ne ht (fun he => h ⟨A,ha,he.symm⟩))
  exact Nat.not_succ_le_self _ (le_csSup hb hh)

theorem ratio_core (a:ℝ) (ha:0≤a) (hu:a<√2-1) :
    (∀ A:Finset ℕ, (12000000:ℝ)^8+1 ≤ log A.card →
      ∃ B:Finset ℕ, A.card ≤ B.card ∧ rich a B ∧ score B ≤ score A ∧
        (¬rich a A → A.card^2 ≤ B.card ∧ √2*score B ≤ (1+a)*score A)) ∧
    (∀ (N:ℕ) (c:ℝ), (12000000:ℝ)^8+1 ≤ log N →
      ((∀ n:ℕ, N≤n → c*√(log n) ≤ log (cofactorThreshold n)-log n/2) ↔
       (∀ A:Finset ℕ, N≤A.card → rich a A → c≤score A))) := by
  constructor
  · intro A h
    by_cases hr:rich a A
    · exact ⟨A,le_rfl,hr,le_rfl,fun hh => (hh hr).elim⟩
    obtain ⟨T,ht,he⟩ := descend a ha A h hr
    have ham : A.card≤T.card := by nlinarith [big_card h]
    obtain ⟨B,hb,hrb,hhb⟩ := find_rich a ha hu T (big_mono h ham)
    have hz : √2*score B ≤ (1+a)*score A :=
      (mul_le_mul_of_nonneg_left hhb (Real.sqrt_nonneg _)).trans he
    have hs : 0≤score A := by linarith [score_low A h]
    refine ⟨B,ham.trans hb,hrb,?_,fun _ => ⟨ht.trans hb,hz⟩⟩
    exact le_of_mul_le_mul_left (hz.trans (mul_le_mul_of_nonneg_right (by linarith) hs))
      (by positivity : 0<√2)
  intro N c hN
  constructor
  · intro hl A hn _
    have h := big_mono hN hn
    have hla : 0<log A.card := by linarith [bigS_ge_one]
    obtain ⟨T,ht,hq⟩ := threshold_witness A.card
    have hp := num_pos T (big_mono h ht.ge)
    have hu' : cofactorThreshold A.card ≤ (numerators A).card :=
      Erdos539Upper.cofactorThreshold_le (A:=A) rfl
    unfold score
    rw [le_div_iff₀ (by positivity)]
    exact (hl _ hn).trans (by have hh := log_nat_le (hq ▸ hp) hu'; linarith only [hh])
  · intro hl n hn
    obtain ⟨A,hcard,hq⟩ := threshold_witness n
    subst n
    have h := big_mono hN hn
    have hla : 0<log A.card := by linarith [bigS_ge_one]
    obtain ⟨B,hb,hr,hs⟩ := find_rich a ha hu A h
    have hh := (hl B (hn.trans hb) hr).trans hs
    unfold score at hh
    rw [le_div_iff₀ (by positivity),hq] at hh
    exact hh

def residual (n:ℕ) := (log (cofactorThreshold n) - log n/2)/√(log n)

theorem unrestricted_descent (a:ℝ) (ha:0≤a) (hu:a<√2-1) :
    (∀ A:Finset ℕ, (12000000:ℝ)^8+1 ≤ log A.card →
      ∃ B:Finset ℕ, A.card ≤ B.card ∧ rich a B ∧ score B ≤ score A ∧
        (¬rich a A → A.card^2 ≤ B.card ∧ √2*score B ≤ (1+a)*score A)) ∧
    (∀ (N:ℕ) (c:ℝ), (12000000:ℝ)^8+1 ≤ log N →
      ((∀ n:ℕ, N≤n → c*√(log n) ≤ log (cofactorThreshold n)-log n/2) ↔
       (∀ A:Finset ℕ, N≤A.card → rich a A → c≤score A))) ∧
    (∀ A:Finset ℕ, (12000000:ℝ)^8+1 ≤ log A.card →
       (numerators A).card=cofactorThreshold A.card → ¬rich a A →
       ∃ m:ℕ, A.card^2≤m ∧ √2*(residual A.card-residual m) ≥ (√2-1-a)/9) := by
  obtain ⟨h₁,h₂⟩ := ratio_core a ha hu
  refine ⟨h₁,h₂,?_⟩
  intro A h he hf
  obtain ⟨B,hb,_,_,hh⟩ := h₁ A h
  obtain ⟨hm,ht⟩ := hh hf
  refine ⟨B.card,hm,?_⟩
  have hs : score A = residual A.card := by unfold score residual;rw [he]
  have hbig := big_mono h hb
  have hp : 0<log B.card := by linarith [bigS_ge_one]
  have hl : residual B.card≤score B := by
    obtain ⟨T,ht',hq⟩ := threshold_witness B.card
    have hv : 0<cofactorThreshold B.card := hq ▸ num_pos T (big_mono hbig ht'.ge)
    have hh' : cofactorThreshold B.card ≤ (numerators B).card :=
      Erdos539Upper.cofactorThreshold_le (A:=B) rfl
    unfold residual score
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    linarith only [log_nat_le hv hh']
  rw [←hs]
  linarith only [ht,mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg 2),
    mul_le_mul_of_nonneg_left (score_low A h) (show 0≤√2-1-a by linarith)]

#print axioms unrestricted_descent
end
end Erdos539
