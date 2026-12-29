/- Copyright 2026 Sven Hardy Benson and Jaime Nistal. SPDX-License-Identifier: Apache-2.0
Valuation lemmas adapted from SharpNumber in Svyable/500@97773622a0a88217ba2a89244c603592f5014628.
AI-assisted. -/
module
public import VariableWidth
@[expose] public section
set_option maxHeartbeats 2000000
namespace Erdos539Upper
noncomputable section
open scoped Classical
open Finset Real
abbrev ZVec (ι : Type) := ι → ℤ
variable {ι κ : Type}
def primeCoords (A:Finset ℕ) : Finset ℕ :=
  A.biUnion fun a↦a.factorization.support

def valuation (A:Finset ℕ) (a:ℕ) : ZVec (primeCoords A) :=
  fun p↦(a.factorization p.val:ℤ)

def expSet (A:Finset ℕ) : Finset (ZVec (primeCoords A)) :=
  A.image (valuation A)

lemma valuation_injOn (A:Finset ℕ) (hA:∀a∈A,0<a) :
    Set.InjOn (valuation A) A := by
  intro a ha b hb he
  apply Nat.factorization_inj (hA a ha).ne' (hA b hb).ne'
  ext p
  by_cases hp:p∈primeCoords A
  · have h := congrFun he ⟨p,hp⟩
    change (a.factorization p:ℤ)=(b.factorization p:ℤ) at h
    exact_mod_cast h
  · have h₁ : a.factorization p=0 := Finsupp.notMem_support_iff.mp (by
      intro h
      exact hp (Finset.mem_biUnion.mpr ⟨a,ha,h⟩))
    have h₂ : b.factorization p=0 := Finsupp.notMem_support_iff.mp (by
      intro h
      exact hp (Finset.mem_biUnion.mpr ⟨b,hb,h⟩))
    rw [h₁,h₂]

lemma expSet_card (A:Finset ℕ) (hA:∀a∈A,0<a) :
    (expSet A).card=A.card :=
  Finset.card_image_of_injOn (valuation_injOn A hA)

def zpd (x y:ZVec ι) : ZVec ι := fun i↦max (x i-y i) 0

lemma gcd_valuation (A:Finset ℕ) {a b:ℕ} (ha:0<a) (hb:0<b) :
    valuation A (a/a.gcd b)=zpd (valuation A a) (valuation A b) := by
  have he : (a/a.gcd b).factorization = a.factorization-b.factorization := by
    rw [Nat.factorization_div (Nat.gcd_dvd_left a b),Nat.factorization_gcd ha.ne' hb.ne']
    ext p
    simp only [Finsupp.tsub_apply,Finsupp.inf_apply]
    omega
  funext p
  unfold valuation zpd
  rw [he,Finsupp.tsub_apply]
  by_cases h:b.factorization p.val ≤ a.factorization p.val
  · rw [Nat.cast_sub h,max_eq_left]
    apply sub_nonneg.mpr
    change (b.factorization p.val:ℤ)≤(a.factorization p.val:ℤ)
    exact_mod_cast h
  · have hh : a.factorization p.val ≤ b.factorization p.val := le_of_not_ge h
    rw [Nat.sub_eq_zero_of_le hh,Nat.cast_zero,max_eq_right]
    apply sub_nonpos.mpr
    change (a.factorization p.val:ℤ)≤(b.factorization p.val:ℤ)
    exact_mod_cast hh

lemma exp_posdiff_card_le (A:Finset ℕ) (hA:∀a∈A,0<a) :
    (posDiff (expSet A)).card≤(cofactors A).card := by
  have hsub : posDiff (expSet A)⊆(cofactors A).image (valuation A) := by
    intro z hz
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨a/a.gcd b,
      Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩,
      gcd_valuation A (hA a ha) (hA b hb)⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

lemma tensor [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (F:Finset (ι→ℤ)) (G:Finset (κ→ℤ)) :
    ∃ H:Finset (ι⊕κ→ℤ), H.card=F.card*G.card ∧
      (posDiff H).card ≤ (posDiff F).card*(posDiff G).card := by
  let f : (ι→ℤ) × (κ→ℤ) → (ι⊕κ→ℤ) := fun p => Sum.elim p.1 p.2
  have hi : Function.Injective f := by
    intro p q he
    exact Prod.ext (funext fun i => congrFun he (.inl i)) (funext fun i => congrFun he (.inr i))
  refine ⟨(F ×ˢ G).image f,by rw [card_image_of_injective _ hi,card_product],?_⟩
  have hs : posDiff ((F ×ˢ G).image f) ⊆ (posDiff F ×ˢ posDiff G).image f := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_posDiff.mp hz
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hx
    obtain ⟨⟨c,d⟩,hcd,rfl⟩ := mem_image.mp hy
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨hc,hd⟩ := mem_product.mp hcd
    refine mem_image.mpr ⟨(zpd a c,zpd b d),mem_product.mpr
      ⟨mem_posDiff.mpr ⟨a,ha,c,hc,rfl⟩,mem_posDiff.mpr ⟨b,hb,d,hd,rfl⟩⟩,?_⟩
    funext i
    cases i <;> rfl
  exact (card_le_card hs).trans (card_image_le.trans_eq (card_product _ _))

lemma opt (n:ℕ) : ∃ A:Finset ℕ, A.card=n ∧ (cofactors A).card=cofactorThreshold n := by
  by_contra h
  have hb : BddAbove {m | IsCofactorLowerBound n m} :=
    ⟨(cofactors (range n)).card,fun _ hm => hm _ (card_range n)⟩
  have hh : IsCofactorLowerBound n (cofactorThreshold n+1) := by
    intro A ha
    have hh := cofactorThreshold_le ha
    exact Nat.succ_le_iff.mpr (lt_of_le_of_ne hh (fun he => h ⟨A,ha,he.symm⟩))
  exact Nat.not_succ_le_self _ (le_csSup hb hh)

lemma hpos {n:ℕ} (hn:0<n) : 0<cofactorThreshold n := by
  obtain ⟨A,ha,hq⟩ := opt n
  rw [←hq]
  have he : A.Nonempty := card_pos.mp (ha.symm ▸ hn)
  exact (he.product he).image _ |>.card_pos

lemma packet (n:ℕ) : ∃ A:Finset ℕ, (∀ a∈A,0<a) ∧ n≤2*A.card ∧
    (cofactors A).card ≤ cofactorThreshold n := by
  obtain ⟨A,ha,hq⟩ := opt n
  by_cases h : n=1
  · refine ⟨{1},by simp,by simp [h],?_⟩
    have := hpos (show 0<n by omega)
    have h1 : 1 ≤ cofactorThreshold n := this
    simpa [cofactors] using h1
  refine ⟨A.erase 0,fun a ha' => Nat.pos_of_ne_zero (mem_erase.mp ha').1,?_,
    (card_le_card (cofactors_mono (erase_subset _ _))).trans_eq hq⟩
  by_cases hz : 0∈A
  · rw [card_erase_of_mem hz];omega
  · rw [erase_eq_of_notMem hz];omega

lemma product_transfer {m n k:ℕ} (hm : 4*m ≤ n*k) :
    cofactorThreshold m ≤ cofactorThreshold n * cofactorThreshold k := by
  obtain ⟨A,ha,hn,hqa⟩ := packet n
  obtain ⟨B,hb,hk,hqb⟩ := packet k
  obtain ⟨H,hh,hp⟩ := tensor (expSet A) (expSet B)
  obtain ⟨T,ht,hq,_⟩ := exists_set_of_gadget H
  rw [hh,expSet_card A ha,expSet_card B hb] at ht
  have hmt : m≤T.card := by rw [ht]; nlinarith only [hm,Nat.mul_le_mul hn hk]
  obtain ⟨U,hu,he⟩ := exists_subset_card_eq hmt
  exact (cofactorThreshold_le he).trans ((card_le_card (cofactors_mono hu)).trans
    (hq.trans (hp.trans (Nat.mul_le_mul ((exp_posdiff_card_le A ha).trans hqa)
      ((exp_posdiff_card_le B hb).trans hqb)))))
end
end Erdos539Upper

namespace Erdos539Upper
open Real
set_option maxHeartbeats 2000000
lemma transfer {m n : ℕ} (hn:0<n) (hm:n≤m) :
    log (cofactorThreshold m) - log m/2 ≤ log (cofactorThreshold n) - log n/2 +
      12500000000002 + (76478/100000:ℝ)*√(log m-log n+25000000000004) := by
  have hnr : 0<(n:ℝ) := by exact_mod_cast hn
  have hmr : 0<(m:ℝ) := by exact_mod_cast hn.trans_le hm
  have hmn := Real.log_le_log hnr (show (n:ℝ)≤m by exact_mod_cast hm)
  let x := log m-log n+25000000000003
  let k := ⌈exp x⌉₊
  have hxl : 25000000000000≤x := by unfold x;linarith
  have hk : exp x ≤ k := Nat.le_ceil _
  have hk0 : (0:ℝ)<k := lt_of_lt_of_le (exp_pos _) hk
  have hk1 : (1:ℝ)≤exp x := Real.one_le_exp_iff.mpr (by linarith)
  have hkup : log k ≤ log m-log n+25000000000004 := by
    have hb : (k:ℝ)≤exp (x+1) := by
      rw [exp_add]
      nlinarith [show (k:ℝ)<exp x+1 from Nat.ceil_lt_add_one (exp_pos x).le,Real.add_one_le_exp 1]
    have ht := Real.log_le_log hk0 hb
    rw [Real.log_exp] at ht
    unfold x at ht
    linarith
  have hkn : 4*m≤n*k := by
    have he : (n:ℝ)*exp x=(m:ℝ)*exp 25000000000003 := by
      unfold x
      rw [exp_add,exp_sub,exp_log hnr,exp_log hmr]
      field_simp
    have hl : (4:ℝ)*m≤(n:ℝ)*k := by
      have ht : (4:ℝ)≤exp 25000000000003 := by linarith [Real.add_one_le_exp 25000000000003]
      linarith only [he,mul_le_mul_of_nonneg_left hk hnr.le,mul_le_mul_of_nonneg_left ht hmr.le]
    exact_mod_cast hl
  have hu := erdos539_sqrtlog_upper_76478_cutoff k (Nat.ceil_le.mpr ((exp_le_exp.mpr hxl).trans hk))
  have hv : (cofactorThreshold m:ℝ) ≤ (cofactorThreshold n:ℝ)*cofactorThreshold k := by
    exact_mod_cast product_transfer hkn
  have hp : (0:ℝ)<cofactorThreshold n := by exact_mod_cast hpos hn
  have hq : (0:ℝ)<cofactorThreshold m := by exact_mod_cast hpos (hn.trans_le hm)
  have hh := Real.log_le_log hq (hv.trans (mul_le_mul_of_nonneg_left hu hp.le))
  rw [Real.log_mul hp.ne' (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_sqrt hk0.le,Real.log_exp] at hh
  linarith only [hh,hkup,Real.sqrt_le_sqrt hkup]

#print axioms transfer
end Erdos539Upper
