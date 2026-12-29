/- Copyright 2026 Sven Hardy Benson. AI-assisted. SPDX-License-Identifier: Apache-2.0 -/
module
public import Pay
public import Rate
public import Mathlib.Algebra.Order.Floor.Ring
@[expose] public section
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000
namespace Erdos539Sharp.Frame
noncomputable section
open scoped Classical
open Finset Real
local instance (priority := 10000) pointZ (I:Type) : DecidableEq (I→ℤ) := Classical.decEq _

def Builds (d : ℕ) (A : ℝ) : Prop :=
  ∃ C:ℝ, 0<C ∧ 1≤C ∧ 9*C ≤ 45^d ∧ ∀ L:ℝ, 0≤L →
    ∃ (ι:Type) (t:Fintype ι), @Fintype.card ι t = d ∧ ∃ F:Finset (ι→ℤ),
      exp L ≤ F.card ∧ ((shadow F).card:ℝ) ≤ C*exp (A*L) ∧
      ((diffs F).card:ℝ) ≤ C*exp L

lemma level (s:ℝ) (hs:0≤s) : ∃ K:ℕ, exp s ≤ K ∧ (K:ℝ) ≤ 2*exp s ∧
    2*(K:ℝ)+1 ≤ 5*exp s := by
  have h : 1 ≤ exp s := Real.one_le_exp_iff.mpr hs
  exact ⟨⌈exp s⌉₊,Nat.le_ceil _,by linarith [Nat.ceil_lt_add_one (exp_pos s).le],
    by linarith [Nat.ceil_lt_add_one (exp_pos s).le]⟩

lemma base : Builds 1 1 := by
  refine ⟨5,by norm_num,by norm_num,by norm_num,?_⟩
  intro L hL
  obtain ⟨K,hK,_,hk⟩ := level L hL
  let f := fun j : ℕ => fun _ : Unit => (j:ℤ)
  let F := (range K).image f
  have hf : Function.Injective f := by
    intro x y he
    have h : (x:ℤ) = (y:ℤ) := congrFun he ()
    omega
  refine ⟨Unit,inferInstance,by simp,F,?_,?_,?_⟩
  · unfold F
    rw [card_image_of_injective _ hf,card_range]
    exact hK
  · have sub : shadow F ⊆ F := by
      intro w hw
      obtain ⟨⟨x,y⟩,hp,rfl⟩ := mem_image.mp hw
      obtain ⟨hx,hy⟩ := mem_product.mp hp
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      obtain ⟨v,_,rfl⟩ := mem_image.mp hy
      have := mem_range.mp hu
      refine mem_image.mpr ⟨u-v,mem_range.mpr (by omega),?_⟩
      funext i
      change ((u-v:ℕ):ℤ)=max ((u:ℤ)-v) 0
      omega
    have hn : (shadow F).card ≤ K :=
      (card_le_card sub).trans (card_image_le.trans_eq (card_range _))
    rw [one_mul]
    have ht : ((shadow F).card:ℝ) ≤ K := by exact_mod_cast hn
    linarith [Nat.cast_nonneg (α:=ℝ) K]
  · let g := fun j : ℤ => fun _ : Unit => j
    have sub : diffs F ⊆ (Icc (-(K:ℤ)) (K:ℤ)).image g := by
      intro w hw
      obtain ⟨⟨x,y⟩,hp,rfl⟩ := mem_image.mp hw
      obtain ⟨hx,hy⟩ := mem_product.mp hp
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
      simp only [mem_range] at hu hv
      exact mem_image.mpr ⟨(u:ℤ)-v,mem_Icc.mpr (by omega),rfl⟩
    have hn : (diffs F).card ≤ 2*K+1 :=
      (card_le_card sub).trans (card_image_le.trans_eq (by rw [Int.card_Icc];omega))
    exact (show ((diffs F).card:ℝ) ≤ 2*(K:ℝ)+1 by exact_mod_cast hn).trans hk

lemma assemble {p q d:ℕ} (hp:0<p) (hd:p+q=d) (he:rate d=fuse (rate p) (rate q))
    (hP:Builds p (rate p)) (hQ:Builds q (rate q)) : Builds d (rate d) := by
  obtain ⟨a,ha,ha1,hca,hf⟩ := hP
  obtain ⟨b,hb,hb1,hcb,hg⟩ := hQ
  refine ⟨5*a*b+2*a+2*b,by positivity,by nlinarith,?_,?_⟩
  · rw [←hd,pow_add]
    apply le_trans _ (mul_le_mul hca hcb (by positivity) (by positivity))
    nlinarith [mul_le_mul_of_nonneg_left ha1 hb.le,mul_le_mul_of_nonneg_left hb1 ha.le]
  intro L hL
  let R := (1-rate d)*L
  let S := (2*rate d-1)*L
  have hR : 0≤R := mul_nonneg (sub_nonneg.mpr (rate_range d).2) hL
  have hS : 0≤S := mul_nonneg (by linarith [(rate_range d).1]) hL
  have hpop : S+R+R=L := by unfold S R;ring
  have hcross : S+R=rate d*L := by unfold S R;ring
  have hsame : rate p*R+rate q*R=rate d*L := by
    have ht : 0<1+rate p+rate q := by linarith [(rate_range p).1,(rate_range q).1]
    unfold R
    rw [he,fuse]
    field_simp
    ring
  obtain ⟨ι,t,hι,F,hF,hpf,hdf⟩ := hf R hR
  obtain ⟨κ,u,hκ,G,hG,hpg,hdg⟩ := hg R hR
  let _ : Fintype ι := t
  let _ : Fintype κ := u
  have : Nonempty ι := Fintype.card_pos_iff.mp (hι.symm ▸ hp)
  obtain ⟨K,hK,hk,hk'⟩ := level S hS
  obtain ⟨M,hm,hsf,hsg⟩ := chooseM F G
  refine ⟨ι⊕κ,inferInstance,by rw [Fintype.card_sum,hι,hκ,hd],layers K M F G,?_,?_,?_⟩
  · rw [count K hm F G hsf,Nat.cast_mul,Nat.cast_mul,←hpop,exp_add,exp_add]
    exact mul_le_mul (mul_le_mul hK hF (exp_pos _).le (by positivity)) hG
      (exp_pos _).le (by positivity)
  · have hu : ((shadow (layers K M F G)).card:ℝ) ≤
        ((shadow F).card:ℝ)*(shadow G).card+(K:ℝ)*(diffs F).card+(K:ℝ)*(diffs G).card :=
      by exact_mod_cast shadow_count K hm F G hsf hsg
    have h1 := mul_le_mul hpf hpg (by positivity) (by positivity)
    have h2 := mul_le_mul hk hdf (by positivity) (by positivity)
    have h3 := mul_le_mul hk hdg (by positivity) (by positivity)
    refine (hu.trans (add_le_add (add_le_add h1 h2) h3)).trans ?_
    have hx : exp S * exp R = exp (rate d*L) := by rw [←exp_add,hcross]
    have hy : exp (rate p*R)*exp (rate q*R)=exp (rate d*L) := by rw [←exp_add,hsame]
    linarith only [congrArg (fun z => a*b*z) hy,congrArg (fun z => (2*a+2*b)*z) hx,
      show 0≤a*b*exp (rate d*L) by positivity]
  · have hu : ((diffs (layers K M F G)).card:ℝ) ≤
        (2*(K:ℝ)+1)*(diffs F).card*(diffs G).card :=
      by exact_mod_cast diff_count K M F G
    refine (hu.trans (mul_le_mul (mul_le_mul hk' hdf (by positivity) (by positivity))
      hdg (by positivity) (by positivity))).trans ?_
    rw [←hpop,exp_add,exp_add]
    linarith only [show 0≤(2*a+2*b)*(exp S*exp R*exp R) by positivity]

theorem construct (d:ℕ) (hd:0<d) : Builds d (rate d) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases h:1<d
    · obtain ⟨p,q,hp,hq,hpq,he⟩ := rate_split h
      exact assemble hp hpq he (ih p (by omega) hp) (ih q (by omega) hq)
    · have : d=1 := by omega
      subst d
      rw [rate,dite_eq_right (by omega)]
      exact base

#print axioms construct
end
end Erdos539Sharp.Frame
