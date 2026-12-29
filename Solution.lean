/- Copyright 2026 Sven Hardy Benson. AI-assisted. Apache-2.0. -/
module
public import Descent
@[expose] public section
namespace Erdos539
noncomputable section
open Real Finset Erdos539Sharp
open scoped Classical Pointwise
set_option maxHeartbeats 2500000
local instance (priority := 10000) thinEq (I:Type) : DecidableEq (I→ℤ) := Classical.decEq _

lemma boundary_count (d:ℕ) (H:Finset (Fin d→ℤ)) :
    2^d*H.card ≤ (intDiff H).card+
      2^d*(∑ i:Fin d, (H.image (fun v j => if j=i then 0 else v j)).card) := by
  obtain ⟨G,hg,hs,hp,hd⟩ := exists_downset H
  let U := G.filter fun v => ∀ i, v i ≠ 0
  let B := fun i:Fin d => G.filter fun v => v i=0
  have hh : G ⊆ U ∪ univ.biUnion B := by
    intro v hv
    by_cases h : ∀ i,v i≠0
    · exact mem_union_left _ (mem_filter.mpr ⟨hv,h⟩)
    have h := not_forall.mp h
    obtain ⟨i,hii⟩ := h
    have hi := not_not.mp hii
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hv,hi⟩⟩)
  have hc (i:Fin d) : (B i).card ≤ (H.image (fun v j => if j=i then 0 else v j)).card := by
    let I := univ.erase i
    have he (v:Fin d→ℤ) : mask I v = fun j => if j=i then 0 else v j := by
      funext j
      by_cases hj:j=i <;> simp [mask,I,hj]
    have hb : B i ⊆ G.image (mask I) := by
      intro v hv
      obtain ⟨hv,hi⟩ := mem_filter.mp hv
      refine mem_image.mpr ⟨v,hv,?_⟩
      rw [he]
      funext j
      by_cases hj:j=i <;> simp [hj,hi]
    have heq : mask I = fun v j => if j=i then 0 else v j := funext he
    rw [←heq]
    exact (card_le_card hb).trans (hp I)
  have hl : 2^d*U.card ≤ (intDiff H).card := by
    have hsum : 2^d*U.card = ∑ v∈U,2^(supportZ v).card := by
      calc
        _ = ∑ _v∈U,(2:ℕ)^d := by simp [Nat.mul_comm]
        _ = _ := by
          refine sum_congr rfl ?_
          intro v hv
          have he : supportZ v=univ := by
            ext i
            simp [mem_supportZ,(mem_filter.mp hv).2 i]
          rw [he,card_univ,Fintype.card_fin]
    rw [hsum]
    exact (sum_le_sum_of_subset (show U ⊆ G from filter_subset _ _)).trans
      ((support_count G hd).trans hs)
  rw [←hg]
  have ht := (card_le_card hh).trans (card_union_le _ _)
  have hu := (card_biUnion_le (s:=univ) (t:=B)).trans (sum_le_sum (fun i _ => hc i))
  apply (Nat.mul_le_mul_left (2^d) (ht.trans (Nat.add_le_add_left hu _))).trans
  rw [Nat.mul_add]
  exact Nat.add_le_add_right hl _

theorem thinning (d:ℕ) (A:Finset ℕ) (f:ℕ→Fin d→ℤ) (g:ℕ→Fin d→ℤ)
    (Z:Finset (Fin d→ℤ))
    (h:∀ x∈A, ∀ y∈A, f x-f y∈Z ∨ f x-f y=g (x/x.gcd y) ∨ f y-f x=g (y/y.gcd x)) :
    2^d*(A.image f).card ≤ 2*(numerators A).card+Z.card+
      2^d*(∑ i:Fin d, ((A.image f).image (fun v j => if j=i then 0 else v j)).card) ∧
    ∀ (a:ℝ) (P:ℕ), 0≤a → a<√2-1 → 0<P →
      (12000000:ℝ)^8+1≤log A.card →
      2*P+Z.card+2^d*(∑ i:Fin d, ((A.image f).image (fun v j => if j=i then 0 else v j)).card)
        ≤ 2^d*(A.image f).card →
      log (ratios A).card - log A.card + 2*log 9 < 2*a*(log P-log A.card/2) →
      ∃ m:ℕ, A.card^2≤m ∧
        (score A-residual A.card ≥ (√2-1-a)/36 ∨
         residual A.card-residual m ≥ (√2-1-a)/36) := by
  let Q := numerators A
  have hs : intDiff (A.image f) ⊆ (Q.image g ∪ Q.image (fun z => -g z)) ∪ Z := by
    intro z hz
    obtain ⟨⟨u,v⟩,huv,rfl⟩ := mem_image.mp hz
    obtain ⟨hu,hv⟩ := mem_product.mp huv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    change f x-f y ∈ _
    rcases h x hx y hy with ht|ht|ht
    · exact mem_union_right _ ht
    · exact mem_union_left _ (mem_union_left _ (mem_image.mpr
        ⟨x/x.gcd y, mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩,ht.symm⟩))
    · refine mem_union_left _ (mem_union_right _ (mem_image.mpr
        ⟨y/y.gcd x,mem_image.mpr ⟨(y,x),mem_product.mpr ⟨hy,hx⟩,rfl⟩,?_⟩))
      rw [←ht,neg_sub]
  have hd : (intDiff (A.image f)).card ≤ 2*Q.card+Z.card := by
    rw [two_mul]
    exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)) _))
  have he := (boundary_count d (A.image f)).trans (Nat.add_le_add_right hd _)
  refine ⟨he,?_⟩
  intro a P ha hu hp hb hc hr
  have hq : P ≤ Q.card := by have := hc.trans he; omega
  have hf : ¬rich a A := by
    unfold rich
    have hl : log P ≤ log (numerators A).card := log_nat_le hp hq
    linarith only [hr,mul_le_mul_of_nonneg_left hl ha]
  obtain ⟨B,hAB,_,_,hh⟩ := (unrestricted_descent a ha hu).1 A hb
  obtain ⟨hm,hdrop⟩ := hh hf
  refine ⟨B.card,hm,?_⟩
  have hbig := big_mono hb hAB
  have ht : residual B.card≤score B := by
    obtain ⟨T,ht',htq⟩ := threshold_witness B.card
    have hv : 0<cofactorThreshold B.card := htq ▸ num_pos T (big_mono hbig ht'.ge)
    have hh' : cofactorThreshold B.card ≤ (numerators B).card :=
      Erdos539Upper.cofactorThreshold_le (A:=B) rfl
    unfold residual score
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    linarith only [log_nat_le hv hh']
  have hs' := mul_le_mul_of_nonneg_left (score_low A hb)
    (show 0≤√2-1-a by linarith)
  have hpos : 0<√2 := by positivity
  have hle : √2≤2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  have hgap : (√2-1-a)/18 ≤ score A-score B := by
    apply le_of_mul_le_mul_left _ hpos
    linarith only [hdrop,hs',mul_le_mul_of_nonneg_right hle (show 0≤√2-1-a by linarith)]
  by_cases hh' : (√2-1-a)/36 ≤ score A-residual A.card
  · exact Or.inl hh'
  · exact Or.inr (by linarith only [hh',hgap,ht])

#print axioms thinning
end
end Erdos539
