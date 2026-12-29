/-
Copyright 2026 Jaime Nistal. AI-assisted proof by Codex.
SPDX-License-Identifier: Apache-2.0
Simultaneous compression of F and -F: no small-doubling inverse theorem.
-/
module
public import SharpCompression

@[expose] public section
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000
set_option linter.unusedVariables false
namespace Erdos539Sharp
noncomputable section
open scoped Classical BigOperators Pointwise
local instance (priority := 10000) reflectZDecEq (I:Type) : DecidableEq (I→ℤ) := Classical.decEq _
variable {ι:Type}

def reflect (J:Finset ι) (x:ZVec ι) : ZVec ι :=
  fun i↦if i∈J then -x i else x i

lemma reflect_involutive (J:Finset ι) : Function.Involutive (reflect J) := by
  intro x
  funext i
  by_cases h:i∈J <;> simp [reflect,h]

lemma reflect_injective (J:Finset ι) : Function.Injective (reflect J) :=
  (reflect_involutive J).injective

lemma erase_reflect (J:Finset ι) (i:ι) (x:ZVec ι) :
    eraseCoord i (reflect J x)=reflect (J.erase i) (eraseCoord i x) := by
  funext j
  by_cases hj:j=i
  · subst j
    simp [eraseCoord,reflect]
  · by_cases hJ:j∈J <;> simp [eraseCoord,reflect,hj,hJ]

def flipVal (J:Finset ι) (i:ι) (a:ℤ) : ℤ :=
  if i∈J then -a else a

lemma flipVal_injective (J:Finset ι) (i:ι) : Function.Injective (flipVal J i) := by
  intro a b h
  by_cases hi:i∈J <;> simp [flipVal,hi] at h <;> exact h

lemma bases_reflect (F:Finset (ZVec ι)) (J:Finset ι) (i:ι) :
    bases (F.image (reflect J)) i=(bases F i).image (reflect (J.erase i)) := by
  simp only [bases,Finset.image_image]
  apply Finset.image_congr
  intro x _
  exact erase_reflect J i x

lemma zfiber_reflect (F:Finset (ZVec ι)) (J:Finset ι) (i:ι) (u:ZVec ι) :
    zfiber (F.image (reflect J)) i (reflect (J.erase i) u)=
      (zfiber F i u).image (flipVal J i) := by
  ext a
  rw [mem_zfiber]
  constructor
  · rintro ⟨y,hy,he,ha⟩
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    rw [erase_reflect] at he
    have hbase := reflect_injective (J.erase i) he
    refine Finset.mem_image.mpr ⟨x i,mem_zfiber.mpr ⟨x,hx,hbase,rfl⟩,?_⟩
    simpa [reflect,flipVal] using ha
  · intro h
    obtain ⟨b,hb,ha⟩ := Finset.mem_image.mp h
    obtain ⟨x,hx,he,hxi⟩ := mem_zfiber.mp hb
    exact ⟨reflect J x,Finset.mem_image.mpr ⟨x,hx,rfl⟩,
      by rw [erase_reflect,he],by simpa [reflect,flipVal,hxi] using ha⟩

lemma zfiber_reflect_card (F:Finset (ZVec ι)) (J:Finset ι) (i:ι) (u:ZVec ι) :
    (zfiber (F.image (reflect J)) i (reflect (J.erase i) u)).card=
      (zfiber F i u).card := by
  rw [zfiber_reflect,Finset.card_image_of_injective _ (flipVal_injective J i)]

lemma reflect_erase_id (J:Finset ι) (i:ι) :
    (J.erase i).erase i=J.erase i := by
  ext j
  simp

lemma mem_compress_reflect_iff (F:Finset (ZVec ι)) (J:Finset ι) (i:ι) (x:ZVec ι) :
    reflect (J.erase i) x∈compress (F.image (reflect J)) i ↔ x∈compress F i := by
  rw [mem_compress,mem_compress,erase_reflect,reflect_erase_id,bases_reflect,
      zfiber_reflect_card]
  have hval : reflect (J.erase i) x i=x i := by simp [reflect]
  rw [hval]
  have hbase : reflect (J.erase i) (eraseCoord i x)∈
      (bases F i).image (reflect (J.erase i)) ↔ eraseCoord i x∈bases F i := by
    constructor
    · intro h
      obtain ⟨z,hz,he⟩ := Finset.mem_image.mp h
      exact (reflect_injective (J.erase i) he) ▸ hz
    · intro h
      exact Finset.mem_image.mpr ⟨_,h,rfl⟩
  rw [hbase]

lemma compress_reflect (F:Finset (ZVec ι)) (J:Finset ι) (i:ι) :
    compress (F.image (reflect J)) i=(compress F i).image (reflect (J.erase i)) := by
  ext y
  constructor
  · intro hy
    let x := reflect (J.erase i) y
    have hxy : reflect (J.erase i) x=y := reflect_involutive _ _
    refine Finset.mem_image.mpr ⟨x,?_,hxy⟩
    apply (mem_compress_reflect_iff F J i x).mp
    rwa [hxy]
  · intro hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact (mem_compress_reflect_iff F J i x).mpr hx

def intDiff (F:Finset (ZVec ι)) : Finset (ZVec ι) :=
  (F×ˢF).image fun z↦z.1-z.2

def mixedSum [Fintype ι] (F:Finset (ZVec ι)) (J:Finset ι) : Finset (ZVec ι) :=
  F+F.image (reflect (Finset.univ\J))

lemma mixedSum_empty [Fintype ι] (F:Finset (ZVec ι)) :
    mixedSum F ∅=intDiff F := by
  unfold mixedSum intDiff
  simp only [Finset.sdiff_empty]
  ext z
  constructor
  · intro hz
    obtain ⟨x,hx,y,hy,hz⟩ := Finset.mem_add.mp hz
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_image.mpr ⟨(x,w),Finset.mem_product.mpr ⟨hx,hw⟩,?_⟩
    have h : reflect (Finset.univ:Finset ι) w=-w := by funext i;simp [reflect]
    rwa [h,←sub_eq_add_neg] at hz
  · intro hz
    obtain ⟨⟨x,y⟩,hxy,hz⟩ := Finset.mem_image.mp hz
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
    refine Finset.mem_add.mpr ⟨x,hx,reflect Finset.univ y,
      Finset.mem_image.mpr ⟨y,hy,rfl⟩,?_⟩
    have h : reflect (Finset.univ:Finset ι) y=-y := by funext i;simp [reflect]
    rwa [h,←sub_eq_add_neg]

lemma mixedSum_univ [Fintype ι] (F:Finset (ZVec ι)) :
    mixedSum F Finset.univ=F+F := by
  unfold mixedSum
  simp only [Finset.sdiff_self]
  have h : reflect (∅:Finset ι)=id := by
    funext x i
    simp [reflect]
  rw [h,Finset.image_id]

lemma compress_mixed_card [Fintype ι] (F:Finset (ZVec ι)) (J:Finset ι) (i:ι) :
    (mixedSum (compress F i) (insert i J)).card≤(mixedSum F J).card := by
  have hset : (Finset.univ\J).erase i=Finset.univ\insert i J := by
    ext j
    simp
  have h := compress_add_card F (F.image (reflect (Finset.univ\J))) i
  rw [compress_reflect,hset] at h
  exact h

theorem exists_downset [Fintype ι] (F:Finset (ZVec ι)) :
    ∃ G:Finset (ZVec ι),G.card=F.card ∧
      (G+G).card≤(intDiff F).card ∧
      (∀ I:Finset ι,(G.image (mask I)).card≤(F.image (mask I)).card) ∧
      ∀ i,DownAt G i := by
  have h : ∀ J:Finset ι,∃ G:Finset (ZVec ι),G.card=F.card ∧
      (mixedSum G J).card≤(intDiff F).card ∧
      (∀ I:Finset ι,(G.image (mask I)).card≤(F.image (mask I)).card) ∧
      ∀ i∈J,DownAt G i := by
    intro J
    induction J using Finset.induction_on with
    | empty =>
      refine ⟨F,rfl,?_,fun _↦le_rfl,?_⟩
      · rw [mixedSum_empty]
      · simp
    | @insert i J hi ih =>
      obtain ⟨H,hcard,hmix,hproj,hdown⟩ := ih
      let G := compress H i
      refine ⟨G,(compress_card H i).trans hcard,
        (compress_mixed_card H J i).trans hmix,
        fun I↦(compress_mask_card H i I).trans (hproj I),?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact compress_down H _
      · exact compress_down_other (by intro e;subst j;exact hi hj) (hdown j hj)
  obtain ⟨G,hcard,hmix,hproj,hdown⟩ := h Finset.univ
  rw [mixedSum_univ] at hmix
  exact ⟨G,hcard,hmix,hproj,fun i↦hdown i (Finset.mem_univ _)⟩

#print axioms exists_downset

end
end Erdos539Sharp
