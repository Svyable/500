/-
Copyright 2026 Jaime Nistal. AI-assisted proof by Codex.
SPDX-License-Identifier: Apache-2.0
The local geometric-mean multiplication lemma for sparse bipartite sets.
-/
module
public import SharpCore
public import Mathlib.Data.Int.Interval

@[expose] public section
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000
set_option linter.unusedVariables false
namespace Erdos539Sharp
noncomputable section
open scoped Classical BigOperators


variable {ι κ : Type}

def LRPair (ι κ : Type) := (ι→ℝ) × (κ→ℝ)

def row (E : Finset (LRPair ι κ)) (u : ι→ℝ) : Finset (κ→ℝ) :=
  (E.filter fun z↦z.1=u).image Prod.snd

def rows (E : Finset (LRPair ι κ)) : Finset (ι→ℝ) := E.image Prod.fst
def cols (E : Finset (LRPair ι κ)) : Finset (κ→ℝ) := E.image Prod.snd

lemma mem_row {E : Finset (LRPair ι κ)} {u v} : v∈row E u ↔ (u,v)∈E := by
  constructor
  · intro h
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hzE,hz'⟩ := Finset.mem_filter.mp hz
    have hh : (u,z.2)=z := Prod.ext hz'.symm rfl
    exact hh ▸ hzE
  · intro h
    exact Finset.mem_image.mpr ⟨(u,v),Finset.mem_filter.mpr ⟨h,rfl⟩,rfl⟩

lemma row_card_eq (E : Finset (LRPair ι κ)) (u : ι→ℝ) :
    (row E u).card=(E.filter fun z↦z.1=u).card := by
  unfold row
  apply Finset.card_image_of_injOn
  intro a ha b hb hs
  exact Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) hs

lemma row_card_le (E : Finset (LRPair ι κ)) (u : ι→ℝ) :
    (row E u).card≤E.card := by
  rw [row_card_eq]
  exact Finset.card_le_card (Finset.filter_subset _ _)

lemma row_nonempty {E : Finset (LRPair ι κ)} {u : ι→ℝ} (hu:u∈rows E) :
    (row E u).Nonempty := by
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hu
  exact ⟨z.2,mem_row.mpr (by cases z; exact hz)⟩

lemma card_eq_sum_rows (E T : Finset (LRPair ι κ)) (h : T⊆E) :
    T.card = ∑ u∈rows E,(row T u).card := by
  simp_rw [row_card_eq]
  exact Finset.card_eq_sum_card_fiberwise (fun z hz↦Finset.mem_image.mpr ⟨z,h hz,rfl⟩)

lemma rows_nonempty {E : Finset (LRPair ι κ)} (h:E.Nonempty) : (rows E).Nonempty :=
  h.image _
lemma cols_nonempty {E : Finset (LRPair ι κ)} (h:E.Nonempty) : (cols E).Nonempty :=
  h.image _

def joinPair (z : LRPair ι κ) : (ι⊕κ)→ℝ := Sum.elim z.1 z.2

lemma joinPair_injective : Function.Injective (joinPair (ι:=ι) (κ:=κ)) := by
  intro a b h
  apply Prod.ext
  · funext i
    exact congrFun h (Sum.inl i)
  · funext j
    exact congrFun h (Sum.inr j)

def joined (E : Finset (LRPair ι κ)) : Finset ((ι⊕κ)→ℝ) := E.image joinPair

lemma joined_card (E : Finset (LRPair ι κ)) : (joined E).card=E.card :=
  Finset.card_image_of_injective _ joinPair_injective

def dirDiff (forward : Bool) (x y : ι→ℝ) : ι→ℝ :=
  if forward then pdiff x y else pdiff y x

def dirLabels (forward : Bool) (F : Finset (ι→ℝ)) (x : ι→ℝ) : Finset (ι→ℝ) :=
  F.image (dirDiff forward x)

lemma dirLabels_true (F : Finset (ι→ℝ)) (x) :
    dirLabels true F x=plusLabels F x := by
  rfl
lemma dirLabels_false (F : Finset (ι→ℝ)) (x) :
    dirLabels false F x=minusLabels F x := by
  rfl

lemma dirLabels_nonempty (b : Bool) {F : Finset (ι→ℝ)} (hF:F.Nonempty) (x) :
    (dirLabels b F x).Nonempty := hF.image _

lemma dirDiff_join (b : Bool) (x u : ι→ℝ) (y v : κ→ℝ) :
    dirDiff b (joinPair (x,y)) (joinPair (u,v)) =
      joinPair (dirDiff b x u,dirDiff b y v) := by
  cases b <;> funext i <;> cases i <;> rfl

-- The two independent sets of local labels combine at one actual pivot.
lemma joined_dir_lower (b : Bool) (E : Finset (LRPair ι κ))
    (U : Finset (ι→ℝ)) (hU : U.Nonempty) (u₀ : ι→ℝ) (v₀ : κ→ℝ)
    (G : ℝ)
    (hrow : ∀ u∈U,(row E u).Nonempty ∧ lnCard (dirLabels b (row E u) v₀)≥G) :
    lnCard (dirLabels b (joined E) (joinPair (u₀,v₀))) ≥
      lnCard (dirLabels b U u₀)+G := by
  let P := dirLabels b U u₀
  have hP : P.Nonempty := dirLabels_nonempty b hU u₀
  have hw : ∀ w∈P,∃ u∈U,dirDiff b u₀ u=w := fun w hw↦Finset.mem_image.mp hw
  let wit : (ι→ℝ) → (ι→ℝ) := fun w↦if h:w∈P then (hw w h).choose else u₀
  have hW : ∀ w∈P,wit w∈U ∧ dirDiff b u₀ (wit w)=w := by
    intro w hw'
    simp only [wit,dite_eq_left hw']
    exact (hw w hw').choose_spec
  let T : (ι→ℝ) → Finset (κ→ℝ) := fun w↦dirLabels b (row E (wit w)) v₀
  let S := P.sigma T
  let f : (Σ _ : ι→ℝ, κ→ℝ) → ((ι⊕κ)→ℝ) :=
    fun z↦joinPair (z.1,z.2)
  have hf : Function.Injective f := by
    intro a a' h
    have hh := joinPair_injective h
    have h₁ := congrArg Prod.fst hh
    have h₂ := congrArg Prod.snd hh
    cases a
    cases a'
    simp only at h₁ h₂
    subst_vars
    rfl
  have hmap : ∀ z∈S,f z∈dirLabels b (joined E) (joinPair (u₀,v₀)) := by
    intro z hz
    obtain ⟨hw',hv'⟩ := Finset.mem_sigma.mp hz
    obtain ⟨v,hv,hvl⟩ := Finset.mem_image.mp hv'
    have hzE : (wit z.1,v)∈E := mem_row.mp hv
    apply Finset.mem_image.mpr
    refine ⟨joinPair (wit z.1,v),Finset.mem_image.mpr ⟨_,hzE,rfl⟩,?_⟩
    rw [dirDiff_join,(hW z.1 hw').2,hvl]
  have hcard : S.card≤(dirLabels b (joined E) (joinPair (u₀,v₀))).card :=
    Finset.card_le_card_of_injOn f hmap hf.injOn
  have hsum : (P.card:ℝ)*Real.exp G ≤ S.card := by
    calc
      _ = ∑ _w∈P,Real.exp G := by simp
      _ ≤ ∑ w∈P,((T w).card:ℝ) := by
        apply Finset.sum_le_sum
        intro w hw'
        have h := Real.exp_le_exp.mpr (hrow _ (hW w hw').1).2
        have hT : (T w).Nonempty :=
          dirLabels_nonempty b (hrow _ (hW w hw').1).1 v₀
        change Real.exp G ≤ Real.exp (Real.log ((T w).card:ℝ)) at h
        rwa [Real.exp_log (card_pos_real hT)] at h
      _ = (S.card:ℝ) := by
        rw [Finset.card_sigma]
        push_cast
        rfl
  have hreal : (P.card:ℝ)*Real.exp G≤
      ((dirLabels b (joined E) (joinPair (u₀,v₀))).card:ℝ) :=
    hsum.trans (by exact_mod_cast hcard)
  have hlog := Real.log_le_log (mul_pos (card_pos_real hP) (Real.exp_pos G)) hreal
  rw [Real.log_mul (by exact_mod_cast hP.card_pos.ne') (Real.exp_ne_zero _),Real.log_exp] at hlog
  exact hlog

def GrowthHyp (ι : Type) (A c : ℝ) (N : ℕ) : Prop :=
  ∀ F : Finset (ι→ℝ),F.Nonempty → F.card≤N →
    ∃ x∈F,A*lnCard F-c≤localLog F x

def ratioBand (E : Finset (LRPair ι κ)) (z : LRPair ι κ) : ℤ :=
  (Nat.log 2 (plusLabels (row E z.1) z.2).card : ℤ) -
  (Nat.log 2 (minusLabels (row E z.1) z.2).card : ℤ)

lemma ratioBand_bounds (E : Finset (LRPair ι κ)) {N : ℕ} (hm:E.card≤N)
    (z : LRPair ι κ) :
    ratioBand E z ∈ Finset.Icc (-(L N:ℤ)) (L N:ℤ) := by
  have hp := Nat.log_mono_right (b:=2) ((plus_card_le (F:=row E z.1) z.2).trans
    ((row_card_le E z.1).trans hm))
  have hn := Nat.log_mono_right (b:=2) ((minus_card_le (F:=row E z.1) z.2).trans
    ((row_card_le E z.1).trans hm))
  simp only [Finset.mem_Icc,ratioBand,L,Nat.cast_add,Nat.cast_one]
  constructor <;> omega

lemma ratioBand_logs {E : Finset (LRPair ι κ)} {z : LRPair ι κ}
    (hz:z∈E) :
    (↑(ratioBand E z-1) : ℝ) * Real.log 2 ≤ lp (row E z.1) z.2-lm (row E z.1) z.2 ∧
    lp (row E z.1) z.2-lm (row E z.1) z.2 ≤ (↑(ratioBand E z+1) : ℝ)*Real.log 2 := by
  have hR : (row E z.1).Nonempty := ⟨z.2,mem_row.mpr (by cases z;exact hz)⟩
  obtain ⟨hp₁,hp₂⟩ := L_log_bounds (plus_nonempty hR z.2).card_pos
  obtain ⟨hm₁,hm₂⟩ := L_log_bounds (minus_nonempty hR z.2).card_pos
  unfold ratioBand lp lm lnCard L at *
  push_cast at *
  constructor <;> linarith

-- Product lemma in log form. The ratio band is a difference of integer log floors,
-- hence width 4 rather than 2; the harmless loss is log 2 / 2.
theorem local_product_growth (E : Finset (LRPair ι κ)) (hE:E.Nonempty)
    {N : ℕ} (hEN:E.card≤N) {A B c₁ c₂ : ℝ}
    (hA:0≤A) (hB:0≤B)
    (hG₁:GrowthHyp ι A c₁ N) (hG₂:GrowthHyp κ B c₂ N) :
    ∃ z∈joined E, A*(lnCard E-lnCard (cols E)-Real.log (12*(L N:ℝ)))+
      B*(lnCard E-lnCard (rows E)-Real.log 4)-c₁-c₂-Real.log 2/2
      ≤ localLog (joined E) z := by
  let m : ℝ := E.card
  let x : ℝ := (rows E).card
  let y : ℝ := (cols E).card
  have hm : 0<m := card_pos_real hE
  have hx : 0<x := card_pos_real (rows_nonempty hE)
  have hy : 0<y := card_pos_real (cols_nonempty hE)
  let G : ℝ := B*(Real.log m-Real.log x-Real.log 4)-c₂
  let heavy : (ι→ℝ) → Prop := fun u↦m≤2*x*(row E u).card
  let T := E.filter fun z↦heavy z.1 ∧ G≤localLog (row E z.1) z.2
  have hTE : T⊆E := Finset.filter_subset _ _
  have hrowT : ∀ u∈rows E, ((row E u).card:ℝ) ≤
      2*(row T u).card + m/(2*x) := by
    intro u hu
    by_cases hheavy:heavy u
    · let S := (row E u).filter fun v↦localLog (row E u) v<G
      have hSsmall : 2*S.card<(row E u).card := by
        by_contra hlarge
        have hsize : (row E u).card≤2*S.card := by omega
        have hS : S.Nonempty := Finset.card_pos.mp (by
          have := (row_nonempty hu).card_pos
          by_contra hz; omega)
        have hSN : S.card≤N := (Finset.card_le_card (Finset.filter_subset _ _)).trans
          ((row_card_le E u).trans hEN)
        obtain ⟨v,hv,hvG⟩ := hG₂ S hS hSN
        have hsizeR : m≤4*x*S.card := by
          have hh : ((row E u).card:ℝ) ≤ 2*S.card := by exact_mod_cast hsize
          have hh' := mul_le_mul_of_nonneg_left hh (show 0≤2*x by positivity)
          unfold heavy at hheavy
          nlinarith
        have hlog := Real.log_le_log hm hsizeR
        rw [show (4*x*(S.card:ℝ)) = 4*x*(S.card:ℝ) by rfl,
            Real.log_mul (by positivity) (by exact_mod_cast hS.card_pos.ne'),
            Real.log_mul (by norm_num) hx.ne'] at hlog
        have hGle : G≤B*lnCard S-c₂ := by
          unfold G lnCard
          nlinarith [mul_nonneg hB (show 0≤Real.log (4:ℝ)+Real.log x+
            Real.log (S.card:ℝ)-Real.log m by linarith)]
        have hmon := localLog_mono hS (Finset.filter_subset _ _) v
        have hbad := (Finset.mem_filter.mp hv).2
        linarith
      have hroweq : row T u = (row E u)\S := by
        ext v
        constructor
        · intro hv
          have ht := Finset.mem_filter.mp (mem_row.mp hv)
          refine Finset.mem_sdiff.mpr ⟨mem_row.mpr ht.1,?_⟩
          intro hs
          exact (not_lt_of_ge ht.2.2) (Finset.mem_filter.mp hs).2
        · intro hv
          obtain ⟨hvR,hvS⟩ := Finset.mem_sdiff.mp hv
          apply mem_row.mpr
          apply Finset.mem_filter.mpr
          refine ⟨mem_row.mp hvR,hheavy,?_⟩
          apply le_of_not_gt
          intro hvbad
          exact hvS (Finset.mem_filter.mpr ⟨hvR,hvbad⟩)
      have hSsub : S⊆row E u := Finset.filter_subset _ _
      have hcard := Finset.card_sdiff_of_subset hSsub
      rw [hroweq]
      have hh : (row E u).card≤2*((row E u)\S).card := by omega
      have hh' : ((row E u).card:ℝ)≤2*((row E u)\S).card := by exact_mod_cast hh
      exact hh'.trans (le_add_of_nonneg_right (by positivity))
    · have hsmall : ((row E u).card:ℝ)≤m/(2*x) := by
        apply (le_div_iff₀ (by positivity)).mpr
        unfold heavy at hheavy
        nlinarith
      exact hsmall.trans (le_add_of_nonneg_left (by positivity))
  have hquarter : E.card≤4*T.card := by
    have hs := Finset.sum_le_sum hrowT
    have hmrows : (∑ u∈rows E,((row E u).card:ℝ))=m := by
      change _ = (E.card:ℝ)
      exact_mod_cast (card_eq_sum_rows E E (by intro u hu;exact hu)).symm
    have hTrows : (∑ u∈rows E,((row T u).card:ℝ))=T.card := by
      exact_mod_cast (card_eq_sum_rows E T hTE).symm
    rw [Finset.sum_add_distrib,←Finset.mul_sum,hmrows,hTrows,Finset.sum_const] at hs
    simp only [nsmul_eq_mul] at hs
    change m≤2*(T.card:ℝ)+x*(m/(2*x)) at hs
    have heq : x*(m/(2*x))=m/2 := by field_simp [hx.ne']
    rw [heq] at hs
    exact_mod_cast (show (E.card:ℝ)≤4*T.card by change m≤_;linarith)
  have hT : T.Nonempty := Finset.card_pos.mp (by
    have := hE.card_pos
    by_contra h; omega)
  let bands := Finset.Icc (-(L N:ℤ)) (L N:ℤ)
  obtain ⟨j,_,hV,hVsize⟩ := large_fiber T bands hT (ratioBand E)
    (fun z _↦ratioBand_bounds E hEN z)
  let V := @Finset.filter _ (fun z↦ratioBand E z=j) (fun _↦Classical.propDecidable _) T
  have memV (z : LRPair ι κ) : z∈V ↔ z∈T ∧ ratioBand E z=j := by
    unfold V
    exact @Finset.mem_filter _ (fun w↦ratioBand E w=j) (fun _↦Classical.propDecidable _) T z
  have hVsub : V ⊆ T := fun z hz↦((memV z).mp hz).1
  have hbands : bands.card≤3*L N := by
    unfold bands
    rw [Int.card_Icc]
    have hL := L_pos N
    omega
  have hmV : E.card≤12*L N*V.card := by
    calc
      E.card≤4*T.card := hquarter
      _≤4*(bands.card*V.card) := Nat.mul_le_mul_left _ hVsize
      _≤4*((3*L N)*V.card) := Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right _ hbands)
      _=_ := by ring
  obtain ⟨v₀,hv₀,hC,hCsize⟩ := large_fiber V (cols E) hV Prod.snd (by
    intro z hz
    exact Finset.mem_image.mpr ⟨z,hTE (hVsub hz),rfl⟩)
  let C := V.filter fun z↦z.2=v₀
  let U := C.image Prod.fst
  have hU : U.Nonempty := hC.image _
  have hCU : C.card=U.card := by
    symm
    apply Finset.card_image_of_injOn
    intro a ha b hb hh
    exact Prod.ext hh ((Finset.mem_filter.mp ha).2.trans
      (Finset.mem_filter.mp hb).2.symm)
  have hEU : E.card≤12*L N*(cols E).card*U.card := by
    calc
      E.card≤12*L N*V.card := hmV
      _≤12*L N*((cols E).card*C.card) := Nat.mul_le_mul_left _ hCsize
      _=_ := by rw [hCU];ring
  have hUN : U.card≤N := Finset.card_image_le.trans
      ((Finset.card_le_card (Finset.filter_subset _ _)).trans
      ((Finset.card_le_card hVsub).trans
      ((Finset.card_le_card hTE).trans hEN)))
  obtain ⟨u₀,hu₀,huG⟩ := hG₁ U hU hUN
  have hUV : ∀ u∈U,(u,v₀)∈V := by
    intro u hu
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hu
    have hp' := (Finset.mem_filter.mp hp).2
    have hh : (p.1,v₀)=p := Prod.ext rfl hp'.symm
    rw [hh]
    exact (Finset.mem_filter.mp hp).1
  have hmarks : ∀ u∈U,(row E u).Nonempty ∧
      lp (row E u) v₀ ≥ G+((j:ℝ)-1)*Real.log 2/2 ∧
      lm (row E u) v₀ ≥ G-((j:ℝ)+1)*Real.log 2/2 := by
    intro u hu
    have hmark := hUV u hu
    obtain ⟨ht,hj⟩ := (memV _).mp hmark
    obtain ⟨he,_,hg⟩ := Finset.mem_filter.mp ht
    have hrow : (row E u).Nonempty := ⟨v₀,mem_row.mpr he⟩
    obtain ⟨hlo,hhi⟩ := ratioBand_logs he
    rw [hj] at hlo hhi
    push_cast at hlo hhi
    change G≤localLog (row E u) v₀ at hg
    unfold localLog at hg
    exact ⟨hrow,by linarith,by linarith⟩
  have hp := joined_dir_lower true E U hU u₀ v₀
    (G+((j:ℝ)-1)*Real.log 2/2) (fun u hu↦
      ⟨(hmarks u hu).1,by rw [dirLabels_true];exact (hmarks u hu).2.1⟩)
  have hn := joined_dir_lower false E U hU u₀ v₀
    (G-((j:ℝ)+1)*Real.log 2/2) (fun u hu↦
      ⟨(hmarks u hu).1,by rw [dirLabels_false];exact (hmarks u hu).2.2⟩)
  rw [dirLabels_true,dirLabels_true] at hp
  rw [dirLabels_false,dirLabels_false] at hn
  have hzE : (u₀,v₀)∈E := hTE (hVsub (hUV u₀ hu₀))
  refine ⟨joinPair (u₀,v₀),Finset.mem_image.mpr ⟨_,hzE,rfl⟩,?_⟩
  have hEUreal : m≤12*(L N:ℝ)*y*(U.card:ℝ) := by
    dsimp [m,y]
    exact_mod_cast hEU
  have hlog := Real.log_le_log hm hEUreal
  have hLpos : (0:ℝ)<L N := by exact_mod_cast L_pos N
  rw [Real.log_mul (mul_ne_zero (mul_ne_zero (by norm_num) hLpos.ne') hy.ne')
      (by exact_mod_cast hU.card_pos.ne'),
      Real.log_mul (mul_ne_zero (by norm_num) hLpos.ne') hy.ne'] at hlog
  have hmul : A*(Real.log m-Real.log y-Real.log (12*(L N:ℝ)))≤A*lnCard U :=
    mul_le_mul_of_nonneg_left (by unfold lnCard;linarith) hA
  change lp (joined E) (joinPair (u₀,v₀)) ≥ lp U u₀+_ at hp
  change lm (joined E) (joinPair (u₀,v₀)) ≥ lm U u₀+_ at hn
  unfold localLog at huG ⊢
  unfold G lnCard at *
  dsimp [m,x,y] at *
  linarith

end
end Erdos539Sharp
