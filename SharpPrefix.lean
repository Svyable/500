/-
Copyright 2026 Jaime Nistal. AI-assisted proof by Codex.
SPDX-License-Identifier: Apache-2.0
Exact dyadic conditional-prefix regularization. No assumptions on shape of the set.
-/
module
public import SharpCore

@[expose] public section
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000
set_option linter.unusedVariables false
namespace Erdos539Sharp

noncomputable section
open scoped Classical BigOperators

variable {d : ℕ}
abbrev Point (d : ℕ) := Fin d → ℝ

def pref (k : ℕ) (x : Point d) : Point d :=
  fun i ↦ if i.val < k then x i else 0

def prefSlice (F : Finset (Point d)) (k : ℕ) (x : Point d) : Finset (Point d) :=
  F.filter fun y ↦ pref k y = pref k x

def mass (F : Finset (Point d)) (k : ℕ) (x : Point d) : ℕ :=
  (prefSlice F k x).card

@[simp] lemma pref_zero (x : Point d) : pref 0 x = 0 := by
  funext i
  simp [pref]

@[simp] lemma pref_full (x : Point d) : pref d x = x := by
  funext i
  simp [pref,i.isLt]

lemma pref_pref {i j : ℕ} (h : i ≤ j) (x : Point d) :
    pref i (pref j x) = pref i x := by
  funext k
  by_cases hk : k.val < i
  · simp [pref,hk,hk.trans_le h]
  · simp [pref,hk]

lemma pref_eq_of_le {i j : ℕ} (h : i≤j) {x y : Point d}
    (he : pref j x = pref j y) : pref i x=pref i y := by
  rw [←pref_pref h x,←pref_pref h y,he]

lemma mass_pos {F : Finset (Point d)} {x : Point d} (hx : x∈F) (k : ℕ) :
    0 < mass F k x :=
  Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,rfl⟩⟩

lemma mass_le_card (F : Finset (Point d)) (k : ℕ) (x : Point d) :
    mass F k x ≤ F.card := Finset.card_le_card (Finset.filter_subset _ _)

lemma mass_mono (F : Finset (Point d)) {i j : ℕ} (h : i≤j) (x : Point d) :
    mass F j x ≤ mass F i x := by
  apply Finset.card_le_card
  intro y hy
  obtain ⟨hyF,hy⟩ := Finset.mem_filter.mp hy
  exact Finset.mem_filter.mpr ⟨hyF,pref_eq_of_le h hy⟩

@[simp] lemma mass_zero (F : Finset (Point d)) (x : Point d) :
    mass F 0 x = F.card := by simp [mass,prefSlice]

lemma mass_full {F : Finset (Point d)} {x} (hx : x∈F) : mass F d x = 1 := by
  have h : prefSlice F d x = {x} := by
    ext y
    simp only [prefSlice,Finset.mem_filter,pref_full,Finset.mem_singleton]
    exact ⟨And.right,fun h ↦ ⟨h.symm ▸ hx,h⟩⟩
  simp [mass,h]

def band (F : Finset (Point d)) (i : Fin d) (x : Point d) : ℕ :=
  Nat.log 2 (mass F i.val x / mass F (i.val+1) x)

lemma band_lt (F : Finset (Point d)) (i : Fin d) (x : Point d) :
    band F i x < L F.card := by
  unfold band L
  have h : mass F i.val x / mass F (i.val+1) x ≤ F.card :=
    (Nat.div_le_self _ _).trans (mass_le_card _ _ _)
  exact Nat.lt_succ_of_le (Nat.log_mono_right h)

-- Record all conditional branching bands simultaneously.
def profile (F : Finset (Point d)) (x : Point d) : Fin d → Fin (L F.card) :=
  fun i ↦ ⟨band F i x,band_lt F i x⟩

lemma dyadic_mass {F : Finset (Point d)} {x : Point d} (hx : x∈F) (i : Fin d) :
    2 ^ band F i x * mass F (i.val+1) x ≤ mass F i.val x ∧
    mass F i.val x < (2 * 2 ^ band F i x) * mass F (i.val+1) x := by
  have hs := mass_pos hx (i.val+1)
  have hle := mass_mono F (show i.val ≤ i.val+1 by omega) x
  have hdiv : 0 < mass F i.val x / mass F (i.val+1) x := Nat.div_pos hle hs
  constructor
  · exact (Nat.le_div_iff_mul_le hs).mp (Nat.pow_log_le_self 2 hdiv.ne')
  · have h := Nat.lt_pow_succ_log_self (by decide : 1<2)
       (mass F i.val x / mass F (i.val+1) x)
    unfold band
    rw [pow_succ, mul_comm (2 ^ Nat.log 2
      (mass F i.val x / mass F (i.val+1) x)) 2] at h
    exact (Nat.div_lt_iff_lt_mul hs).mp h

lemma exists_profile_class (F : Finset (Point d)) (hF : F.Nonempty) :
    ∃ E : Finset (Point d), E.Nonempty ∧ E⊆F ∧
      F.card ≤ (L F.card)^d * E.card ∧
      ∃ e : Fin d → Fin (L F.card), ∀ x∈E,profile F x=e := by
  obtain ⟨e,_,hE,hcard⟩ := large_fiber F
    (Finset.univ : Finset (Fin d → Fin (L F.card))) hF (profile F)
    (fun _ _ ↦ Finset.mem_univ _)
  refine ⟨F.filter fun x↦profile F x=e,?_,Finset.filter_subset _ _,?_,e,?_⟩
  · convert hE using 1
    ext x
    simp only [Finset.mem_filter]
  · simp only [Finset.card_univ,Fintype.card_fun,Fintype.card_fin] at hcard
    convert hcard using 3
    congr 1
  · intro x hx
    exact (Finset.mem_filter.mp hx).2

def baseAt (e : Fin d → Fin l) (j : ℕ) : ℕ :=
  if hj : j<d then 2^((e ⟨j,hj⟩).val) else 1

lemma baseAt_pos (e : Fin d → Fin l) (j : ℕ) : 0 < baseAt e j := by
  unfold baseAt
  split <;> positivity

lemma profile_product_le {F : Finset (Point d)} {x : Point d} (hx : x∈F)
    {e : Fin d → Fin (L F.card)} (he : profile F x=e) :
    (∏ i : Fin d, 2 ^ (e i).val) ≤ F.card := by
  have htel : ∀ k : ℕ, k≤d →
      (∏ j∈Finset.range k, baseAt e j) * mass F k x ≤ F.card := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hk' : k<d := by omega
      let i : Fin d := ⟨k,hk'⟩
      have hb : band F i x = (e i).val :=
        congrArg Fin.val (congrFun he i)
      have hstep := (dyadic_mass hx i).1
      change 2 ^ band F i x * mass F (k+1) x ≤ mass F k x at hstep
      rw [hb] at hstep
      have hbase : baseAt e k=2^(e i).val := by simp [baseAt,hk',i]
      rw [Finset.prod_range_succ,mul_assoc,hbase]
      exact (Nat.mul_le_mul_left _ hstep).trans (ih (by omega))
  have h := htel d le_rfl
  rw [mass_full hx,mul_one] at h
  calc
    (∏ i : Fin d, 2^(e i).val) = ∏ i : Fin d, baseAt e i.val := by
      apply Finset.prod_congr rfl
      intro i _
      simp [baseAt,i.isLt]
    _ = ∏ j∈Finset.range d,baseAt e j := Fin.prod_univ_eq_prod_range _ _
    _ ≤ F.card := h

-- Children are actual occupied next prefixes of a parent.
def children (E : Finset (Point d)) (k : ℕ) (x : Point d) : Finset (Point d) :=
  (prefSlice E k x).image (pref (k+1))

lemma children_mono {E E' : Finset (Point d)} (h : E⊆E') (k) (x) :
    children E k x ⊆ children E' k x := by
  apply Finset.image_subset_image
  intro y hy
  exact Finset.mem_filter.mpr ⟨h (Finset.mem_filter.mp hy).1,(Finset.mem_filter.mp hy).2⟩

lemma children_congr (E : Finset (Point d)) (k : ℕ) {x y : Point d}
    (h : pref k x = pref k y) : children E k x=children E k y := by
  simp [children,prefSlice,h]

lemma original_child_mass {F : Finset (Point d)} {x y : Point d} {k : ℕ}
    (h : pref k y=pref k x) :
    ((prefSlice F k x).filter fun z↦pref (k+1) z=pref (k+1) y).card =
      mass F (k+1) y := by
  congr 1
  ext z
  simp only [prefSlice,Finset.mem_filter]
  constructor
  · intro hz
    exact ⟨hz.1.1,hz.2⟩
  · intro hz
    exact ⟨⟨hz.1,(pref_eq_of_le (show k≤k+1 by omega) hz.2).trans h⟩,hz.2⟩

lemma children_bound {F E : Finset (Point d)} (hEF : E⊆F)
    {e : Fin d → Fin (L F.card)} (he : ∀ x∈E,profile F x=e)
    {x : Point d} (hx : x∈E) (i : Fin d) :
    (children E i.val x).card ≤ 2*2^(e i).val := by
  let S := prefSlice F i.val x
  let T := children E i.val x
  have hS : S.Nonempty := ⟨x,Finset.mem_filter.mpr ⟨hEF hx,rfl⟩⟩
  apply large_fibers_card_le S T hS (pref (i.val+1)) (2*2^(e i).val)
  intro z hz
  obtain ⟨y,hyS,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨hy,hyx⟩ := Finset.mem_filter.mp hyS
  have hb : band F i y = (e i).val :=
    congrArg Fin.val (congrFun (he y hy) i)
  have hstep := (dyadic_mass (hEF hy) i).2
  rw [hb] at hstep
  have hparent : mass F i.val y = mass F i.val x := by
    simp [mass,prefSlice,hyx]
  rw [hparent] at hstep
  have hle := hstep.le
  rw [← original_child_mass hyx] at hle
  convert hle using 3
  unfold S
  congr 1
  ext w
  simp only [Finset.mem_filter]
  rfl

def fixedSlice (E : Finset (Point d)) (I : Finset (Fin d)) (z : Point d) :
    Finset (Point d) := E.filter fun y↦∀ i∈I,y i=z i

lemma fixedSlice_subset (E : Finset (Point d)) (I) (z) :
    fixedSlice E I z ⊆ E := Finset.filter_subset _ _

lemma children_fixed_le_one (E : Finset (Point d)) (I : Finset (Fin d))
    (z x : Point d) (i : Fin d) (hi : i∈I) :
    (children (fixedSlice E I z) i.val x).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hb
  have hyp := (Finset.mem_filter.mp hy).2
  have hwp := (Finset.mem_filter.mp hw).2
  have hyfix := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
  have hwfix := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
  funext j
  by_cases hlt : j.val < i.val
  · have hh := congrFun (hyp.trans hwp.symm) j
    simpa [pref,hlt,show j.val < i.val+1 by omega] using hh
  · by_cases heq : j.val=i.val
    · have hji : j=i := Fin.ext heq
      subst j
      simp [pref,hyfix i hi,hwfix i hi]
    · simp [pref,show ¬ j.val < i.val+1 by omega]

def prefixSet (E : Finset (Point d)) (k : ℕ) : Finset (Point d) :=
  E.image (pref k)

lemma pref_fiber_children (E : Finset (Point d)) (k : ℕ) (x : Point d) :
    (prefixSet E (k+1)).filter (fun y↦pref k y = pref k x) = children E k x := by
  ext y
  constructor
  · intro hy
    obtain ⟨hy,hyp⟩ := Finset.mem_filter.mp hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    rw [pref_pref (show k≤k+1 by omega)] at hyp
    exact Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨hz,hyp⟩,rfl⟩
  · intro hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hz,hzp⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨z,hz,rfl⟩,
      by rwa [pref_pref (show k≤k+1 by omega)]⟩

lemma prefix_card_step (E : Finset (Point d)) (k c : ℕ)
    (h : ∀ x∈E,(children E k x).card≤c) :
    (prefixSet E (k+1)).card ≤ c*(prefixSet E k).card := by
  have hm : ∀ y∈prefixSet E (k+1),pref k y∈prefixSet E k := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    rw [pref_pref (show k≤k+1 by omega)]
    exact Finset.mem_image.mpr ⟨x,hx,rfl⟩
  calc
    _ = ∑ y∈prefixSet E k,((prefixSet E (k+1)).filter
      fun z↦pref k z=y).card := Finset.card_eq_sum_card_fiberwise hm
    _ ≤ ∑ _y∈prefixSet E k,c := by
      apply Finset.sum_le_sum
      intro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      rw [pref_fiber_children]
      exact h x hx
    _ = _ := by simp [mul_comm]

def fibreFactor (e : Fin d → Fin l) (I : Finset (Fin d)) (j : ℕ) : ℕ :=
  if hj:j<d then if (⟨j,hj⟩ : Fin d)∈I then 1
               else 2*2^(e ⟨j,hj⟩).val
  else 1

lemma fixedSlice_bound {F E : Finset (Point d)} (hEF : E⊆F)
    {e : Fin d → Fin (L F.card)} (he : ∀ x∈E,profile F x=e)
    (I : Finset (Fin d)) (z : Point d) :
    (fixedSlice E I z).card ≤ ∏ i : Fin d, if i∈I then 1 else 2*2^(e i).val := by
  let U := fixedSlice E I z
  have hchildren : ∀ k<d,∀ x∈U,(children U k x).card≤fibreFactor e I k := by
    intro k hk x hx
    let i : Fin d := ⟨k,hk⟩
    by_cases hi:i∈I
    · simpa [fibreFactor,hk,i,hi] using children_fixed_le_one E I z x i hi
    · have hxE := fixedSlice_subset E I z hx
      have h := (Finset.card_le_card (children_mono (fixedSlice_subset E I z) k x)).trans
        (children_bound hEF he hxE i)
      simpa [fibreFactor,hk,i,hi] using h
  have hprod : ∀ k≤d,(prefixSet U k).card ≤
      ∏ j∈Finset.range k,fibreFactor e I j := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Finset.range_zero,Finset.prod_empty]
      apply Finset.card_le_one.mpr
      intro a ha b hb
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hb
      simp
    | succ k ih =>
      intro hk
      rw [Finset.prod_range_succ]
      calc
        _ ≤ fibreFactor e I k * (prefixSet U k).card :=
          prefix_card_step _ _ _ (hchildren k (by omega))
        _ ≤ fibreFactor e I k * ∏ j∈Finset.range k,fibreFactor e I j :=
          Nat.mul_le_mul_left _ (ih (by omega))
        _ = _ := by ring
  have h := hprod d le_rfl
  have hfull : prefixSet U d=U := by
    have heq : pref d = (id : Point d → Point d) := funext pref_full
    simp [prefixSet,heq]
  rw [hfull] at h
  calc
    (fixedSlice E I z).card ≤ ∏ j∈Finset.range d,fibreFactor e I j := h
    _ = ∏ i:Fin d,fibreFactor e I i.val := (Fin.prod_univ_eq_prod_range _ _).symm
    _ = ∏ i:Fin d,if i∈I then 1 else 2*2^(e i).val := by
      apply Finset.prod_congr rfl
      intro i _
      simp [fibreFactor,i.isLt]

end
end Erdos539Sharp
