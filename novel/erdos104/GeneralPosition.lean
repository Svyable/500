module
public import Bounds
/-! Sharp small cases, a five-cycle obstruction and a general-position extension lemma. -/
@[expose] public section
open Finset EuclideanGeometry
open scoped Classical

namespace Erdos104

private noncomputable def p : Fin 4 → ℝ² :=
  ![!₂[1, 0], !₂[0, 1], !₂[-3/5, -4/5], !₂[2/5, 1/5]]

private noncomputable def c : Fin 4 → Sphere ℝ² :=
  fun i ↦ ⟨(![!₂[-3/5, 1/5], !₂[2/5, -4/5], !₂[1, 1], !₂[0, 0]] : Fin 4 → ℝ²) i, 1⟩

private lemma hits (i j : Fin 4) : p i ∈ c j ↔ i ≠ j := by
  rw [mem_sphere, show (c j).radius = 1 from rfl, ← sq_eq_sq₀ dist_nonneg zero_le_one,
    EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> norm_num [p, c, Real.dist_eq, sq_abs]

private lemma pinj : Function.Injective p := by
  intro i j h
  by_contra ne
  have m := (hits i j).mpr ne
  rw [h, hits] at m
  exact m rfl

private lemma cinj : Function.Injective c := by
  intro i j h
  by_contra ne
  have m := (hits i j).mpr ne
  rw [← h, hits] at m
  exact m rfl

private lemma gp : InGeneralPosition (Set.range p) := by
  constructor
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ ij jk ik
    obtain ⟨l, il, jl, kl⟩ : ∃ l : Fin 4, i ≠ l ∧ j ≠ l ∧ k ≠ l :=
      (by decide : ∀ a b d : Fin 4, ∃ l : Fin 4, a ≠ l ∧ b ≠ l ∧ d ≠ l) i j k
    let f : Fin 3 → ℝ² := ![p i, p j, p k]
    have sub : Set.range f ⊆ (c l : Set ℝ²) := by
      rintro _ ⟨a, rfl⟩
      fin_cases a
      · exact (hits i l).mpr il
      · exact (hits j l).mpr jl
      · exact (hits k l).mpr kl
    have inj : Function.Injective f := by
      intro a b
      fin_cases a <;> fin_cases b <;> simp [f, ij, jk, ik, Ne.symm ij, Ne.symm jk, Ne.symm ik]
    have H := affineIndependent_iff_not_collinear.mp ((c l).cospherical.affineIndependent sub inj)
    have e : Set.range f = {p i, p j, p k} := by
      ext x
      simp [f, Matrix.range_cons, or_comm, or_left_comm]
    rwa [e] at H
  · intro T sub hT h
    have eq := Set.eq_of_subset_of_ncard_le sub (by rw [Set.ncard_range_of_injective pinj, hT]; simp)
    subst T
    obtain ⟨s, hs⟩ := cospherical_iff_exists_sphere.mp h
    have hs' (i : Fin 4) : p i ∈ s := hs (Set.mem_range_self i)
    have ne : s ≠ c 3 := by
      intro he
      exact (hits 3 3).mp (he ▸ hs' 3) rfl
    have H := eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two (by simp) ne
      (pinj.ne (by decide : (0 : Fin 4) ≠ 1)) (hs' 0) (hs' 1) (hs' 2)
      ((hits 0 3).mpr (by decide)) ((hits 1 3).mpr (by decide)) ((hits 2 3).mpr (by decide))
    exact H.elim (pinj.ne (by decide)) (pinj.ne (by decide))

theorem four : IsGreatest {k : ℕ | ∃ P : Finset ℝ², P.card = 4 ∧
    InGeneralPosition (P : Set ℝ²) ∧ unitCircleCount P = k} 4 := by
  let P := univ.image p
  have cardP : P.card = 4 := by simp [P, card_image_of_injective _ pinj]
  have coeP : (P : Set ℝ²) = Set.range p := by simp [P]
  have sub : Set.range c ⊆ rich P := by
    rintro _ ⟨i, rfl⟩
    refine ⟨rfl, ?_⟩
    let A := univ.erase i
    have card : (A.image p).card = 3 := by simp [A, card_image_of_injective _ pinj]
    rw [← card, ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard ?_ (P.finite_toSet.subset (Set.sep_subset _ _))
    intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    exact ⟨mem_image.mpr ⟨j, mem_univ _, rfl⟩, (hits j i).mpr (mem_erase.mp hj).1⟩
  have lo : 4 ≤ unitCircleCount P := by
    have h := Set.ncard_le_ncard sub (rich_finite P)
    rw [Set.ncard_range_of_injective cinj] at h
    simpa [Nat.card_eq_fintype_card, unitCircleCount, rich] using h
  constructor
  · refine ⟨P, cardP, coeP.symm ▸ gp, ?_⟩
    have b := finite_bound P
    rw [cardP] at b
    omega
  · rintro _ ⟨Q, hQ, _, rfl⟩
    have b := finite_bound Q
    rw [hQ] at b
    omega

end Erdos104
#print axioms Erdos104.four
open EuclideanGeometry Finset
open scoped Classical

namespace Erdos104.Five

def T (a b c : ℝ²) := ∃ u : ℝ², dist a u = 1 ∧ dist b u = 1 ∧ dist c u = 1

lemma swap (a b c : ℝ²) : T a b c ↔ T b a c := by unfold T; grind
lemma rot (a b c : ℝ²) : T a b c ↔ T b c a := by unfold T; grind

lemma mirror {a b u v : ℝ²} (ab : a ≠ b) (uv : u ≠ v)
    (au : dist a u = 1) (bu : dist b u = 1) (av : dist a v = 1) (bv : dist b v = 1) :
    a + b = u + v := by
  have aux (x : ℝ²) (xu : dist x u = 1) (xv : dist x v = 1) :
      u + v - x = a ∨ u + v - x = b := by
    refine eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) uv ab au bu ?_ av bv ?_
    · rw [dist_eq_norm, show u + v - x - u = v - x by abel, ← dist_eq_norm, dist_comm, xv]
    · rw [dist_eq_norm, show u + v - x - v = u - x by abel, ← dist_eq_norm, dist_comm, xu]
  rcases aux a au av with ha | ha
  · rcases aux b bu bv with hb | hb
    · linear_combination (norm := module) -hb
    · exfalso; apply ab
      exact smul_right_injective ℝ² (by norm_num : (2 : ℝ) ≠ 0)
        (by linear_combination (norm := module) hb - ha)
  · linear_combination (norm := module) -ha

variable {P : Finset ℝ²}

lemma separate (G : NoFourConcyclic (P : Set ℝ²)) {x a b c u v : ℝ²}
    (X : x ∈ P) (A : a ∈ P) (B : b ∈ P) (C : c ∈ P)
    (xa : x ≠ a) (xb : x ≠ b) (xc : x ≠ c) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (xu : dist x u = 1) (au : dist a u = 1) (bu : dist b u = 1)
    (cv : dist c v = 1) : u ≠ v := by
  rintro rfl
  apply G {x,a,b,c} (by intro i hi; simp at hi; change i ∈ P; grind) (by simp [xa,xb,xc,ab,ac,bc])
  exact ⟨u, 1, by simp [xu,au,bu,cv]⟩

lemma close (G : NoFourConcyclic (P : Set ℝ²)) {x a b c : ℝ²}
    (X : x ∈ P) (A : a ∈ P) (B : b ∈ P) (C : c ∈ P)
    (xa : x ≠ a) (xb : x ≠ b) (xc : x ≠ c) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (h : T x a b) (i : T x a c) (j : T x b c) : T a b c := by
  obtain ⟨u,xu,au,bu⟩ := h
  obtain ⟨v,xv,av,cv⟩ := i
  obtain ⟨w,xw,bw,cw⟩ := j
  have ha := mirror xa (separate G X A B C xa xb xc ab ac bc xu au bu cv) xu au xv av
  have hb := mirror xb (separate G X A B C xa xb xc ab ac bc xu au bu cw) xu bu xw bw
  have hc := mirror xc (separate G X A C B xa xc xb ac ab bc.symm xv av cv bw) xv cv xw cw
  refine ⟨u + v + w - x - x, ?_, ?_, ?_⟩
  · rw [dist_eq_norm, show a - (u + v + w - x - x) = x - w by linear_combination (norm := module) ha,
      ← dist_eq_norm, xw]
  · rw [dist_eq_norm, show b - (u + v + w - x - x) = x - v by linear_combination (norm := module) hb,
      ← dist_eq_norm, xv]
  · rw [dist_eq_norm, show c - (u + v + w - x - x) = x - u by linear_combination (norm := module) hc,
      ← dist_eq_norm, xu]

lemma fan (G : NoFourConcyclic (P : Set ℝ²)) {a b c d e : ℝ²}
    (A : a ∈ P) (B : b ∈ P) (C : c ∈ P) (D : d ∈ P) (E : e ∈ P)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e)
    (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e) (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e)
    (h : T a b c) (i : T a b d) (j : T a b e) : False := by
  obtain ⟨u,au,bu,cu⟩ := h
  obtain ⟨v,av,bv,dv⟩ := i
  obtain ⟨w,aw,bw,ew⟩ := j
  have uv := separate G A B C D ab ac ad bc bd cd au bu cu dv
  have uw := separate G A B C E ab ac ae bc be ce au bu cu ew
  have vw := separate G A B D E ab ad ae bd be de av bv dv ew
  exact vw (add_left_cancel ((mirror ab uv au bu av bv).symm.trans (mirror ab uw au bu aw bw)))

lemma cycle (G : NoFourConcyclic (P : Set ℝ²)) {a b c d e : ℝ²}
    (A : a ∈ P) (B : b ∈ P) (C : c ∈ P) (D : d ∈ P) (E : e ∈ P)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e)
    (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e) (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e)
    (h : T a b c) (i : T b c d) (j : T c d e) (k : T d e a) (l : T e a b) : False := by
  obtain ⟨u,au,bu,cu⟩ := h
  obtain ⟨v,bv,cv,dv⟩ := i
  obtain ⟨w,cw,dw,ew⟩ := j
  obtain ⟨y,dy,ey,ay'⟩ := k
  obtain ⟨z,ez,az,bz⟩ := l
  have h₁ := mirror bc (separate G A B C D ab ac ad bc bd cd au bu cu dv) bu cu bv cv
  have h₂ := mirror cd (separate G B C D E bc bd be cd ce de bv cv dv ew) cv dv cw dw
  have h₃ := mirror de (separate G C D E A cd ce ac.symm de ad.symm ae.symm cw dw ew ay') dw ew dy ey
  have h₄ := mirror ae (separate G D E A B de ad.symm bd.symm ae.symm be.symm ab dy ey ay' bz) ay' ey az ez
  have h₅ := mirror ab (separate G E A B C ae.symm be.symm ce.symm ab ac bc ez az bz cu) az bz au bu
  have eq : b = u := smul_right_injective ℝ² (by norm_num : (2 : ℝ) ≠ 0)
    (by linear_combination (norm := module) h₁ - h₂ + h₃ - h₄ + h₅)
  rw [eq, dist_self] at bu
  exact zero_ne_one bu

noncomputable def block (P : Finset ℝ²) (a b c : ℝ²) :=
  (rich_finite P).toFinset.filter fun s ↦ a ∈ s ∧ b ∈ s ∧ c ∈ s

lemma cost (P : Finset ℝ²) {a b c : ℝ²} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    (block P a b c).card ≤ if T a b c then 1 else 0 := by
  split
  · apply card_le_one.mpr
    intro s hs t ht
    obtain ⟨_, sa, sb, sc⟩ := mem_filter.mp hs
    obtain ⟨_, ta, tb, tc⟩ := mem_filter.mp ht
    by_contra ne
    exact (eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two (by simp) ne ab sa sb sc ta tb tc).elim
      ac.symm bc.symm
  · rename_i h
    apply Nat.le_zero.mpr
    rw [card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro s hs
    obtain ⟨hs, sa, sb, sc⟩ := mem_filter.mp hs
    have hr := ((rich_finite P).mem_toFinset.mp hs).1
    exact h ⟨s.center, (mem_sphere.mp sa).trans hr, (mem_sphere.mp sb).trans hr,
      (mem_sphere.mp sc).trans hr⟩

lemma T.move {a b c : ℝ²} (h : T a b c) : T b c a := (rot _ _ _).mp h
lemma T.flip {a b c : ℝ²} (h : T a b c) : T b a c := (swap _ _ _).mp h
set_option maxHeartbeats 3000000 in
private theorem packingFive (habc habd habe hacd hace hade hbcd hbce hbde hcde : Prop)
    (r0 : habc → habd → habe → False)
    (r1 : habc → hacd → hace → False)
    (r2 : habd → hacd → hade → False)
    (r3 : habe → hace → hade → False)
    (r4 : habc → hbcd → hbce → False)
    (r5 : habd → hbcd → hbde → False)
    (r6 : habe → hbce → hbde → False)
    (r7 : hacd → hbcd → hcde → False)
    (r8 : hace → hbce → hcde → False)
    (r9 : hade → hbde → hcde → False)
    (r10 : habc → habd → hacd → hbcd)
    (r11 : habc → habd → hbcd → hacd)
    (r12 : habc → hacd → hbcd → habd)
    (r13 : habd → hacd → hbcd → habc)
    (r14 : habc → habe → hace → hbce)
    (r15 : habc → habe → hbce → hace)
    (r16 : habc → hace → hbce → habe)
    (r17 : habe → hace → hbce → habc)
    (r18 : habd → habe → hade → hbde)
    (r19 : habd → habe → hbde → hade)
    (r20 : habd → hade → hbde → habe)
    (r21 : habe → hade → hbde → habd)
    (r22 : hacd → hace → hade → hcde)
    (r23 : hacd → hace → hcde → hade)
    (r24 : hacd → hade → hcde → hace)
    (r25 : hace → hade → hcde → hacd)
    (r26 : hbcd → hbce → hbde → hcde)
    (r27 : hbcd → hbce → hcde → hbde)
    (r28 : hbcd → hbde → hcde → hbce)
    (r29 : hbce → hbde → hcde → hbcd)
    (r30 : habc → hbcd → hcde → hade → habe → False)
    (r31 : habc → hbce → hcde → hade → habd → False)
    (r32 : habd → hbcd → hcde → hace → habe → False)
    (r33 : habd → hbde → hcde → hace → habc → False)
    (r34 : habe → hbce → hcde → hacd → habd → False)
    (r35 : habe → hbde → hcde → hacd → habc → False)
    (r36 : habc → hbcd → hbde → hade → hace → False)
    (r37 : habc → hbce → hbde → hade → hacd → False)
    (r38 : hacd → hbcd → hbde → habe → hace → False)
    (r39 : hace → hbce → hbde → habd → hacd → False)
    (r40 : habd → hbcd → hbce → hace → hade → False)
    (r41 : hacd → hbcd → hbce → habe → hade → False)
    : (if habc then 1 else 0) + (if habd then 1 else 0) + (if habe then 1 else 0) + (if hacd then 1 else 0) + (if hace then 1 else 0) + (if hade then 1 else 0) + (if hbcd then 1 else 0) + (if hbce then 1 else 0) + (if hbde then 1 else 0) + (if hcde then 1 else 0) ≤ 4 := by
  grind (splits := 25)

set_option maxHeartbeats 3000000 in
theorem five_upper (G : NoFourConcyclic (P : Set ℝ²)) (hp : P.card = 5) :
    unitCircleCount P ≤ 4 := by
  obtain ⟨a, Q, ha, eq, hQ⟩ := card_eq_succ.mp hp
  obtain ⟨b,c,d,e,bc,bd,be,cd,ce,de,rfl⟩ := card_eq_four.mp hQ
  simp only [mem_insert, mem_singleton, not_or] at ha
  obtain ⟨ab,ac,ad,ae⟩ := ha
  have A : a ∈ P := by rw [← eq]; simp
  have B : b ∈ P := by rw [← eq]; simp
  have C : c ∈ P := by rw [← eq]; simp
  have D : d ∈ P := by rw [← eq]; simp
  have E : e ∈ P := by rw [← eq]; simp
  have cover : (rich_finite P).toFinset ⊆
      block P a b c ∪
      block P a b d ∪
      block P a b e ∪
      block P a c d ∪
      block P a c e ∪
      block P a d e ∪
      block P b c d ∪
      block P b c e ∪
      block P b d e ∪
      block P c d e := by
    intro s hs
    obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ :=
      (Set.two_lt_ncard_iff (P.finite_toSet.subset (Set.sep_subset _ (· ∈ s)))).mp
        ((rich_finite P).mem_toFinset.mp hs).2
    simp only [Set.mem_ofPred_eq, mem_coe, ← eq, mem_insert, mem_singleton] at hx hy hz
    simp only [mem_union, block, mem_filter, hs, true_and]
    grind (splits := 25)
  change (rich P).ncard ≤ _
  rw [Set.ncard_eq_toFinset_card _ (rich_finite P)]
  refine (card_le_card cover).trans ?_
  calc
    _ ≤ (block P a b c).card +
        (block P a b d).card +
        (block P a b e).card +
        (block P a c d).card +
        (block P a c e).card +
        (block P a d e).card +
        (block P b c d).card +
        (block P b c e).card +
        (block P b d e).card +
        (block P c d e).card := by
      refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      exact le_rfl
    _ ≤ (if T a b c then 1 else 0) +
        (if T a b d then 1 else 0) +
        (if T a b e then 1 else 0) +
        (if T a c d then 1 else 0) +
        (if T a c e then 1 else 0) +
        (if T a d e then 1 else 0) +
        (if T b c d then 1 else 0) +
        (if T b c e then 1 else 0) +
        (if T b d e then 1 else 0) +
        (if T c d e then 1 else 0) := by
      refine Nat.add_le_add ?_ (cost P cd ce de)
      refine Nat.add_le_add ?_ (cost P bd be de)
      refine Nat.add_le_add ?_ (cost P bc be ce)
      refine Nat.add_le_add ?_ (cost P bc bd cd)
      refine Nat.add_le_add ?_ (cost P ad ae de)
      refine Nat.add_le_add ?_ (cost P ac ae ce)
      refine Nat.add_le_add ?_ (cost P ac ad cd)
      refine Nat.add_le_add ?_ (cost P ab ae be)
      refine Nat.add_le_add ?_ (cost P ab ad bd)
      exact cost P ab ac bc
    _ ≤ 4 := by
      apply packingFive
      · exact fun u0 u1 u2 ↦ fan G A B C D E ab ac ad ae bc bd be cd ce de u0 u1 u2
      · exact fun u0 u1 u2 ↦ fan G A C B D E ac ab ad ae bc.symm cd ce bd be de u0.flip.move u1 u2
      · exact fun u0 u1 u2 ↦ fan G A D B C E ad ab ac ae bd.symm cd.symm de bc be ce u0.flip.move u1.flip.move u2
      · exact fun u0 u1 u2 ↦ fan G A E B C D ae ab ac ad be.symm ce.symm de.symm bc bd cd u0.flip.move u1.flip.move u2.flip.move
      · exact fun u0 u1 u2 ↦ fan G B C A D E bc (Ne.symm ab) bd be (Ne.symm ac) cd ce ad ae de u0.move u1 u2
      · exact fun u0 u1 u2 ↦ fan G B D A C E bd (Ne.symm ab) bc be (Ne.symm ad) cd.symm de ac ae ce u0.move u1.flip.move u2
      · exact fun u0 u1 u2 ↦ fan G B E A C D be (Ne.symm ab) bc bd (Ne.symm ae) ce.symm de.symm ac ad cd u0.move u1.flip.move u2.flip.move
      · exact fun u0 u1 u2 ↦ fan G C D A B E cd (Ne.symm ac) bc.symm ce (Ne.symm ad) bd.symm de ab ae be u0.move u1.move u2
      · exact fun u0 u1 u2 ↦ fan G C E A B D ce (Ne.symm ac) bc.symm cd (Ne.symm ae) be.symm de.symm ab ad bd u0.move u1.move u2.flip.move
      · exact fun u0 u1 u2 ↦ fan G D E A B C de (Ne.symm ad) bd.symm cd.symm (Ne.symm ae) be.symm ce.symm ab ac bc u0.move u1.move u2.move
      · exact fun u0 u1 u2 ↦ (close G A B C D ab ac ad bc bd cd u0 u1 u2)
      · exact fun u0 u1 u2 ↦ (close G B A C D (Ne.symm ab) bc bd ac ad cd u0.flip u1.flip u2)
      · exact fun u0 u1 u2 ↦ (close G C A B D (Ne.symm ac) bc.symm cd ab ad bd u0.move.move u1.flip u2.flip)
      · exact fun u0 u1 u2 ↦ (close G D A B C (Ne.symm ad) bd.symm cd.symm ab ac bc u0.move.move u1.move.move u2.move.move)
      · exact fun u0 u1 u2 ↦ (close G A B C E ab ac ae bc be ce u0 u1 u2)
      · exact fun u0 u1 u2 ↦ (close G B A C E (Ne.symm ab) bc be ac ae ce u0.flip u1.flip u2)
      · exact fun u0 u1 u2 ↦ (close G C A B E (Ne.symm ac) bc.symm ce ab ae be u0.move.move u1.flip u2.flip)
      · exact fun u0 u1 u2 ↦ (close G E A B C (Ne.symm ae) be.symm ce.symm ab ac bc u0.move.move u1.move.move u2.move.move)
      · exact fun u0 u1 u2 ↦ (close G A B D E ab ad ae bd be de u0 u1 u2)
      · exact fun u0 u1 u2 ↦ (close G B A D E (Ne.symm ab) bd be ad ae de u0.flip u1.flip u2)
      · exact fun u0 u1 u2 ↦ (close G D A B E (Ne.symm ad) bd.symm de ab ae be u0.move.move u1.flip u2.flip)
      · exact fun u0 u1 u2 ↦ (close G E A B D (Ne.symm ae) be.symm de.symm ab ad bd u0.move.move u1.move.move u2.move.move)
      · exact fun u0 u1 u2 ↦ (close G A C D E ac ad ae cd ce de u0 u1 u2)
      · exact fun u0 u1 u2 ↦ (close G C A D E (Ne.symm ac) cd ce ad ae de u0.flip u1.flip u2)
      · exact fun u0 u1 u2 ↦ (close G D A C E (Ne.symm ad) cd.symm de ac ae ce u0.move.move u1.flip u2.flip)
      · exact fun u0 u1 u2 ↦ (close G E A C D (Ne.symm ae) ce.symm de.symm ac ad cd u0.move.move u1.move.move u2.move.move)
      · exact fun u0 u1 u2 ↦ (close G B C D E bc bd be cd ce de u0 u1 u2)
      · exact fun u0 u1 u2 ↦ (close G C B D E bc.symm cd ce bd be de u0.flip u1.flip u2)
      · exact fun u0 u1 u2 ↦ (close G D B C E bd.symm cd.symm de bc be ce u0.move.move u1.flip u2.flip)
      · exact fun u0 u1 u2 ↦ (close G E B C D be.symm ce.symm de.symm bc bd cd u0.move.move u1.move.move u2.move.move)
      · exact fun u0 u1 u2 u3 u4 ↦ cycle G A B C D E ab ac ad ae bc bd be cd ce de u0 u1 u2 u3.move u4.move.move
      · exact fun u0 u1 u2 u3 u4 ↦ cycle G A B C E D ab ac ae ad bc be bd ce cd de.symm u0 u1 u2.flip.move u3.flip.move.move u4.move.move
      · exact fun u0 u1 u2 u3 u4 ↦ cycle G A B D C E ab ad ac ae bd bc be cd.symm de ce u0 u1.flip.move u2.flip u3.move u4.move.move
      · exact fun u0 u1 u2 u3 u4 ↦ cycle G A B D E C ab ad ae ac bd be bc de cd.symm ce.symm u0 u1 u2.move u3.flip.move.move u4.move.move
      · exact fun u0 u1 u2 u3 u4 ↦ cycle G A B E C D ab ae ac ad be bc bd ce.symm de.symm cd u0 u1.flip.move u2.move.move u3.move u4.move.move
      · exact fun u0 u1 u2 u3 u4 ↦ cycle G A B E D C ab ae ad ac be bd bc de.symm ce.symm cd.symm u0 u1.flip.move u2.flip.move.move u3.flip.move.move u4.move.move
      · exact fun u0 u1 u2 u3 u4 ↦ cycle G A C B D E ac ab ad ae bc.symm cd ce bd be de u0.flip.move u1.flip u2 u3.move u4.move.move
      · exact fun u0 u1 u2 u3 u4 ↦ cycle G A C B E D ac ab ae ad bc.symm ce cd be bd de.symm u0.flip.move u1.flip u2.flip.move u3.flip.move.move u4.move.move
      · exact fun u0 u1 u2 u3 u4 ↦ cycle G A C D B E ac ad ab ae cd bc.symm ce bd.symm de be u0 u1.move u2.flip u3.move u4.move.move
      · exact fun u0 u1 u2 u3 u4 ↦ cycle G A C E B D ac ae ab ad ce bc.symm cd be.symm de.symm bd u0 u1.move u2.move.move u3.move u4.move.move
      · exact fun u0 u1 u2 u3 u4 ↦ cycle G A D B C E ad ab ac ae bd.symm cd.symm de bc be ce u0.flip.move u1.move.move u2 u3.move u4.move.move
      · exact fun u0 u1 u2 u3 u4 ↦ cycle G A D C B E ad ac ab ae cd.symm bd.symm de bc.symm ce be u0.flip.move u1.flip.move.move u2.flip u3.move u4.move.move
end Erdos104.Five
#print axioms Erdos104.Five.five_upper

namespace Erdos104

private noncomputable def q : ℝ² := !₂[3,0]

private lemma away (i : Fin 4) : q ∉ c i := by
  rw [mem_sphere, show (c i).radius = 1 from rfl, ← sq_eq_sq₀ dist_nonneg zero_le_one,
    EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  fin_cases i <;> norm_num [q, c, Real.dist_eq, sq_abs]

private lemma offLine (i j : Fin 4) (ne : i ≠ j) : ¬ Collinear ℝ ({q, p i, p j} : Set ℝ²) := by
  have nz : (p i 0 - q 0) * (p j 1 - q 1) ≠ (p i 1 - q 1) * (p j 0 - q 0) := by
    fin_cases i <;> fin_cases j <;> first | exact False.elim (ne rfl) | norm_num [p, q]
  intro h
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (by simp : q ∈ ({q,p i,p j} : Set ℝ²))).mp h
  obtain ⟨r, hr⟩ := hv (p i) (by simp)
  obtain ⟨s, hs⟩ := hv (p j) (by simp)
  apply nz
  rw [hr, hs]
  simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma gpFive : InGeneralPosition (insert q (Set.range p)) := by
  constructor
  · have aux (x y : ℝ²) (hx : x ∈ Set.range p) (hy : y ∈ Set.range p) (ne : x ≠ y) :
        ¬ Collinear ℝ ({q,x,y} : Set ℝ²) := by
      obtain ⟨i,rfl⟩ := hx
      obtain ⟨j,rfl⟩ := hy
      exact offLine i j (fun h ↦ ne (congrArg p h))
    intro x hx y hy z hz xy yz xz h
    rcases hx with rfl | hx
    · exact aux y z (hy.resolve_left xy.symm) (hz.resolve_left xz.symm) yz h
    rcases hy with rfl | hy
    · exact aux x z hx (hz.resolve_left yz.symm) xz (by rwa [Set.insert_comm] at h)
    rcases hz with rfl | hz
    · exact aux x y hx hy xy (by convert h using 1; ext; simp; tauto)
    exact gp.1 hx hy hz xy yz xz h
  · intro U sub card cos
    by_cases h : q ∈ U
    · have fin := ((Set.finite_range p).insert q).subset sub
      have h3 : (U \ {q}).ncard = 3 := by
        have := Set.ncard_sdiff_singleton_add_one h fin
        omega
      obtain ⟨x,y,z,xy,xz,yz,e⟩ := Set.ncard_eq_three.mp h3
      have su : ({x,y,z} : Set ℝ²) ⊆ Set.range p := by
        rw [← e]
        exact fun a ha ↦ (sub ha.1).resolve_left ha.2
      obtain ⟨i,rfl⟩ := su (by simp : x ∈ ({x,y,z} : Set ℝ²))
      obtain ⟨j,rfl⟩ := su (by simp : y ∈ ({p i,y,z} : Set ℝ²))
      obtain ⟨k,rfl⟩ := su (by simp : z ∈ ({p i,p j,z} : Set ℝ²))
      obtain ⟨l,il,jl,kl⟩ : ∃ l : Fin 4, i ≠ l ∧ j ≠ l ∧ k ≠ l :=
        (by decide : ∀ a b d : Fin 4, ∃ l : Fin 4, a ≠ l ∧ b ≠ l ∧ d ≠ l) i j k
      obtain ⟨s,hs⟩ := cospherical_iff_exists_sphere.mp cos
      have ne : s ≠ c l := fun he ↦ away l (he ▸ hs h)
      have inc : ({p i,p j,p k} : Set ℝ²) ⊆ (s : Set ℝ²) := by
        rw [← e]
        exact fun _ ha ↦ hs ha.1
      exact (eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two (by simp) ne xy
        (inc (by simp)) (inc (by simp)) (inc (by simp : p k ∈ ({p i,p j,p k} : Set ℝ²)))
        ((hits i l).mpr il) ((hits j l).mpr jl) ((hits k l).mpr kl)).elim xz.symm yz.symm
    · exact gp.2 U (fun a ha ↦ (sub ha).resolve_left (fun e ↦ h (e ▸ ha))) card cos

private lemma seedFive :
    let P := insert q (univ.image p)
    P.card = 5 ∧ InGeneralPosition (P : Set ℝ²) ∧ unitCircleCount P = 4 := by
  let P := insert q (univ.image p)
  have nq : q ∉ univ.image p := by
    intro h
    obtain ⟨i,_,e⟩ := mem_image.mp h
    obtain ⟨j,hj⟩ := exists_ne i
    exact away j (e ▸ (hits i j).mpr hj.symm)
  have cardP : P.card = 5 := by simp [P, nq, card_image_of_injective _ pinj]
  have G : InGeneralPosition (P : Set ℝ²) := by simpa [P] using gpFive
  have sub : Set.range c ⊆ rich P := by
    rintro _ ⟨i, rfl⟩
    refine ⟨rfl, ?_⟩
    let A := univ.erase i
    have card : (A.image p).card = 3 := by simp [A, card_image_of_injective _ pinj]
    rw [← card, ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard ?_ (P.finite_toSet.subset (Set.sep_subset _ _))
    intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    exact ⟨mem_insert_of_mem (mem_image.mpr ⟨j, mem_univ _, rfl⟩), (hits j i).mpr (mem_erase.mp hj).1⟩
  refine ⟨cardP,G, le_antisymm (Five.five_upper G.2 cardP) ?_⟩
  have h := Set.ncard_le_ncard sub (rich_finite P)
  rw [Set.ncard_range_of_injective cinj] at h
  simpa [Nat.card_eq_fintype_card, unitCircleCount, rich, P] using h

theorem five : IsGreatest {k : ℕ | ∃ P : Finset ℝ², P.card = 5 ∧
    InGeneralPosition (P : Set ℝ²) ∧ unitCircleCount P = k} 4 := by
  constructor
  · exact ⟨insert q (univ.image p), seedFive⟩
  · rintro _ ⟨Q, hQ, g, rfl⟩
    exact Five.five_upper g.2 hQ
end Erdos104
#print axioms Erdos104.five

namespace Erdos104
open Filter

private lemma circle_inf (s : Sphere ℝ²) (hr : s.radius = 1) :
    (s : Set ℝ²).Infinite := by
  intro h
  apply Set.Ioo_infinite (show (0 : ℝ) < 1 by norm_num)
  refine (h.image fun x : ℝ² ↦ (x - s.center) 0).subset ?_
  intro t ht
  let v : ℝ² := !₂[t, Real.sqrt (1 - t^2)]
  refine ⟨v + s.center, ?_, by simp [v]⟩
  change dist (v + s.center) s.center = s.radius
  rw [hr, dist_eq_norm, add_sub_cancel_right, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have ht' : 0 ≤ 1 - t^2 := by nlinarith [ht.1, ht.2]
  simp [v, Real.sq_sqrt ht']

private lemma few {U : Set ℝ²}
    (h : ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, a ≠ b → a ≠ c → b ≠ c → False) : U.Finite := by
  by_contra H
  obtain ⟨V, sub, fin, eq⟩ := Set.Infinite.exists_subset_ncard_eq H 3
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := (Set.two_lt_ncard_iff fin).mp (by omega)
  exact h a (sub ha) b (sub hb) c (sub hc) ab ac bc

private lemma miss (s t : Sphere ℝ²) (ne : s ≠ t) :
    ∀ᶠ x : ℝ² in cofinite, x ∈ s → x ∉ t := by
  apply Set.Finite.subset (s := {x : ℝ² | x ∈ s ∧ x ∈ t}) _ (by intro x; simp)
  apply few
  intro a ha b hb c hc ab ac bc
  exact (eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two (by simp) ne ab
    ha.1 hb.1 hc.1 ha.2 hb.2 hc.2).elim ac.symm bc.symm

private lemma line_miss (s : Sphere ℝ²) (a b : ℝ²) (ab : a ≠ b) :
    ∀ᶠ x : ℝ² in cofinite, x ∈ s → ¬ Collinear ℝ ({x,a,b} : Set ℝ²) := by
  have fin : {x : ℝ² | x ∈ s ∧ x ∈ line[ℝ,a,b]}.Finite := by
    apply few
    intro i hi j hj k hk ij ik jk
    let f : Fin 3 → ℝ² := ![i,j,k]
    have sub : Set.range f ⊆ (s : Set ℝ²) := by
      rintro _ ⟨l,rfl⟩
      fin_cases l
      · exact hi.1
      · exact hj.1
      · exact hk.1
    have inj : Function.Injective f := by
      intro l m
      fin_cases l <;> fin_cases m <;> simp [f, ij, ik, jk, ij.symm, ik.symm, jk.symm]
    have h := affineIndependent_iff_not_collinear.mp (s.cospherical.affineIndependent sub inj)
    have e : Set.range f = {i,j,k} := by
      ext x
      simp [f, Matrix.range_cons, or_comm, or_left_comm]
    rw [e] at h
    exact h (collinear_triple_of_mem_affineSpan_pair hi.2 hj.2 hk.2)
  apply fin.subset
  intro x hx
  change ¬ (x ∈ s → ¬ Collinear ℝ ({x,a,b} : Set ℝ²)) at hx
  push Not at hx
  exact ⟨hx.1, hx.2.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) ab⟩

structure Ready (P : Finset ℝ²) (s : Sphere ℝ²) (a b : ℝ²) : Prop where
  gp : InGeneralPosition (P : Set ℝ²)
  unit : s.radius = 1
  left : a ∈ P
  right : b ∈ P
  ne : a ≠ b
  first : a ∈ s
  second : b ∈ s
  only : ∀ x ∈ P, x ∈ s → x = a ∨ x = b

variable {P : Finset ℝ²} {s : Sphere ℝ²} {a b : ℝ²}

private lemma Ready.fresh (h : Ready P s a b) :
    ∀ᶠ x : ℝ² in cofinite, x ∈ s → InGeneralPosition (insert x (P : Set ℝ²)) := by
  have L : ∀ᶠ x : ℝ² in cofinite, ∀ y ∈ P, ∀ z ∈ P, y ≠ z → x ∈ s →
      ¬ Collinear ℝ ({x,y,z} : Set ℝ²) := by
    refine (eventually_all_finset P).mpr fun y _ ↦
      (eventually_all_finset P).mpr fun z _ ↦ ?_
    by_cases e : y = z
    · exact Eventually.of_forall (by simp [e])
    filter_upwards [line_miss s y z e] with x hx using fun _ ↦ hx
  have C : ∀ᶠ x : ℝ² in cofinite, ∀ i ∈ P, ∀ j ∈ P, ∀ k ∈ P, i ≠ j → i ≠ k → j ≠ k →
      x ∈ s → ∀ t : Sphere ℝ², i ∈ t → j ∈ t → k ∈ t → x ∉ t := by
    refine (eventually_all_finset P).mpr fun i hi ↦
      (eventually_all_finset P).mpr fun j hj ↦ (eventually_all_finset P).mpr fun k hk ↦ ?_
    by_cases E : i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ∃ t : Sphere ℝ², i ∈ t ∧ j ∈ t ∧ k ∈ t
    · obtain ⟨ij,ik,jk,t,it,jt,kt⟩ := E
      have st : s ≠ t := by
        rintro rfl
        have := h.only i hi it; have := h.only j hj jt; have := h.only k hk kt; grind
      filter_upwards [miss s t st] with x hx
      intro _ _ _ xs u iu ju ku
      by_cases e : t = u
      · exact e ▸ hx xs
      exact False.elim ((eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two (by simp) e ij
        it jt kt iu ju ku).elim ik.symm jk.symm)
    exact Eventually.of_forall fun _ ij ik jk _ t it jt kt ↦
      False.elim (E ⟨ij,ik,jk,t,it,jt,kt⟩)
  filter_upwards [L,C] with x l f
  intro xs
  constructor
  · intro i hi j hj k hk ij jk ik col
    rcases hi with rfl | hi
    · exact l j (hj.resolve_left ij.symm) k (hk.resolve_left ik.symm) jk xs col
    rcases hj with rfl | hj
    · exact l i hi k (hk.resolve_left jk.symm) ik xs (by rwa [Set.insert_comm] at col)
    rcases hk with rfl | hk
    · exact l i hi j hj ij xs (by convert col using 1; ext; simp; tauto)
    exact h.gp.1 hi hj hk ij jk ik col
  · intro U sub card cos
    by_cases m : x ∈ U
    · have fin := (P.finite_toSet.insert x).subset sub
      have h3 := Set.ncard_sdiff_singleton_add_one m fin
      obtain ⟨i,j,k,hi,hj,hk,ij,ik,jk⟩ := (Set.two_lt_ncard_iff (fin.sdiff (t := {x}))).mp (by omega)
      obtain ⟨t,ht⟩ := cospherical_iff_exists_sphere.mp cos
      exact f i ((sub hi.1).resolve_left hi.2) j ((sub hj.1).resolve_left hj.2)
        k ((sub hk.1).resolve_left hk.2) ij ik jk xs t (ht hi.1) (ht hj.1) (ht hk.1) (ht m)
    exact h.gp.2 U (fun y hy ↦ (sub hy).resolve_left (fun e ↦ m (e ▸ hy))) card cos

private lemma Ready.step (h : Ready P s a b) :
    ∃ (Q : Finset ℝ²) (t : Sphere ℝ²) (x : ℝ²), Ready Q t a x ∧
      Q.card = P.card + 1 ∧ unitCircleCount P + 1 ≤ unitCircleCount Q := by
  have avoid : ∀ᶠ x : ℝ² in cofinite, ∀ y ∈ P, y ≠ a → x ∈ s →
      dist y (a + x - s.center) ≠ 1 := by
    refine (eventually_all_finset P).mpr fun y _ ↦ ?_
    by_cases e : y = a
    · exact Eventually.of_forall (by simp [e])
    let u : Sphere ℝ² := ⟨y + s.center - a, 1⟩
    have ne : s ≠ u := by
      intro eq
      have hu : s.center = y + s.center - a := congrArg Sphere.center eq
      apply e
      linear_combination (norm := module) -hu
    filter_upwards [miss s u ne] with x hx
    intro _ xs he
    apply hx xs
    change dist x (y + s.center - a) = 1
    rw [dist_comm, dist_eq_norm, show y + s.center - a - x = y - (a + x - s.center) by abel,
      ← dist_eq_norm, he]
  have outside : ∀ᶠ x : ℝ² in cofinite, x ∉ P := by
    exact P.finite_toSet.subset (fun _ hx ↦ not_not.mp hx)
  have good := (h.fresh.and avoid).and outside
  obtain ⟨x,xs,hx⟩ := ((circle_inf s h.unit).sdiff good).nonempty
  have ok : (x ∈ s → InGeneralPosition (insert x (P : Set ℝ²))) ∧
      (∀ y ∈ P, y ≠ a → x ∈ s → dist y (a + x - s.center) ≠ 1) := (not_not.mp hx).1
  have xp : x ∉ P := (not_not.mp hx).2
  have ax : a ≠ x := by rintro rfl; exact xp h.left
  have bx : b ≠ x := by rintro rfl; exact xp h.right
  let t : Sphere ℝ² := ⟨a + x - s.center, 1⟩
  refine ⟨insert x P, t, x, ⟨by rw [coe_insert]; exact ok.1 xs, rfl,
    mem_insert_of_mem h.left, mem_insert_self _ _, ax, ?_, ?_, ?_⟩, card_insert_of_notMem xp, ?_⟩
  · change dist a (a + x - s.center) = 1
    rw [dist_eq_norm, show a - (a + x - s.center) = s.center - x by abel, ← dist_eq_norm,
      mem_sphere'.mp xs, h.unit]
  · change dist x (a + x - s.center) = 1
    rw [dist_eq_norm, show x - (a + x - s.center) = s.center - a by abel, ← dist_eq_norm,
      mem_sphere'.mp h.first, h.unit]
  · intro y hy yt
    rcases mem_insert.mp hy with rfl | m
    · exact Or.inr rfl
    exact Or.inl (Classical.byContradiction fun e ↦ ok.2 y m e xs (mem_sphere.mp yt))
  · have old : s ∉ rich P := by
      intro hs
      obtain ⟨i,j,k,hi,hj,hk,ij,ik,jk⟩ :=
        (Set.two_lt_ncard_iff (P.finite_toSet.subset (Set.sep_subset _ (· ∈ s)))).mp hs.2
      have oi := h.only i hi.1 hi.2
      have oj := h.only j hj.1 hj.2
      have ok' := h.only k hk.1 hk.2
      grind
    change (rich P).ncard + 1 ≤ (rich (insert x P)).ncard
    rw [← Set.ncard_insert_of_notMem old (rich_finite P)]
    refine Set.ncard_le_ncard ?_ (rich_finite _)
    rintro u (rfl | hu)
    · refine ⟨h.unit, ?_⟩
      apply (Set.two_lt_ncard_iff ((insert x P).finite_toSet.subset (Set.sep_subset _ _))).mpr
      exact ⟨a,b,x,⟨mem_insert_of_mem h.left,h.first⟩,⟨mem_insert_of_mem h.right,h.second⟩,
        ⟨mem_insert_self _ _,xs⟩,h.ne,ax,bx⟩
    · exact ⟨hu.1, hu.2.trans (Set.ncard_le_ncard (fun _ hz ↦ ⟨mem_insert_of_mem hz.1,hz.2⟩)
        ((insert x P).finite_toSet.subset (Set.sep_subset _ _)))⟩

private lemma grow (n : ℕ) (hn : 5 ≤ n) :
    ∃ (P : Finset ℝ²) (s : Sphere ℝ²) (a b : ℝ²), Ready P s a b ∧
      P.card = n ∧ n - 1 ≤ unitCircleCount P := by
  induction n, hn using Nat.le_induction with
  | base =>
    let s : Sphere ℝ² := ⟨!₂[2,0],1⟩
    have inc (i : Fin 4) : p i ∈ s ↔ i = 0 := by
      rw [mem_sphere, show s.radius = 1 from rfl, ← sq_eq_sq₀ dist_nonneg zero_le_one,
        EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
      fin_cases i <;> norm_num [p, s, Real.dist_eq, sq_abs]
    have qs : q ∈ s := by
      rw [mem_sphere, show s.radius = 1 from rfl, ← sq_eq_sq₀ dist_nonneg zero_le_one,
        EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
      norm_num [q, s, Real.dist_eq, sq_abs]
    refine ⟨insert q (univ.image p), s, p 0, q, ⟨seedFive.2.1, rfl,
      mem_insert_of_mem (mem_image_of_mem p (mem_univ _)), mem_insert_self _ _,
      ?_, (inc 0).mpr rfl, qs, ?_⟩, seedFive.1, seedFive.2.2.ge⟩
    · intro e
      have := congrArg (fun z : ℝ² ↦ z 0) e
      norm_num [p,q] at this
    · intro y hy ys
      rcases mem_insert.mp hy with rfl | m
      · exact Or.inr rfl
      obtain ⟨i,_,rfl⟩ := mem_image.mp m
      exact Or.inl (congrArg p ((inc i).mp ys))
  | succ n hn ih =>
    obtain ⟨P,s,a,b,h,hP,bound⟩ := ih
    obtain ⟨Q,t,x,r,size,more⟩ := h.step
    exact ⟨Q,t,a,x,r,by omega,by omega⟩

theorem linear_lower (n : ℕ) (hn : 4 ≤ n) : n - 1 ≤ gpMax n := by
  have hb : BddAbove {k : ℕ | ∃ P : Finset ℝ², P.card = n ∧
      InGeneralPosition (P : Set ℝ²) ∧ unitCircleCount P = k} := by
    refine ⟨n * (n-1), ?_⟩
    rintro _ ⟨P, rfl, _, rfl⟩
    have := finite_bound P
    omega
  rcases hn.eq_or_lt with rfl | h
  · exact le_trans (by decide : 4 - 1 ≤ (4 : ℕ)) (le_csSup hb four.1)
  obtain ⟨P,s,a,b,r,size,lo⟩ := grow n h
  exact lo.trans (le_csSup hb ⟨P,size,r.gp,rfl⟩)

end Erdos104
#print axioms Erdos104.linear_lower
