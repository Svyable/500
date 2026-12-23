module

public import Erdos589Ratio

/-! Growing alphabets with many highly unbalanced secants, without four on a line. -/

@[expose] public section
open Finset EuclideanGeometry
open scoped Classical
namespace Erdos589

/-- Count unordered triples. The last point lies more than H steps
backwards from the first, in units of the first-to-second gap. -/
noncomputable def longTriples (H : ℕ) (S : Finset ℝ²) :=
  (S.powersetCard 3).filter fun e => ∃ a b c : ℝ², e = {a,b,c} ∧
    ∃ t : ℝ, t < -(H : ℝ) ∧ t • (b - a) + a = c

namespace Cubic

lemma secant {x y z t : ℝ} (h : t * (y-x) + x = z) :
    t * (y^3-x^3) + x^3 = z^3 ↔ z = x ∨ z = y ∨ z = -x-y := by
  have he : t * (y^3-x^3) + x^3 - z^3 = (x-z)*(y-z)*(-x-y-z) := by
    rw [← h]
    ring
  rw [← sub_eq_zero, he, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero,
    sub_eq_zero, or_assoc]
  simp only [eq_comm]

abbrev Idx := Option (Option (Fin 2))

def liftPt (x : ℝ) (p : ℝ²) : Idx → ℝ
  | none => x
  | some none => x^3
  | some (some i) => p i

variable {A : Type} {S : Finset ℝ²} {x : A → ℝ}

abbrev v (x : A → ℝ) (w : A × ↥S) := liftPt (x w.1) w.2.val

lemma inj (hx : Function.Injective x) : Function.Injective (v (S := S) x) := by
  intro a b h
  refine Prod.ext (hx (congrFun h none)) (Subtype.ext ?_)
  ext i
  exact congrFun h (some (some i))

lemma noLine {k : ℕ} (hx : Function.Injective x) (hs : NonCollinearFor k (S : Set ℝ²))
    (hk : 3 ≤ k) (hp : k = 3 → ∀ i, 0 < x i)
    (J : Finset (A × ↥S)) (hc : J.card = k)
    (hl : ∀ a ∈ J, ∀ b ∈ J, a ≠ b → ∀ c ∈ J, ∃ t : ℝ,
      t • (v x b - v x a) + v x a = v x c) : False := by
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (show 1 < J.card by omega)
  have h := hl a ha b hb hab
  by_cases he : a.1 = b.1
  · have he' (w) (hw : w ∈ J) : w.1 = a.1 := by
      obtain ⟨t,ht⟩ := h w hw
      have e : t * (x b.1 - x a.1) + x a.1 = x w.1 := congrFun ht none
      rw [← he, sub_self, mul_zero, zero_add] at e
      exact hx e.symm
    let f := fun w : A × ↥S => w.2.val
    refine hs (J.image f : Set ℝ²) ?_ (finite_toSet _) ?_ ?_
    · intro p hp
      obtain ⟨w,_,rfl⟩ := mem_image.mp (mem_coe.mp hp)
      exact w.2.property
    · rw [Set.ncard_coe_finset, card_image_of_injOn, hc]
      intro u hu w hw heq
      exact Prod.ext ((he' u hu).trans (he' w hw).symm) (Subtype.ext heq)
    · rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨f a, f b - f a, ?_⟩
      intro p hp
      obtain ⟨w,hw,rfl⟩ := mem_image.mp (mem_coe.mp hp)
      obtain ⟨t,ht⟩ := h w hw
      refine ⟨t, ?_⟩
      change f w = t • (f b - f a) + f a
      ext i
      exact (congrFun ht (some (some i))).symm
  · have hn := sub_ne_zero.mpr (hx.ne (Ne.symm he))
    let B : Finset ℝ := if k = 3 then {x a.1, x b.1} else {x a.1, x b.1, -x a.1-x b.1}
    have hb' : B.card < k := by
      have h2 : ( {x a.1, x b.1} : Finset ℝ).card ≤ 2 :=
        (card_insert_le _ _).trans (by simp)
      have h3 : ( {x a.1, x b.1, -x a.1-x b.1} : Finset ℝ).card ≤ 3 :=
        (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))
      unfold B
      split <;> omega
    suffices J.card ≤ B.card by omega
    apply card_le_card_of_injOn (fun w => x w.1)
    · intro w hw
      obtain ⟨t,ht⟩ := h w hw
      have e : t * (x b.1 - x a.1) + x a.1 = x w.1 := congrFun ht none
      have hh := (secant e).mp (congrFun ht (some none))
      by_cases h3 : k = 3
      · simp only [B, h3, ↓reduceIte, mem_coe, mem_insert, mem_singleton]
        rcases hh with e|e|e
        · exact Or.inl e
        · exact Or.inr e
        · linarith [hp h3 a.1,hp h3 b.1,hp h3 w.1]
      · simpa [B,h3] using hh
    · intro u hu w hw heq
      obtain ⟨t,ht⟩ := h u hu
      obtain ⟨s,hs'⟩ := h w hw
      have e : t * (x b.1 - x a.1) + x a.1 = x u.1 := congrFun ht none
      have e' : s * (x b.1 - x a.1) + x a.1 = x w.1 := congrFun hs' none
      have ets := mul_right_cancel₀ hn (add_right_cancel (e.trans (heq.trans e'.symm)))
      exact inj hx (ht.symm.trans (ets ▸ hs'))

variable {P : (Idx → ℝ) →ₗ[ℝ] ℝ²} {F : (A × ↥S) ↪ ℝ²}

lemma projected [Fintype A] {k : ℕ} (hx : Function.Injective x)
    (hs : NonCollinearFor k (S : Set ℝ²)) (hk : 3 ≤ k) (hp : k = 3 → ∀ i, 0 < x i)
    (hr : ∀ a b c, a ≠ b → ∀ t : ℝ,
      t • (F b - F a) + F a = F c → t • (v x b - v x a) + v x a = v x c) :
    NonCollinearFor k (univ.map F : Set ℝ²) := by
    intro A ha hfin hc hcol
    have hsub : hfin.toFinset ⊆ univ.map F :=
      fun _ h => mem_coe.mp (ha (hfin.mem_toFinset.mp h))
    obtain ⟨J, _, hJ⟩ := subset_map_iff.mp hsub
    rw [Set.ncard_eq_toFinset_card A hfin, hJ, card_map] at hc
    have hm (w) (hw : w ∈ J) : F w ∈ A :=
      hfin.mem_toFinset.mp (by rw [hJ]; exact mem_map_of_mem _ hw)
    apply noLine hx hs hk hp J hc
    intro a ha' b hb' hab c hc'
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp
      (hcol.mem_affineSpan_of_mem_of_ne (hm a ha') (hm b hb') (hm c hc') (F.injective.ne hab))
    rw [AffineMap.lineMap_apply_module'] at ht
    exact ⟨t, hr a b c hab t ht⟩

lemma fiberCap [Fintype A] {b : ℕ} (hb : Capped S b)
    (hf : ∀ w, F w = P (v x w)) (J : Finset (A × ↥S))
    (hj : NonCollinearFor 3 (J.map F : Set ℝ²)) :
    J.card ≤ Fintype.card A * b := by
  have key (i : A) : (J.filter fun w => w.1 = i).card ≤ b := by
    let K := J.filter fun w => w.1 = i
    let f := fun w : A × ↥S => w.2.val
    have hi : Set.InjOn f (K : Set (A × ↥S)) := by
      intro u hu w hw he
      exact Prod.ext (((mem_filter.mp hu).2).trans (mem_filter.mp hw).2.symm)
        (Subtype.ext he)
    change K.card ≤ b
    rw [← card_image_of_injOn hi]
    apply hb
    · intro p hp
      obtain ⟨w,_,rfl⟩ := mem_image.mp hp
      exact w.2.property
    intro T ht hfin hc hcol
    let L := fun p : ℝ² => P (liftPt (x i) p)
    have lift (p) (hp : p ∈ T) : ∃ w ∈ J, f w = p ∧ F w = L p := by
      obtain ⟨w,hw,rfl⟩ := mem_image.mp (mem_coe.mp (ht hp))
      refine ⟨w,(mem_filter.mp hw).1,rfl,?_⟩
      rw [hf]
      simp only [L, v, f, (mem_filter.mp hw).2]
    refine hj (L '' T) ?_ (hfin.image L) ?_ ?_
    · rintro _ ⟨p,hp,rfl⟩
      obtain ⟨w,hw,_,e⟩ := lift p hp
      exact mem_coe.mpr (mem_map.mpr ⟨w,hw,e⟩)
    · refine (Set.InjOn.ncard_image (f := L) (s := T) ?_).trans hc
      intro p hp q hq he
      obtain ⟨u,_,rfl,eu⟩ := lift p hp
      obtain ⟨w,_,rfl,ew⟩ := lift q hq
      exact congrArg f (F.injective (eu.trans (he.trans ew.symm)))
    · rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol ⊢
      obtain ⟨p,d,hd⟩ := hcol
      refine ⟨L p,P (liftPt 0 d),?_⟩
      rintro _ ⟨q,hq,rfl⟩
      obtain ⟨t,ht'⟩ := hd q hq
      change q = t • d + p at ht'
      refine ⟨t, ?_⟩
      change P (liftPt (x i) q) = t • P (liftPt 0 d) + P (liftPt (x i) p)
      rw [← map_smul, ← map_add, ht']
      congr 1
      funext j
      rcases j with _|(_|j) <;> simp [liftPt]
  rw [card_eq_sum_card_fiberwise (t := univ) (f := Prod.fst) (fun _ _ => mem_univ _)]
  simpa using sum_le_card_nsmul univ (fun i => (J.filter fun w => w.1 = i).card)
    b (fun i _ => key i)

variable {m : ℕ}

def gap (H m : ℕ) := 2 * m * H + 1

def label (H : ℕ) (i : Fin (4*m)) : ℤ :=
  if i.val < 2*m then (gap H m : ℤ) + i.val
  else -(2 * (gap H m : ℤ) + m + (i.val : ℤ) - 2*m)

lemma label_inj (H : ℕ) : Function.Injective (fun i : Fin (4*m) => (label H i : ℝ)) := by
  intro i j he
  have e := Int.cast_injective (α := ℝ) he
  apply Fin.ext
  have : 0 < gap H m := Nat.succ_pos _
  unfold label at e
  split_ifs at e <;> omega

def left (i : Fin m) : Fin (4*m) := ⟨i.val, by omega⟩
def right (i : Fin m) : Fin (4*m) := ⟨m+i.val, by omega⟩
def back (i j : Fin m) : Fin (4*m) := ⟨2*m+i.val+j.val, by omega⟩

lemma long (H : ℕ) (i j : Fin m) (p : ℝ²) :
    ∃ t : ℝ, t < -(H : ℝ) ∧
      t • (liftPt (label H (right j)) p - liftPt (label H (left i)) p)
      + liftPt (label H (left i)) p = liftPt (label H (back i j)) p := by
  let a := (label H (left i) : ℝ)
  let b := (label H (right j) : ℝ)
  let c := (label H (back i j) : ℝ)
  have ea : a = gap H m + (i.val : ℝ) := by
    simp [a, label, left, show i.val < 2*m by omega]
  have eb : b = gap H m + ((m : ℝ) + j.val) := by
    simp [b, label, right, show m+j.val < 2*m by omega]
  have ec : c = -a-b := by
    rw [ea, eb]
    simp [c, label, back, show ¬ 2*m+i.val+j.val < 2*m by omega]
    ring
  have hi : (i.val : ℝ) < m := by exact_mod_cast i.isLt
  have hj : (j.val : ℝ) < m := by exact_mod_cast j.isLt
  have hab : 0 < b-a := by rw [ea, eb]; linarith [Nat.cast_nonneg (α := ℝ) j.val]
  let t := (c-a)/(b-a)
  have et : t * (b-a) + a = c := by unfold t; rw [ div_mul_cancel₀ _ hab.ne', sub_add_cancel]
  refine ⟨t, (div_lt_iff₀ hab).mpr ?_, ?_⟩
  · rw [ec, ea, eb]
    simp only [gap, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    nlinarith [Nat.cast_nonneg (α := ℝ) i.val, Nat.cast_nonneg (α := ℝ) j.val,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) H) (Nat.cast_nonneg (α := ℝ) i.val),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) H) (Nat.cast_nonneg (α := ℝ) m),
      mul_le_mul_of_nonneg_left hj.le (Nat.cast_nonneg (α := ℝ) H)]
  · funext k
    rcases k with _|(_|k)
    · exact et
    · exact (secant et).mpr (Or.inr (Or.inr ec))
    · simp [liftPt]

abbrev Words (m : ℕ) (S : Finset ℝ²) := Fin (4*m) × ↥S

lemma many {G : Words m S ↪ ℝ²} {H : ℕ}
    (hg : ∀ w, G w = P (v (fun i => (label H i : ℝ)) w)) :
    m*m*S.card ≤ (longTriples H (univ.map G)).card := by
  let E := fun u : Fin m × Fin m × ↥S =>
    ({G (left u.1,u.2.2),G (right u.2.1,u.2.2),G (back u.1 u.2.1,u.2.2)} : Finset ℝ²)
  rw [mul_assoc, show m * (m * S.card) = (univ : Finset (Fin m × Fin m × ↥S)).card by simp]
  apply card_le_card_of_injOn E
  · rintro ⟨i,j,p⟩ _
    have h₁ : left i ≠ right j := by simp only [left,right, ne_eq, Fin.mk.injEq]; omega
    have h₂ : left i ≠ back i j := by simp only [left,back, ne_eq, Fin.mk.injEq]; omega
    have h₃ : right j ≠ back i j := by simp only [right,back, ne_eq, Fin.mk.injEq]; omega
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,?_⟩,G (left i,p),G (right j,p),
      G (back i j,p),rfl,?_⟩
    · simp [E, insert_subset_iff]
    · simp [E, G.injective.eq_iff, h₁, h₂, h₃]
    obtain ⟨t,ht,he⟩ := long H i j p.val
    refine ⟨t,ht,?_⟩
    rw [hg,hg,hg,← map_sub,← map_smul,← map_add]
    exact congrArg P he
  · rintro ⟨i,j,p⟩ _ ⟨u,w,q⟩ _ he
    have ha : G (left i,p) ∈ E (u,w,q) := he ▸ (show G (left i,p) ∈ E (i,j,p) by simp [E])
    have hb : G (right j,p) ∈ E (u,w,q) := he ▸ (show G (right j,p) ∈ E (i,j,p) by simp [E])
    simp only [E, mem_insert, mem_singleton, G.injective.eq_iff, Prod.mk.injEq,
      left, right, back, Fin.mk.injEq] at ha hb
    have e : p = q := by tauto
    exact Prod.ext (Fin.ext (by dsimp; omega)) (Prod.ext (Fin.ext (by dsimp; omega)) e)

end Cubic
open Erdos589.Cubic

/-- A large general-position subset survives on the positive branch. -/
def Retains (S T : Finset ℝ²) (m : ℕ) : Prop :=
  ∀ I ⊆ S, NonCollinearFor 3 (I : Set ℝ²) →
    ∃ J ⊆ T, J.card = 2*m*I.card ∧ NonCollinearFor 3 (J : Set ℝ²)

/-- Tensor an arbitrary configuration with the cubic alphabet. The general
position fraction does not increase, even when H is chosen after m. -/
theorem cubic_nested {R S : Finset ℝ²} {b : ℕ}
    (hs : NonCollinearFor 4 (S : Set ℝ²)) (hb : Capped S b) (hR : R ⊆ S) (m H : ℕ) :
    ∃ T : Finset ℝ², T.card = 4*m*S.card ∧ NonCollinearFor 4 (T : Set ℝ²) ∧
      Capped T (4*m*b) ∧ Retains S T m ∧ ∃ U ⊆ T, U.card = 4*m*R.card ∧ m*m*R.card ≤ (longTriples H U).card := by
  let x := fun i : Fin (4*m) => (label H i : ℝ)
  have hx : Function.Injective x := label_inj H
  obtain ⟨P,_,hi,hr⟩ := project (v (S := S) x) (inj hx)
  let F : Words m S ↪ ℝ² := ⟨fun w => P (v x w),hi⟩
  refine ⟨univ.map F, by simp [Words], ?_, ?_, ?_, ?_⟩
  · exact projected hx hs (by decide) (fun h => by contradiction) hr
  · intro I hI hnc
    obtain ⟨J, _, rfl⟩ := subset_map_iff.mp hI
    rw [card_map]
    simpa using fiberCap (P := P) (x := x) (F := F) hb (fun _ => rfl) J hnc

  · intro I hI h3
    let j : Fin (2*m) → Fin (4*m) := fun i => ⟨i.val, by omega⟩
    have hj : Function.Injective j := fun _ _ he => Fin.ext (congrArg (fun i : Fin (4*m) => i.val) he)
    let e : (Fin (2*m) × ↥I) ↪ Words m S :=
      ⟨fun w => (j w.1,⟨w.2.val,hI w.2.property⟩), by
        intro a b he
        exact Prod.ext (hj (congrArg (fun t : Words m S => t.1) he))
          (Subtype.ext (congrArg (fun t : Words m S => t.2.val) he))⟩
    refine ⟨univ.map (e.trans F),?_,by simp,?_⟩
    · intro y hy
      obtain ⟨w,_,rfl⟩ := mem_map.mp hy
      exact mem_map_of_mem F (mem_univ (e w))
    apply projected (hx.comp hj) h3 le_rfl
    · intro _ i
      change (0 : ℝ) < (label H (j i) : ℝ)
      simp only [label, j, i.isLt, ↓reduceIte, gap]
      positivity
    · intro a b c hab t h
      exact hr (e a) (e b) (e c) (e.injective.ne hab) t h
  · let e : Words m R ↪ Words m S :=
      ⟨fun w => (w.1,⟨w.2.val,hR w.2.property⟩), by
        intro a b he
        exact Prod.ext (congrArg (fun t : Words m S => t.1) he)
          (Subtype.ext (congrArg (fun t : Words m S => t.2.val) he))⟩
    refine ⟨univ.map (e.trans F),?_,by simp [Words],many (P := P) (fun _ => rfl)⟩
    intro y hy
    obtain ⟨w,_,rfl⟩ := mem_map.mp hy
    exact mem_map_of_mem F (mem_univ (e w))

theorem cubic_product {S : Finset ℝ²} {b : ℕ}
    (hs : NonCollinearFor 4 (S : Set ℝ²)) (hb : Capped S b) (m H : ℕ) :
    ∃ T : Finset ℝ², T.card = 4*m*S.card ∧ NonCollinearFor 4 (T : Set ℝ²) ∧
      Capped T (4*m*b) ∧ Retains S T m ∧ m*m*S.card ≤ (longTriples H T).card := by
  obtain ⟨T,ht,h4,hb',hkeep,U,hu,hc,hl⟩ := cubic_nested hs hb (Subset.refl S) m H
  rw [eq_of_subset_of_card_le hu (ht.trans hc.symm).le] at hl
  exact ⟨T,ht,h4,hb',hkeep,hl⟩

open Filter Combinatorics

/-- Fixed density version, uniform in the requested gap ratio and valid
at every sufficiently large size. The coefficient depends on ε. -/
theorem dense_long_triples {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ H : ℕ, ∃ T : Finset ℝ²,
      T.card = n ∧ NonCollinearFor 4 (T : Set ℝ²) ∧
      (∀ I ⊆ T, NonCollinearFor 3 (I : Set ℝ²) → (I.card : ℝ) < ε * n) ∧
      n^2 ≤ C * (longTriples H T).card := by
  let d : ℕ := 3 ^ ack 12 (3 + ⌈1 / (ε / 4 / 3)⌉₊)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨S,hs,_,h4,hsmall⟩ := density_configuration (n := 2*d) (by decide : 2 ≤ 3)
    (show 0 < ε / 4 by positivity) (by change d ≤ 2*d; omega)
  obtain ⟨R,hR,hr⟩ := exists_subset_card_eq (show d ≤ S.card by omega)
  let b := ⌊ε / 4 * ((2*d : ℕ) : ℝ)⌋₊
  have hb : Capped S b := fun I hI hnc => Nat.le_floor (hsmall I hI hnc).le
  have hb' : (b : ℝ) ≤ ε / 4 * ((2*d : ℕ) : ℝ) := Nat.floor_le (by positivity)
  refine ⟨64*d,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (8*d)] with n hn
  intro H
  let m := n / (8*d) + 1
  have h₁ : n ≤ 4*m*(2*d) := by
    have h := Nat.mod_lt n (show 0 < 8*d by positivity)
    have e := Nat.mod_add_div n (8*d)
    rw [show 4*m*(2*d) = 8*d + 8*d*(n/(8*d)) by unfold m; ring]
    omega
  have h₂ : 4*m*d ≤ n := by
    have h := Nat.div_mul_le_self n (8*d)
    unfold m
    nlinarith
  obtain ⟨V,hv,hv4,hcap,_,U,hu,uc,hl⟩ := cubic_nested h4 hb hR m H
  rw [hr] at uc hl
  rw [hs] at hv
  obtain ⟨T,hut,htv,ht⟩ := exists_subsuperset_card_eq hu (uc.trans_le h₂) (h₁.trans_eq hv.symm)
  refine ⟨T,ht,fun A ha => hv4 A (ha.trans (coe_subset.mpr htv)),?_,?_⟩
  · intro I hi hnc
    have hle : (I.card : ℝ) ≤ ↑(4*m*b : ℕ) := by exact_mod_cast hcap I (hi.trans htv) hnc
    have hh : ((4*m*d : ℕ) : ℝ) ≤ n := by exact_mod_cast h₂
    have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    push_cast at hh hle hb'
    calc
      _ ≤ _ := hle
      _ ≤ 4*(m : ℝ) * (ε/4 * (2*d)) := by gcongr
      _ = ε / 2 * (4*m*d) := by ring
      _ ≤ ε / 2 * n := by gcongr
      _ < ε * n := by nlinarith
  · have hlt : longTriples H U ⊆ longTriples H T := by
      intro e he
      obtain ⟨hsub,hc⟩ := mem_powersetCard.mp (mem_filter.mp he).1
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hsub.trans hut,hc⟩,(mem_filter.mp he).2⟩
    calc
      _ ≤ (4*m*(2*d))^2 := by gcongr
      _ = 64*d*(m*m*d) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (hl.trans (card_le_card hlt))

#print axioms cubic_product
#print axioms dense_long_triples

end Erdos589
