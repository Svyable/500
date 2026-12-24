module

public import Erdos589Cubic
public import Erdos589Escape

/-! Sparse linear certificates for the planar extremum in Erdős 589. -/

@[expose] public section
open Finset Module EuclideanGeometry Filter Asymptotics
open scoped Classical

namespace Erdos589.Linear

variable {n : ℕ}

abbrev Row (n : ℕ) := Fin n × Fin n × Fin n
abbrev Height (n : ℕ) := Fin n → ℝ

/-- The signed area equation with fixed abscissae. -/
def rule (x y : Height n) (e : Row n) : Prop :=
  (x e.2.1 - x e.1) * (y e.2.2 - y e.1) =
  (x e.2.2 - x e.1) * (y e.2.1 - y e.1)

def solutions (x : Height n) (E : Finset (Row n)) : Submodule ℝ (Height n) where
  carrier := {y | ∀ e ∈ E, rule x y e}
  zero_mem' := by intro e _; simp [rule]
  add_mem' := by
    intro y z hy hz e he
    have h := hy e he
    have g := hz e he
    simp only [rule,Pi.add_apply] at h g ⊢
    linear_combination h + g
  smul_mem' := by
    intro r y hy e he
    have h := hy e he
    simp only [rule,Pi.smul_apply,smul_eq_mul] at h ⊢
    linear_combination r * h

def closure (x : Height n) (E : Finset (Row n)) (e : Row n) :=
  ∀ y ∈ solutions x E, rule x y e

def Flat (R : Row n → Prop) (J : Finset (Fin n)) : Prop :=
  ∀ a ∈ J, ∀ b ∈ J, ∀ c ∈ J, R (a,b,c)

def Avoids (R : Row n → Prop) (k : ℕ) (I : Finset (Fin n)) : Prop :=
  ∀ J ⊆ I, J.card = k → ¬ Flat R J

/-- The numerical upper bound is only tested after taking linear closure. -/
def Certificate (n : ℕ) (b : ℝ) : Prop :=
  ∃ (x : Height n) (E : Finset (Row n)), Function.Injective x ∧ E.card + 3 ≤ n ∧
    Avoids (closure x E) 4 univ ∧
    ∀ I, Avoids (closure x E) 3 I → (I.card : ℝ) ≤ b

variable {x : Height n} {E : Finset (Row n)}

lemma ones (x : Height n) (E : Finset (Row n)) : (fun _ => (1 : ℝ)) ∈ solutions x E := by
  intro e _
  simp [rule]

lemma self (x : Height n) (E : Finset (Row n)) : x ∈ solutions x E := by
  intro e _
  exact mul_comm _ _

/-- Pinning two heights removes translation and shear. A third degree
of freedom must survive or every vertex lies on the same line. -/
lemma rank_three (hn : 4 ≤ n) (hx : Function.Injective x)
    (h4 : Avoids (closure x E) 4 univ) :
    3 ≤ finrank ℝ (solutions x E) := by
  obtain ⟨a,_,b,_,hab⟩ := one_lt_card.mp
    (show 1 < (univ : Finset (Fin n)).card by simp; omega)
  let W := solutions x E
  let A := W ⊓ LinearMap.ker (LinearMap.proj a : Height n →ₗ[ℝ] ℝ)
  let B := A ⊓ LinearMap.ker (LinearMap.proj b : Height n →ₗ[ℝ] ℝ)
  have h₁ : A < W := by
    refine lt_of_le_not_ge inf_le_left ?_
    intro h
    have he : (1 : ℝ) = 0 := (h (ones x E)).2
    exact one_ne_zero he
  have h₂ : B < A := by
    refine lt_of_le_not_ge inf_le_left ?_
    intro h
    have h' : x - x a • (fun _ => (1 : ℝ)) ∈ A :=
      ⟨W.sub_mem (self x E) (W.smul_mem _ (ones x E)),by simp⟩
    have he : x b - x a * 1 = 0 := (h h').2
    exact hab (hx (by linarith))
  have h₃ : ⊥ < B := by
    refine lt_of_le_not_ge bot_le ?_
    intro h
    obtain ⟨J,hJ,hc⟩ := exists_subset_card_eq
      (show 4 ≤ (univ : Finset (Fin n)).card by simpa)
    apply h4 J hJ hc
    intro i _ j _ k _ y hy
    let r := (y b - y a) / (x b - x a)
    have hr : r * (x b - x a) = y b - y a :=
      div_mul_cancel₀ _ (sub_ne_zero.mpr (hx.ne hab.symm))
    let z := y - r • x - (y a - r*x a) • (fun _ => (1 : ℝ))
    have hz : z ∈ B := by
      refine ⟨⟨W.sub_mem (W.sub_mem hy (W.smul_mem _ (self x E)))
        (W.smul_mem _ (ones x E)),?_⟩,?_⟩
      · simp [z]
      · change y b - r*x b - (y a-r*x a)*1 = 0
        linear_combination -hr
    have he : z = 0 := h hz
    let d := y a-r*x a
    have form (i) : y i = r*x i + d := by
      unfold d
      have hh : y i - r*x i - (y a-r*x a)*1 = 0 := congrFun he i
      linarith
    simp only [rule,form]
    ring
  have l₁ := Submodule.finrank_lt_finrank_of_lt h₁
  have l₂ := Submodule.finrank_lt_finrank_of_lt h₂
  have l₃ := Submodule.finrank_lt_finrank_of_lt h₃
  change 3 ≤ finrank ℝ W
  omega

lemma sol_insert (e : Row n) (y : Height n) :
    y ∈ solutions x (insert e E) ↔ rule x y e ∧ y ∈ solutions x E := by
  change (∀ r ∈ insert e E, rule x y r) ↔ rule x y e ∧ ∀ r ∈ E, rule x y r
  simp

lemma sparse (x : Height n) (D : Finset (Row n)) :
    ∃ E ⊆ D, solutions x E = solutions x D ∧ E.card + finrank ℝ (solutions x D) ≤ n := by
  induction D using Finset.induction_on with
  | empty =>
    refine ⟨∅,Subset.rfl,rfl,?_⟩
    simpa [Height,finrank_pi] using (solutions x ∅).finrank_le
  | @insert e D _ ih =>
    obtain ⟨E,hs,he,hc⟩ := ih
    by_cases h : solutions x (insert e D) = solutions x D
    · exact ⟨E,hs.trans (subset_insert _ _),he.trans h.symm,by rwa [h]⟩
    have hl : solutions x (insert e D) < solutions x D :=
      lt_of_le_of_ne (fun _ hy => (sol_insert _ _ |>.mp hy).2) h
    have := Submodule.finrank_lt_finrank_of_lt hl
    refine ⟨insert e E,insert_subset_insert e hs,?_,by have := card_insert_le e E; omega⟩
    ext y
    rw [sol_insert,sol_insert,he]

/-- Each unforced triple may have a different witness. A single projection
retains all those witnesses without losing a forced incidence. -/
theorem simultaneous (x : Height n) (E : Finset (Row n)) :
    ∃ y : Height n, ∀ e, rule x y e ↔ closure x E e := by
  have witness (e : Row n) : ∃ y ∈ solutions x E, rule x y e → closure x E e := by
    by_cases h : closure x E e
    · exact ⟨0,Submodule.zero_mem _,fun _ => h⟩
    unfold closure at h
    push Not at h
    obtain ⟨y,hy,he⟩ := h
    exact ⟨y,hy,fun h' => (he h').elim⟩
  choose f hf hw using witness
  let v (a : Fin n) := fun e => f e a
  let D (e : Row n) := (x e.2.1 - x e.1) • (v e.2.2 - v e.1) -
    (x e.2.2 - x e.1) • (v e.2.1 - v e.1)
  obtain ⟨p,hp,_⟩ := separate (univ.image D)
  refine ⟨fun i => p (v i),fun e => ?_⟩
  have hd (r) : D e r = 0 ↔ rule x (f r) e := sub_eq_zero
  have he : p (D e) = 0 ↔ rule x (fun i => p (v i)) e := by
    simp [D,rule,sub_eq_zero]
  rw [← he]
  exact ⟨fun h => hw e ((hd e).mp (congrFun (hp _ (mem_image.mpr ⟨e,mem_univ _,rfl⟩) h) e)),
    fun h => by rw [show D e = 0 from funext fun r => (hd r).mpr (h _ (hf r)),map_zero]⟩

def On (F : Fin n ↪ ℝ²) (e : Row n) : Prop :=
  e.1 = e.2.1 ∨ ∃ t : ℝ, t • (F e.2.1 - F e.1) + F e.1 = F e.2.2

lemma avoid_iff (F : Fin n ↪ ℝ²) (I : Finset (Fin n)) {k : ℕ} (hk : 2 ≤ k) :
    Avoids (On F) k I ↔ NonCollinearFor k (I.map F : Set ℝ²) := by
  constructor
  · intro h A ha hf hc hcol
    have hs : hf.toFinset ⊆ I.map F := fun _ hz => mem_coe.mp (ha (hf.mem_toFinset.mp hz))
    obtain ⟨J,hJ,he⟩ := subset_map_iff.mp hs
    rw [Set.ncard_eq_toFinset_card A hf,he,card_map] at hc
    apply h J hJ hc
    have hm (i) (hi : i ∈ J) : F i ∈ A :=
      hf.mem_toFinset.mp (by rw [he]; exact mem_map_of_mem _ hi)
    intro a ha' b hb c hcc
    by_cases hab : a = b
    · exact Or.inl hab
    obtain ⟨t,ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp
      (hcol.mem_affineSpan_of_mem_of_ne (hm a ha') (hm b hb) (hm c hcc) (F.injective.ne hab))
    rw [AffineMap.lineMap_apply_module'] at ht
    exact Or.inr ⟨t,ht⟩
  · intro h J hj hc hflat
    obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (show 1 < J.card by omega)
    apply h (J.map F) (coe_subset.mpr (map_subset_map.mpr hj)) (finite_toSet _)
      (by rw [Set.ncard_coe_finset,card_map,hc])
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨F a,F b - F a,?_⟩
    intro p hp
    obtain ⟨w,hw,rfl⟩ := mem_map.mp (mem_coe.mp hp)
    obtain ⟨t,ht⟩ := (hflat a ha b hb w hw).resolve_left hab
    exact ⟨t,ht.symm⟩

lemma ratio {a b c : Fin n} (hx : Function.Injective x) (hab : a ≠ b) {y : Height n}
    (h : rule x y (a,b,c)) :
    (x c-x a)/(x b-x a) * (y b-y a) + y a = y c := by
  have hn := sub_ne_zero.mpr (hx.ne hab.symm)
  rw [div_mul_eq_mul_div,← eq_sub_iff_add_eq,div_eq_iff hn,mul_comm (y c-y a)]
  exact h.symm

theorem realize (hx : Function.Injective x) (E : Finset (Row n)) :
    ∃ F : Fin n ↪ ℝ², closure x E = On F := by
  obtain ⟨y,hy⟩ := simultaneous x E
  let F : Fin n ↪ ℝ² := ⟨fun a => WithLp.toLp 2 ![x a,y a],
    fun _ _ h => hx (congrArg (fun q : ℝ² => q 0) h)⟩
  refine ⟨F,?_⟩
  funext ⟨a,b,c⟩
  apply propext
  rw [← hy]
  by_cases hab : a = b
  · simp [rule,On,hab]
  constructor
  · intro h
    refine Or.inr ⟨(x c-x a)/(x b-x a),?_⟩
    ext i
    fin_cases i
    · exact ratio (c := c) hx hab (y := x) (self x {(a,b,c)} _ (mem_singleton_self _))
    · exact ratio (c := c) (y := y) hx hab h
  · intro h
    obtain ⟨t,ht⟩ := h.resolve_left hab
    have h₀ : t * (x b-x a) + x a = x c := congrArg (fun q : ℝ² => q 0) ht
    have h₁ : t * (y b-y a) + y a = y c := congrArg (fun q : ℝ² => q 1) ht
    simp only [rule,← h₀,← h₁]
    ring

theorem encode (F : Fin n ↪ ℝ²) :
    ∃ x : Height n, Function.Injective x ∧ ∃ D, closure x D = On F := by
  let v (a : Fin n) := fun i => F a i
  obtain ⟨p,hp,_⟩ := separate (univ.image (fun ab : Fin n × Fin n => v ab.1 - v ab.2))
  let x (a) := p (v a)
  have hx : Function.Injective x := by
    intro a b h
    have he := sub_eq_zero.mp (hp _ (mem_image.mpr ⟨(a,b),mem_univ _,rfl⟩)
      (by change p (v a - v b) = 0; rw [map_sub,sub_eq_zero]; exact h))
    exact F.injective (by ext i; exact congrFun he i)
  let D := univ.filter (On F)
  have sol (i) : (fun a => F a i) ∈ solutions x D := by
    rintro ⟨a,b,c⟩ he
    rcases (mem_filter.mp he).2 with hab | ⟨t,ht⟩
    · change a = b at hab
      simp [rule,hab]
    have hv : t • (v b - v a) + v a = v c := funext fun j =>
      congrArg (fun q : ℝ² => q j) ht
    have h₀ : t * (x b-x a) + x a = x c := by
      simpa [x] using congrArg p hv
    have h₁ : t * (F b i-F a i) + F a i = F c i := congrFun hv i
    simp only [rule,← h₀,← h₁]
    ring
  refine ⟨x,hx,D,?_⟩
  funext ⟨a,b,c⟩
  apply propext
  constructor
  · intro h
    by_cases hab : a = b
    · exact Or.inl hab
    refine Or.inr ⟨(x c-x a)/(x b-x a),?_⟩
    ext i
    exact ratio (c := c) (y := fun z => F z i) hx hab (h _ (sol i))
  · intro h y hy
    exact hy _ (mem_filter.mpr ⟨mem_univ _,h⟩)


theorem certificate_iff (hn : 4 ≤ n) (b : ℝ) :
    Certificate n b ↔ (g n : ℝ) ≤ b := by
  let A : Set ℕ := {m | m ≤ n ∧ ∀ U : Finset ℝ², U.card = n →
    NonCollinearFor 4 (U : Set ℝ²) →
    ∃ I ⊆ U, I.card = m ∧ NonCollinearFor 3 (I : Set ℝ²)}
  have hb : BddAbove A := ⟨n,fun _ h => h.1⟩
  constructor
  · rintro ⟨x,E,hx,_,h4,cap⟩
    obtain ⟨F,he⟩ := realize hx E
    rw [he] at h4 cap
    have ha : A.Nonempty := by
      refine ⟨0,Nat.zero_le _,fun U _ _ => ⟨∅,empty_subset _,rfl,?_⟩⟩
      intro B hB _ hc
      have he' : B = ∅ := Set.eq_empty_of_subset_empty (by simpa using hB)
      simp [he'] at hc
    have hg : g n ∈ A := Nat.sSup_mem ha hb
    obtain ⟨I,hi,hc,h3⟩ := hg.2 (univ.map F) (by simp)
      ((avoid_iff F _ (by decide : 2 ≤ 4)).mp h4)
    obtain ⟨J,_,rfl⟩ := subset_map_iff.mp hi
    rw [card_map] at hc
    rw [← hc]
    exact cap J ((avoid_iff F _ (by decide : 2 ≤ 3)).mpr h3)
  intro hg
  by_cases h : n ≤ g n
  · let x : Height n := fun i => i.val
    have hx : Function.Injective x := fun i j he =>
      Fin.ext (Nat.cast_injective (R := ℝ) he)
    refine ⟨x,∅,hx,by simp; omega,?_,fun I _ =>
      (Nat.cast_le.mpr ((card_le_univ I).trans (by simpa using h))).trans hg⟩
    intro J _ hc hf
    obtain ⟨a,b',c,d,hab,hac,_,hbc,_,_,rfl⟩ := card_eq_four.mp hc
    have he := hf a (by simp) b' (by simp) c (by simp)
      (fun i => if i = c then (1 : ℝ) else 0) (by intro e he; simp at he)
    simp [rule,hac,hbc,sub_eq_zero,hx.eq_iff,hab.symm] at he
  have ex : ∃ S : Finset ℝ², S.card = n ∧ NonCollinearFor 4 (S : Set ℝ²) ∧ Capped S (g n) := by
    by_contra hex
    have hmem : g n + 1 ∈ A := by
      refine ⟨by omega,?_⟩
      intro S hs h4
      have hbad : ¬ Capped S (g n) := fun hh => hex ⟨S,hs,h4,hh⟩
      unfold Capped at hbad
      push Not at hbad
      obtain ⟨I,hi,h3,hl⟩ := hbad
      obtain ⟨J,hj,hc⟩ := exists_subset_card_eq (show g n + 1 ≤ I.card by omega)
      exact ⟨J,hj.trans hi,hc,fun B hB => h3 B (hB.trans (coe_subset.mpr hj))⟩
    exact (Nat.not_succ_le_self (g n)) (le_csSup hb hmem)
  obtain ⟨S,hs,h4,cap⟩ := ex
  obtain ⟨F,rfl⟩ := Function.Embedding.exists_of_card_eq_finset
    ((Fintype.card_fin n).trans hs.symm)
  obtain ⟨x,hx,D,hd⟩ := encode F
  obtain ⟨E,_,he,hc⟩ := sparse x D
  have h' := (avoid_iff F univ (by decide : 2 ≤ 4)).mpr h4
  rw [← hd] at h'
  have hr := rank_three hn hx h'
  have he' : closure x E = closure x D := by unfold closure; rw [he]
  refine ⟨x,E,hx,by omega,he'.symm ▸ h',?_⟩
  rw [he',hd]
  intro I hi
  have hle := cap (I.map F) (map_subset_map.mpr (subset_univ _))
    ((avoid_iff F I (by decide : 2 ≤ 3)).mp hi)
  rw [card_map] at hle
  exact (Nat.cast_le.mpr hle).trans hg

theorem bigO_iff (f : ℕ → ℝ) :
    ((fun n => (g n : ℝ)) =O[atTop] f) ↔
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, Certificate n (C * ‖f n‖) := by
  constructor
  · intro h
    obtain ⟨C,hC,hb⟩ := h.exists_pos
    refine ⟨C,hC,?_⟩
    filter_upwards [eventually_ge_atTop 4,hb.bound] with n hn h'
    rw [certificate_iff hn]
    rwa [Real.norm_of_nonneg (Nat.cast_nonneg _)] at h'
  · rintro ⟨C,_,h⟩
    refine isBigO_iff.mpr ⟨C,?_⟩
    filter_upwards [eventually_ge_atTop 4,h] with n hn h'
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact (certificate_iff hn _).mp h'

theorem matching_iff :
    ((fun n => (g n : ℝ)) =Θ[atTop] (fun n : ℕ => Real.sqrt ((n : ℝ) * Real.log n))) ↔
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
        Certificate n (C * Real.sqrt ((n : ℝ) * Real.log n)) := by
  have h := bigO_iff (fun n : ℕ => Real.sqrt ((n : ℝ) * Real.log n))
  simp only [Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h
  exact ⟨fun ht => h.mp ht.1,fun hc => ⟨h.mpr hc,erdos_589.variants.furedi_lower_bound⟩⟩

noncomputable def triples (R : Row n → Prop) (U : Finset (Fin n)) :=
  (U.powersetCard 3).filter (Flat R)

/-- Reverse alteration on *each* restriction, with no geometric hypothesis. -/
lemma pressure {R : Row n → Prop} {t : ℕ} (ht : 2 ≤ t)
    (h : ∀ I, Avoids R 3 I → I.card < t) (U : Finset (Fin n)) (hu : 2*t ≤ U.card) :
    U.card^3 ≤ 8*t^2*(triples R U).card := by
  let B := triples R U
  have hm : t * U.card.choose (2*t) ≤ B.card * (U.card-3).choose (2*t-3) := by
    by_contra! hl
    have hcost : B.card * (U.card-3).choose (2*t-3) +
        (∅ : Finset (Finset (Fin n))).card * (U.card-1).choose (2*t-1) <
        U.card.choose (2*t) * (2*t+1-t) := by
      simp only [card_empty,zero_mul,add_zero]
      rw [mul_comm (U.card.choose _)]
      exact hl.trans_le (Nat.mul_le_mul_right _ (by omega))
    obtain ⟨T,hs,hc,hgood⟩ := Sample.alter (S := U) (B := B) (D := ∅)
      (filter_subset _ _) (empty_subset _) (by decide : 0 < 3) (by decide : 0 < 1)
      (by omega : t ≤ 2*t) hu hcost
    refine (h T ?_).ne hc
    intro J hj hJ hf
    exact hgood J (mem_union_left _ (mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨hj.trans hs,hJ⟩,hf⟩)) hj
  apply Nat.le_of_mul_le_mul_right _ (show 0 < t * U.card.choose (2*t) from
    Nat.mul_pos (by omega) (Nat.choose_pos hu))
  calc
    _ ≤ U.card^3 * (B.card * (U.card-3).choose (2*t-3)) := Nat.mul_le_mul_left _ hm
    _ = B.card * (U.card^3 * (U.card-3).choose (2*t-3)) := by ring
    _ ≤ B.card * ((2*t)^3 * U.card.choose (2*t)) :=
      Nat.mul_le_mul_left _ (Grid.fraction hu (by omega))
    _ = _ := by unfold B; ring

/-- Even after erasing any |U| triples, half the cubic lower bound survives.
In particular at full scale one can erase every defining row. -/
def Robust (R : Row n → Prop) (t : ℕ) : Prop :=
  ∀ U : Finset (Fin n), 4*t ≤ U.card → ∀ D : Finset (Finset (Fin n)), D.card ≤ U.card →
    U.card^3 ≤ 16*t^2*((triples R U) \ D).card

theorem robust_of_cap {R : Row n → Prop} {t : ℕ} (ht : 2 ≤ t)
    (h : ∀ I, Avoids R 3 I → I.card < t) : Robust R t := by
  intro U hu D hd
  have hp := pressure ht h U (by omega)
  have hd' : 16*t^2*D.card ≤ U.card^3 := calc
    _ = (4*t)^2*D.card := by ring
    _ ≤ U.card^2*U.card := Nat.mul_le_mul (Nat.pow_le_pow_left hu _) hd
    _ = _ := by ring
  have hl := Nat.mul_le_mul_left (16*t^2) (show (triples R U).card ≤
      ((triples R U) \ D).card + D.card from by
    simpa using (card_le_card (show triples R U ⊆ ((triples R U) \ D) ∪ D from
      fun a ha => by by_cases h' : a ∈ D <;> simp [h',ha])).trans (card_union_le _ _))
  rw [mul_add] at hl
  linarith

theorem cap_of_robust {R : Row n → Prop} {t : ℕ} (ht : 0 < t) (h : Robust R t)
    (I : Finset (Fin n)) (hi : Avoids R 3 I) : I.card < 4*t := by
  by_contra! hl
  have he : triples R I = ∅ := by
    apply eq_empty_of_forall_notMem
    intro J hj
    obtain ⟨hs,hf⟩ := mem_filter.mp hj
    exact hi J (mem_powersetCard.mp hs).1 (mem_powersetCard.mp hs).2 hf
  have hh := lt_of_lt_of_le (pow_pos (show 0 < I.card by omega) 3) (h I hl ∅ (by simp))
  simp [he] at hh

/-- The middle condition uses only counts in linear closures. -/
def Profile (f : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∃ (x : Height n) (E : Finset (Row n)) (t : ℕ),
    Function.Injective x ∧ E.card + 3 ≤ n ∧ Avoids (closure x E) 4 univ ∧
    2 ≤ t ∧ (t : ℝ) ≤ C * f n ∧ Robust (closure x E) t

theorem profile_iff (f : ℕ → ℝ) (hf : ∀ᶠ n in atTop, 1 ≤ f n) :
    ((fun n => (g n : ℝ)) =O[atTop] f) ↔ Profile f := by
  rw [bigO_iff]
  constructor
  · rintro ⟨C,hC,h⟩
    refine ⟨C+2,by positivity,?_⟩
    filter_upwards [h,hf] with n hn hn'
    rw [Real.norm_of_nonneg (by linarith : 0 ≤ f n)] at hn
    obtain ⟨x,E,hx,he,h4,hb⟩ := hn
    let t := ⌊C * f n⌋₊ + 2
    have ht : 2 ≤ t := by unfold t; omega
    refine ⟨x,E,t,hx,he,h4,ht,?_,robust_of_cap ht ?_⟩
    · unfold t
      push_cast
      linarith [Nat.floor_le (show 0 ≤ C * f n from mul_nonneg hC.le (by linarith))]
    · intro I hi
      have := Nat.le_floor (hb I hi)
      unfold t
      omega
  · rintro ⟨C,hC,h⟩
    refine ⟨4*C,by positivity,?_⟩
    filter_upwards [h,hf] with n hn hn'
    obtain ⟨x,E,t,hx,he,h4,ht,hb,hr⟩ := hn
    refine ⟨x,E,hx,he,h4,?_⟩
    intro I hi
    have hl : (I.card : ℝ) < 4 * (t : ℝ) := by
      exact_mod_cast cap_of_robust (by omega : 0 < t) hr I hi
    rw [Real.norm_of_nonneg (by linarith : 0 ≤ f n)]
    linarith

theorem below_five_sixths_iff :
    (∃ a : ℝ, 0 ≤ a ∧ a < 5/6 ∧
      (fun n => (g n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ)^a)) ↔
    ∃ a : ℝ, 0 ≤ a ∧ a < 5/6 ∧ Profile (fun n : ℕ => (n : ℝ)^a) := by
  refine exists_congr fun a => and_congr_right fun ha => and_congr_right fun _ =>
    profile_iff _ ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact Real.one_le_rpow (by exact_mod_cast hn) ha

#print axioms simultaneous
#print axioms certificate_iff
#print axioms bigO_iff
#print axioms matching_iff
#print axioms pressure
#print axioms robust_of_cap
#print axioms profile_iff
#print axioms below_five_sixths_iff

end Erdos589.Linear
