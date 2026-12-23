module

public import Erdos589Sublinear
public import Mathlib.Combinatorics.Additive.AP.Three.Behrend

/-! A finite obstruction to midpoint constructions for Erdős 589. -/

@[expose] public section
open Finset Real EuclideanGeometry
open scoped Classical
namespace Erdos589

variable {W : Type} [Fintype W] {M : ℕ}

/-- Two numbers in the same floor bucket modulo M cause a collision
in at least one of the two directed differences. -/
lemma collision {a b : ℝ} (h : ⌊a⌋ ≡ ⌊b⌋ [ZMOD (M : ℤ)])
    (hf : b - ⌊b⌋ ≤ a - ⌊a⌋) : (M : ℤ) ∣ ⌊a - b⌋ := by
  have he : ⌊a - b⌋ = ⌊a⌋ - ⌊b⌋ := by
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith [Int.lt_floor_add_one a, Int.floor_le b]
  rw [he]
  exact h.symm.dvd

/-- Independently vary one summand for each ordered pair. No measure
theory or bound on the sizes of the real coordinates is required. -/
noncomputable def scale (f : W → ℝ) (ω : W × W → Fin M) : ℝ :=
  ∑ p : W × W, ((ω p).val : ℝ) / (f p.1 - f p.2)

def hit (f : W → ℝ) (p : W × W) (ω : W × W → Fin M) : Prop :=
  p.1 ≠ p.2 ∧ (M : ℤ) ∣ ⌊scale f ω * (f p.1 - f p.2)⌋

lemma hit_bound {f : W → ℝ} (hf : Function.Injective f) (p : W × W) :
    (univ.filter (hit (M := M) f p)).card * M ≤ Fintype.card (W × W → Fin M) := by
  let B := univ.filter (hit (M := M) f p)
  let g := fun a : (W × W → Fin M) × Fin M => Function.update a.1 p a.2
  suffices (B ×ˢ (univ : Finset (Fin M))).card ≤ (univ : Finset (W × W → Fin M)).card by
    simpa [B] using this
  apply card_le_card_of_injOn g (fun _ _ => mem_univ _)
  rintro ⟨u,i⟩ hu ⟨v,j⟩ hv he
  have hu' := (mem_filter.mp (mem_product.mp hu).1).2
  have hv' := (mem_filter.mp (mem_product.mp hv).1).2
  have hne : f p.1 - f p.2 ≠ 0 := sub_ne_zero.mpr (hf.ne hu'.1)
  have heq : ∀ q, q ≠ p → u q = v q := by
    intro q hq
    simpa [g, hq] using congrFun he q
  have hi : i = j := by simpa [g] using congrFun he p
  let R := (∑ q ∈ (univ.erase p), ((u q).val : ℝ) / (f q.1 - f q.2)) * (f p.1 - f p.2)
  have split (w : W × W → Fin M) (hw : ∀ q, q ≠ p → u q = w q) :
      ⌊scale f w * (f p.1 - f p.2)⌋ = ⌊R⌋ + (w p).val := by
    unfold scale
    rw [← sum_erase_add _ _ (mem_univ p), add_mul, div_mul_cancel₀ _ hne,
      Int.floor_add_natCast]
    have hs : (∑ q ∈ univ.erase p, ((w q).val : ℝ) / (f q.1 - f q.2)) =
        ∑ q ∈ univ.erase p, ((u q).val : ℝ) / (f q.1 - f q.2) := by
      apply sum_congr rfl
      intro q hq
      rw [hw q (mem_erase.mp hq).1]
    rw [hs]
  have h : (⌊R⌋ + (u p).val : ℤ) ≡ ⌊R⌋ + (v p).val [ZMOD (M : ℤ)] := by
    rw [← split u (fun _ _ => rfl), ← split v heq]
    exact (hu'.2.modEq_zero_int).trans hv'.2.zero_modEq_int
  have hm := Int.ModEq.add_left_cancel' _ h
  unfold Int.ModEq at hm
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (u p).isLt),
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (v p).isLt)] at hm
  have huv : u = v := by
    funext q
    by_cases hq : q = p
    · subst q
      exact Fin.ext (by exact_mod_cast hm)
    · exact heq q hq
  exact Prod.ext huv hi

lemma compress [Nonempty W] {f : W → ℝ} (hf : Function.Injective f) :
    ∃ (t : ℝ) (S : Finset W), 3 * Fintype.card W ≤ 4 * S.card ∧
      ∀ a ∈ S, ∀ b ∈ S, ⌊t * f a⌋ ≡ ⌊t * f b⌋ [ZMOD (4 * (Fintype.card W : ℤ))] → a = b := by
  let n := Fintype.card W
  let m := 4 * n
  have hn : 0 < n := Fintype.card_pos
  let : NeZero m := ⟨by unfold m; positivity⟩
  let Ω := W × W → Fin m
  let bad := fun ω : Ω => univ.filter (fun p => hit f p ω)
  obtain ⟨ω, _, hω⟩ := exists_min_image (univ : Finset Ω) (fun u => (bad u).card)
    univ_nonempty
  have hav : Fintype.card Ω * ((bad ω).card * m) ≤ n * n * Fintype.card Ω := calc
    _ = ∑ _u : Ω, (bad ω).card * m := by simp
    _ ≤ ∑ u : Ω, (bad u).card * m :=
      sum_le_sum (fun u hu => Nat.mul_le_mul_right _ (hω u hu))
    _ = ∑ p : W × W, (univ.filter (hit (M := m) f p)).card * m := by
      simp only [bad, card_filter, ← sum_mul]
      rw [sum_comm]
    _ ≤ ∑ _p : W × W, Fintype.card Ω := sum_le_sum (fun p _ => hit_bound hf p)
    _ = _ := by simp [n]
  have hcount : 4 * (bad ω).card ≤ n := by
    rw [mul_comm (n * n)] at hav
    have h := Nat.le_of_mul_le_mul_left hav Fintype.card_pos
    change (bad ω).card * (4 * n) ≤ n * n at h
    rw [← mul_assoc, mul_comm _ 4] at h
    exact Nat.le_of_mul_le_mul_right h hn
  let S := (univ : Finset W) \ (bad ω).image Prod.fst
  have hS : S.card + ((bad ω).image Prod.fst).card = n :=
    card_sdiff_add_card_eq_card (subset_univ _)
  have hnobad : ∀ a ∈ S, ∀ b, a ≠ b → ¬ ((m : ℤ) ∣ ⌊scale f ω * (f a - f b)⌋) := by
    intro a ha b hab h
    exact (mem_sdiff.mp ha).2 (mem_image.mpr ⟨(a,b),
      mem_filter.mpr ⟨mem_univ _, hab, h⟩, rfl⟩)
  refine ⟨scale f ω, S, ?_, ?_⟩
  · have h : ((bad ω).image Prod.fst).card ≤ (bad ω).card := card_image_le
    change 3 * n ≤ _
    omega
  · intro a ha b hb he
    by_contra hab
    have he' : ⌊scale f ω * f a⌋ ≡ ⌊scale f ω * f b⌋ [ZMOD (m : ℤ)] := by
      simpa [m, n] using he
    rcases le_total (scale f ω * f b - ⌊scale f ω * f b⌋)
      (scale f ω * f a - ⌊scale f ω * f a⌋) with h | h
    · apply hnobad a ha b hab
      rw [mul_sub]
      exact collision he' h
    · apply hnobad b hb a (Ne.symm hab)
      rw [mul_sub]
      exact collision he'.symm h

lemma small_residue {a b m : ℤ} (ha : 0 ≤ a) (ha' : a < m) (hb : 0 ≤ b) (hb' : b < m)
    (h : a ≡ b [ZMOD m]) : a = b := by
  unfold Int.ModEq at h
  rwa [Int.emod_eq_of_lt ha ha', Int.emod_eq_of_lt hb hb'] at h

/-- A real progression incurs at most one unit of rounding error. A common
parity of the rounded labels forces that error to vanish. -/
lemma rounded {a b c : ℝ} (h : a + c = b + b)
    (hp : ⌊a⌋ ≡ ⌊c⌋ [ZMOD 2]) : ⌊a⌋ + ⌊c⌋ = ⌊b⌋ + ⌊b⌋ := by
  have h₁ : ⌊a⌋ + ⌊c⌋ < ⌊b⌋ + ⌊b⌋ + 2 := by
    suffices (⌊a⌋ : ℝ) + ⌊c⌋ < ⌊b⌋ + (⌊b⌋ : ℝ) + 2 by exact_mod_cast this
    linarith [Int.floor_le a, Int.floor_le c, Int.lt_floor_add_one b]
  have h₂ : ⌊b⌋ + ⌊b⌋ < ⌊a⌋ + ⌊c⌋ + 2 := by
    suffices (⌊b⌋ : ℝ) + ⌊b⌋ < ⌊a⌋ + (⌊c⌋ : ℝ) + 2 by exact_mod_cast this
    linarith [Int.floor_le b, Int.lt_floor_add_one a, Int.lt_floor_add_one c]
  unfold Int.ModEq at hp
  omega

lemma large_fiber {α β : Type} [DecidableEq β] (A : Finset α) (B : Finset β) (g : α → β)
    (hb : B.Nonempty) (hg : ∀ a ∈ A, g a ∈ B) :
    ∃ b, A.card ≤ B.card * (A.filter fun a => g a = b).card := by
  obtain ⟨b, _, h⟩ := exists_max_image B (fun y => (A.filter fun a => g a = y).card) hb
  refine ⟨b, ?_⟩
  have hsum := sum_card_fiberwise_eq_card_filter A B g
  rw [filter_true_of_mem hg] at hsum
  rw [← hsum]
  simpa using sum_le_card_nsmul B (fun y => (A.filter fun a => g a = y).card) _ h

/-- A Komlós–Sulyok–Szemerédi type transfer with an absolute constant.
The input positions can be arbitrary distinct real numbers. -/
theorem transfer [Nonempty W] {f : W → ℝ} (hf : Function.Injective f) :
    ∃ T : Finset W, 3 * rothNumberNat (Fintype.card W) ≤ 16 * T.card ∧
      ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, f a + f c = f b + f b → a = b := by
  let n := Fintype.card W
  have hn : 0 < n := Fintype.card_pos
  obtain ⟨t, S, hs, hinj⟩ := compress hf
  obtain ⟨B, hb, hsize, hfree⟩ := rothNumberNat_spec n
  let m : ℤ := 4 * n
  have hm : 0 < m := by unfold m; positivity
  let L := fun a => ⌊t * f a⌋
  let g := fun p : W × ℕ => (L p.1 - 2 * p.2) % m
  obtain ⟨r, hr⟩ := large_fiber (S ×ˢ B) (Ico 0 m) g (nonempty_Ico.mpr hm)
    (fun _ _ => mem_Ico.mpr ⟨Int.emod_nonneg _ hm.ne', Int.emod_lt_of_pos _ hm⟩)
  let U := (S ×ˢ B).filter (fun p => g p = r)
  have label : ∀ p ∈ U, p.1 ∈ S ∧ p.2 ∈ B ∧ L p.1 ≡ r + 2 * p.2 [ZMOD m] := by
    intro p hp
    obtain ⟨hp', he⟩ := mem_filter.mp hp
    refine ⟨(mem_product.mp hp').1, (mem_product.mp hp').2, ?_⟩
    have hl : L p.1 - 2 * p.2 ≡ r [ZMOD m] := by
      rw [← he]
      unfold g Int.ModEq
      rw [Int.emod_emod]
    simpa using hl.add_right (2 * (p.2 : ℤ))
  have small : ∀ b ∈ B, 0 ≤ (2 * b : ℤ) ∧ (2 * b : ℤ) < 2 * n := by
    intro b h
    have := mem_range.mp (hb h)
    omega
  have inj : Set.InjOn Prod.fst (U : Set (W × ℕ)) := by
    intro p hp q hq he
    obtain ⟨_, hbp, h1⟩ := label p hp
    obtain ⟨_, hbq, h2⟩ := label q hq
    rw [he] at h1
    have heq := Int.ModEq.add_left_cancel' r (h1.symm.trans h2)
    obtain ⟨h3,h4⟩ := small _ hbp
    obtain ⟨h5,h6⟩ := small _ hbq
    unfold m at heq
    have := small_residue h3 (by omega) h5 (by omega) heq
    exact Prod.ext he (by omega)
  refine ⟨U.image Prod.fst, ?_, ?_⟩
  · rw [card_image_of_injOn inj]
    have hc : (Ico 0 m).card = 4 * n := by rw [Int.card_Ico]; unfold m; omega
    rw [card_product, hc, hsize] at hr
    change 3 * n ≤ _ at hs
    apply Nat.le_of_mul_le_mul_left _ hn
    change S.card * rothNumberNat n ≤ 4 * n * U.card at hr
    change n * (3 * rothNumberNat n) ≤ _
    nlinarith [Nat.mul_le_mul_right (rothNumberNat n) hs]
  · intro a ha b hB c hc he
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hB
    obtain ⟨s, hS, rfl⟩ := mem_image.mp hc
    obtain ⟨hpa, hpb, h1⟩ := label p hp
    obtain ⟨hqa, hqb, h2⟩ := label q hq
    obtain ⟨_, hsb, h3⟩ := label s hS
    have hd : (2 : ℤ) ∣ m := ⟨2 * n, by unfold m; ring⟩
    have hpar : L p.1 ≡ L s.1 [ZMOD 2] :=
      (h1.of_dvd hd).trans (Int.ModEq.trans (by unfold Int.ModEq; omega) (h3.of_dvd hd).symm)
    have hrnd : L p.1 + L s.1 = L q.1 + L q.1 :=
      rounded (by linear_combination t * he) hpar
    have hr' := h1.add h3
    rw [hrnd] at hr'
    have hh := hr'.symm.trans (h2.add h2)
    rw [add_add_add_comm r _ r, add_add_add_comm r _ r] at hh
    have hl := Int.ModEq.add_left_cancel' _ hh
    have hp' := small _ hpb
    have hq' := small _ hqb
    have hs' := small _ hsb
    unfold m at hl
    have heq := small_residue (by omega) (by omega) (by omega) (by omega) hl
    have hsame : p.2 = q.2 := hfree hpb hqb hsb (by omega)
    rw [hsame] at h1
    exact hinj _ hpa _ hqa (h1.trans h2.symm)

/-- Every finite planar set contains a large subset avoiding *all*
midpoint triples, with no restriction on collinearities or coordinates. -/
theorem midpoint_extraction (S : Finset ℝ²) :
    ∃ T ⊆ S, ThreeAPFree (T : Set ℝ²) ∧ 3 * rothNumberNat S.card ≤ 16 * T.card := by
  by_cases hs : S.Nonempty
  · let : Nonempty ↥S := ⟨⟨hs.choose, hs.choose_spec⟩⟩
    let v := fun a : ↥S => fun i => a.val i
    have hv : Function.Injective v := by
      intro a b h
      exact Subtype.ext (by ext i; exact congrFun h i)
    obtain ⟨x,hx,_⟩ := separate (univ.image (fun p : ↥S × ↥S => v p.1 - v p.2))
    have hi : Function.Injective (fun a => x (v a)) := by
      intro a b h
      apply hv
      apply sub_eq_zero.mp
      exact hx _ (mem_image.mpr ⟨(a,b), mem_univ _, rfl⟩)
        (by rw [map_sub]; exact sub_eq_zero.mpr h)
    obtain ⟨U,hu,he⟩ := transfer hi
    refine ⟨U.image Subtype.val, ?_, ?_, ?_⟩
    · intro a ha
      obtain ⟨p, _, rfl⟩ := mem_image.mp ha
      exact p.property
    · intro a ha b hb c hc h
      obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
      obtain ⟨s,hs',rfl⟩ := mem_image.mp hc
      apply congrArg Subtype.val
      apply he p hp q hq s hs'
      rw [← map_add, ← map_add]
      exact congrArg x (funext fun i => congrArg (fun z : ℝ² => z i) h)
    · rw [card_image_of_injective _ Subtype.val_injective]
      simpa using hu
  · rw [not_nonempty_iff_eq_empty.mp hs]
    refine ⟨∅, Subset.rfl, by simp, ?_⟩
    simp

#print axioms transfer
#print axioms midpoint_extraction

/-- The exceptional triples that survive midpoint removal. -/
noncomputable def skew (S : Finset ℝ²) :=
  (S.powersetCard 3).filter (fun e : Finset ℝ² =>
    Collinear ℝ (e : Set ℝ²) ∧ ThreeAPFree (e : Set ℝ²))

def Capped (S : Finset ℝ²) (m : ℕ) : Prop :=
  ∀ I ⊆ S, NonCollinearFor 3 (I : Set ℝ²) → I.card ≤ m

lemma free_of_no_skew {I S : Finset ℝ²} (hi : I ⊆ S) (ha : ThreeAPFree (I : Set ℝ²))
    (he : ∀ e ∈ skew S, ¬ e ⊆ I) : NonCollinearFor 3 (I : Set ℝ²) := by
  intro A hA hf hc hcol
  have hs : hf.toFinset ⊆ I := fun _ h => mem_coe.mp (hA (hf.mem_toFinset.mp h))
  refine he hf.toFinset (mem_filter.mpr ⟨mem_powersetCard.mpr
    ⟨hs.trans hi, by rwa [← Set.ncard_eq_toFinset_card A hf]⟩, ?_⟩) hs
  rw [Set.Finite.coe_toFinset]
  exact ⟨hcol, ha.mono hA⟩

/-- Simultaneously count monochromatic edges over all colorings. Changing
the colors of two of the three vertices is reversible on a monochromatic edge. -/
lemma mono_count [DecidableEq W] {r : ℕ} {a b c : W} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (B : Finset (W → Fin r)) (h : ∀ f ∈ B, f a = f c ∧ f b = f c) :
    B.card * r^2 ≤ Fintype.card (W → Fin r) := by
  let g := fun p : (W → Fin r) × (Fin r × Fin r) =>
    Function.update (Function.update p.1 a p.2.1) b p.2.2
  suffices (B ×ˢ (univ : Finset (Fin r × Fin r))).card ≤
      (univ : Finset (W → Fin r)).card by simpa [sq] using this
  apply card_le_card_of_injOn g (fun _ _ => mem_univ _)
  rintro ⟨u,i,j⟩ hu ⟨v,s,t⟩ hv he
  have h0 : ∀ x, x ≠ a → x ≠ b → u x = v x := by
    intro x hxa hxb
    simpa [g, hxa, hxb] using congrFun he x
  have hc := h0 c hac.symm hbc.symm
  obtain ⟨hua, hub⟩ := h u (mem_product.mp hu).1
  obtain ⟨hva, hvb⟩ := h v (mem_product.mp hv).1
  have huv : u = v := by
    funext x
    by_cases hxa : x = a
    · rw [hxa, hua, hva, hc]
    by_cases hxb : x = b
    · rw [hxb, hub, hvb, hc]
    exact h0 x hxa hxb
  have hi : i = s := by simpa [g, hab] using congrFun he a
  have hj : j = t := by simpa [g] using congrFun he b
  exact Prod.ext huv (Prod.ext hi hj)

def singleColor {r : ℕ} (f : ℝ² → Fin r) (e : Finset ℝ²) : Prop :=
  ∀ a ∈ e, ∀ b ∈ e, f a = f b

lemma sparse_coloring (S : Finset ℝ²) {r : ℕ} (hr : 0 < r) :
    ∃ f : ℝ² → Fin r, ((skew S).filter (singleColor f)).card * r^2 ≤ (skew S).card := by
  let C := ↥S → Fin r
  let z : Fin r := ⟨0,hr⟩
  let : Nonempty C := ⟨fun _ => z⟩
  let extc := fun (u : C) (p : ℝ²) => if h : p ∈ S then u ⟨p,h⟩ else z
  let mono := fun (e : Finset ℝ²) (u : C) =>
    singleColor (extc u) e
  have hcnt : ∀ e ∈ skew S, (univ.filter (mono e)).card * r^2 ≤ Fintype.card C := by
    intro e he
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp (mem_filter.mp he).1
    obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := card_eq_three.mp hc
    have ha : a ∈ S := hs (by simp)
    have hb : b ∈ S := hs (by simp)
    have hc' : c ∈ S := hs (by simp)
    apply mono_count (a := (⟨a,ha⟩ : ↥S)) (b := ⟨b,hb⟩) (c := ⟨c,hc'⟩)
      (by simpa using hab) (by simpa using hac) (by simpa using hbc)
    intro f hf
    have hm := (mem_filter.mp hf).2
    exact ⟨by simpa [extc, ha, hc'] using hm a (by simp) c (by simp),
      by simpa [extc, hb, hc'] using hm b (by simp) c (by simp)⟩
  let bad := fun u => (skew S).filter (fun e => mono e u)
  obtain ⟨u, _, hu⟩ := exists_min_image (univ : Finset C) (fun u => (bad u).card)
    univ_nonempty
  refine ⟨extc u, ?_⟩
  change (bad u).card * r^2 ≤ _
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := C))
  calc
    _ = ∑ _v : C, (bad u).card * r^2 := by simp
    _ ≤ ∑ v : C, (bad v).card * r^2 :=
      sum_le_sum (fun v hv => Nat.mul_le_mul_right _ (hu v hv))
    _ = ∑ e ∈ skew S, (univ.filter (mono e)).card * r^2 := by
      simp only [bad, card_filter, ← sum_mul]
      rw [sum_comm]
    _ ≤ ∑ _e ∈ skew S, Fintype.card C := sum_le_sum hcnt
    _ = _ := by simp [mul_comm]

/-- If every general-position subset has size at most m, there must be
many non-midpoint triples. The color count r is free. -/
theorem skew_pressure {S : Finset ℝ²} {m : ℕ} (hcap : Capped S m)
    (r : ℕ) (hr : 0 < r) :
    3 * rothNumberNat S.card * r^2 ≤ 16 * (r * m * r^2 + (skew S).card) := by
  obtain ⟨T, ht, ha, hsize⟩ := midpoint_extraction S
  obtain ⟨f, hf⟩ := sparse_coloring S hr
  let B := (skew S).filter (singleColor f)
  have hne : ∀ e ∈ B, e.Nonempty := by
    intro e he
    have h := (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp he).1).1).2
    exact card_pos.mp (by omega)
  let pick := fun e : ↥B => (hne e.val e.property).choose
  let D := B.attach.image pick
  let U := T \ D
  have hsmall : ∀ i : Fin r, (U.filter (fun x => f x = i)).card ≤ m := by
    intro i
    have hs : U.filter (fun x => f x = i) ⊆ T :=
      (filter_subset _ _).trans sdiff_subset
    apply hcap _ (hs.trans ht)
    apply free_of_no_skew (hs.trans ht) (ha.mono (coe_subset.mpr hs))
    intro e he hsub
    have hb : e ∈ B := mem_filter.mpr ⟨he, fun a h₁ b h₂ =>
      (mem_filter.mp (hsub h₁)).2.trans (mem_filter.mp (hsub h₂)).2.symm⟩
    have hp : pick ⟨e,hb⟩ ∈ e := (hne e hb).choose_spec
    exact (mem_sdiff.mp (mem_filter.mp (hsub hp)).1).2
      (mem_image.mpr ⟨⟨e,hb⟩, mem_attach _ _, rfl⟩)
  have hu : U.card ≤ r * m := by
    rw [card_eq_sum_card_fiberwise (t := univ) (f := f) (fun _ _ => mem_univ _)]
    simpa using sum_le_card_nsmul univ (fun i => (U.filter (fun x => f x = i)).card)
      m (fun i _ => hsmall i)
  have hd : D.card ≤ B.card := card_image_le.trans (by simp)
  have hsub : T ⊆ U ∪ D := by
    intro x hx
    by_cases h : x ∈ D
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩)
  have ht' := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add hu hd))
  change B.card * r^2 ≤ (skew S).card at hf
  have h := Nat.mul_le_mul_right (r^2) (hsize.trans (Nat.mul_le_mul_left 16 ht'))
  rw [mul_assoc 16, add_mul] at h
  exact h.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left hf _))

#print axioms skew_pressure

/-- Removing one point per exceptional edge is unnecessary if no such edges exist. -/
theorem midpoint_barrier {S : Finset ℝ²} (h : skew S = ∅) :
    ∃ I ⊆ S, NonCollinearFor 3 (I : Set ℝ²) ∧
      3 * (S.card : ℝ) * exp (-4 * √(log S.card)) ≤ 16 * I.card := by
  obtain ⟨T, ht, ha, hc⟩ := midpoint_extraction S
  refine ⟨T, ht, free_of_no_skew ht ha (by simp [h]), ?_⟩
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left Behrend.roth_lower_bound (by norm_num : (0:ℝ) ≤ 3)).trans
    (by exact_mod_cast hc)

abbrev Word (d : ℕ) := Fin d → Fin 3

def vec {d : ℕ} (a : Word d) : Fin d → ℝ := fun i => (a i).val

/-- The affine-ratio condition supplied by `project` in Erdos589Sublinear. -/
def Reflects {d : ℕ} (F : Word d → ℝ²) : Prop :=
  ∀ a b c, a ≠ b → ∀ t : ℝ, t • (F b - F a) + F a = F c →
    t • (vec b - vec a) + vec a = vec c

lemma exists_reflecting (d : ℕ) :
    ∃ P : (Fin d → ℝ) →ₗ[ℝ] ℝ², Function.Injective (fun w : Word d => P (vec w)) ∧
      Reflects (fun w : Word d => P (vec w)) := by
  have hi : Function.Injective (vec (d := d)) := by
    intro a b h
    funext i
    exact Fin.ext (Nat.cast_injective (R := ℝ) (congrFun h i))
  obtain ⟨P, _, hp, hr⟩ := project vec hi
  exact ⟨P, hp, hr⟩

lemma digit_ratio (a b c : Fin 3) (hab : a ≠ b) {t : ℝ} (ht : t ≠ 0) (ht' : t ≠ 1)
    (he : t * ((b.val : ℝ) - a.val) + a.val = c.val) :
    t = -1 ∨ t = 2 ∨ 2 * t = 1 := by
  have hn : (b.val : ℝ) - a.val ≠ 0 := sub_ne_zero.mpr
    (fun h => hab (Fin.ext (by exact_mod_cast h.symm)))
  have hac : a ≠ c := by
    rintro rfl
    exact (mul_ne_zero ht hn) (by linarith)
  have hbc : b ≠ c := by
    rintro rfl
    exact (mul_ne_zero (sub_ne_zero.mpr ht') hn) (by linarith)
  have h : a.val + b.val = c.val + c.val ∨ a.val + c.val = b.val + b.val ∨
      b.val + c.val = a.val + a.val := by omega
  rcases h with h | h | h
  · right; right
    have h' : (a.val : ℝ) + b.val = c.val + (c.val : ℝ) := by exact_mod_cast h
    exact mul_right_cancel₀ hn (by linarith)
  · right; left
    have h' : (a.val : ℝ) + c.val = b.val + (b.val : ℝ) := by exact_mod_cast h
    exact mul_right_cancel₀ hn (by linarith)
  · left
    have h' : (b.val : ℝ) + c.val = a.val + (a.val : ℝ) := by exact_mod_cast h
    exact mul_right_cancel₀ hn (by linarith)

/-- Every restriction, regardless of ambient dimension or sparsity. -/
theorem ternary_no_skew {d : ℕ} {F : Word d → ℝ²} (hr : Reflects F)
    {S : Finset ℝ²} (hs : (S : Set ℝ²) ⊆ Set.range F) : skew S = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨hm, hcol, hfree⟩ := mem_filter.mp he
  obtain ⟨hsub, hc⟩ := mem_powersetCard.mp hm
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := card_eq_three.mp hc
  obtain ⟨a, rfl⟩ := hs (hsub (show x ∈ ({x,y,z} : Finset ℝ²) by simp))
  obtain ⟨b, rfl⟩ := hs (hsub (show y ∈ ({F a,y,z} : Finset ℝ²) by simp))
  obtain ⟨c, rfl⟩ := hs (hsub (show z ∈ ({F a,F b,z} : Finset ℝ²) by simp))
  have ha : F a ∈ (({F a,F b,F c} : Finset ℝ²) : Set ℝ²) := by simp
  have hb : F b ∈ (({F a,F b,F c} : Finset ℝ²) : Set ℝ²) := by simp
  have hc : F c ∈ (({F a,F b,F c} : Finset ℝ²) : Set ℝ²) := by simp
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp
    (hcol.mem_affineSpan_of_mem_of_ne ha hb hc hxy)
  rw [AffineMap.lineMap_apply_module'] at ht
  have ht0 : t ≠ 0 := fun h => hxz (by simpa [h] using ht)
  have ht1 : t ≠ 1 := fun h => hyz (by simpa [h] using ht)
  have hab : a ≠ b := fun h => hxy (congrArg F h)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
  have hd := digit_ratio (a i) (b i) (c i) hi ht0 ht1
    (congrFun (hr a b c hab t ht) i)
  rcases hd with rfl | rfl | h
  · apply hxy.symm
    apply hfree hb ha hc
    rw [← ht]
    module
  · apply hxy
    apply hfree ha hb hc
    rw [← ht]
    module
  · apply hxz
    apply hfree ha hc hb
    rw [← ht, show t = 1/2 by linarith]
    module

theorem ternary_barrier {d : ℕ} {F : Word d → ℝ²} (hr : Reflects F)
    {S : Finset ℝ²} (hs : (S : Set ℝ²) ⊆ Set.range F) :
    ∃ I ⊆ S, NonCollinearFor 3 (I : Set ℝ²) ∧
      3 * (S.card : ℝ) * exp (-4 * √(log S.card)) ≤ 16 * I.card :=
  midpoint_barrier (ternary_no_skew hr hs)

#print axioms exists_reflecting
#print axioms ternary_no_skew
#print axioms ternary_barrier

open Filter

lemma roth_growth {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, 16 * (n : ℝ) ^ (1 - η) < rothNumberNat n := by
  have hlim : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually (eventually_gt_atTop ((20 / η + 1)^2)),
    eventually_ge_atTop 1] with n hl hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hl0 : 0 < Real.log n := lt_of_le_of_lt (sq_nonneg _) hl
  have hs : 20 / η + 1 < √(Real.log n) := by
    have := Real.sqrt_lt_sqrt (sq_nonneg _) hl
    rwa [Real.sqrt_sq (by positivity)] at this
  have h1 : 1 < √(Real.log n) := by linarith [div_pos (by norm_num : (0:ℝ) < 20) hη]
  have h2 := (div_lt_iff₀ hη).mp (show 20 / η < √(Real.log n) by linarith)
  have h3 := mul_lt_mul_of_pos_right h2 (Real.sqrt_pos.mpr hl0)
  have h4 : Real.log 16 + Real.log n * (1 - η) < Real.log n + -4 * √(Real.log n) := by
    nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16),
      congrArg (fun x => x * η) (Real.sq_sqrt hl0.le)]
  apply lt_of_lt_of_le _ Behrend.roth_lower_bound
  have := Real.exp_lt_exp.mpr h4
  rwa [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num : (0:ℝ) < 16),
    Real.exp_log hn0, ← Real.rpow_def_of_pos hn0] at this

/-- Any fixed power saving forces a power-law population of triples
with unequal consecutive gaps, in every sufficiently large example. -/
theorem skew_exponent {a ε : ℝ} (ha : a < 1) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ S : Finset ℝ², S.card = n →
      (∀ I ⊆ S, NonCollinearFor 3 (I : Set ℝ²) → (I.card : ℝ) ≤ (n : ℝ) ^ a) →
      (n : ℝ) ^ (3 - 2 * a - ε) < (skew S).card := by
  let η := min ((1 - a) / 2) (ε / 3)
  have hη : 0 < η := lt_min (by linarith) (by positivity)
  let t := 1 - a - η
  have ht : 0 ≤ t := by unfold t; linarith [show η ≤ (1-a)/2 from min_le_left _ _]
  filter_upwards [roth_growth hη, eventually_ge_atTop 1] with n hn hn1
  intro S hs hcap
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have h0 : (0:ℝ) < n := by linarith
  let r := ⌈(n : ℝ) ^ t⌉₊
  let m := ⌊(n : ℝ) ^ a⌋₊
  have hr : 0 < r := Nat.ceil_pos.mpr (by positivity)
  have hm : Capped S m := fun I hi h => Nat.le_floor (hcap I hi h)
  have h := skew_pressure hm r hr
  rw [hs] at h
  have hp : 3 * (rothNumberNat n : ℝ) * (r : ℝ)^2 ≤
      16 * ((r : ℝ) * m * (r : ℝ)^2 + (skew S).card) := by exact_mod_cast h
  have hr' : (r : ℝ) ≤ 2 * (n : ℝ) ^ t := by
    unfold r
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (n : ℝ) ^ t),
      Real.one_le_rpow h1 ht]
  have hcost : (r : ℝ) * m ≤ 2 * (n : ℝ) ^ (1 - η) := by
    have H := mul_le_mul hr' (Nat.floor_le (by positivity : 0 ≤ (n : ℝ) ^ a))
      (by positivity) (by positivity)
    rwa [mul_assoc, ← Real.rpow_add h0, show t + a = 1 - η by unfold t; ring] at H
  have hlo : (n : ℝ) ^ (1 - η) * (r : ℝ)^2 < (skew S).card := by
    have hgap : 16 * ((r : ℝ) * m + (n : ℝ) ^ (1 - η)) < 3 * (rothNumberNat n : ℝ) :=
      by linarith
    nlinarith [mul_lt_mul_of_pos_right hgap (by positivity : 0 < (r : ℝ)^2)]
  apply lt_of_le_of_lt _ hlo
  calc
    _ ≤ (n : ℝ) ^ ((1 - η) + (t + t)) := by
      apply Real.rpow_le_rpow_of_exponent_le h1
      unfold t
      linarith [show η ≤ ε / 3 from min_le_right _ _]
    _ ≤ _ := by
      rw [Real.rpow_add h0, Real.rpow_add h0, ← sq]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) 2)
        (by positivity)

#print axioms skew_exponent

end Erdos589
