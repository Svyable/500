import Spectrum

/-! Prime digit recursion for maximum congruence coverage. -/
namespace Erdos278.Digit
open Finset CongruenceCovering
open scoped Classical
noncomputable section
variable {ι β : Type} [Fintype ι] [Fintype β] {p L : ℕ}

def lower (p : ℕ) (n : ι → ℕ) (i : ι) := if p ∣ n i then n i / p else n i

def split (p : ℕ) (n : ι → ℕ) (B : β → ι → Prop) (c : ι → Fin p)
    (z : β × Fin p) (i : ι) : Prop := B z.1 i ∧ (p ∣ n i → c i = z.2)

def score (L : ℕ) (n : ι → ℕ) (B : β → ι → Prop) (a : ι → Fin L) : ℕ :=
  ∑ b, ∑ x : Fin L, if ∃ i, B b i ∧ x.val ≡ (a i).val [MOD n i] then 1 else 0

def code (p q : ℕ) (z : Fin p × Fin L) := q * z.1.val + p * z.2.val

lemma first {q : ℕ} (hq : p.Coprime q) {z w : Fin p × Fin L}
    (h : code p q z ≡ code p q w [MOD p]) : z.1 = w.1 := by
  unfold code at h
  rw [Nat.add_modulus_mul_modEq_iff, Nat.modEq_add_modulus_mul_iff] at h
  have e := Nat.ModEq.cancel_left_of_coprime hq h
  apply Fin.ext
  simpa [Nat.ModEq, Nat.mod_eq_of_lt z.1.isLt, Nat.mod_eq_of_lt w.1.isLt] using e

lemma digit {q m : ℕ} (hp : p.Prime) (hq : p.Coprime q) (hd : ¬p ∣ m → m ∣ q)
    (z w : Fin p × Fin L) :
    code p q z ≡ code p q w [MOD m] ↔
      (p ∣ m → w.1 = z.1) ∧ z.2.val ≡ w.2.val [MOD if p ∣ m then m / p else m] := by
  by_cases h : p ∣ m
  · rw [if_pos h]
    constructor
    · intro e
      have f := first hq (e.of_dvd h)
      refine ⟨fun _ => f.symm, ?_⟩
      unfold code at e
      rw [f] at e
      have k := Nat.ModEq.add_left_cancel' _ e
      exact Nat.ModEq.mul_left_cancel' hp.ne_zero (by rwa [Nat.mul_div_cancel' h])
    · rintro ⟨f, e⟩
      have k := e.mul_left' p
      rw [Nat.mul_div_cancel' h] at k
      unfold code
      rw [f h]
      exact k.add_left _
  · rw [if_neg h]
    have aux (z : Fin p × Fin L) : code p q z ≡ p * z.2.val [MOD m] := by
      have e : q ≡ 0 [MOD m] := Nat.modEq_zero_iff_dvd.mpr (hd h)
      simpa [code] using (e.mul_right z.1.val).add_right (p * z.2.val)
    exact ⟨fun e => ⟨fun he => False.elim (h he), Nat.ModEq.cancel_left_of_coprime
      (hp.coprime_iff_not_dvd.mpr h).symm ((aux z).symm.trans (e.trans (aux w)))⟩,
      fun e => (aux z).trans ((e.2.mul_left p).trans (aux w).symm)⟩

theorem coordinates (hp : p.Prime) (hL : 0 < L) (n : ι → ℕ)
    (hd : ∀ i, n i ∣ p * L) :
    ∃ E : Fin p × Fin L ≃ Fin (p * L), ∀ z w i,
      (E z).val ≡ (E w).val [MOD n i] ↔
      (p ∣ n i → w.1 = z.1) ∧ z.2.val ≡ w.2.val [MOD lower p n i] := by
  let t := univ.filter fun i => ¬p ∣ n i
  let q := ∏ i ∈ t, n i
  have hq : p.Coprime q := Nat.coprime_prod_right_iff.mpr fun i hi =>
    hp.coprime_iff_not_dvd.mpr (mem_filter.mp hi).2
  let f : Fin p × Fin L → Fin (p * L) := fun z =>
    ⟨code p q z % (p * L), Nat.mod_lt _ (Nat.mul_pos hp.pos hL)⟩
  have inj : Function.Injective f := by
    intro z w e
    have k : code p q z ≡ code p q w [MOD p * L] := congrArg Fin.val e
    have u := (digit hp hq (m := p * L) (fun h => (h (dvd_mul_right p L)).elim) z w).mp k
    refine Prod.ext (u.1 (dvd_mul_right p L)).symm (Fin.ext ?_)
    have v := u.2
    rw [if_pos (dvd_mul_right p L), Nat.mul_div_cancel_left _ hp.pos] at v
    simpa [Nat.ModEq, Nat.mod_eq_of_lt z.2.isLt, Nat.mod_eq_of_lt w.2.isLt] using v
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj, by simp⟩), ?_⟩
  intro z w i
  have aux (z : Fin p × Fin L) : (f z).val ≡ code p q z [MOD n i] :=
    (Nat.mod_modEq _ _).of_dvd (hd i)
  apply Iff.trans _ (digit hp hq (m := n i) (fun h =>
    dvd_prod_of_mem n (show i ∈ t from mem_filter.mpr ⟨mem_univ _, h⟩)) z w)
  exact ⟨fun e => (aux z).symm.trans (e.trans (aux w)),
    fun e => (aux z).trans (e.trans (aux w).symm)⟩

theorem transition (hp : p.Prime) (hL : 0 < L) (n : ι → ℕ)
    (hd : ∀ i, n i ∣ p * L) (B : β → ι → Prop) :
    ∃ E : Fin p × Fin L ≃ Fin (p * L), ∀ (c : ι → Fin p) (a : ι → Fin L),
      score (p * L) n B (fun i => E (c i, a i)) =
      score L (lower p n) (split p n B c) a := by
  obtain ⟨E, he⟩ := coordinates hp hL n hd
  refine ⟨E, fun c a => ?_⟩
  unfold score
  rw [Fintype.sum_prod_type (f := fun z : β × Fin p =>
    ∑ x : Fin L, if ∃ i, split p n B c z i ∧ x.val ≡ (a i).val [MOD lower p n i] then 1 else 0)]
  refine sum_congr rfl fun b _ => ?_
  rw [← Fintype.sum_prod_type']
  symm
  apply Fintype.sum_equiv E
  intro z
  simp only [he, split, and_assoc]

/-- Edges that can still collide after this digit. Ignore pairs that have
already been separated in every row, and indices that do not use this digit. -/
def edges (p : ℕ) (n : ι → ℕ) (B : β → ι → Prop) (c : ι → Fin p) : Finset (ι × ι) :=
  univ.filter fun e => e.1 ≠ e.2 ∧ p ∣ n e.1 ∧ p ∣ n e.2 ∧
    (∃ b, B b e.1 ∧ B b e.2) ∧ c e.1 = c e.2

def frontier (p : ℕ) (n : ι → ℕ) (B : β → ι → Prop) : Finset (ι → Fin p) :=
  univ.filter fun c => ∀ d, edges p n B d ⊆ edges p n B c →
    edges p n B c ⊆ edges p n B d

theorem refine_digit (n : ι → ℕ) (B : β → ι → Prop) (c : ι → Fin p) :
    ∃ d ∈ frontier p n B, edges p n B d ⊆ edges p n B c := by
  let E := edges p n B
  let t := univ.filter fun d => E d ⊆ E c
  have ht : c ∈ t := mem_filter.mpr ⟨mem_univ _, Subset.rfl⟩
  obtain ⟨d, hd, hmin⟩ := exists_min_image t (fun d => (E d).card) ⟨_, ht⟩
  have hdc : E d ⊆ E c := (mem_filter.mp hd).2
  refine ⟨d, mem_filter.mpr ⟨mem_univ _, fun e he => ?_⟩, hdc⟩
  exact (eq_of_subset_of_card_le he
    (hmin e (mem_filter.mpr ⟨mem_univ _, Subset.trans he hdc⟩))).symm.subset

lemma row_le (n : ι → ℕ) (B : β → ι → Prop) {c d : ι → Fin p}
    (h : edges p n B d ⊆ edges p n B c) (b : β) (P : ι → Prop) [DecidablePred P] :
    (∑ r : Fin p, if ∃ i, split p n B c (b,r) i ∧ P i then 1 else 0 : ℕ) ≤
    (∑ r : Fin p, if ∃ i, split p n B d (b,r) i ∧ P i then 1 else 0 : ℕ) := by
  let S := univ.filter fun i => B b i ∧ P i
  by_cases free : ∃ i ∈ S, ¬ p ∣ n i
  · obtain ⟨i, hi, hn⟩ := free
    obtain ⟨hb, hp⟩ := (mem_filter.mp hi).2
    apply sum_le_sum
    intro r _
    rw [if_pos (show ∃ j, split p n B d (b,r) j ∧ P j from
      ⟨i, ⟨hb, fun e => (hn e).elim⟩, hp⟩)]
    split <;> simp
  have active (i : ι) (hi : i ∈ S) : p ∣ n i := by
    by_contra hn
    exact free ⟨i, hi, hn⟩
  have count (u : ι → Fin p) :
      (∑ r : Fin p, if ∃ i, split p n B u (b,r) i ∧ P i then 1 else 0 : ℕ) =
      (S.image u).card := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    congr 1
    ext r
    rw [mem_filter, mem_image, and_iff_right (mem_univ r)]
    constructor
    · rintro ⟨i, ⟨hb, hr⟩, hi⟩
      have hs : i ∈ S := mem_filter.mpr ⟨mem_univ _, hb, hi⟩
      exact ⟨i, hs, hr (active i hs)⟩
    · rintro ⟨i, hi, hr⟩
      exact ⟨i, ⟨(mem_filter.mp hi).2.1, fun _ => hr⟩, (mem_filter.mp hi).2.2⟩
  rw [count, count]
  let f : Fin p → Fin p := fun r =>
    if hr : ∃ i ∈ S, d i = r then c hr.choose else r
  apply card_le_card_of_surjOn f
  intro r hr
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hr
  refine ⟨d i, mem_image_of_mem _ hi, ?_⟩
  have hx : ∃ j ∈ S, d j = d i := ⟨i, hi, rfl⟩
  unfold f
  rw [dif_pos hx]
  obtain ⟨hj, he⟩ := hx.choose_spec
  by_cases eq : hx.choose = i
  · rw [eq]
  have e : (hx.choose, i) ∈ edges p n B d :=
    mem_filter.mpr ⟨mem_univ _, eq, active _ hj, active _ hi,
      ⟨b, (mem_filter.mp hj).2.1, (mem_filter.mp hi).2.1⟩, he⟩
  exact (mem_filter.mp (h e)).2.2.2.2.2

theorem dominance (n : ι → ℕ) (B : β → ι → Prop) {c d : ι → Fin p}
    (h : edges p n B d ⊆ edges p n B c) (a : ι → Fin L) :
    score L (lower p n) (split p n B c) a ≤ score L (lower p n) (split p n B d) a := by
  simp only [score, Fintype.sum_prod_type]
  apply sum_le_sum
  intro b _
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_le_sum fun x _ => row_le n B h b (fun i => x.val ≡ (a i).val [MOD lower p n i])

/-- Keep just one representative of each inclusion-minimal edge set. -/
def options (p : ℕ) (n : ι → ℕ) (B : β → ι → Prop) : Finset (ι → Fin p) :=
  (frontier p n B).image fun c =>
    (show ∃ d, edges p n B d = edges p n B c from ⟨c, rfl⟩).choose

lemma cofinal (n : ι → ℕ) (B : β → ι → Prop) (c : ι → Fin p) :
    ∃ d ∈ options p n B, edges p n B d ⊆ edges p n B c := by
  obtain ⟨d, hd, he⟩ := refine_digit n B c
  have e : ∃ u, edges p n B u = edges p n B d := ⟨d, rfl⟩
  exact ⟨e.choose, mem_image_of_mem _ hd, e.choose_spec.symm ▸ he⟩

def solve (ps : List ℕ) (n : ι → ℕ) {γ : Type} [Fintype γ] (B : γ → ι → Prop) : ℕ :=
  match ps with
  | [] => ∑ b, if ∃ i, B b i then 1 else 0
  | p :: qs => (options p n B).sup fun c => solve qs (lower p n) (split p n B c)

omit [Fintype ι] in
lemma lower_dvd (hp : p.Prime) (n : ι → ℕ) (hd : ∀ i, n i ∣ p * L) :
    ∀ i, lower p n i ∣ L := by
  intro i
  unfold lower
  split
  next h => exact Nat.dvd_of_mul_dvd_mul_left hp.pos (by rw [Nat.mul_div_cancel' h]; exact hd i)
  next h => exact (hp.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left (hd i)

theorem optimal (ps : List ℕ) (prime : ∀ p ∈ ps, Nat.Prime p)
    (hL : 0 < L) (eq : ps.prod = L) (n : ι → ℕ) (hd : ∀ i, n i ∣ L)
    (B : β → ι → Prop) :
    (∃ a, score L n B a = solve ps n B) ∧
    ∀ a, score L n B a ≤ solve ps n B := by
  induction ps generalizing β L n with
  | nil =>
    subst L
    have e (a : ι → Fin 1) : score 1 n B a = solve [] n B := by
      have hn (i : ι) : n i = 1 := Nat.eq_one_of_dvd_one (hd i)
      simp [score, solve, hn, Nat.ModEq]
    exact ⟨⟨fun _ => (0 : Fin 1), e _⟩, fun a => (e a).le⟩
  | cons p qs ih =>
    rw [List.prod_cons] at eq
    subst L
    have hp := prime p (by simp)
    have hq : 0 < qs.prod := Nat.pos_of_ne_zero fun h => by simp [h] at hL
    obtain ⟨E, he⟩ := transition hp hq n hd B
    have recu (c : ι → Fin p) := ih (fun r hr => prime r (by simp [hr])) hq rfl
      (lower p n) (lower_dvd hp n hd) (split p n B c)
    rw [solve]
    constructor
    · obtain ⟨d, hd', _⟩ := cofinal n B (fun _ => (⟨0, hp.pos⟩ : Fin p))
      obtain ⟨c, _, hc⟩ := exists_mem_eq_sup (options p n B) ⟨d, hd'⟩
        (fun c => solve qs (lower p n) (split p n B c))
      obtain ⟨a, ha⟩ := (recu c).1
      exact ⟨_, (he c a).trans (ha.trans hc.symm)⟩
    · intro a
      let c := fun i => (E.symm (a i)).1
      let v := fun i => (E.symm (a i)).2
      obtain ⟨d, hd', h⟩ := cofinal n B c
      have e : score (p * qs.prod) n B a = score qs.prod (lower p n) (split p n B c) v := by
        simpa [c, v] using he c v
      rw [e]
      exact (dominance n B h v).trans (((recu d).2 v).trans (Finset.le_sup
        (f := fun u => solve qs (lower p n) (split p n B u)) hd'))

def rootMask (_ : Unit) (_ : ι) : Prop := True

lemma count_score (n : ι → ℕ) (a : ι → Fin L) :
    coverCount L n (fun i => (a i).val) = score L n rootMask a := by
  unfold score
  rw [Fintype.sum_unique, Fin.sum_univ_eq_sum_range
    (fun x => if ∃ i, rootMask () i ∧ x ≡ (a i).val [MOD n i] then 1 else 0)]
  simp only [rootMask, true_and, ← sum_filter, sum_const, smul_eq_mul, mul_one,
    coverCount, Covered, Int.natCast_modEq_iff]

theorem structural_max (ps : List ℕ) (prime : ∀ p ∈ ps, Nat.Prime p)
    (hL : 0 < L) (eq : ps.prod = L) (n : ι → ℕ) (hd : ∀ i, n i ∣ L) :
    IsGreatest {δ : ℝ | ∃ a : ι → ℤ, HasNatDensity {x : ℕ | Covered n a x} δ}
      ((solve ps n rootMask : ℝ) / L) := by
  obtain ⟨⟨a, ha⟩, upper⟩ := optimal ps prime hL eq n hd rootMask
  constructor
  · refine ⟨fun i => (a i).val, ?_⟩
    rw [← ha, ← count_score]
    exact hasNatDensity_covered hL n hd _
  · rintro δ ⟨b, hb⟩
    have he : δ = (coverCount L n b : ℝ) / L :=
      tendsto_nhds_unique hb (hasNatDensity_covered hL n hd b)
    obtain ⟨v, hv⟩ := Erdos278.normalize n (fun i => Nat.pos_of_dvd_of_pos (hd i) hL) L b
    let w : ι → Fin L := fun i => ⟨(v i).val, lt_of_lt_of_le (v i).isLt
      (Nat.le_of_dvd hL (hd i))⟩
    have hc : coverCount L n b = score L n rootMask w := hv.trans (count_score n w)
    rw [he, hc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast upper w) (by positivity)


/-- The payoff of a single digit against a row and an arbitrary residual hit mask. -/
def gain (p : ℕ) (n : ι → ℕ) (B : β → ι → Prop) (u : ι → Fin p)
    (b : β) (P : ι → Prop) : ℕ :=
  ∑ r : Fin p, if ∃ i, split p n B u (b,r) i ∧ P i then 1 else 0

omit [Fintype β] in
lemma pair_gain (n : ι → ℕ) (B : β → ι → Prop) (u : ι → Fin p)
    {b : β} {i j : ι} (hi : B b i) (hj : B b j) (pi : p ∣ n i) (pj : p ∣ n j) :
    gain p n B u b (fun k => k = i ∨ k = j) = if u i = u j then 1 else 2 := by
  have e (r : Fin p) : (∃ k, split p n B u (b,r) k ∧ (k = i ∨ k = j)) ↔
      r ∈ ({u i, u j} : Finset (Fin p)) := by
    simp only [mem_insert, mem_singleton]
    constructor
    · rintro ⟨k, ⟨_, h⟩, rfl | rfl⟩
      · exact Or.inl (h pi).symm
      · exact Or.inr (h pj).symm
    · rintro (rfl | rfl)
      · exact ⟨i, ⟨hi, fun _ => rfl⟩, Or.inl rfl⟩
      · exact ⟨j, ⟨hj, fun _ => rfl⟩, Or.inr rfl⟩
  unfold gain
  simp_rw [e]
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  have hf : (univ.filter fun r => r ∈ ({u i, u j} : Finset (Fin p))) = {u i, u j} := by
    ext r
    simp only [mem_filter, mem_univ, true_and]
  rw [hf]
  by_cases h : u i = u j <;> simp [h]

/-- For one digit, convex domination over all live row tests collapses to
pure domination by every positive-weight member. Pair tests force this. -/
theorem mixture_iff (n : ι → ℕ) (B : β → ι → Prop) (c : ι → Fin p)
    (w : (ι → Fin p) → ℝ) (hw : ∀ d, 0 ≤ w d) (mass : ∑ d, w d = 1) :
    (∀ b P, (gain p n B c b P : ℝ) ≤ ∑ d, w d * gain p n B d b P) ↔
    ∀ d, 0 < w d → edges p n B d ⊆ edges p n B c := by
  constructor
  · intro h d hd
    rintro ⟨i,j⟩ he
    obtain ⟨_, hij, pi, pj, ⟨b, hi, hj⟩, eq⟩ := mem_filter.mp he
    refine mem_filter.mpr ⟨mem_univ _, hij, pi, pj, ⟨b, hi, hj⟩, ?_⟩
    change c i = c j
    change d i = d j at eq
    by_contra ne
    specialize h b (fun k => k = i ∨ k = j)
    simp_rw [pair_gain n B _ hi hj pi pj] at h
    rw [if_neg ne] at h
    have strict : (∑ u, w u * (↑(if u i = u j then 1 else 2 : ℕ) : ℝ)) <
        ∑ u, w u * 2 := by
      apply sum_lt_sum
      · intro u _
        apply mul_le_mul_of_nonneg_left _ (hw u)
        split <;> norm_num
      · exact ⟨d, mem_univ _, by rw [if_pos eq]; norm_num; linarith⟩
    rw [← sum_mul, mass] at strict
    exact (not_lt_of_ge h) (by simpa using strict)
  · intro h b P
    calc
      _ = ∑ d, w d * (gain p n B c b P : ℝ) := by rw [← sum_mul, mass, one_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro d _
        rcases (hw d).eq_or_lt with he | he
        · rw [← he, zero_mul, zero_mul]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (row_le n B (h d he) b P)) (hw d)

/-- A digit can be fixed before seeing any residual mask exactly when the
graph of co-occurring active indices admits a proper p-coloring. -/
theorem universal_iff (hp : p.Prime) (n : ι → ℕ) (B : β → ι → Prop) (c : ι → Fin p) :
    (∀ (u : ι → Fin p) b P, gain p n B u b P ≤ gain p n B c b P) ↔
    edges p n B c = ∅ := by
  constructor
  · intro h
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨i,j⟩ he
    obtain ⟨_, hij, pi, pj, ⟨b, hi, hj⟩, eq⟩ := mem_filter.mp he
    change i ≠ j at hij
    change c i = c j at eq
    let u : ι → Fin p := fun k => if k = j then ⟨1, hp.one_lt⟩ else ⟨0, hp.pos⟩
    have ne : u i ≠ u j := by simp [u, hij, Fin.ext_iff]
    specialize h u b (fun k => k = i ∨ k = j)
    rw [pair_gain n B u hi hj pi pj, pair_gain n B c hi hj pi pj, if_neg ne, if_pos eq] at h
    omega
  · intro e u b P
    exact row_le n B (c := u) (d := c) (by rw [e]; exact empty_subset _) b P

/-- Only positivity is required. Any order of the period's prime factors works. -/
theorem maximum (A : Finset ℕ) (hA : ∀ i ∈ A, 0 < i) :
    let L := (univ : Finset ↥A).lcm Subtype.val
    IsGreatest {δ : ℝ | ∃ a : ↥A → ℤ,
      HasNatDensity {x : ℕ | Covered (fun n : ↥A => n.val) a x} δ}
      ((solve L.primeFactorsList (fun n : ↥A => n.val) rootMask : ℝ) / L) := by
  let L := (univ : Finset ↥A).lcm Subtype.val
  have hL : L ≠ 0 := by
    intro h
    obtain ⟨i, _, hi⟩ := Finset.lcm_eq_zero_iff.mp h
    exact (hA i i.property).ne' hi
  exact structural_max L.primeFactorsList (fun _ hp => Nat.prime_of_mem_primeFactorsList hp)
    (Nat.pos_of_ne_zero hL) (Nat.prod_primeFactorsList hL) (fun n : ↥A => n.val)
    (fun i => Finset.dvd_lcm (mem_univ i))

#print axioms mixture_iff
#print axioms universal_iff
#print axioms maximum

#print axioms dominance
#print axioms structural_max
end
end Erdos278.Digit
