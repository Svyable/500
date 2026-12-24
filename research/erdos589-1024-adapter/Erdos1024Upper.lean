module

public import Erdos589Adapter
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

open Finset Real Filter
open scoped Classical
namespace Erdos589Adapter

variable {n : ℕ}
abbrev Family (n : ℕ) := Finset (Finset (Fin n))

/-- Linear subfamilies of the allowed triples. -/
noncomputable def pack (A : Family n) := A.powerset.filter IsLinear

noncomputable def Z (x : ℝ) (A : Family n) : ℝ := ∑ H ∈ pack A, x ^ H.card

lemma in_pack {A H : Family n} : H ∈ pack A ↔ H ⊆ A ∧ IsLinear H := by
  simp only [pack, mem_filter, mem_powerset]

lemma Zpos {x : ℝ} (hx : 0 < x) (A : Family n) : 0 < Z x A := by
  apply sum_pos (fun _ _ => pow_pos hx _)
  exact ⟨∅, in_pack.mpr ⟨empty_subset _, by constructor <;> simp⟩⟩

lemma Zmono {x : ℝ} (hx : 0 < x) {A B : Family n} (h : A ⊆ B) : Z x A ≤ Z x B := by
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => (pow_pos hx _).le)
  intro H hH
  exact in_pack.mpr ⟨(in_pack.mp hH).1.trans h, (in_pack.mp hH).2⟩

def compatible (e : Finset (Fin n)) (A : Family n) :=
  A.filter (fun f => (e ∩ f).card ≤ 1)

/-- Split at one triple. Those packings which use it have to avoid its neighbors. -/
lemma Zinsert (x : ℝ) {A : Family n} {e : Finset (Fin n)} (he : e ∉ A)
    (hc : e.card = 3) :
    Z x (insert e A) = x * Z x (compatible e A) + Z x A := by
  have h0 : (pack (insert e A)).filter (fun H => e ∉ H) = pack A := by
    ext H
    rw [mem_filter, in_pack, in_pack]
    constructor
    · rintro ⟨⟨h, hl⟩, hn⟩
      refine ⟨?_, hl⟩
      intro f hf
      exact (mem_insert.mp (h hf)).resolve_left (fun hfe => hn (hfe ▸ hf))
    · rintro ⟨h, hl⟩
      exact ⟨⟨h.trans (subset_insert _ _), hl⟩, fun h' => he (h h')⟩
  unfold Z
  rw [← sum_filter_add_sum_filter_not _ (fun H => e ∈ H), h0, mul_sum]
  congr 1
  symm
  have hn : ∀ H ∈ pack (compatible e A), e ∉ H :=
    fun _ h h' => he (mem_filter.mp ((in_pack.mp h).1 h')).1
  apply sum_bij (fun H _ => insert e H)
  · intro H h
    obtain ⟨hs, hu, hl⟩ := in_pack.mp h
    refine mem_filter.mpr ⟨in_pack.mpr ⟨?_, ?_, ?_⟩, mem_insert_self _ _⟩
    · exact insert_subset_insert e (hs.trans (filter_subset _ _))
    · intro a ha
      rcases mem_insert.mp ha with rfl | ha
      · exact hc
      · exact hu a ha
    · intro a ha₀ b hb₀ hab
      rcases mem_insert.mp ha₀ with rfl | ha <;> rcases mem_insert.mp hb₀ with rfl | hb
      · exact (hab rfl).elim
      · exact (mem_filter.mp (hs hb)).2
      · rw [inter_comm]
        exact (mem_filter.mp (hs ha)).2
      · exact hl a ha b hb hab
  · intro H h K k heq
    simpa only [erase_insert (hn H h), erase_insert (hn K k)] using
      congrArg (fun L : Family n => L.erase e) heq
  · intro H h
    obtain ⟨hH, heH⟩ := mem_filter.mp h
    obtain ⟨hs, hu, hl⟩ := in_pack.mp hH
    refine ⟨H.erase e, in_pack.mpr ⟨?_, ?_, ?_⟩, insert_erase heH⟩
    · intro f hf
      obtain ⟨hne, hf⟩ := mem_erase.mp hf
      exact mem_filter.mpr ⟨(mem_insert.mp (hs hf)).resolve_left hne, hl e heH f hf hne.symm⟩
    · exact fun f hf => hu f (mem_erase.mp hf).2
    · exact fun a ha b hb => hl a (mem_erase.mp ha).2 b (mem_erase.mp hb).2
  · intro H h
    rw [card_insert_of_notMem (hn H h), pow_succ, mul_comm]

def triples (n : ℕ) := (univ : Finset (Fin n)).powersetCard 3

lemma conflicts {A : Family n} (hA : A ⊆ triples n) {e : Finset (Fin n)}
    (hc : e.card = 3) : (A \ compatible e A).card ≤ 3 * n := by
  let B := fun p : Finset (Fin n) => univ.image (fun v : Fin n => insert v p)
  have hsub : A \ compatible e A ⊆ (e.powersetCard 2).biUnion B := by
    intro f hf
    obtain ⟨ha, hn⟩ := mem_sdiff.mp hf
    have hf3 := (mem_powersetCard.mp (hA ha)).2
    have hi : 2 ≤ (e ∩ f).card := by
      by_contra! h
      exact hn (mem_filter.mpr ⟨ha, by omega⟩)
    obtain ⟨p, hp, hp2⟩ := exists_subset_card_eq hi
    have hpf := hp.trans inter_subset_right
    have hx : (f \ p).card = 1 := by rw [card_sdiff_of_subset hpf, hf3, hp2]
    obtain ⟨v, hv⟩ := card_eq_one.mp hx
    refine mem_biUnion.mpr ⟨p, mem_powersetCard.mpr ⟨hp.trans inter_subset_left, hp2⟩,
      mem_image.mpr ⟨v, mem_univ _, ?_⟩⟩
    rw [← singleton_union, ← hv, sdiff_union_of_subset hpf]
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _p ∈ e.powersetCard 2, n := by
      apply sum_le_sum
      intro p _
      exact card_image_le.trans (by simp)
    _ = _ := by rw [sum_const, smul_eq_mul, card_powersetCard, hc]; rfl

lemma Zupper {x : ℝ} (hx : 0 < x) {A : Family n} (hA : A ⊆ triples n)
    (B : Family n) :
    Z x (A ∪ B) ≤ (1 + x) ^ A.card * Z x B := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert e A he ih =>
    have h3 := (mem_powersetCard.mp (hA (mem_insert_self e A))).2
    have h := ih ((subset_insert _ _).trans hA)
    rw [insert_union, card_insert_of_notMem he, pow_succ', mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity))
    by_cases hm : e ∈ A ∪ B
    · rw [insert_eq_of_mem hm]
      exact le_mul_of_one_le_left (Zpos hx _).le (by linarith)
    · rw [Zinsert x hm h3, add_mul, one_mul, add_comm]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (Zmono hx
        (show compatible e (A ∪ B) ⊆ A ∪ B from filter_subset _ _)) hx.le) _

lemma Zstep (hn : 0 < n) {A : Family n} (hA : A ⊆ triples n)
    {e : Finset (Fin n)} (he : e ∉ A) (hc : e.card = 3) :
    (1 + 1 / (9 * (n : ℝ))) * Z (1 / (3 * (n : ℝ))) A ≤
      Z (1 / (3 * (n : ℝ))) (insert e A) := by
  let x := 1 / (3 * (n : ℝ))
  have hx : 0 < x := by unfold x; positivity
  have hs : compatible e A ⊆ A := filter_subset _ _
  have h := Zupper hx (sdiff_subset.trans hA : A \ compatible e A ⊆ triples n)
    (compatible e A)
  rw [sdiff_union_of_subset hs] at h
  have hp : (1 + x) ^ (A \ compatible e A).card ≤ (3 : ℝ) := by
    calc
      _ ≤ (1 + x) ^ (3 * n) := pow_le_pow_right₀ (by linarith) (conflicts hA hc)
      _ ≤ (exp x) ^ (3 * n) := pow_le_pow_left₀ (by positivity)
        (by rw [add_comm]; exact Real.add_one_le_exp x) _
      _ ≤ 3 := by
        rw [← Real.exp_nat_mul, show ((3 * n : ℕ) : ℝ) * x = 1 by
          unfold x; push_cast; field_simp]
        linarith [Real.exp_one_lt_d9]
  have hh := h.trans (mul_le_mul_of_nonneg_right hp (Zpos hx _).le)
  change (1 + 1 / (9 * (n : ℝ))) * Z x A ≤ Z x (insert e A)
  rw [Zinsert x he hc, show 1 / (9 * (n : ℝ)) = x / 3 by unfold x; ring]
  nlinarith [mul_le_mul_of_nonneg_left hh hx.le]

lemma Zlower (hn : 0 < n) {A B : Family n} (hA : A ⊆ triples n)
    (hB : B ⊆ triples n) (hd : Disjoint A B) :
    (1 + 1 / (9 * (n : ℝ))) ^ A.card * Z (1 / (3 * (n : ℝ))) B ≤
      Z (1 / (3 * (n : ℝ))) (A ∪ B) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert e A he ih =>
    have ha := (subset_insert e A).trans hA
    have h3 := (mem_powersetCard.mp (hA (mem_insert_self e A))).2
    have hdis := disjoint_of_subset_left (subset_insert e A) hd
    have hne : e ∉ A ∪ B := by
      intro h
      exact disjoint_left.mp hd (mem_insert_self e A) ((mem_union.mp h).resolve_left he)
    rw [insert_union, card_insert_of_notMem he, pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih ha hdis) (by positivity)).trans
      (Zstep hn (union_subset ha hB) hne h3)

/-- A sufficient finite inequality. A packing missing all triples in a
fixed k-set loses a factor for each of the k choose 3 forbidden triples. -/
theorem finite_upper (hn : 0 < n) (k : ℕ)
    (hk : (n.choose k : ℝ) < (1 + 1 / (9 * (n : ℝ))) ^ (k.choose 3)) :
    ∃ E : Family n, IsLinear E ∧ ∀ I, IsIndep E I → I.card < k := by
  let x : ℝ := 1 / (3 * (n : ℝ))
  let q : ℝ := (1 + 1 / (9 * (n : ℝ))) ^ (k.choose 3)
  let A := triples n
  let K := (univ : Finset (Fin n)).powersetCard k
  let B := fun S : Finset (Fin n) => A \ S.powersetCard 3
  have hx : 0 < x := by unfold x; positivity
  have hq : 0 < q := by unfold q; positivity
  have hbound : ∀ S ∈ K, q * Z x (B S) ≤ Z x A := by
    intro S hS
    have hs : S.powersetCard 3 ⊆ A := by
      intro e he
      exact mem_powersetCard.mpr ⟨subset_univ _, (mem_powersetCard.mp he).2⟩
    have h := Zlower hn hs (sdiff_subset : B S ⊆ A) disjoint_sdiff_self_right
    rw [union_sdiff_of_subset hs, card_powersetCard, (mem_powersetCard.mp hS).2] at h
    exact h
  by_contra! hbad
  have hcover : ∀ H ∈ pack A, ∃ S ∈ K, H ∈ pack (B S) := by
    intro H hH
    obtain ⟨hs, hl⟩ := in_pack.mp hH
    obtain ⟨I, hi, hki⟩ := hbad H hl
    obtain ⟨S, hsi, hsc⟩ := exists_subset_card_eq hki
    refine ⟨S, mem_powersetCard.mpr ⟨subset_univ _, hsc⟩, in_pack.mpr ⟨?_, hl⟩⟩
    intro e he
    exact mem_sdiff.mpr ⟨hs he, fun h => hi e he ((mem_powersetCard.mp h).1.trans hsi)⟩
  have hz : Z x A ≤ ∑ S ∈ K, Z x (B S) := by
    calc
      Z x A ≤ ∑ H ∈ pack A, ∑ S ∈ K, if H ∈ pack (B S) then x ^ H.card else 0 := by
        apply sum_le_sum
        intro H hH
        obtain ⟨S, hs, hm⟩ := hcover H hH
        apply le_trans _ (single_le_sum (f := fun T => if H ∈ pack (B T) then x ^ H.card else 0)
          (fun _ _ => by split <;> positivity) hs)
        simp [hm]
      _ ≤ _ := by
        rw [sum_comm]
        apply sum_le_sum
        intro S _
        rw [← sum_filter]
        exact sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp h).2)
          (fun _ _ _ => (pow_pos hx _).le)
  have hlt : q * Z x A < q * Z x A := calc
    _ ≤ q * ∑ S ∈ K, Z x (B S) := mul_le_mul_of_nonneg_left hz hq.le
    _ ≤ ∑ _S ∈ K, Z x A := by rw [mul_sum]; exact sum_le_sum hbound
    _ = (n.choose k : ℝ) * Z x A := by simp [K]
    _ < _ := mul_lt_mul_of_pos_right hk (Zpos hx _)
  exact lt_irrefl _ hlt

lemma count_gap (hn : 3 ≤ n) {k : ℕ} (hk : 4 ≤ k)
    (hlarge : 32 * Real.sqrt ((n : ℝ) * Real.log n) < k) :
    (n.choose k : ℝ) < (1 + 1 / (9 * (n : ℝ))) ^ (k.choose 3) := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hlog := Real.log_pos (show (1 : ℝ) < n by linarith)
  have hs : 480 * (n : ℝ) * Real.log n < (k : ℝ)^2 := by
    have hh := pow_lt_pow_left₀ hlarge (by positivity) (by decide : (2 : ℕ) ≠ 0)
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hh
    nlinarith [mul_pos hn0 hlog]
  have hchoose : (k : ℝ)^3 / 48 ≤ k.choose 3 := by
    have hh : (k : ℝ) / 2 ≤ ((k + 1 - 3 : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
      exact_mod_cast (by omega : k ≤ (k + 1 - 3) * 2)
    apply le_trans _ (Nat.pow_le_choose (α := ℝ) 3 k)
    rw [show Nat.factorial 3 = 6 by decide]
    push_cast
    rw [show k + 1 - 3 = k - 2 by omega] at hh
    nlinarith [pow_le_pow_left₀ (by positivity) hh 3]
  let r := 1 + 1 / (9 * (n : ℝ))
  have hr : 0 < r := by unfold r; positivity
  have hrl : 1 / (10 * (n : ℝ)) ≤ Real.log r := by
    apply le_trans _ (Real.one_sub_inv_le_log_of_pos hr)
    unfold r
    field_simp
    linarith
  have hgap : (k : ℝ) * Real.log n < (k.choose 3 : ℝ) * Real.log r := calc
    _ < (k : ℝ)^3 / 48 * (1 / (10 * (n : ℝ))) := by
      field_simp
      nlinarith [mul_lt_mul_of_pos_left hs hk0]
    _ ≤ _ := mul_le_mul hchoose hrl (by positivity) (by positivity)
  have ht : (n : ℝ)^k < r ^ (k.choose 3) := by
    apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    rwa [Real.log_pow, Real.log_pow]
  exact lt_of_le_of_lt (by exact_mod_cast Nat.choose_le_pow n k) ht

/-- Explicit uniform construction bound. -/
theorem small_independence (hn : 3 ≤ n) :
    ∃ E : Family n, IsLinear E ∧
      ∀ I, IsIndep E I → (I.card : ℝ) ≤ 32 * Real.sqrt ((n : ℝ) * Real.log n) := by
  let t := 32 * Real.sqrt ((n : ℝ) * Real.log n)
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 1 ≤ Real.log n := by
    have he : Real.exp 1 ≤ n := by linarith [Real.exp_one_lt_d9]
    simpa using Real.log_le_log (Real.exp_pos 1) he
  have ht : 3 ≤ t := by
    have hh : 1 ≤ Real.sqrt ((n : ℝ) * Real.log n) := by
      have := Real.sqrt_le_sqrt (show 1 ≤ (n : ℝ) * Real.log n by nlinarith)
      simpa using this
    unfold t
    linarith
  have hk : 4 ≤ ⌊t⌋₊ + 1 := by
    have : 3 ≤ ⌊t⌋₊ := Nat.le_floor (by simpa using ht)
    omega
  obtain ⟨E, he, hi⟩ := finite_upper (by omega : 0 < n) _
    (count_gap hn hk (by rw [Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one t))
  refine ⟨E, he, fun I hI => ?_⟩
  exact (Nat.cast_le.mpr (Nat.le_of_lt_succ (hi I hI))).trans (Nat.floor_le (by linarith : 0 ≤ t))

#print axioms finite_upper
#print axioms small_independence

end Erdos589Adapter
