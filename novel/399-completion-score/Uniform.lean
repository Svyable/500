module
public import Exact
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section
namespace Trifference
open Finset

namespace Uniform

def f : ℕ → ℚ
  | 0 => 1
  | n+1 => f n * (2*n+2) / (2*n+3)

def b (n : ℕ) : ℚ := f n / (2*n+3)

theorem pos (n : ℕ) : 0 < f n := by
  induction n with
  | zero => exact one_pos
  | succ n ih => rw [f]; positivity

theorem pay (n : ℕ) : f (n+1) = b n * (2*n+2) := by
  rw [f,b]; ring

theorem step (n : ℕ) : f (n+1) + b n = f n := by
  rw [pay,b]
  field_simp
  ring

theorem anti {i j : ℕ} (h : i ≤ j) : b j ≤ b i := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have hb : 0 < b j := div_pos (pos j) (by positivity)
    apply le_trans _ ih
    rw [show b (j+1) = f (j+1) / (2*((j+1 : ℕ) : ℚ)+3) from rfl, div_le_iff₀ (by positivity), pay]
    push_cast
    linarith only [hb]

theorem save (i j n : ℕ) (h : i ≤ j) (k : j ≤ n+1) :
    f j + b n*j ≤ f i + b n*i := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have h₁ := anti (show j ≤ n by omega)
    have h₂ := ih (by omega)
    push_cast
    linarith [step j]

theorem tangent (i n : ℕ) : f n + b n*n ≤ f i + b n*i := by
  rcases Nat.le_total i n with h|h
  · exact save i n n h (by omega)
  · induction i, h using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      push_cast
      linarith [anti hj,step j]
end Uniform

open Uniform
variable {α : Type} [DecidableEq α]
theorem uniform_delete (S : Finset α) (E : Finset (Finset α))
    (ok : ∀ e ∈ E, e ⊆ S ∧ e.card = 3) :
    ∃ R ⊆ S, (∀ e ∈ E, ¬ e ⊆ R) ∧
      (∑ x ∈ S, f (deg E x)) ≤ (R.card : ℚ) := by
  by_cases empty : E = ∅
  · subst E
    exact ⟨S,Subset.rfl,by simp,by simp [deg,f]⟩
  obtain ⟨e,he⟩ := nonempty_iff_ne_empty.mpr empty
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < e.card by rw [(ok e he).2]; decide)
  have mem := (ok e he).1 hy
  obtain ⟨x,hx,mx⟩ := exists_max_image S (deg E) ⟨y,mem⟩
  have pos : 0 < deg E x :=
    lt_of_lt_of_le (card_pos.mpr ⟨e,mem_filter.mpr ⟨he,hy⟩⟩) (mx y mem)
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  change deg E x = n+1 at hn
  let F := E.filter fun e => x ∉ e
  have small := card_erase_lt_of_mem hx
  have next : ∀ e ∈ F, e ⊆ S.erase x ∧ e.card = 3 := by
    intro a ha
    obtain ⟨mem',miss⟩ := mem_filter.mp ha
    exact ⟨fun z hz => mem_erase.mpr ⟨fun h => miss (h ▸ hz), (ok a mem').1 hz⟩, (ok a mem').2⟩
  obtain ⟨R,sub,good,size⟩ := uniform_delete (S.erase x) F next
  refine ⟨R, fun z hz => (mem_erase.mp (sub hz)).2, ?_, ?_⟩
  · intro a ha hr
    exact good a (mem_filter.mpr ⟨ha, fun h => (mem_erase.mp (sub (hr h))).1 rfl⟩) hr
  have split : deg E x + F.card = E.card :=
    card_filter_add_card_filter_not (fun a => x ∈ a)
  have diff : ∑ z ∈ S.erase x, deg E z = (∑ z ∈ S.erase x, deg F z) + 2*(n+1) := by
    have a := degrees S E ok
    rw [← add_sum_erase _ _ hx] at a
    rw [degrees _ _ next]
    omega
  have saveAll :
      (∑ z ∈ S.erase x, (f (deg E z) + b n * deg E z)) ≤
      ∑ z ∈ S.erase x, (f (deg F z) + b n * deg F z) := by
    refine sum_le_sum fun z hz => save _ _ _ ?_ ?_
    · exact card_le_card fun a ha => mem_filter.mpr
        ⟨(mem_filter.mp (mem_filter.mp ha).1).1,(mem_filter.mp ha).2⟩
    · rw [← hn]
      exact mx z (mem_erase.mp hz).2
  simp only [sum_add_distrib, ← mul_sum, ← Nat.cast_sum] at saveAll
  rw [diff] at saveAll
  push_cast at saveAll
  rw [← add_sum_erase _ _ hx, hn, pay]
  linarith only [saveAll,size]
termination_by S.card


theorem mean_delete (S : Finset α) (E : Finset (Finset α))
    (ok : ∀ e ∈ E, e ⊆ S ∧ e.card = 3)
    (d : ℕ) (avg : E.card * 3 ≤ S.card * d) :
    ∃ R ⊆ S, (∀ e ∈ E, ¬ e ⊆ R) ∧ f d * S.card ≤ (R.card : ℚ) := by
  obtain ⟨R,sub,good,size⟩ := uniform_delete S E ok
  refine ⟨R,sub,good,?_⟩
  have h := sum_le_sum (s := S) (fun x _ => tangent (deg E x) d)
  rw [sum_const, nsmul_eq_mul, sum_add_distrib, ← mul_sum, ← Nat.cast_sum, degrees S E ok] at h
  have hb : 0 < b d := div_pos (pos d) (by positivity)
  have g := mul_le_mul_of_nonneg_left (show ((E.card * 3 : ℕ) : ℚ) ≤ ↑(S.card*d) by exact_mod_cast avg) hb.le
  push_cast at h g
  linarith only [h,g,size]

variable {m : ℕ}
theorem uniform_code (S : Finset (Word m)) (d : ℕ)
    (avg : (triples S off).card ≤ 2*(S.card*d)) :
    ∃ C : Finset (Codeword m), trifferent C ∧
      f d * S.card ≤ (C.card : ℚ) := by
  let T := triples S off
  let E := T.image support3
  have bound : 6 * E.card ≤ T.card := by
    calc
      _ = ∑ _e ∈ E, 6 := by rw [sum_const, Nat.nsmul_eq_mul, mul_comm]
      _ ≤ ∑ e ∈ E, (T.filter fun t => e = support3 t).card :=
        sum_le_sum fun e he => six S e he
      _ = T.card := by
        rw [incidence E T (fun e t => e = support3 t)]
        have h : ∀ t ∈ T, E.filter (fun e => e = support3 t) = {support3 t} := by
          intro t ht
          ext y
          simp only [mem_filter,mem_singleton]
          exact and_iff_right_of_imp (fun eq => eq.symm ▸ mem_image_of_mem support3 ht)
        calc
          _ = ∑ _t ∈ T, 1 := sum_congr rfl fun t ht => by rw [h t ht, card_singleton]
          _ = _ := by rw [sum_const, Nat.nsmul_eq_mul, mul_one]
  have ok : ∀ e ∈ E, e ⊆ S ∧ e.card = 3 := by
    intro e he
    obtain ⟨⟨x,y,z⟩, ht, rfl⟩ := mem_image.mp he
    obtain ⟨h₁,h₂₃⟩ := mem_product.mp (mem_filter.mp ht).1
    obtain ⟨h₂,h₃⟩ := mem_product.mp h₂₃
    exact ⟨insert_subset h₁ (insert_subset h₂ (singleton_subset_iff.mpr h₃)),
      card_triple_eq_three_iff.mpr (mem_filter.mp ht).2.1⟩
  obtain ⟨R,sub,good,size⟩ := mean_delete S E ok d (by change T.card ≤ _ at avg; omega)
  have empty : triples R off = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨x,y,z⟩ ht
    obtain ⟨h₁,h₂₃⟩ := mem_product.mp (mem_filter.mp ht).1
    obtain ⟨h₂,h₃⟩ := mem_product.mp h₂₃
    have h : (x,y,z) ∈ T := mem_filter.mpr ⟨mem_product.mpr
      ⟨sub h₁, mem_product.mpr ⟨sub h₂, sub h₃⟩⟩, (mem_filter.mp ht).2⟩
    exact good _ (mem_image_of_mem support3 h)
      (insert_subset h₁ (insert_subset h₂ (singleton_subset_iff.mpr h₃)))
  obtain ⟨C,hc,hle⟩ := delete R off
  have noPairs : pairs R off = ∅ := by simp [pairs,off]
  simp only [noPairs, empty, card_empty] at hle
  change 6*E.card ≤ (triples S off).card at bound
  exact ⟨C,hc,le_trans size (by exact_mod_cast (show R.card ≤ C.card by omega))⟩


def pivotDegree (m : ℕ) := (25^m + 2 - 3*9^m) / 2

theorem degree_eq (m : ℕ) : 2*pivotDegree m + 3*9^m = 25^m + 2 := by
  have h : 3*9^m ≤ 25^m + 2 := by
    induction m with
    | zero => decide
    | succ m ih =>
      have hp : 0 < 25^m := Nat.pow_pos (by decide)
      rw [pow_succ,pow_succ]
      omega
  have odd (a : ℕ) (ha : a%2 = 1) : a^m%2 = 1 := by
    rw [Nat.pow_mod,ha,one_pow]; decide
  unfold pivotDegree
  have h25 := odd 25 (by decide)
  have h9 := odd 9 (by decide)
  omega

theorem uniform_product (m : ℕ) :
    ∃ C : Finset (Codeword m), trifferent C ∧
      f (pivotDegree m) * (9:ℚ)^m ≤ (C.card : ℚ) := by
  have h := exact_product m
  have hd := congrArg (fun t : ℕ => t * 9^m) (degree_eq m)
  simp only [Nat.add_mul, Nat.mul_assoc, ← Nat.mul_pow] at hd
  have a : (triples (univ : Finset (Word m)) off).card ≤
      2*((univ : Finset (Word m)).card * pivotDegree m) := by
    rw [word_count, Nat.mul_comm (9^m)]
    change 2 * (pivotDegree m * 9 ^ m) + 3 * 81 ^ m = 225 ^ m + 2 * 9 ^ m at hd
    omega
  simpa only [word_count,Nat.cast_pow,Nat.cast_ofNat] using uniform_code _ _ a
end Trifference
