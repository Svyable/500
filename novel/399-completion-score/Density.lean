module
public import Overlap

@[expose] public section
namespace Trifference
open Finset

namespace Cost

def slope (n v : ℕ) := max 79925 (1 + (999999999 - v) / (2*n+3))

def w : ℕ → ℕ
  | 0 => 0
  | n+1 => let v := w n; v + slope n v

def b (n : ℕ) := slope n (w n)

theorem step (n : ℕ) : w (n+1) = w n + b n := by rw [w]; rfl

theorem mono (i j : ℕ) (h : i ≤ j) : w i ≤ w j := by
  induction j, h using Nat.le_induction with
  | base => exact Nat.le_refl _
  | succ j _ ih => rw [step]; omega

theorem anti {i j : ℕ} (h : i ≤ j) : b j ≤ b i := by
  unfold b slope
  apply max_le_max (Nat.le_refl _)
  apply Nat.add_le_add_left
  have h₁ := mono i j h
  exact le_trans (Nat.div_le_div_right (show 999999999 - w j ≤ 999999999 - w i by omega))
    (Nat.div_le_div_left (by omega) (by omega))

theorem pay (n : ℕ) : 1000000000 ≤ w (n+1) + b n * (2*(n+1)) := by
  have h : (999999999 - w n)/(2*n+3) < b n := by unfold b slope; omega
  have g := (Nat.div_lt_iff_lt_mul (by omega)).mp h
  rw [step]
  rw [show b n * (2*n+3) = b n * (2*(n+1)) + b n by ring] at g
  omega

theorem save (i j n : ℕ) (h : i ≤ j) (k : j ≤ n+1) :
    w i + b n*j ≤ w j + b n*i := by
  induction j, h using Nat.le_induction with
  | base => exact Nat.le_refl _
  | succ j _ ih =>
    have h₁ := anti (show j ≤ n by omega)
    have h₂ := ih (by omega)
    rw [step, Nat.mul_succ]
    omega

set_option maxRecDepth 5000 in
theorem pivot : w 313 = 949967514 ∧ b 313 = 79925 := by decide +kernel

theorem line (i : ℕ) : w i ≤ 924950989 + 79925*i := by
  obtain ⟨hw,hb⟩ := pivot
  rcases Nat.le_total i 313 with h|h
  · have hh := save i 313 313 h (by decide)
    rw [hb] at hh
    omega
  · induction i, h using Nat.le_induction with
    | base => omega
    | succ i hi ih =>
      have hh := anti hi
      rw [step]
      omega
end Cost

variable {α : Type} [DecidableEq α]

def deg (E : Finset (Finset α)) (x : α) := (E.filter fun e => x ∈ e).card

theorem degrees (S : Finset α) (E : Finset (Finset α))
    (ok : ∀ e ∈ E, e ⊆ S ∧ e.card = 3) :
    ∑ x ∈ S, deg E x = E.card * 3 := by
  unfold deg
  rw [incidence S E (fun x e => x ∈ e)]
  calc
    _ = ∑ _e ∈ E, 3 := by
      refine sum_congr rfl fun e he => ?_
      have h : S.filter (fun x => x ∈ e) = e := by
        ext x
        simp only [mem_filter, and_iff_right_of_imp (fun hx => (ok e he).1 hx)]
      rw [h, (ok e he).2]
    _ = _ := by rw [sum_const, Nat.nsmul_eq_mul]

open Cost

/-- Removing a maximum degree vertex releases enough total potential to pay
for that deletion, even when its incident edges overlap away from it. -/
theorem density_delete (S : Finset α) (E : Finset (Finset α))
    (ok : ∀ e ∈ E, e ⊆ S ∧ e.card = 3) :
    ∃ R ⊆ S, (∀ e ∈ E, ¬ e ⊆ R) ∧
      1000000000*S.card ≤ 1000000000*R.card + ∑ x ∈ S, w (deg E x) := by
  by_cases empty : E = ∅
  · subst E
    exact ⟨S,Subset.rfl,by simp,Nat.le_add_right _ _⟩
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
  obtain ⟨R,sub,good,size⟩ := density_delete (S.erase x) F next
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
      (∑ z ∈ S.erase x, (w (deg F z) + b n * deg E z)) ≤
      ∑ z ∈ S.erase x, (w (deg E z) + b n * deg F z) := by
    refine sum_le_sum fun z hz => save _ _ _ ?_ ?_
    · exact card_le_card fun a ha => mem_filter.mpr
        ⟨(mem_filter.mp (mem_filter.mp ha).1).1,(mem_filter.mp ha).2⟩
    · rw [← hn]
      exact mx z (mem_erase.mp hz).2
  simp only [sum_add_distrib, ← mul_sum] at saveAll
  rw [diff, Nat.mul_add] at saveAll
  rw [← add_sum_erase _ _ hx, hn]
  have count := card_erase_add_one hx
  have hpay := pay n
  omega
termination_by S.card

theorem density_linear (S : Finset α) (E : Finset (Finset α))
    (ok : ∀ e ∈ E, e ⊆ S ∧ e.card = 3) :
    ∃ R ⊆ S, (∀ e ∈ E, ¬ e ⊆ R) ∧
      75049011*S.card ≤ 1000000000*R.card + 239775*E.card := by
  obtain ⟨R,sub,good,size⟩ := density_delete S E ok
  have h := sum_le_sum (s := S) (fun x _ => line (deg E x))
  rw [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, ← mul_sum, degrees S E ok] at h
  exact ⟨R,sub,good,by omega⟩

variable {m : ℕ}
theorem density_code (S : Finset (Word m)) :
    ∃ C : Finset (Codeword m), trifferent C ∧
      150098022*S.card ≤ 2000000000*C.card + 79925*(triples S off).card := by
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
  obtain ⟨R,sub,good,size⟩ := density_linear S E ok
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
  exact ⟨C,hc,by omega⟩


theorem density_thin (S : Finset (Word m)) (a b K : ℕ) (hd : 0 < a+b)
    (cap : ∀ C : Finset (Codeword m), trifferent C → C.card ≤ K) :
    150098022 * ((a+b)^2 * (a*S.card)) ≤
      (a+b)^3 * (2000000000*K) + 79925 * (a^3 * (triples S off).card) := by
  let d := a+b
  have hsum :
      (∑ R ∈ S.powerset, mass S a b R * (150098022*R.card)) ≤
      ∑ R ∈ S.powerset, mass S a b R * (2000000000*K + 79925 * (triples R off).card) := by
    refine sum_le_sum fun R _ => Nat.mul_le_mul_left _ ?_
    obtain ⟨C,hC,hle⟩ := density_code R
    have h := cap C hC
    omega
  have sw (R : Finset (Word m)) :
      mass S a b R * (150098022*R.card) = 150098022 * (mass S a b R * R.card) := mul_left_comm _ _ _
  have st (R : Finset (Word m)) :
      mass S a b R * (79925 * (triples R off).card) =
      79925 * (mass S a b R * (triples R off).card) := mul_left_comm _ _ _
  simp only [st, sw, Nat.mul_add, sum_add_distrib] at hsum
  rw [← mul_sum, ← sum_mul, mass_sum, ← mul_sum] at hsum
  have h := Nat.mul_le_mul_left (d^3) hsum
  have w := kept_words S a b
  rw [pow_one, pow_one] at w
  have lhs : d^3 * (150098022 * (∑ R ∈ S.powerset, mass S a b R * R.card)) =
      d^S.card * (150098022 * (d^2 * (a*S.card))) := by
    calc
      _ = 150098022 * d^2 * (d * (∑ R ∈ S.powerset, mass S a b R * R.card)) := by ring
      _ = _ := by rw [w]; ring
  rw [lhs, Nat.mul_add, mul_left_comm (d^3) 79925, kept_triples S off a b, mul_left_comm (d^3) (d^S.card), mul_left_comm 79925 (d^S.card), ← Nat.mul_add] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.pow_pos hd)

end Trifference
