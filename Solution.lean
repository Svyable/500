/-
Copyright 2026 The Formal Conjectures Authors (the threshold definitions).
Copyright 2026 Sven Hardy Benson (new bound).
SPDX-License-Identifier: Apache-2.0
The threshold definitions are from FormalConjectures/ErdosProblems/539.lean.
-/
module
public import VariableWidth

@[expose] public section

open scoped Finset

namespace Erdos539

/-- The Formal Conjectures definition, with nonnegative integers and literal natural-number division. -/
def IsCofactorLowerBound (n m : ℕ) : Prop := ∀ A : Finset ℕ, #A = n →
  m ≤ #((A ×ˢ A).image fun (a, b) ↦ a / a.gcd b)

/-- The same cofactor threshold as Formal Conjectures, including zero. -/
noncomputable def cofactorThreshold (n : ℕ) : ℕ :=
  sSup {m | IsCofactorLowerBound n m}

/-- An explicit eventual upper bound, not a resolution of the multiplicative-order problem. -/
theorem upper_76478_explicit (n : ℕ) (hn : ⌈Real.exp 25000000000000⌉₊ ≤ n) :
    (cofactorThreshold n : ℝ) ≤ Real.sqrt n * Real.exp ((76478/100000:ℝ)*Real.sqrt (Real.log n)) := by
  exact Erdos539Upper.erdos539_sqrtlog_upper_76478_cutoff n hn


theorem upper_band (n s : ℕ) (hn : ⌈Real.exp 25000000000000⌉₊ ≤ n)
    (hl : 208/100 * (2:ℝ)^s ≤ Real.sqrt (Real.log n))
    (hh : Real.sqrt (Real.log n) < 4 * (2:ℝ)^s) :
    (cofactorThreshold n : ℝ) ≤ Real.sqrt n * Real.exp ((75999/100000:ℝ)*Real.sqrt (Real.log n)) := by
  have hp : 0 < (2:ℝ)^s := by positivity
  apply Erdos539Upper.upper_at_depth n hn s _ (by linarith) (by linarith)
  intro L t u hu ht he htR
  exact Erdos539Upper.scalar_band hu (by rw [ht, he]; exact hl) (by rw [ht, he]; exact hh) htR

theorem upper_center (n s : ℕ) (hn : ⌈Real.exp 25000000000000⌉₊ ≤ n)
    (hl : 278/100 * (2:ℝ)^s ≤ Real.sqrt (Real.log n))
    (hh : Real.sqrt (Real.log n) < 3 * (2:ℝ)^s) :
    (cofactorThreshold n : ℝ) ≤ Real.sqrt n * Real.exp ((722/1000:ℝ)*Real.sqrt (Real.log n)) := by
  have hp : 0 < (2:ℝ)^s := by positivity
  apply Erdos539Upper.upper_at_depth n hn s _ (by linarith) (by linarith)
  intro L t u hu ht he htR
  exact Erdos539Upper.scalar_center hu (by rw [ht, he]; exact hl) (by rw [ht, he]; exact hh) htR


/-- A whole interval [m,m²] lies in the wider band. A nested interval
[m,2m] has the smaller constant. -/
theorem recurring (B : ℕ) : ∃ m : ℕ, B < m ∧
    (∀ n : ℕ, m ≤ n → n ≤ m^2 →
      (cofactorThreshold n : ℝ) ≤ Real.sqrt n * Real.exp ((75999/100000:ℝ)*Real.sqrt (Real.log n))) ∧
    (∀ n : ℕ, m ≤ n → n ≤ 2*m →
      (cofactorThreshold n : ℝ) ≤ Real.sqrt n * Real.exp ((722/1000:ℝ)*Real.sqrt (Real.log n))) := by
  obtain ⟨s,hs⟩ := pow_unbounded_of_one_lt ((B:ℝ) + 5000000) (show (1:ℝ) < 2 by norm_num)
  set t := (2:ℝ)^s
  have hb : (B:ℝ) + 5000000 < t := hs
  have hB := Nat.cast_nonneg (α := ℝ) B
  have ht : 5000000 < t := by linarith
  have ht2 : 25000000000000 < t^2 := by nlinarith
  let L := 39/5 * t^2
  set m := ⌈Real.exp L⌉₊
  have hm : Real.exp L ≤ (m:ℝ) := Nat.le_ceil _
  have hL : 25000000000000 ≤ L := by unfold L; linarith
  have hlarge : ⌈Real.exp 25000000000000⌉₊ ≤ m :=
    Nat.ceil_le.mpr ((Real.exp_le_exp.mpr hL).trans hm)
  have hm0 : (0:ℝ) < m := (Real.exp_pos _).trans_le hm
  have hm1 : (1:ℝ) ≤ Real.exp L := Real.one_le_exp_iff.mpr (by linarith)
  have hmU : Real.log m ≤ L + 1 := by
    apply (Real.log_le_iff_le_exp hm0).mpr
    rw [Real.exp_add]
    have h := Nat.ceil_lt_add_one (Real.exp_pos L).le
    change (m:ℝ) < _ at h
    nlinarith [Real.exp_one_gt_two]
  have lower (n : ℕ) (hn : m ≤ n) : 278/100 * t ≤ Real.sqrt (Real.log n) := by
    have hn' : (m:ℝ) ≤ n := by exact_mod_cast hn
    have hl := (Real.le_log_iff_exp_le (hm0.trans_le hn')).mpr (hm.trans hn')
    have hr := Real.sq_sqrt (show 0 ≤ Real.log n by linarith)
    have hz := Real.sqrt_nonneg (Real.log n)
    unfold L at hl
    nlinarith
  refine ⟨m,?_,?_,?_⟩
  · have ht' : t < L := by unfold L; nlinarith
    have h : (B:ℝ) < m := by linarith [Real.add_one_le_exp L]
    exact_mod_cast h
  · intro n hn hn'
    have hl := lower n hn
    apply upper_band n s (hlarge.trans hn) (by change 208/100*t ≤ _; linarith)
    have hmn : (m:ℝ) ≤ n := by exact_mod_cast hn
    have hn2 : (n:ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast hn'
    have hu := Real.log_le_log (hm0.trans_le hmn) hn2
    rw [Real.log_pow] at hu
    norm_num at hu
    change _ < 4*t
    apply (Real.sqrt_lt (Real.log_nonneg (hm1.trans (hm.trans hmn))) (by linarith)).mpr
    unfold L at hmU
    nlinarith
  · intro n hn hn'
    have hl := lower n hn
    apply upper_center n s (hlarge.trans hn) hl
    have hmn : (m:ℝ) ≤ n := by exact_mod_cast hn
    have hn2 : (n:ℝ) ≤ 2*(m:ℝ) := by exact_mod_cast hn'
    have hu := Real.log_le_log (hm0.trans_le hmn) hn2
    rw [Real.log_mul (by norm_num) hm0.ne'] at hu
    change _ < 3*t
    apply (Real.sqrt_lt (Real.log_nonneg (hm1.trans (hm.trans hmn))) (by linarith)).mpr
    unfold L at hmU
    nlinarith [Real.log_two_lt_d9]
#print axioms recurring

end Erdos539
#print axioms Erdos539.upper_76478_explicit
#print axioms Erdos539.upper_band
#print axioms Erdos539.upper_center

open Filter Finset
open scoped Topology
namespace Erdos539
open Erdos539Upper (cofactors)

/-- The maximum element gives distinct reduced fractions even when zero belongs to A. -/
theorem offdiag_bound (A : Finset ℕ) :
    2 * (A.card - 1) ≤ (cofactors A).card * ((cofactors A).card - 1) := by
  by_cases hs : A.card ≤ 1
  · omega
  have hne := card_pos.mp (show 0 < A.card by omega)
  let a := A.max' hne
  let f := fun b => (a / Nat.gcd a b, b / Nat.gcd a b)
  let B := A.erase a
  have ha : a ∈ A := A.max'_mem hne
  have lt (b) (hb : b ∈ B) : b < a :=
    lt_of_le_of_ne (le_max' A b (mem_erase.mp hb).2) (mem_erase.mp hb).1
  have hgt (b) (hb : b ∈ B) : (f b).2 < (f b).1 := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (a.gcd b))
    dsimp [f]
    rw [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _), Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]
    exact lt b hb
  have hinj : Set.InjOn f B := by
    intro b hb c hc he
    have ep : a / a.gcd b = a / a.gcd c := congrArg Prod.fst he
    have eq : b / a.gcd b = c / a.gcd c := congrArg Prod.snd he
    have hg : a.gcd b = a.gcd c := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < a / a.gcd b from lt_of_le_of_lt (Nat.zero_le _) (hgt b hb))
      rw [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _), ep,Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
    rw [← hg] at eq
    have h := congrArg (fun x => x * a.gcd b) eq
    exact (Nat.div_mul_cancel (Nat.gcd_dvd_right a b)).symm.trans
      (h.trans (Nat.div_mul_cancel (hg.symm ▸ Nat.gcd_dvd_right a c)))
  let S := B.image f
  have hc : S.card = A.card-1 := (card_image_iff.mpr hinj).trans (card_erase_of_mem ha)
  have major {p} (hp : p ∈ S) : p.2 < p.1 ∧ p.1 ∈ cofactors A ∧ p.2 ∈ cofactors A := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hp
    have hm := (mem_erase.mp hb).2
    refine ⟨hgt b hb, mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hm⟩,rfl⟩,
      mem_image.mpr ⟨(b,a),mem_product.mpr ⟨hm,ha⟩,?_⟩⟩
    dsimp [f]
    rw [Nat.gcd_comm]
  have hd : Disjoint S (S.image Prod.swap) := by
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨q,hmem,rfl⟩ := mem_image.mp hq
    exact (major hmem).1.asymm (major hp).1
  have sub : S ∪ S.image Prod.swap ⊆ (cofactors A).offDiag := by
    intro p hp
    rw [mem_offDiag]
    rcases mem_union.mp hp with hp|hp
    · exact ⟨(major hp).2.1,(major hp).2.2,(major hp).1.ne'⟩
    · obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      exact ⟨(major hq).2.2,(major hq).2.1,(major hq).1.ne⟩
  have h := card_le_card sub
  rw [card_union_of_disjoint hd,card_image_of_injective _ Prod.swap_injective,hc,offDiag_card] at h
  rw [Nat.mul_sub (cofactors A).card, Nat.mul_one]
  omega

theorem quadratic_lower (n : ℕ) :
    2 * (n-1) ≤ cofactorThreshold n * (cofactorThreshold n - 1) := by
  have hb : BddAbove {m | IsCofactorLowerBound n m} :=
    ⟨(cofactors (range n)).card, fun _ hm => hm (range n) (card_range n)⟩
  by_contra h
  have he : IsCofactorLowerBound n (cofactorThreshold n + 1) := by
    intro A hA
    change cofactorThreshold n + 1 ≤ (cofactors A).card
    by_contra hx
    have hh := offdiag_bound A
    rw [hA] at hh
    exact h (hh.trans (Nat.mul_le_mul (by omega) (by omega)))
  exact (Nat.lt_irrefl (cofactorThreshold n)) (le_csSup hb he)

theorem log_order :
    Tendsto (fun n : ℕ => Real.log (cofactorThreshold n : ℝ) / Real.log n)
      atTop (𝓝 (1/2:ℝ)) := by
  have hlim : Tendsto (fun n : ℕ => Real.sqrt (Real.log n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have err : Tendsto (fun n : ℕ => 1/2 + 76478/100000 / Real.sqrt (Real.log n)) atTop
      (𝓝 (1/2:ℝ)) := by
    simpa using (tendsto_const_nhds (x := (1/2:ℝ))).add
      (tendsto_const_nhds (x := (76478/100000:ℝ)) |>.div_atTop hlim)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds err ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hl := quadratic_lower n
    have hs : n ≤ cofactorThreshold n ^ 2 := by
      rw [sq]
      exact le_trans (by omega : n ≤ 2*(n-1)) (hl.trans (Nat.mul_le_mul_left _ (by omega)))
    have hp : (1:ℝ) < n := by exact_mod_cast hn
    have hh := Real.log_le_log (by linarith : (0:ℝ) < n)
      (show (n:ℝ) ≤ (cofactorThreshold n:ℝ)^2 by exact_mod_cast hs)
    rw [Real.log_pow] at hh
    norm_num at hh
    exact (le_div_iff₀ (Real.log_pos hp)).mpr (by linarith)
  · filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop ⌈Real.exp 25000000000000⌉₊]
      with n hn hc
    have hp : (1:ℝ) < n := by exact_mod_cast hn
    have hl := Real.log_pos hp
    have hq : 0 < cofactorThreshold n := by
      have := quadratic_lower n
      by_contra! hz
      rw [show cofactorThreshold n = 0 by omega] at this
      simp at this
      omega
    have hh := Real.log_le_log (Nat.cast_pos.mpr hq) (upper_76478_explicit n hc)
    rw [Real.log_mul (by positivity) (by positivity),Real.log_sqrt (by positivity),Real.log_exp] at hh
    apply (div_le_iff₀ hl).mpr
    have hr := Real.sqrt_pos.mpr hl
    rw [add_mul, div_mul_eq_mul_div,div_mul_eq_mul_div, show (76478/100000:ℝ) * Real.log n / Real.sqrt (Real.log n) = 76478/100000 * Real.sqrt (Real.log n) by
      rw [div_eq_iff hr.ne', mul_assoc, ← sq, Real.sq_sqrt hl.le]]
    linarith
#print axioms quadratic_lower
#print axioms log_order
end Erdos539

open Finset Filter
open scoped Topology
namespace Erdos539Upper
theorem variable_flexible (s W : ℕ) (r : ℝ) (hr0 : 0 < r) (hW : 2 ≤ W) (hrW : r*W ≤ W-2) :
    ((r^(2^s)*8^(2^s))/(4*((2^s:ℕ):ℝ)^2)) *
      (W:ℝ)^(4*2^s-1) ≤ (variableGadget s W).card ∧
    ((posDiff (variableGadget s W)).card : ℝ) ≤
      (1/2)*8^(2^s)*(W:ℝ)^(2*2^s) ∧
    ((diffSet (variableGadget s W)).card : ℝ) ≤
      (64^(2^s)/(8*((2^s:ℕ):ℝ)^2))*(W:ℝ)^(4*2^s-1) := by
  have hW1 : 1 ≤ W := by omega
  have hW2 : 2 ≤ W := by omega

  induction s with
  | zero =>
      rw [variableGadget_zero]
      norm_num
      refine ⟨?_,wideBase_pos_card_le W hW2,wideBase_diffSet_card_le W hW2⟩
      have hnat := wideBase_card_ge W hW2
      have hle : 2*W ≤ W^2+1 := by nlinarith [hW2]
      have hcast := (Nat.cast_le (α := ℝ)).mpr hnat
      push_cast [Nat.cast_sub hle] at hcast
      refine le_trans ?_ hcast
      have ht := mul_le_mul_of_nonneg_right hrW (sq_nonneg (W:ℝ))
      nlinarith only [ht,Nat.cast_nonneg (α := ℝ) W]
  | succ s ih =>
      obtain ⟨hm,hq,hd⟩ := ih
      set t := 2^s with htdef
      set K := t^2*W with hKdef
      have ht : 1 ≤ t := Nat.one_le_two_pow
      have htr : (0:ℝ) < t := by exact_mod_cast (show 0<t by omega)
      have hKr : (K:ℝ) = (t:ℝ)^2*(W:ℝ) := by rw [hKdef]; push_cast; ring
      have hK : 1 ≤ K := by
        rw [hKdef]
        exact Nat.succ_le_of_lt (Nat.mul_pos (pow_pos (show 0<t by omega) _) (by omega))
      have hW' : (1:ℝ) ≤ W := by exact_mod_cast hW1
      set M := Classical.choose (exists_separation (variableGadget s W)) with hMdef
      have hM := Classical.choose_spec (exists_separation (variableGadget s W))
      have hE1 : (W:ℝ)^(4*2^(s+1)-1) = (W:ℝ)*((W:ℝ)^(4*t-1))^2 := by
        rw [show 4*2^(s+1)-1 = 1+2*(4*t-1) by rw [pow_succ]; omega, pow_add,pow_mul]
        ring
      have hE2 : (W:ℝ)^(2*2^(s+1)) = ((W:ℝ)^(2*t))^2 := by
        rw [pow_succ, show 2*(2^s*2)=(2*t)*2 by rw [htdef]; ring,pow_mul]
      have hPW : (W:ℝ)*((W:ℝ)^(4*t-1)) = ((W:ℝ)^(2*t))^2 := by
        rw [← pow_mul, show 2*t*2=(4*t-1)+1 by omega, pow_succ]
        ring
      have h8 : (8:ℝ)^(2^(s+1))=((8:ℝ)^t)^2 := by rw [pow_succ,← pow_mul]
      have h64 : (64:ℝ)^(2^(s+1))=((64:ℝ)^t)^2 := by rw [pow_succ,← pow_mul]
      have hr : r^(2^(s+1))=(r^t)^2 := by
        rw [pow_succ,← pow_mul]
      have hT : ((2^(s+1):ℕ):ℝ)=2*(t:ℝ) := by rw [pow_succ,Nat.cast_mul,htdef]; push_cast; ring
      have h64eq : (64:ℝ)^t=((8:ℝ)^t)^2 := by
        rw [← pow_mul, Nat.mul_comm, pow_mul]
        norm_num
      have hm' : ((r^t*8^t)/(4*(t:ℝ)^2))*(W:ℝ)^(4*t-1) ≤
          (variableGadget s W).card := hm
      have hq' : ((posDiff (variableGadget s W)).card:ℝ) ≤
          (1/2)*8^t*(W:ℝ)^(2*t) := hq
      have hd' : ((diffSet (variableGadget s W)).card:ℝ) ≤
          (64^t/(8*(t:ℝ)^2))*(W:ℝ)^(4*t-1) := hd
      refine ⟨?_,?_,?_⟩
      · have hcardnat : (variableGadget (s+1) W).card =
            K*(variableGadget s W).card*(variableGadget s W).card := by
          rw [variableGadget_succ]
          exact suspSet_card K M _
        have hcard : ((variableGadget (s+1) W).card:ℝ) =
            (K:ℝ)*((variableGadget s W).card:ℝ)^2 := by
          rw [hcardnat]; push_cast; ring
        rw [hcard,hE1,h8,hr,hT]
        calc
          _ = (K:ℝ)*(((r^t*8^t)/(4*(t:ℝ)^2))*
              (W:ℝ)^(4*t-1))^2 := by rw [hKr]; field_simp [htr.ne']; ring
          _ ≤ _ := by gcongr
      · have hnat : (posDiff (variableGadget (s+1) W)).card ≤
            (posDiff (variableGadget s W)).card*(posDiff (variableGadget s W)).card +
              2*(K-1)*(diffSet (variableGadget s W)).card := by
          rw [variableGadget_succ]
          exact suspSet_posDiff_card_le hM
        have hcast : ((posDiff (variableGadget (s+1) W)).card:ℝ) ≤
            ((posDiff (variableGadget s W)).card:ℝ)^2 +
              2*((K:ℝ)-1)*(diffSet (variableGadget s W)).card := by
          have := (Nat.cast_le (α:=ℝ)).mpr hnat
          push_cast at this
          have hKsub : ((K-1:ℕ):ℝ)=(K:ℝ)-1 := by rw [Nat.cast_sub hK]; simp
          rw [hKsub] at this
          convert this using 1; ring
        have hKr1 : (1:ℝ) ≤ K := by exact_mod_cast hK
        have hDnonneg : 0 ≤ ((diffSet (variableGadget s W)).card:ℝ) := by positivity
        have hD : 2*((K:ℝ)-1)*(diffSet (variableGadget s W)).card ≤
            2*(K:ℝ)*(64^t/(8*(t:ℝ)^2)*(W:ℝ)^(4*t-1)) := by
          exact mul_le_mul (by linarith) hd' hDnonneg (by positivity)
        have hQnonneg : 0 ≤ ((posDiff (variableGadget s W)).card:ℝ) := by positivity
        have hQb : 0 ≤ (1/2:ℝ)*8^t*(W:ℝ)^(2*t) := by positivity
        have hsq := sq_le_sq' ((neg_nonpos.mpr hQb).trans hQnonneg) hq'
        rw [hE2,h8]
        calc
          _ ≤ ((posDiff (variableGadget s W)).card:ℝ)^2 +
              2*((K:ℝ)-1)*(diffSet (variableGadget s W)).card := hcast
          _ ≤ ((1/2:ℝ)*8^t*(W:ℝ)^(2*t))^2 +
              2*(K:ℝ)*(64^t/(8*(t:ℝ)^2)*(W:ℝ)^(4*t-1)) :=
            add_le_add hsq hD
          _ = ((1/2:ℝ)*8^t*(W:ℝ)^(2*t))^2 +
              (1/4:ℝ)*(64^t)*((W:ℝ)*((W:ℝ)^(4*t-1))) := by
            rw [hKr]; field_simp [htr.ne']; ring
          _ = _ := by rw [h64eq,hPW]; ring
      · have hnat : (diffSet (variableGadget (s+1) W)).card ≤
            (2*K-1)*(diffSet (variableGadget s W)).card*(diffSet (variableGadget s W)).card := by
          rw [variableGadget_succ]
          exact suspSet_diffSet_card_le hK M _
        have hcast : ((diffSet (variableGadget (s+1) W)).card:ℝ) ≤
            (2*(K:ℝ)-1)*((diffSet (variableGadget s W)).card:ℝ)^2 := by
          have := (Nat.cast_le (α:=ℝ)).mpr hnat
          push_cast at this
          have hKsub : ((2*K-1:ℕ):ℝ)=2*(K:ℝ)-1 := by
            rw [Nat.cast_sub (by omega : 1≤2*K)]; push_cast; ring
          rw [hKsub] at this
          convert this using 1; ring
        have hDnonneg : 0 ≤ ((diffSet (variableGadget s W)).card:ℝ) := by positivity
        have hDb : 0 ≤ (64^t/(8*(t:ℝ)^2))*(W:ℝ)^(4*t-1) := by positivity
        have hsq := sq_le_sq' ((neg_nonpos.mpr hDb).trans hDnonneg) hd'
        rw [hE1,h64,hT]
        calc
          _ ≤ (2*(K:ℝ)-1)*((diffSet (variableGadget s W)).card:ℝ)^2 := hcast
          _ ≤ 2*(K:ℝ)*((64^t/(8*(t:ℝ)^2))*(W:ℝ)^(4*t-1))^2 :=
            mul_le_mul (by linarith) hsq (by positivity) (by positivity)
          _ = _ := by rw [hKr]; field_simp [htr.ne']; ring


lemma log8_range : 2 ≤ Real.log 8 ∧ Real.log 8 ≤ 3 := by
  constructor <;> linarith [log8_tight_bounds.1,log8_tight_bounds.2]

/-- The scale can be varied with depth. Its rounding and strip losses
are bounded by an additive constant in the logarithm. -/
theorem envelope (n s : ℕ) (hn : 0 < n)
    (ht : 40 ≤ (2:ℝ)^s)
    (hl : 4*((2:ℝ)^s)^2 ≤ Real.log n)
    (hh : Real.log n ≤ 25*((2:ℝ)^s)^2) :
    Real.log (Erdos539.cofactorThreshold n : ℝ) ≤
      Real.log n/2 + (Real.log 8/2 * (2:ℝ)^s + Real.log n/(8*(2:ℝ)^s)) +
        Real.log ((2:ℝ)^s) + 6 := by
  let t := (2:ℝ)^s
  let L := Real.log (n:ℝ)
  let b := Real.log 8
  have hbn : 2 ≤ b := log8_range.1
  have hbu : b ≤ 3 := log8_range.2
  change 40 ≤ t at ht
  change 4*t^2 ≤ L at hl
  change L ≤ 25*t^2 at hh
  have ht0 : 0 < t := by linarith
  have hlog := Real.log_nonneg (show 1 ≤ t by linarith)
  have hlog' := Real.log_le_sub_one_of_pos ht0
  have hd : 0 < 4*t-1 := by linarith
  let D := 3 + 2*Real.log t
  let x := (L-b*t+D)/(4*t-1)
  have hx : t/2 ≤ x := by
    unfold x D
    rw [le_div_iff₀ hd]
    nlinarith [mul_le_mul_of_nonneg_right hbu ht0.le]
  have hlarge : 2*(t+1) ≤ Real.exp x := by
    have h10 : 2*t ≤ (t/4+1)^2-2 := by nlinarith
    have hh1 : t/4+1 ≤ Real.exp (x/2) := by linarith [Real.add_one_le_exp (x/2)]
    rw [show Real.exp x = Real.exp (x/2)^2 by rw [sq,← Real.exp_add]; ring_nf]
    nlinarith
  set W := ⌈Real.exp x⌉₊
  have hw : Real.exp x ≤ (W:ℝ) := Nat.le_ceil _
  have hw' : 2*(t+1) ≤ (W:ℝ) := hlarge.trans hw
  have hw2 : 2 ≤ W := by exact_mod_cast (show (2:ℝ) ≤ W by linarith)
  let r := t/(t+1)
  have hr : 0 < r := by unfold r; positivity
  have hrw : r*W ≤ (W:ℝ)-2 := by
    unfold r
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < t+1)]
    nlinarith
  obtain ⟨hm,hq,_⟩ := variable_flexible s W r hr hw2 hrw
  have htr : ((2^s:ℕ):ℝ) = t := by unfold t; push_cast; rfl
  have hrlog : -1 ≤ t * Real.log r := by
    have hp := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hr) ht0.le
    refine le_trans (le_of_eq ?_) hp
    unfold r
    field_simp
    ring
  have hfac : Real.exp (b*t-D) ≤ r^(2^s)*8^(2^s)/(4*t^2) := by
    rw [(Real.le_log_iff_exp_le (by positivity)).symm,Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_pow,Real.log_pow,Real.log_pow,htr]
    have h4 : Real.log 4 ≤ 2 := by
      rw [show (4:ℝ)=2^2 by norm_num, Real.log_pow]
      norm_num
      linarith [Real.log_two_lt_d9]
    unfold D b
    push_cast
    linarith
  have hcast : ((4*2^s-1:ℕ):ℝ) = 4*t-1 := by
    rw [Nat.cast_sub (by have h := Nat.one_le_two_pow (n:=s); omega)]
    push_cast
    rfl
  have hpow : Real.exp (L-b*t+D) ≤ (W:ℝ)^(4*2^s-1) := by
    have heq : ((4*2^s-1:ℕ):ℝ)*x = L-b*t+D := by
      rw [hcast]; unfold x; exact mul_div_cancel₀ _ hd.ne'
    rw [← heq, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hw _
  have hsize : n ≤ (variableGadget s W).card := by
    rw [htr] at hm
    have he := (mul_le_mul hfac hpow (Real.exp_pos _).le (by positivity)).trans hm
    rw [← Real.exp_add,show b*t-D+(L-b*t+D)=L by ring,
      show Real.exp L = n from Real.exp_log (by exact_mod_cast hn)] at he
    exact_mod_cast he
  obtain ⟨A, hc, hcof, _⟩ := exists_set_of_gadget (variableGadget s W)
  obtain ⟨B,hs,hB⟩ := exists_subset_card_eq (hsize.trans hc.ge)
  have hnat : Erdos539.cofactorThreshold n ≤ (posDiff (variableGadget s W)).card :=
    (cofactorThreshold_le hB).trans ((card_le_card (cofactors_mono hs)).trans hcof)
  have hnp : 2 ≤ n := by
    by_contra! h
    have hn1 : n=1 := by omega
    have he : L=0 := by simp [L,hn1]
    nlinarith
  have hqpos : 0 < Erdos539.cofactorThreshold n := by
    have h := Erdos539.quadratic_lower n
    by_contra! hz
    rw [show Erdos539.cofactorThreshold n=0 by omega] at h
    simp at h
    omega
  have hreal := (Nat.cast_le (α := ℝ)).mpr hnat
  have hexp := Real.log_le_log (Nat.cast_pos.mpr hqpos) (hreal.trans hq)
  have hwpos : (0:ℝ) < W := (Real.exp_pos _).trans_le hw
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow,Real.log_pow,htr,Nat.cast_mul,Nat.cast_ofNat,htr] at hexp
  have hneg : Real.log (1/2) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
  have hround : Real.log W ≤ x + 1/t := by
    rw [Real.log_le_iff_le_exp hwpos, Real.exp_add]
    have hu : (W:ℝ) ≤ Real.exp x + 1 := (Nat.ceil_lt_add_one (Real.exp_pos x).le).le
    have hp := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1/t)) (Real.exp_pos x).le
    have h1 : 1 ≤ Real.exp x * (1/t) := by
      rw [← mul_div_assoc, le_div_iff₀ ht0]; linarith
    linarith
  have hmain : Real.log (Erdos539.cofactorThreshold n : ℝ) ≤ b*t + 2*t*x + 2 := by
    have hz := mul_le_mul_of_nonneg_left hround (by linarith : 0 ≤ 2*t)
    have he : 2*t*(1/t)=2 := by field_simp
    unfold b
    linarith
  refine hmain.trans ?_
  let z := L/(8*t)
  change b*t + 2*t*x + 2 ≤ L/2 + (b/2*t+z) + Real.log t + 6
  have hz : z ≤ 4*t := by
    unfold z
    rw [div_le_iff₀ (by positivity : 0 < 8*t)]
    nlinarith
  have hz' : z*(8*t) = L := div_mul_cancel₀ _ (by positivity)
  have hx' : x*(4*t-1) = L-b*t+D := div_mul_cancel₀ _ hd.ne'
  apply le_of_mul_le_mul_right _ hd
  unfold D at hx'
  linarith only [congrArg (fun y : ℝ => 2*t*y) hx', hz', hz, hlog', ht,
    mul_le_mul_of_nonneg_right hbn ht0.le]
#print axioms envelope
end Erdos539Upper

open Filter Erdos539Upper
open scoped Topology
namespace Erdos539

noncomputable def upperConstant : ℝ := 3/8 * Real.sqrt (2 * Real.log 8)
noncomputable def centralConstant : ℝ := Real.sqrt (Real.log 8)/2
noncomputable def residual (n : ℕ) :=
  (Real.log (Erdos539.cofactorThreshold n : ℝ) - Real.log n/2) / Real.sqrt (Real.log n)

theorem sharp_global (n : ℕ) (hn : 40000 ≤ Real.log n) :
    Real.log (Erdos539.cofactorThreshold n : ℝ) ≤
    Real.log n/2 + upperConstant * Real.sqrt (Real.log n) + Real.log (Real.sqrt (Real.log n)) + 6 := by
  let L := Real.log (n:ℝ)
  let u := Real.sqrt L
  let a := Real.sqrt (2*Real.log 8)
  have h8 := log8_range
  have ha2 : a^2 = 2*Real.log 8 := Real.sq_sqrt (by linarith [h8.1])
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have ha : 2 ≤ a := by nlinarith [h8.1]
  have ha' : a ≤ 5/2 := by nlinarith [h8.2]
  change 40000 ≤ L at hn
  have hu : u^2 = L := Real.sq_sqrt (by linarith)
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu' : 200 ≤ u := by nlinarith
  have ha1 : 1 ≤ u/a := by rw [le_div_iff₀ (by linarith : 0 < a)]; linarith
  obtain ⟨s,hl,hh⟩ := exists_depth (show 1 ≤ (u/a)^2 by nlinarith)
  rw [Real.sqrt_sq (by linarith)] at hl hh
  let t := (2:ℝ)^s
  have h1 : t*a ≤ u := (le_div_iff₀ (by linarith : 0 < a)).mp hl
  have h2 : u < 2*t*a := (div_lt_iff₀ (by linarith : 0 < a)).mp hh
  have ht : 0 < t := by unfold t; positivity
  have hta : 2*t ≤ u := by nlinarith
  have htb : u ≤ 5*t := by nlinarith
  have hn' : 0 < n := by
    by_contra! h
    have hz : L=0 := by simp [L,show n=0 by omega]
    linarith
  have h := envelope n s hn' (by change 40 ≤ t; linarith)
    (by change 4*t^2 ≤ L; nlinarith) (by change L ≤ 25*t^2; nlinarith)
  have scalar : Real.log 8/2*t + L/(8*t) ≤ 3/8*a*u := by
    rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity : 0 < 8*t)]
    linarith only [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2.le),hu,
      congrArg (fun x : ℝ => x*t^2) ha2]
  have hlog := Real.log_le_log ht (show t ≤ u by linarith)
  refine h.trans ?_
  change L/2 + (Real.log 8/2*t + L/(8*t)) + Real.log t + 6 ≤ L/2 + 3/8*a*u + Real.log u + 6
  linarith

lemma error_small {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Real.log (Real.sqrt (Real.log n)) + 7 < ε * Real.sqrt (Real.log n) := by
  have hlim : Tendsto (fun n : ℕ => Real.sqrt (Real.sqrt (Real.log n))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  filter_upwards [hlim.eventually (eventually_ge_atTop 6),hlim.eventually
    (eventually_ge_atTop (3/ε))] with n hn hε
  let y := Real.sqrt (Real.sqrt (Real.log n))
  change 6 ≤ y at hn
  change 3/ε ≤ y at hε
  have hy : 0 < y := by linarith
  have he' := (div_le_iff₀ he).mp hε
  have hy2 : y^2 = Real.sqrt (Real.log n) := Real.sq_sqrt (Real.sqrt_nonneg _)
  rw [← hy2,Real.log_pow]
  norm_num
  nlinarith [Real.log_le_sub_one_of_pos hy,mul_le_mul_of_nonneg_right he' hy.le]

theorem sharp_eventually {c : ℝ} (hc : upperConstant < c) :
    ∀ᶠ n : ℕ in atTop, residual n < c := by
  have hlim : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually (eventually_ge_atTop 40000),
    error_small (sub_pos.mpr hc)] with n hn he
  unfold residual
  rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by linarith : 0 < Real.log n))]
  linarith [sharp_global n hn]

theorem global_decimal : ∀ᶠ n in atTop, residual n < 76475025/100000000 := by
  apply sharp_eventually
  unfold upperConstant
  have he : Real.log 8 = 3*Real.log 2 := by
    rw [show (8:ℝ)=2^3 by norm_num,Real.log_pow]; norm_num
  nlinarith [Real.log_two_lt_d9,Real.sq_sqrt (show 0 ≤ 2*Real.log 8 by linarith [log8_range.1])]

theorem central_blocks {c : ℝ} (hc : centralConstant < c) (B : ℕ) :
    ∃ m : ℕ, B < m ∧ ∀ n : ℕ, m ≤ n → n ≤ 2*m → residual n < c := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (error_small (sub_pos.mpr hc))
  obtain ⟨s,hs⟩ := pow_unbounded_of_one_lt ((B:ℝ) + N + 40) (show (1:ℝ)<2 by norm_num)
  let t := (2:ℝ)^s
  change (B:ℝ)+N+40 < t at hs
  have hB := Nat.cast_nonneg (α:=ℝ) B
  have hN' := Nat.cast_nonneg (α:=ℝ) N
  have ht : 40 ≤ t := by linarith
  let b := Real.log 8
  have hb : 2 ≤ b := log8_range.1
  have hb' : b ≤ 3 := log8_range.2
  let L := 4*b*t^2
  have hL : 8*t^2 ≤ L := by unfold L; nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg t)]
  have hU : L ≤ 12*t^2 := by unfold L; nlinarith [mul_le_mul_of_nonneg_right hb' (sq_nonneg t)]
  let m := ⌈Real.exp L⌉₊
  have hm : Real.exp L ≤ (m:ℝ) := Nat.le_ceil _
  have hmt : t < (m:ℝ) := by nlinarith [Real.add_one_le_exp L]
  have hm0 : 0 < (m:ℝ) := by linarith
  have hmu : Real.log m ≤ L+1 := by
    apply (Real.log_le_iff_le_exp hm0).mpr
    rw [Real.exp_add]
    have h := Nat.ceil_lt_add_one (Real.exp_pos L).le
    change (m:ℝ) < _ at h
    nlinarith [Real.exp_one_gt_two,Real.add_one_le_exp L]
  refine ⟨m,by exact_mod_cast (show (B:ℝ) < m by linarith),?_⟩
  intro n hn hn'
  have hmn : (m:ℝ) ≤ n := by exact_mod_cast hn
  have hn2 : (n:ℝ) ≤ 2*(m:ℝ) := by exact_mod_cast hn'
  have hp := hm0.trans_le hmn
  have hl := (Real.le_log_iff_exp_le hp).mpr (hm.trans hmn)
  have hu := Real.log_le_log hp hn2
  rw [Real.log_mul (by norm_num) hm0.ne'] at hu
  have hu' : Real.log n ≤ L+2 := by linarith [Real.log_two_lt_d9]
  have he := envelope n s (by exact_mod_cast hp) ht
    (by change 4*t^2 ≤ _; nlinarith) (by change _ ≤ 25*t^2; nlinarith)
  let u := Real.sqrt (Real.log n)
  have hu2 : u^2 = Real.log n := Real.sq_sqrt (by nlinarith)
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have htu : t ≤ u := by nlinarith
  have hsqrt : 2*Real.sqrt b*t ≤ u := by
    have hr := Real.sq_sqrt (show 0 ≤ b by linarith)
    unfold L at hl
    nlinarith only [hu0,hu2,hl,congrArg (fun y : ℝ => y*t^2) hr,
      mul_nonneg (Real.sqrt_nonneg b) (show 0 ≤ t by linarith)]
  have hmain : b*t ≤ centralConstant*u := by
    change _ ≤ Real.sqrt b/2*u
    have hr := Real.sq_sqrt (show 0 ≤ b by linarith)
    linarith only [mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg b),
      congrArg (fun y : ℝ => y*t) hr]
  have hz : Real.log n/(8*t) ≤ b/2*t + 1 := by
    rw [div_le_iff₀ (by linarith : 0 < 8*t)]
    unfold L at hu'
    linarith
  have herr := hN n (by exact_mod_cast (show (N:ℝ) ≤ n by linarith))
  change Real.log u + 7 < (c-centralConstant)*u at herr
  change _ ≤ Real.log n/2 + (b/2*t+Real.log n/(8*t)) + Real.log t + 6 at he
  unfold residual
  rw [div_lt_iff₀ (show 0 < u by linarith)]
  linarith only [he,hmain,hz,Real.log_le_log (by linarith : 0 < t) htu,herr]

#print axioms sharp_global
#print axioms global_decimal
#print axioms central_blocks
end Erdos539

open Filter Erdos539Upper
namespace Erdos539

theorem residual_bounds :
    0 ≤ liminf residual atTop ∧ liminf residual atTop ≤ centralConstant ∧
    liminf residual atTop ≤ limsup residual atTop ∧ limsup residual atTop ≤ upperConstant := by
  have hn0 : ∀ᶠ n in atTop, 0 ≤ residual n := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hl := quadratic_lower n
    have hs : n ≤ cofactorThreshold n ^ 2 := by
      rw [sq]
      exact le_trans (by omega : n ≤ 2*(n-1)) (hl.trans (Nat.mul_le_mul_left _ (by omega)))
    have hp : (1:ℝ) < n := by exact_mod_cast hn
    have hh := Real.log_le_log (by linarith : (0:ℝ) < n)
      (show (n:ℝ) ≤ (cofactorThreshold n:ℝ)^2 by exact_mod_cast hs)
    rw [Real.log_pow] at hh
    norm_num at hh
    exact div_nonneg (sub_nonneg.mpr (by linarith)) (Real.sqrt_nonneg _)
  have low := isBoundedUnder_of_eventually_ge hn0
  have high := isBoundedUnder_of_eventually_le (global_decimal.mono fun _ h => h.le)
  refine ⟨le_liminf_of_le ?_ hn0, ?_, liminf_le_limsup high low, ?_⟩
  · refine ⟨76475025/100000000,fun x hx => ?_⟩
    obtain ⟨n,hn,hu⟩ := (global_decimal.and (show ∀ᶠ n in atTop, x ≤ residual n from hx)).exists
    exact hu.trans hn.le
  · apply le_of_forall_gt
    intro c hc
    obtain ⟨d,hd,hc'⟩ := exists_between hc
    refine lt_of_le_of_lt (liminf_le_of_frequently_le (frequently_atTop.mpr ?_) low) hc'
    intro B
    obtain ⟨m,hm,h⟩ := central_blocks hd B
    exact ⟨m,hm.le,(h m le_rfl (by omega)).le⟩
  · apply le_of_forall_gt
    intro c hc
    obtain ⟨d,hd,hc'⟩ := exists_between hc
    refine lt_of_le_of_lt (limsup_le_of_le ?_ ((sharp_eventually hd).mono fun _ h => h.le)) hc'
    refine ⟨0,fun x hx => ?_⟩
    obtain ⟨n,hn,hu⟩ := (hn0.and (show ∀ᶠ n in atTop, residual n ≤ x from hx)).exists
    exact hn.trans hu

/-- The leading expression in the dyadic estimate has unavoidable transition
peaks on the real log scale. This gives no lower bound on h itself. -/
theorem transition_floor (s j : ℕ) :
    let t := (2:ℝ)^s
    let x := (2:ℝ)^j
    let u := 2 * Real.sqrt (2*Real.log 8) * t
    upperConstant * u ≤ Real.log 8 / 2 * x + u^2 / (8*x) := by
  intro t x u
  have h : 0 ≤ (x-t)*(x-2*t) := by
    rcases le_or_gt j s with hj|hj
    · have hx : x ≤ t := pow_le_pow_right₀ (by norm_num) hj
      have ht : 0 < t := by unfold t; positivity
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have hx : 2*t ≤ x := by
        unfold t x
        rw [mul_comm, ← pow_succ]
        exact pow_le_pow_right₀ (by norm_num) hj
      have ht : 0 < t := by unfold t; positivity
      exact mul_nonneg (by linarith) (by linarith)
  rw [← sub_le_iff_le_add', le_div_iff₀ (by unfold x; positivity : 0 < 8*x)]
  unfold upperConstant u
  have hs := Real.sq_sqrt (show 0 ≤ 2*Real.log 8 by linarith [log8_range.1])
  linarith only [mul_nonneg (show 0 ≤ Real.log 8 by linarith [log8_range.1]) h,
    congrArg (fun z : ℝ => z*t*x) hs,congrArg (fun z : ℝ => z*t^2) hs]
theorem transition_above_target : (76:ℝ)/100 < upperConstant := by
  unfold upperConstant
  have h := Real.sq_sqrt (show 0 ≤ 2*Real.log 8 by linarith [log8_range.1])
  nlinarith [Real.sqrt_nonneg (2*Real.log 8),log8_tight_bounds.1]
#print axioms transition_above_target
#print axioms residual_bounds
#print axioms transition_floor
end Erdos539

open Filter Erdos539Upper
namespace Erdos539

/-- Full binary trees with independently chosen stopping depths.
This is a model of leading costs, not a lower bound on the cofactor threshold. -/
inductive Split where
  | leaf
  | fork : Split → Split → Split

/-- Each leaf at depth j pays log(8)/2 for size and L/(8·4^j)
for the scale. The complete tree recovers the dyadic leading expression. -/
noncomputable def Split.cost (L : ℝ) : Split → ℝ
  | .leaf => Real.log 8/2 + L/8
  | .fork a b => a.cost (L/4) + b.cost (L/4)

def Split.full : ℕ → Split
  | 0 => .leaf
  | j+1 => .fork (full j) (full j)

theorem full_cost (j : ℕ) (L : ℝ) :
    (Split.full j).cost L = Real.log 8/2 * 2^j + L/(8*2^j) := by
  induction j generalizing L with
  | zero => simp [Split.full,Split.cost]
  | succ j ih =>
    rw [Split.full,Split.cost,ih,pow_succ]
    field_simp
    ring

/-- Every hybrid is dominated by a complete depth at the same scale.
Use the less expensive child twice and continue recursively. -/
theorem flatten (a : Split) (L : ℝ) :
    ∃ j : ℕ, (Split.full j).cost L ≤ a.cost L := by
  induction a generalizing L with
  | leaf => exact ⟨0, le_rfl⟩
  | fork a b ha hb =>
    obtain ⟨i,hi⟩ := ha (L/4)
    obtain ⟨j,hj⟩ := hb (L/4)
    rcases le_total (a.cost (L/4)) (b.cost (L/4)) with h|h
    · refine ⟨i+1,?_⟩
      rw [Split.full, Split.cost, Split.cost]
      exact add_le_add hi (hi.trans h)
    · refine ⟨j+1,?_⟩
      rw [Split.full, Split.cost, Split.cost]
      exact add_le_add (hj.trans h) hj

theorem mixed_transition (s : ℕ) (a : Split) :
    (76/100:ℝ) * (2 * Real.sqrt (2*Real.log 8) * 2^s) <
      a.cost ((2 * Real.sqrt (2*Real.log 8) * 2^s)^2) := by
  obtain ⟨j,hj⟩ := flatten a ((2 * Real.sqrt (2*Real.log 8) * 2^s)^2)
  rw [full_cost] at hj
  have h := Real.log_pos (by norm_num : (1:ℝ)<8)
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right transition_above_target (by positivity))
    ((transition_floor s j).trans hj)

/-- A single intermediate estimate is needed only at transition scales.
The premise describes a genuine 3/2-depth bound on the actual FC threshold. -/
def MiddleEstimate : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ s : ℕ,
    4 * (2:ℝ)^s ≤ Real.sqrt (Real.log n) →
    Real.sqrt (Real.log n) ≤ 4.16 * (2:ℝ)^s →
    Real.log (cofactorThreshold n : ℝ) ≤
      Real.log n/2 + (Real.log 8/2 * (1.5 * (2:ℝ)^s) + Real.log n/(12*(2:ℝ)^s)) +
        Real.log (Real.sqrt (Real.log n)) + 6

theorem middle_suffices (h : MiddleEstimate) :
    ∀ᶠ n in atTop, residual n < 759999/1000000 := by
  have hlim : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  unfold MiddleEstimate at h
  filter_upwards [h,hlim.eventually (eventually_ge_atTop 40000),
    error_small (show (0:ℝ) < 9/1000000 by norm_num)] with n hm hn he
  let u := Real.sqrt (Real.log n)
  have hu : u^2 = Real.log n := Real.sq_sqrt (by linarith)
  have hp : 0 ≤ u := Real.sqrt_nonneg _
  have hu' : 200 ≤ u := by nlinarith
  obtain ⟨j,hj,hj'⟩ := exists_depth (show 1 ≤ (u/2)^2 by nlinarith)
  rw [Real.sqrt_sq (by linarith)] at hj hj'
  have hn' : 0 < n := by
    by_contra! hz
    norm_num [show n=0 by omega] at hn
  unfold residual
  rw [div_lt_iff₀ (show 0 < u by linarith)]
  let x := (2:ℝ)^j
  change x ≤ u/2 at hj
  change u/2 < 2*x at hj'
  have hx : 0 < x := by linarith
  have h8 := log8_tight_bounds.2
  by_cases hb : 2.08*x ≤ u
  · have hh := envelope n j hn' (by change 40 ≤ x; linarith)
      (by change 4*x^2 ≤ Real.log n; nlinarith) (by change Real.log n ≤ 25*x^2; nlinarith)
    have hbnd : Real.log 8/2*x + Real.log n/(8*x) ≤ 75999/100000*u := by
      rw [← le_sub_iff_add_le',div_le_iff₀ (by positivity : 0 < 8*x)]
      have h1 := mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ 4*x-u by linarith)
      have h2 := mul_le_mul_of_nonneg_right h8 (sq_nonneg x)
      have h3 := mul_le_mul_of_nonneg_right (show u ≤ 4*x by linarith) hx.le
      linarith only [hu,h1,h2,h3,sq_nonneg x]
    have hlog := Real.log_le_log hx (show x ≤ u by linarith)
    unfold x u at *
    linarith
  · have hj0 : j ≠ 0 := by
      intro h0
      simp [x,h0] at hj'
      linarith
    have hs : (2:ℝ)^(j-1) = x/2 := by
      rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0),← pow_succ,Nat.sub_add_cancel (by omega)]
    specialize hm (j-1)
    rw [hs] at hm
    specialize hm (by change 4*(x/2) ≤ u; linarith) (by change u ≤ 4.16*(x/2); linarith)
    have hbnd : Real.log 8/2*(1.5*(x/2)) + Real.log n/(12*(x/2)) ≤ 75999/100000*u := by
      rw [← le_sub_iff_add_le',div_le_iff₀ (by positivity : 0 < 12*(x/2))]
      have h1 := mul_nonneg (show 0 ≤ u-2*x by linarith) (show 0 ≤ 2.08*x-u by linarith)
      have h2 := mul_le_mul_of_nonneg_right h8 (sq_nonneg x)
      have h3 := mul_le_mul_of_nonneg_right hj hx.le
      linarith only [hu,h1,h2,h3,sq_nonneg x]
    unfold u at *
    linarith

/-- Unconditional sub-0.76 intervals of power length 3.69. -/
theorem long_blocks (B : ℕ) :
    ∃ m : ℕ, B < m ∧ ∀ n : ℕ, m ≤ n → n^100 ≤ m^369 →
      residual n < 759999/1000000 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (error_small (show (0:ℝ)<9/1000000 by norm_num))
  obtain ⟨s,hs⟩ := pow_unbounded_of_one_lt ((B:ℝ) + N + 40) (show (1:ℝ)<2 by norm_num)
  let t := (2:ℝ)^s
  change (B:ℝ)+N+40 < t at hs
  have hB := Nat.cast_nonneg (α:=ℝ) B
  have hN' := Nat.cast_nonneg (α:=ℝ) N
  have ht : 40 ≤ t := by linarith
  let L := (433/100:ℝ)*t^2
  have hL : 4*t^2 ≤ L := by unfold L; nlinarith [sq_nonneg t]
  let m := ⌈Real.exp L⌉₊
  have hm : Real.exp L ≤ (m:ℝ) := Nat.le_ceil _
  have hmt : t < (m:ℝ) := by nlinarith [Real.add_one_le_exp L]
  have hm0 : 0 < (m:ℝ) := by linarith
  have hmu : Real.log m ≤ L+1 := by
    apply (Real.log_le_iff_le_exp hm0).mpr
    rw [Real.exp_add]
    have h := Nat.ceil_lt_add_one (Real.exp_pos L).le
    change (m:ℝ) < _ at h
    nlinarith [Real.exp_one_gt_two,Real.add_one_le_exp L]
  refine ⟨m,by exact_mod_cast (show (B:ℝ) < m by linarith),?_⟩
  intro n hn hn'
  have hmn : (m:ℝ) ≤ n := by exact_mod_cast hn
  have hp := hm0.trans_le hmn
  have hl := (Real.le_log_iff_exp_le hp).mpr (hm.trans hmn)
  have hu := Real.log_le_log (pow_pos hp 100) (show (n:ℝ)^100 ≤ (m:ℝ)^369 by exact_mod_cast hn')
  rw [Real.log_pow,Real.log_pow] at hu
  norm_num at hu
  have hu' : Real.log n ≤ 16*t^2 := by
    unfold L at hmu
    nlinarith
  have he := envelope n s (by exact_mod_cast hp) ht
    (by change 4*t^2 ≤ _; linarith) (by change _ ≤ 25*t^2; nlinarith)
  let u := Real.sqrt (Real.log n)
  have hu2 : u^2 = Real.log n := Real.sq_sqrt (by nlinarith)
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hb : 2.08*t ≤ u := by unfold L at hl; nlinarith
  have ht0 : 0 < t := by linarith
  have hmain : Real.log 8/2*t + Real.log n/(8*t) ≤ 75999/100000*u := by
    rw [← le_sub_iff_add_le',div_le_iff₀ (by positivity : 0 < 8*t)]
    have h1 := mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ 4*t-u by nlinarith)
    have h2 := mul_le_mul_of_nonneg_right log8_tight_bounds.2 (sq_nonneg t)
    have h3 := mul_le_mul_of_nonneg_right (show u ≤ 4*t by nlinarith) ht0.le
    linarith only [hu2,h1,h2,h3,sq_nonneg t]
  have herr := hN n (by exact_mod_cast (show (N:ℝ) ≤ n by linarith))
  change Real.log u + 7 < 9/1000000*u at herr
  change _ ≤ Real.log n/2 + (Real.log 8/2*t+Real.log n/(8*t)) + Real.log t + 6 at he
  unfold residual
  rw [div_lt_iff₀ (show 0 < u by linarith)]
  linarith only [he,hmain,Real.log_le_log ht0 (show t ≤ u by linarith),herr]

#print axioms long_blocks
#print axioms flatten
#print axioms mixed_transition
#print axioms middle_suffices
end Erdos539

namespace Erdos539
/-- Exponent accounting for possibly unequal strips and separated suspensions.
m is the population exponent, p the positive-difference exponent.
A shift of exponent k gives population m₁+m₂+k. Within-level differences
cost p₁+p₂ and the two orientations of cross-level differences cost
m₁+k and m₂+k. Widths and the two child populations can vary independently.
This describes a sufficient counting recipe, never a necessity for sets. -/
inductive Budget : Split → ℝ → ℝ → Prop where
  | strip {m p : ℝ} (hp : 0 ≤ p) (h : 2*m ≤ 3*p) : Budget .leaf m p
  | combine {a b : Split} {m₁ m₂ p₁ p₂ k m p : ℝ}
      (ha : Budget a m₁ p₁) (hb : Budget b m₂ p₂)
      (pop : m ≤ m₁ + m₂ + k) (same : p₁+p₂ ≤ p)
      (left : m₁+k ≤ p) (right : m₂+k ≤ p) : Budget (.fork a b) m p

noncomputable def Split.loss : Split → ℝ
  | .leaf => 1/2
  | .fork a b => (a.loss + b.loss)/4

def Split.count : Split → ℕ
  | .leaf => 1
  | .fork a b => a.count + b.count

theorem Split.loss_bounds (a : Split) : 0 < a.loss ∧ a.loss ≤ 1/2 := by
  induction a with
  | leaf => norm_num [loss]
  | fork a b ha hb => rw [loss]; constructor <;> linarith

/-- Harmonic averaging leaves a nonnegative square measuring imbalance. -/
theorem Budget.estimate {a : Split} {m p : ℝ} (h : Budget a m p) :
    0 ≤ p ∧ m ≤ (2-a.loss)*p := by
  induction h with
  | strip hp h => rw [Split.loss]; exact ⟨hp,by linarith⟩
  | @combine a b m₁ m₂ p₁ p₂ k m p ha hb pop same left right ia ib =>
    have h₁ : m-p ≤ (2-a.loss)*p₁ := by linarith [ia.2]
    have h₂ : m-p ≤ (2-b.loss)*p₂ := by linarith [ib.2]
    have pa : 0 < 2-a.loss := by linarith [a.loss_bounds.2]
    have pb : 0 < 2-b.loss := by linarith [b.loss_bounds.2]
    have hp : 0 ≤ p := by linarith [ia.1,ib.1]
    refine ⟨hp,?_⟩
    rw [Split.loss]
    apply le_of_mul_le_mul_left _ (show 0 < 4-a.loss-b.loss by linarith)
    linarith only [mul_le_mul_of_nonneg_left h₁ pb.le,mul_le_mul_of_nonneg_left h₂ pa.le,
      mul_le_mul_of_nonneg_left same (mul_pos pa pb).le,
      mul_nonneg (sq_nonneg (a.loss-b.loss)) hp]

theorem Split.cost_eq (a : Split) (L : ℝ) :
    a.cost L = Real.log 8/2 * a.count + L/4*a.loss := by
  induction a generalizing L with
  | leaf => rw [cost,loss,count]; push_cast; ring
  | fork a b ha hb =>
    rw [cost,loss,count,ha,hb,Nat.cast_add]
    ring

/-- Optimizing individual width exponents at every node still cannot
cross 0.76 at the transition in this leading-cost model. -/
theorem asymmetric_transition (s : ℕ) {a : Split} {m p : ℝ}
    (h : Budget a m p) (hp : 0 < p) :
    let u := 2 * Real.sqrt (2*Real.log 8) * 2^s
    (76/100:ℝ)*u < Real.log 8/2 * a.count + u^2/4*((2*p-m)/p) := by
  intro u
  have ht := mixed_transition s a
  rw [Split.cost_eq] at ht
  refine ht.trans_le (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_
    (by positivity : 0 ≤ u^2/4)))
  rw [le_div_iff₀ hp]
  linarith [h.estimate.2]

/-- For three strips the exponent ratio cannot exceed 47/26.
Equality is attained with widths 7,3,3 and shifts 3,5. -/
theorem triple_optimum :
    let a : Split := .fork .leaf (.fork .leaf .leaf)
    Budget a 47 26 ∧ ∀ {m p : ℝ}, Budget a m p → 26*m ≤ 47*p := by
  intro a
  constructor
  · exact .combine (k := 5) (.strip (m:=21) (p:=14) (by norm_num) (by norm_num))
      (.combine (m:=21) (p:=12) (k:=3)
        (.strip (m:=9) (p:=6) (by norm_num) (by norm_num))
        (.strip (m:=9) (p:=6) (by norm_num) (by norm_num))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · intro m p h
    unfold a at h
    cases h with
    | combine ha hb hpop hsame hl hr =>
      have h₁ := ha.estimate.2
      have h₂ := hb.estimate.2
      simp only [Split.loss] at h₁ h₂
      linarith
#print axioms Budget.estimate
#print axioms asymmetric_transition
#print axioms triple_optimum
end Erdos539
namespace Erdos539
/-- Scalar certificate for a strip joined to two already joined strips.
The three input pairs are population and positive-difference exponents.
The inner exponent budget is p and the outer one q. -/
def ThreeStrip (m q : ℝ) : Prop :=
  ∃ a b c x y z k l p : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ k ∧ 0 ≤ l ∧
    2*a ≤ 3*x ∧ 2*b ≤ 3*y ∧ 2*c ≤ 3*z ∧
    y+z ≤ p ∧ b+k ≤ p ∧ c+k ≤ p ∧
    x+p ≤ q ∧ a+l ≤ q ∧ b+c+k+l ≤ q ∧ m ≤ a+b+c+k+l

theorem sharp_three_strip :
    ThreeStrip 47 26 ∧ ∀ m q : ℝ, ThreeStrip m q → 26*m ≤ 47*q := by
  constructor
  · refine ⟨21,9,9,14,6,6,3,5,12,?_⟩
    norm_num
  · rintro m q ⟨a,b,c,x,y,z,k,l,p,hx,hy,hz,_,_,ha,hb,hc,hp,hb',hc',hq,ha',hbc,hm⟩
    exact triple_optimum.2 (.combine (k:=l) (.strip hx ha)
      (.combine (m:=b+c+k) (k:=k) (.strip hy hb) (.strip hz hc) le_rfl hp hb' hc')
      (by linarith) hq ha' hbc)
#print axioms sharp_three_strip
end Erdos539

