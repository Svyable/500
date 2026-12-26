/- Integer adaptations of `real_pairs` and `real_cap` from Yi Zong
   (singletaps), copyright (c) 2026 singletaps, MIT; see DONOR-LICENSE.txt. -/
import Asymptotic

/-! Integer-valued projection adapter for Yi Zong / singletaps' MIT-licensed
parity construction. The finite source, parity separation, difference
injectivity, and tensor-cap obstruction are consumed from the registered
donor rather than re-proved. Only the integer-valued separator is new to
this adapter; the real exponent theorem is already in the donor. -/

open Finset IntGHZ

namespace ZongIntegerBridge

variable {I : Type} [Fintype I]

/-- Integer linear separation of any finite family of integer vectors.
At each induction step the new coefficient dominates all existing values. -/
theorem encode_integer (D : Finset (Vec I)) :
    ∃ f : Vec I → ℤ, (∀ x y, f (x+y) = f x + f y) ∧ Set.InjOn f (D : Set (Vec I)) := by
  classical
  suffices ∀ s : Finset I, ∃ f : Vec I → ℤ, (∀ x y, f (x+y)=f x+f y) ∧
      ∀ x ∈ D, ∀ y ∈ D, f x = f y → ∀ i ∈ s, x i = y i by
    obtain ⟨f,hf,hi⟩ := this univ
    exact ⟨f,hf,fun x hx y hy he => funext fun i=>hi x hx y hy he i (mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨f,hf,hi⟩ := ih
    let t : ℤ := 2*(∑ x ∈ D, |f x|)+1
    have ht : 0 < t := by dsimp [t]; positivity
    refine ⟨fun x => f x+t*x i, ?_, ?_⟩
    · intro x y
      dsimp only
      rw [hf,Pi.add_apply]
      ring
    · intro x hx y hy e
      have hxy : x i = y i := by
        by_contra hn
        have hx' : |f x| ≤ ∑ a ∈ D, |f a| := single_le_sum (f := fun a : Vec I => |f a|) (fun a _ => abs_nonneg (f a)) hx
        have hy' : |f y| ≤ ∑ a ∈ D, |f a| := single_le_sum (f := fun a : Vec I => |f a|) (fun a _ => abs_nonneg (f a)) hy
        have htri : |f y-f x| ≤ |f y|+|f x| := by
          rw [sub_eq_add_neg]
          simpa only [abs_neg] using abs_add_le (f y) (-f x)
        have hlt : |f y-f x| < t := by dsimp [t]; omega
        have hd : 1 ≤ |x i-y i| := by
          have h := abs_pos.mpr (sub_ne_zero.mpr hn)
          omega
        have hp : t ≤ |t*(x i-y i)| := by
          rw [abs_mul,abs_of_pos ht]
          exact le_mul_of_one_le_right ht.le hd
        have he : t*(x i-y i) = f y-f x := by
          rw [mul_sub]
          dsimp only at e
          omega
        rw [he] at hp
        exact (not_lt_of_ge hp) hlt
      dsimp only at e
      rw [hxy] at e
      intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact hxy
      · exact hi x hx y hy (add_right_cancel e) j hj

/-- Consume the donor parity bound through the injective integer-to-real cast. -/
theorem proj_integer (S : Finset (Pair I)) (x : Pair I → Vec I) (h : Sep S x)
    (f : Vec I → ℤ) :
    (S.image (fun p => f (x p))).card ≤ 2 ^ Fintype.card I := by
  classical
  calc
    _ = ((S.image (fun p => f (x p))).image (fun z : ℤ => (z:ℝ))).card :=
      (card_image_of_injective _ Int.cast_injective).symm
    _ = (S.image (fun p => (f (x p):ℝ))).card := by rw [image_image]; rfl
    _ ≤ _ := IntGHZ.proj S x h (fun z => (f z:ℝ))

theorem integer_pairs (S : Finset (Pair I))
    (h₁ : Sep S Prod.fst) (h₂ : Sep S Prod.snd) (h₃ : Sep S last) :
    ∃ G : Finset (ℤ × ℤ),
      (G.image Prod.fst).card ≤ 2 ^ Fintype.card I ∧
      (G.image Prod.snd).card ≤ 2 ^ Fintype.card I ∧
      (G.image (fun p => p.1+p.2)).card ≤ 2 ^ Fintype.card I ∧
      (G.image (fun p => p.1-p.2)).card = S.card := by
  classical
  obtain ⟨f,hf,hi⟩ := encode_integer (S.image diff)
  have h0 : f 0=0 := by
    have e := hf 0 0
    rw [add_zero] at e
    omega
  have hn (x : Vec I) : f (-x) = -f x := by
    have e := hf (-x) x
    rw [neg_add_cancel,h0] at e
    omega
  refine ⟨S.image (fun p => (f p.1,f p.2)), ?_, ?_, ?_, ?_⟩
  · rw [image_image]
    exact proj_integer _ _ h₁ f
  · rw [image_image]
    exact proj_integer _ _ h₂ f
  · rw [image_image]
    simpa only [Function.comp_def,last,hn,hf,neg_neg] using proj_integer S last h₃ (fun x => -f x)
  · rw [image_image]
    apply card_image_of_injOn
    intro p hp q hq e
    apply diff_inj S h₃ hp hq
    apply hi (mem_image_of_mem _ hp) (mem_image_of_mem _ hq)
    simpa only [Function.comp_apply,diff,sub_eq_add_neg,hf,hn] using e

def width (G : Finset (ℤ × ℤ)) : ℕ :=
    max (max (G.image Prod.fst).card (G.image Prod.snd).card) (G.image (fun p=>p.1+p.2)).card

def differences (G : Finset (ℤ × ℤ)) : ℕ := (G.image (fun p=>p.1-p.2)).card

def IntegerAdmissible (c : ℝ) : Prop :=
    ∀ G : Finset (ℤ × ℤ), G.Nonempty → (differences G:ℝ) ≤ (width G:ℝ)^c

theorem integer_cap {c : ℝ} (h0 : 0≤c) (hc : IntegerAdmissible c) : Tensor.Cap ((2:ℝ)^c) := by
  intro J fJ dJ S h₁ h₂ h₃
  obtain ⟨G,hx,hy,hs,hd⟩ := integer_pairs S h₁ h₂ h₃
  have heq : differences G = S.card := hd
  rw [← heq]
  by_cases h : G.Nonempty
  · have hw : width G ≤ 2 ^ Fintype.card J := max_le (max_le hx hy) hs
    have hl : (width G:ℝ) ≤ (2:ℝ)^Fintype.card J := by exact_mod_cast hw
    calc
      _ ≤ _ := hc G h
      _ ≤ ((2:ℝ)^Fintype.card J)^c := Real.rpow_le_rpow (by positivity) hl h0
      _ = _ := by
        rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2), mul_comm,
          Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  · rw [not_nonempty_iff_eq_empty.mp h]
    simp only [differences,image_empty,card_empty,Nat.cast_zero]
    positivity

/-- Transport Zong's already-certified exact obstruction to integer graphs. -/
theorem integer_admissible_lower {c : ℝ} (h0 : 0 ≤ c) (hc : IntegerAdmissible c) :
    Real.log (2 * Real.sqrt 3) / Real.log 2 ≤ c := by
  have h := IntGHZ.cap_obstruction (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) c)
    (integer_cap h0 hc)
  have hl := Real.log_le_log (by positivity : 0 < 2 * Real.sqrt 3) h
  rw [Real.log_rpow (by norm_num : (0:ℝ)<2)] at hl
  exact (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr hl

/-- Actual finite integer counterexamples at every nonnegative exponent strictly
below log₂(2√3). The unbounded-size variant is separate. -/
theorem integer_examples {c : ℝ} (h0 : 0 ≤ c)
    (hc : c < Real.log (2 * Real.sqrt 3) / Real.log 2) :
    ∃ G : Finset (ℤ × ℤ), G.Nonempty ∧ (width G:ℝ)^c < (differences G:ℝ) := by
  by_contra! h
  exact (not_le_of_gt hc) (integer_admissible_lower h0 h)

#print axioms IntGHZ.diff_inj
#print axioms IntGHZ.proj
#print axioms IntGHZ.cap_obstruction
#print axioms encode_integer
#print axioms proj_integer
#print axioms integer_pairs
#print axioms integer_cap
#print axioms integer_admissible_lower
#print axioms integer_examples

end ZongIntegerBridge
