import RampLaw
open RampLaw
namespace InverseRamp

def curvature (f : Int → Int) (t : Int) := f t - 2*f (t-1) + f (t-2)

/-- A left-bounded sequence is determined by its entire second difference. -/
theorem curvature_injective (f g : Int → Int) (L : Int)
    (hf : ∀ t < L, f t = 0) (hg : ∀ t < L, g t = 0)
    (h : ∀ t, curvature f t = curvature g t) : f = g := by
  have hnat : ∀ n : Nat, f (L+n) = g (L+n) ∧
      f (L+n-1) = g (L+n-1) := by
    intro n
    induction n with
    | zero =>
      have h1 : f (L-1) = g (L-1) := by rw [hf _ (by omega), hg _ (by omega)]
      have h2 : f (L-2) = g (L-2) := by rw [hf _ (by omega), hg _ (by omega)]
      have h0 := h L
      unfold curvature at h0
      rw [show L+((0 : Nat) : Int) = L by omega]
      exact ⟨by omega, h1⟩
    | succ n ih =>
      have h0 := h (L+(n : Int)+1)
      unfold curvature at h0
      rw [show L+(n : Int)+1-1 = L+n by omega,
          show L+(n : Int)+1-2 = L+n-1 by omega] at h0
      have e : f (L+(n : Int)+1) = g (L+(n : Int)+1) := by omega
      constructor
      · rw [show L+(n+1 : Nat) = L+(n : Int)+1 by omega]
        exact e
      · rw [show L+(n+1 : Nat)-1 = L+n by omega]
        exact ih.1
  funext t
  by_cases ht : t < L
  · rw [hf _ ht, hg _ ht]
  · have he := (hnat (t-L).toNat).1
    rw [show L+((t-L).toNat : Int) = t by omega] at he
    exact he

def decode (b : Int → Bool) (L : Int) : Nat → List Int
  | 0 => []
  | n+1 => if b L then L :: decode b (L+1) n else decode b (L+1) n

theorem decode_mem (b : Int → Bool) (L : Int) (n : Nat) (t : Int) :
    t ∈ decode b L n ↔ L ≤ t ∧ t < L+n ∧ b t = true := by
  induction n generalizing L with
  | zero => simp [decode]; omega
  | succ n ih =>
    rw [show ((n+1 : Nat) : Int) = (n : Int)+1 by omega]
    simp only [decode]
    split
    · rw [List.mem_cons, ih]
      rename_i hL
      by_cases ht : t = L
      · subst t
        simp [hL]
        omega
      · simp only [ht, false_or]
        cases hbt : b t <;> simp <;> omega
    · rw [ih]
      rename_i hL
      by_cases ht : t = L
      · subst t
        simp [hL]
      · cases hbt : b t <;> simp <;> omega

theorem decode_count (b : Int → Bool) (L : Int) (n : Nat) (t : Int) :
    count (decode b L n) t = if L ≤ t ∧ t < L+n ∧ b t = true then 1 else 0 := by
  induction n generalizing L with
  | zero => simp [decode,count]; omega
  | succ n ih =>
    rw [show ((n+1 : Nat) : Int) = (n : Int)+1 by omega]
    simp only [decode]
    split
    · rename_i hL
      simp only [count, impulse, ih]
      by_cases ht : t = L
      · subst t
        simp [hL]
        omega
      · simp only [ht, ite_false, Int.zero_add]
        cases hbt : b t <;> simp <;> split <;> split <;> omega
    · rename_i hL
      rw [ih]
      by_cases ht : t = L
      · subst t
        simp [hL]
      · cases hbt : b t <;> simp <;> split <;> split <;> omega

theorem before_field (H L t : Int) (marks : List Int)
    (hm : ∀ a ∈ marks, L ≤ a) (ht : t < L) : field H marks t = 0 := by
  induction marks with
  | nil => rfl
  | cons a as ih =>
    have ha := hm a (by simp)
    have hz : ramp H (t-a) = 0 := by
      unfold ramp
      split <;> omega
    simp [field,hz,ih (fun x hx => hm x (by simp [hx]))]

/-- A division-free complete local image test with binary starts.
The bounds and left-zero assumption are exactly a finite-support input
description; no Sidon property is assumed. -/
theorem inverse_of_binary_pulses (H L : Int) (n : Nat) (f : Int → Int)
    (hH : 1 ≤ H) (hf : ∀ t < L, f t = 0)
    (b : Int → Bool)
    (hb : ∀ t, b t = true → L ≤ t ∧ t < L+n)
    (hc : ∀ t, curvature f t =
        H*(if b t then 1 else 0) - (H+1)*(if b (t-1) then 1 else 0) +
        (if b (t-H-1) then 1 else 0)) :
    f = field H (decode b L n) := by
  have he : ∀ t, count (decode b L n) t = if b t then 1 else 0 := by
    intro t
    rw [decode_count]
    split <;> split <;> simp_all
  apply curvature_injective f (field H (decode b L n)) L hf
  · intro t ht
    exact before_field H L t _ (fun a ha => ((decode_mem b L n a).1 ha).1) ht
  · intro t
    unfold curvature
    rw [field_second H _ _ hH, he,he,he]
    exact hc t

#print axioms curvature_injective
#print axioms decode_mem
#print axioms decode_count
#print axioms before_field
#print axioms inverse_of_binary_pulses
theorem adjacent_residues (q t : Int) (hq : 2 ≤ q) :
    t % q ≠ (t-1) % q := by
  intro he
  have hh := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp he
  rw [show t-(t-1) = 1 by omega, Int.emod_eq_of_lt (by omega) (by omega : (1 : Int) < q)] at hh
  omega

def startBit (H q r : Int) (f : Int → Int) (t : Int) : Bool :=
  decide (t % q = r ∧ curvature f t = H)

theorem startBit_spec (H q r : Int) (f : Int → Int) (t : Int)
    (h : t % q = r) (hs : curvature f t = 0 ∨ curvature f t = H) :
    curvature f t = H*(if startBit H q r f t then 1 else 0) := by
  rcases hs with hz | hh
  · by_cases hH : H = 0 <;> simp [startBit,h,hz,eq_comm,hH]
  · simp [startBit,h,hh]

/-- Sufficient local residue test. No assumed preimage; the output is
the reconstructed list, with exactly the decoded starts. -/
theorem residue_inverse (H q r L : Int) (n : Nat) (f : Int → Int)
    (hH : 1 ≤ H) (hq : 2 ≤ q) (hm : H % q = 0)
    (hf : ∀ t < L, f t = 0)
    (hbound : ∀ t, startBit H q r f t = true → L ≤ t ∧ t < L+n)
    (hs : ∀ t, t % q = r → curvature f t = 0 ∨ curvature f t = H)
    (hn : ∀ t, (t-1) % q = r →
      H*curvature f t = 0-(H+1)*curvature f (t-1)+curvature f (t-H-1))
    (hz : ∀ t, t % q ≠ r → (t-1) % q ≠ r → curvature f t = 0) :
    f = field H (decode (startBit H q r f) L n) ∧
    (∀ a ∈ decode (startBit H q r f) L n, a % q = r) := by
  let b := startBit H q r f
  have bzero : ∀ t, t % q ≠ r → b t = false := by
    intro t h
    simp [b,startBit,h]
  have bf : ∀ t, t % q = r → curvature f t = H*(if b t then 1 else 0) :=
    fun t ht => startBit_spec H q r f t ht (hs t ht)
  constructor
  · apply inverse_of_binary_pulses H L n f hH hf b hbound
    intro t
    have hres := expiry_residue H q t hm
    by_cases ht : t % q = r
    · have hp : (t-1) % q ≠ r := fun e => adjacent_residues q t hq (ht.trans e.symm)
      rw [bf t ht, bzero (t-1) hp, bzero (t-H-1) (by rw [hres]; exact hp)]
      simp
    · by_cases hp : (t-1) % q = r
      · have he : (t-H-1) % q = r := hres.trans hp
        have hx := hn t hp
        rw [bf _ hp, bf _ he] at hx
        rw [bzero _ ht]
        simp only [Bool.false_eq_true, ite_false, Int.mul_zero, Int.zero_sub]
        apply Int.eq_of_mul_eq_mul_left (by omega : H ≠ 0)
        rw [hx]
        simp [Int.mul_add, Int.mul_neg, Int.mul_left_comm]
      · rw [hz t ht hp, bzero _ ht, bzero (t-1) hp, bzero (t-H-1) (by rw [hres]; exact hp)]
        simp
  · intro a ha
    have hh := ((decode_mem b L n a).1 ha).2.2
    exact (of_decide_eq_true hh).1

/-- Necessary half of the local test, for distinct starts represented by
a list with binary multiplicities. -/
theorem residue_forward (H q r L : Int) (n : Nat) (marks : List Int)
    (hH : 1 ≤ H) (hq : 2 ≤ q) (hm : H % q = 0)
    (hmarks : ∀ a ∈ marks, a % q = r ∧ L ≤ a ∧ a < L+n)
    (hbin : ∀ t, count marks t = 0 ∨ count marks t = 1) :
    let f := field H marks
    (∀ t < L, f t = 0) ∧
    (∀ t, startBit H q r f t = true → L ≤ t ∧ t < L+n) ∧
    (∀ t, t % q = r → curvature f t = 0 ∨ curvature f t = H) ∧
    (∀ t, (t-1) % q = r →
      H*curvature f t = 0-(H+1)*curvature f (t-1)+curvature f (t-H-1)) ∧
    (∀ t, t % q ≠ r → (t-1) % q ≠ r → curvature f t = 0) := by
  have hr : ∀ a ∈ marks, a % q = r := fun a ha => (hmarks a ha).1
  have hcount : ∀ (xs : List Int) (t : Int), count xs t ≠ 0 → t ∈ xs := by
    intro xs t
    induction xs with
    | nil => simp [count]
    | cons a as ih =>
      intro hc
      by_cases ht : t = a
      · simp [ht]
      · simp [count,impulse,ht] at hc
        exact List.mem_cons_of_mem _ (ih hc)
  have hs : ∀ t, t%q=r → curvature (field H marks) t = H*count marks t := by
    intro t ht
    exact start_recovery H q r t marks hH hm hr
      (fun he => adjacent_residues q t hq (ht.trans he.symm))
  refine ⟨fun t ht => before_field H L t marks (fun a ha => (hmarks a ha).2.1) ht, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have he : t%q=r ∧ curvature (field H marks) t = H := of_decide_eq_true ht
    have hh := hs t he.1
    rw [he.2] at hh
    have hc : count marks t ≠ 0 := by intro h; rw [h, Int.mul_zero] at hh; omega
    exact (hmarks t (hcount marks t hc)).2
  · intro t ht
    rw [hs t ht]
    rcases hbin t with h | h <;> simp [h]
  · intro t ht
    have ht0 : t % q ≠ r := fun he => adjacent_residues q t hq (he.trans ht.symm)
    have he : (t-H-1)%q=r := (expiry_residue H q t hm).trans ht
    rw [hs _ ht, hs _ he]
    unfold curvature
    rw [field_second H marks t hH, count_zero_residue marks q r t hr ht0]
    simp [Int.mul_add, Int.mul_neg, Int.mul_left_comm]
  · intro t ht hp
    exact residue_curvature H q r t marks hH hm hr ht hp

/-- Exact range characterization, including the allowed start interval.
The left support and recovered bit bounds are included in the test. -/
theorem residue_range_iff (H q r L : Int) (n : Nat) (f : Int → Int)
    (hH : 1 ≤ H) (hq : 2 ≤ q) (hm : H%q=0) :
    (∃ marks : List Int, f = field H marks ∧
      (∀ a ∈ marks, a%q=r ∧ L ≤ a ∧ a < L+n) ∧
      (∀ t, count marks t = 0 ∨ count marks t = 1)) ↔
    ((∀ t < L, f t = 0) ∧
      (∀ t, startBit H q r f t = true → L ≤ t ∧ t < L+n) ∧
      (∀ t, t%q=r → curvature f t = 0 ∨ curvature f t = H) ∧
      (∀ t, (t-1)%q=r →
        H*curvature f t = 0-(H+1)*curvature f (t-1)+curvature f (t-H-1)) ∧
      (∀ t, t%q ≠ r → (t-1)%q ≠ r → curvature f t = 0)) := by
  constructor
  · rintro ⟨marks, he, hmarks,hbin⟩
    rw [he]
    exact residue_forward H q r L n marks hH hq hm hmarks hbin
  · rintro ⟨hf,hbound,hs,hn,hz⟩
    have ⟨he,hr⟩ := residue_inverse H q r L n f hH hq hm hf hbound hs hn hz
    refine ⟨_,he,?_,?_⟩
    · intro a ha
      have h := (decode_mem (startBit H q r f) L n a).1 ha
      exact ⟨hr a ha,h.1,h.2.1⟩
    · intro t
      rw [decode_count]
      split <;> simp

#print axioms residue_range_iff

-- A scaled shorter ramp is a genuine counterexample to the support-only test.
theorem short_ramp_expiry_reject :
    let f : Int → Int := fun t => 2*ramp 3 t
    6*curvature f 1 ≠ 0-(6+1)*curvature f 0+curvature f (-6) := by decide

theorem short_ramp_support_pass :
    let f : Int → Int := fun t => 2*ramp 3 t
    (∀ t, t % 3 = 0 → curvature f t = 0 ∨ curvature f t = 6) ∧
    (∀ t, t % 3 ≠ 0 → (t-1) % 3 ≠ 0 → curvature f t = 0) := by
  have hc : ∀ t, curvature (fun t => 2*ramp 3 t) t =
      6*impulse t 0 - 8*impulse t 1 + 2*impulse t 4 := by
    intro t
    have h := ramp_second 3 t (by decide)
    change _ = 3*impulse t 0 - 4*impulse t 1 + impulse t 4 at h
    simp only [curvature]
    omega
  constructor
  · intro t ht
    rw [hc]
    unfold impulse
    split <;> split <;> split <;> omega
  · intro t ht hp
    rw [hc]
    unfold impulse
    split <;> split <;> split <;> omega

#print axioms short_ramp_support_pass
#print axioms adjacent_residues
#print axioms startBit_spec
#print axioms residue_inverse
#print axioms residue_forward
#print axioms short_ramp_expiry_reject
end InverseRamp
