import Atlas

/-!
For the particular H of Window.lean, 36 primes each have exactly
one missing residue. They force separation of copies even in an arbitrary
admissible ambient set. This controls the scope of disjoint-copy bounds.
-/
namespace PrimePatterns.Window
open Finset

def primes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,
  61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,149,151,163]

def period : ℕ := 264223627364521452551144665505940260576702745525641127244470
def start : ℕ := 226869188698870760778384337119124029399468630472000601300260

set_option maxRecDepth 8000
set_option maxHeartbeats 8000000

private theorem product : primes.prod = period := by decide +kernel
private theorem coprime : primes.Pairwise Nat.Coprime := by decide +kernel

private def bits (p : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => (2 ^ (a % p)) ||| bits p l

private theorem bits_spec (p a : ℕ) (l : List ℕ) :
    (bits p l).testBit a = true ↔ ∃ h ∈ l, h % p = a := by
  induction l with
  | nil => simp [bits]
  | cons b l ih =>
    simp only [bits, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
      decide_eq_true_eq, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨c, hc, he⟩)
      · exact ⟨b, .inl rfl, h⟩
      · exact ⟨c, .inr hc, he⟩
    · rintro ⟨c, h | h, he⟩
      · exact .inl (h ▸ he)
      · exact .inr ⟨c, h, he⟩

private def hole (p : ℕ) := (p - start % p) % p

private theorem tested :
    primes.all (fun p => decide (Nat.Prime p ∧ p ≤ 163 ∧ p ∣ start + hole p ∧
      (bits p offsets ||| 2 ^ hole p) = 2 ^ p - 1)) = true := by
  decide +kernel

private theorem sat {p : ℕ} (hp : p ∈ primes) :
    (Nat.Prime p ∧ p ≤ 163) ∧
      ∀ a < p, p ∣ start + a ∨ ∃ h ∈ H, h % p = a := by
  obtain ⟨hpr, hle, hd, he⟩ := of_decide_eq_true (List.all_eq_true.mp tested p hp)
  refine ⟨⟨hpr, hle⟩, ?_⟩
  intro a ha
  have ht := congrArg (fun n : ℕ => n.testBit a) he
  simp only [Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow_sub_one,
    decide_eq_true ha, Bool.or_eq_true, decide_eq_true_eq, bits_spec] at ht
  rcases ht with ⟨b, hb, heq⟩ | h
  · exact .inr ⟨b, List.mem_toFinset.mpr hb, heq⟩
  · exact .inl (h ▸ hd)

private theorem phase {z b p : ℕ} (hp : p ∈ primes) (hb : b < p)
    (avoid : ∀ a ∈ H, (z+a) % p ≠ b) : z ≡ start + b [MOD p] := by
  have hpos := (sat hp).1.1.pos
  obtain ⟨t, _, hd⟩ := neg_residue z p hpos
  let a := (t+b) % p
  have he : (z+a) % p = b := by
    dsimp [a]
    rw [Nat.add_mod_mod, ← Nat.add_assoc, ← Nat.mod_add_mod,
      Nat.mod_eq_zero_of_dvd hd, Nat.zero_add, Nat.mod_eq_of_lt hb]
  rcases (sat hp).2 a (Nat.mod_lt _ hpos) with h | ⟨u, hu, hu'⟩
  · apply Nat.ModEq.add_right_cancel' a
    change (z+a) % p = (start+b+a) % p
    rw [he, Nat.add_right_comm, ← Nat.mod_add_mod (start+a), Nat.mod_eq_zero_of_dvd h,
      Nat.zero_add, Nat.mod_eq_of_lt hb]
  · exact False.elim (avoid u hu (by rw [← Nat.add_mod_mod, hu', he]))

/-- Every prime occurrence, including translates near zero, lies in the
same progression. No occurrence is asserted. -/
theorem progression {x : ℕ} (hh : Hits H x) : x % period = start := by
  have hl : 163 < x := by
    by_contra h
    have small : (List.range 164).all (fun i =>
        [1,3,7,9,13,21,31,33,43,49,51,57,111].any (fun a => !passes (i+a))) = true := by
      decide +kernel
    have sub : ∀ a ∈ ([1,3,7,9,13,21,31,33,43,49,51,57,111] : List ℕ), a ∈ offsets := by
      decide +kernel
    obtain ⟨a, ha, hf⟩ := List.any_eq_true.mp
      (List.all_eq_true.mp small x (List.mem_range.mpr (by omega)))
    rw [passes_of_prime (hh a (List.mem_toFinset.mpr (sub a ha)))] at hf
    contradiction
  have he : x ≡ start [MOD primes.prod] := by
    apply (Nat.modEq_list_prod_iff coprime).mpr
    intro i
    have hp := primes.get_mem i
    obtain ⟨hpr, hle⟩ := (sat hp).1
    apply phase hp hpr.pos
    intro a ha he
    have hd := Nat.dvd_of_mod_eq_zero he
    exact ((hh a ha).eq_one_or_self_of_dvd _ hd).elim hpr.ne_one (by omega)
  rw [product] at he
  exact Eq.trans he (Nat.mod_eq_of_lt (show start < period by decide +kernel))

/-- The least nonnegative representative is itself impossible. -/
theorem first_exclusion {x : ℕ} (hh : Hits H x) : start + period ≤ x := by
  have he := progression hh
  have hm := Nat.mod_add_div x period
  rw [he] at hm
  by_cases h : x / period = 0
  · rw [h, Nat.mul_zero, Nat.add_zero] at hm
    subst x
    have h9 : 9 ∈ offsets := by decide +kernel
    have hdiv : 139 ∣ start + 9 := by decide +kernel
    have ht := (hh 9 (List.mem_toFinset.mpr h9)).eq_one_or_self_of_dvd 139 hdiv
    exact False.elim ((show ¬(139 = 1 ∨ 139 = start + 9) by decide +kernel) ht)
  · have := Nat.le_mul_of_pos_right period (Nat.pos_of_ne_zero h)
    omega

def Copies (A S : Finset ℕ) : Prop := ∀ z ∈ S, ∀ h ∈ H, z+h ∈ A

/-- Even without any prime hits, admissibility forces every copy start
to lie in a common residue class. -/
theorem separation {A S : Finset ℕ} (ha : Admissible A) (hc : Copies A S)
    {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S) : x ≡ y [MOD period] := by
  rw [← product]
  apply (Nat.modEq_list_prod_iff coprime).mpr
  intro i
  have hp := primes.get_mem i
  obtain ⟨b, hb, hav⟩ := ha _ (sat hp).1.1
  have hz (z : ℕ) (h : z ∈ S) : z ≡ start + b [MOD primes.get i] :=
    phase hp hb (fun a ah => hav _ (hc z h a ah))
  exact (hz x hx).trans (hz y hy).symm

theorem packing_bound {A S : Finset ℕ} (ha : Admissible A) (hc : Copies A S) :
    S.card * 447 ≤ A.card := by
  have hinj : Set.InjOn (fun z : ℕ × ℕ => z.1 + z.2) ↑(S ×ˢ H) := by
    rintro ⟨x,a⟩ hx ⟨y,b⟩ hy he
    obtain ⟨hxS, haH⟩ := mem_product.mp hx
    obtain ⟨hyS, hbH⟩ := mem_product.mp hy
    have hxy : x ≡ y [MOD period] := separation ha hc hxS hyS
    change x+a = y+b at he
    have hab : a ≡ b [MOD period] := hxy.add_left_cancel (by rw [he])
    have hp : 3159 < period := by decide +kernel
    have heq := hab.eq_of_lt_of_lt (lt_of_le_of_lt (inside _ haH).2 hp)
      (lt_of_le_of_lt (inside _ hbH).2 hp)
    exact Prod.ext (show x = y by omega) heq
  have hmap : Set.MapsTo (fun z : ℕ × ℕ => z.1 + z.2) ↑(S ×ˢ H) ↑A := by
    intro z hz
    exact hc _ (mem_product.mp hz).1 _ (mem_product.mp hz).2
  simpa only [card_product, size] using card_le_card_of_injOn _ hmap hinj

/-- Exact, for every ambient cardinality and any cutoff for copy starts.
Translations only. This optimality does not cover different patterns. -/
theorem packing_iff (N k m : ℕ) :
    (∃ A S : Finset ℕ, A.card = k ∧ Admissible A ∧ S.card = m ∧
      (∀ z ∈ S, N < z) ∧ Copies A S) ↔ m ≤ k / 447 := by
  constructor
  · rintro ⟨A, S, rfl, ha, rfl, _, hc⟩
    exact (Nat.le_div_iff_mul_le (by decide)).mpr (packing_bound ha hc)
  · intro hm
    obtain ⟨A, W, hk, ha, hw, hA, _⟩ := pack_tests admissible N k
    rw [size] at hA
    let f := fun i : ℕ => (i+1)*W
    have strict : StrictMono f :=
      fun _ _ h => Nat.mul_lt_mul_of_pos_right (Nat.succ_lt_succ h) (by omega)
    refine ⟨A, (range m).image f, hk, ha, ?_, ?_, ?_⟩
    · rw [card_image_of_injective _ strict.injective, card_range]
    · intro z hz
      obtain ⟨i, _, rfl⟩ := mem_image.mp hz
      exact lt_of_lt_of_le hw (Nat.le_mul_of_pos_left _ (Nat.succ_pos i))
    · intro z hz
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
      exact hA i (lt_of_lt_of_le (mem_range.mp hi) hm)

end PrimePatterns.Window
