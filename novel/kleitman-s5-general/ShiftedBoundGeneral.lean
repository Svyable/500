/-!
# Kleitman s=5 general: packet enumeration and shifted/upset reduction

Additive to `CompressionGeneral.lean` (left untouched).  Core Lean 4.36
only.  This module discharges the named packet-enumeration interface
wall from PR #385: the averaging inequality is proved from an explicit
ordered-packet generator, not assumed.

**THEOREM (`packet_interface`).**  For every `m ≥ 1` and every
`No5` family of `(5m+1)`-bit masks, omitted `m`-sets `om` and omitted
`(m+1)`-sets `om1` satisfy
`(m+1)·om1 + 4·(4m+1)·om ≥ (m+1)·C(5m+1,m+1)`.
Mechanism: ordered partitions into blocks `(m+1,m,m,m,m)`; each
packet omits a block by `No5`; double counting incidences.

**THEOREM (`upset_omitted_down`, `shifted_omitted_up`,
`shifted_singleton_prefix`).**  After compression, omitted sets form
a down-set closed under shift-up, and present singletons form a
prefix of length at most 4.

**FALSIFIER (`packet_only_gap_m4`).**  At `m=4`, `n=21`, the packet
inequality is compatible with only `1497` omissions in layers 4–5,
hence with size `2095655 > 2092585 = |P|`.  Packet-only closure of
`e(21,5)` is false as a bound.

**EXACT WALL.**  Profile-partition LP (checker) still leaves gap
`2225`; Kruskal–Katona down-set coupling of the packet floor leaves
gap `2431`.  Maximality at `m≥4` remains OPEN.  Next flip: shifted
layer coupling / LP-dual certificate at `n=21`.

Negative controls: dropping `No5` (`packet_needs_no5`); dropping
shiftedness (`unshifted_four_singletons`).
-/

namespace KleitmanS5Shifted

/-! ## Binomials -/

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_zero_succ (k : Nat) : binom 0 (k + 1) = 0 := rfl

theorem binom_succ_zero (n : Nat) : binom n 0 = 1 := by
  cases n <;> rfl

theorem binom_one : ∀ n, binom n 1 = n
  | 0 => rfl
  | n + 1 => by
      change binom n 0 + binom n 1 = n + 1
      rw [binom_succ_zero, binom_one n]
      omega

theorem binom_gt : ∀ n k, n < k → binom n k = 0
  | 0, 0, h => by omega
  | 0, _k + 1, _ => rfl
  | _n + 1, 0, h => by omega
  | n + 1, k + 1, h => by
      change binom n k + binom n (k + 1) = 0
      rw [binom_gt n k (by omega), binom_gt n (k + 1) (by omega)]

theorem binom_self : ∀ n, binom n n = 1
  | 0 => rfl
  | n + 1 => by
      change binom n n + binom n (n + 1) = 1
      rw [binom_self n, binom_gt n (n + 1) (by omega)]

theorem binom_pos : ∀ n k, k ≤ n → 0 < binom n k
  | 0, 0, _ => by decide
  | 0, _k + 1, h => by omega
  | _n + 1, 0, _ => by
      rw [binom_succ_zero]
      decide
  | n + 1, k + 1, h => by
      have hp := binom_pos n k (by omega)
      change 0 < binom n k + binom n (k + 1)
      omega

/-- `C(n+1, k+1) · (k+1) = (n+1) · C(n, k)`. -/
theorem binom_mul_succ : ∀ n k, binom (n + 1) (k + 1) * (k + 1) = (n + 1) * binom n k
  | n, 0 => by
      change binom (n + 1) 1 * 1 = (n + 1) * binom n 0
      rw [binom_one, binom_succ_zero]
  | 0, k + 1 => by
      change binom 1 (k + 2) * (k + 2) = 1 * binom 0 (k + 1)
      rw [binom_gt 1 (k + 2) (by omega), binom_zero_succ]
      simp
  | n + 1, k + 1 => by
      have ih_lo := binom_mul_succ n k
      have ih_hi := binom_mul_succ n (k + 1)
      have hL : binom (n + 2) (k + 2) =
          binom (n + 1) (k + 1) + binom (n + 1) (k + 2) := rfl
      have hP : binom (n + 1) (k + 1) = binom n k + binom n (k + 1) := rfl
      calc
        binom (n + 2) (k + 2) * (k + 2)
            = (binom (n + 1) (k + 1) + binom (n + 1) (k + 2)) * (k + 2) := by
              rw [hL]
        _ = binom (n + 1) (k + 1) * (k + 2) +
              binom (n + 1) (k + 2) * (k + 2) := Nat.add_mul _ _ _
        _ = (binom (n + 1) (k + 1) * (k + 1) + binom (n + 1) (k + 1)) +
              binom (n + 1) (k + 2) * (k + 2) := by
              rw [Nat.mul_succ]
        _ = ((n + 1) * binom n k + binom (n + 1) (k + 1)) +
              (n + 1) * binom n (k + 1) := by
              rw [ih_lo, ih_hi]
        _ = ((n + 1) * binom n k + (binom n k + binom n (k + 1))) +
              (n + 1) * binom n (k + 1) := by
              rw [hP]
        _ = (n + 1) * binom n k + binom n k +
              ((n + 1) * binom n (k + 1) + binom n (k + 1)) := by
              omega
        _ = (n + 2) * binom n k + (n + 2) * binom n (k + 1) := by
              rw [← Nat.succ_mul, ← Nat.succ_mul]
        _ = (n + 2) * (binom n k + binom n (k + 1)) := by
              rw [Nat.mul_add]
        _ = (n + 2) * binom (n + 1) (k + 1) := by
              rw [hP]

/-! ## Masks, family predicates (same carrier as CompressionGeneral) -/

def Disj (a b : Nat) : Prop := a &&& b = 0

def Sub (a b : Nat) : Prop := a &&& b = a

def No5 (F : List Nat) : Prop :=
  ∀ a b c d e, a ∈ F → b ∈ F → c ∈ F → d ∈ F → e ∈ F →
    Disj a b → Disj a c → Disj a d → Disj a e →
    Disj b c → Disj b d → Disj b e →
    Disj c d → Disj c e →
    Disj d e →
    a ≠ b → a ≠ c → a ≠ d → a ≠ e →
    b ≠ c → b ≠ d → b ≠ e →
    c ≠ d → c ≠ e →
    d ≠ e → False

def Shifted (n : Nat) (F : List Nat) : Prop :=
  ∀ m, m ∈ F → ∀ i j, i < j → j < n →
    Nat.testBit m j = true → Nat.testBit m i = false →
    (m ^^^ (2 ^ i ^^^ 2 ^ j)) ∈ F

def Upset (n : Nat) (F : List Nat) : Prop :=
  ∀ m, m ∈ F → ∀ m', m' < 2 ^ n → Sub m m' → m' ∈ F

def miss (F : List Nat) (x : Nat) : Nat :=
  if x ∈ F then 0 else 1

theorem miss_le_one (F : List Nat) (x : Nat) : miss F x ≤ 1 := by
  unfold miss
  split <;> omega

theorem miss_eq_zero_iff (F : List Nat) (x : Nat) : miss F x = 0 ↔ x ∈ F := by
  unfold miss
  split <;> simp_all

theorem miss_eq_one_iff (F : List Nat) (x : Nat) : miss F x = 1 ↔ x ∉ F := by
  unfold miss
  split <;> simp_all

theorem eq_zero_of_disj_self {a : Nat} (h : Disj a a) : a = 0 := by
  unfold Disj at h
  rwa [Nat.and_self] at h

theorem disj_of_not_both {a b : Nat}
    (h : ∀ k, ¬ (Nat.testBit a k = true ∧ Nat.testBit b k = true)) :
    Disj a b := by
  unfold Disj
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, Nat.zero_testBit]
  cases ha : Nat.testBit a k <;> cases hb : Nat.testBit b k
  · rfl
  · rfl
  · rfl
  · exact absurd ⟨ha, hb⟩ (h k)

theorem not_both_of_disj {a b : Nat} (h : Disj a b) (k : Nat) :
    ¬ (Nat.testBit a k = true ∧ Nat.testBit b k = true) := by
  intro hab
  have h1 : Nat.testBit (a &&& b) k = true := by
    simp [Nat.testBit_and, hab.1, hab.2]
  rw [h] at h1
  simp at h1

theorem ne_of_disj_of_ne_zero {a b : Nat} (hd : Disj a b) (ha : a ≠ 0) :
    a ≠ b := by
  intro heq
  apply ha
  apply eq_zero_of_disj_self
  rw [← heq] at hd
  exact hd

/-! ## Bit lists and full masks -/

def fullMask (n : Nat) : Nat := 2 ^ n - 1

theorem one_le_two_pow (n : Nat) : 1 ≤ 2 ^ n :=
  Nat.pow_le_pow_right (by decide) (Nat.zero_le n)

theorem two_pow_succ (n : Nat) : 2 ^ (n + 1) = 2 * 2 ^ n := by
  rw [Nat.pow_succ, Nat.mul_comm]

theorem fullMask_div_two (n : Nat) : (2 ^ (n + 1) - 1) / 2 = 2 ^ n - 1 := by
  have hpow := two_pow_succ n
  have h1 := one_le_two_pow n
  omega

theorem testBit_fullMask : ∀ n i, i < n → Nat.testBit (fullMask n) i = true
  | 0, _i, h => by omega
  | n + 1, 0, _h => by
      unfold fullMask
      rw [Nat.testBit_zero]
      have hpow := two_pow_succ n
      have h1 := one_le_two_pow n
      have : (2 ^ (n + 1) - 1) % 2 = 1 := by omega
      simp [this]
  | n + 1, i + 1, h => by
      unfold fullMask
      rw [Nat.testBit_succ, fullMask_div_two]
      exact testBit_fullMask n i (by omega)

theorem testBit_fullMask_ge {n i : Nat} (h : n ≤ i) :
    Nat.testBit (fullMask n) i = false := by
  have hlt : fullMask n < 2 ^ n := by
    unfold fullMask
    have := one_le_two_pow n
    omega
  have hle : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) h
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt hle)

def bitsBelow (n univ : Nat) : List Nat :=
  (List.range n).filter (fun i => Nat.testBit univ i)

theorem mem_bitsBelow {n univ i : Nat} :
    i ∈ bitsBelow n univ ↔ i < n ∧ Nat.testBit univ i = true := by
  simp [bitsBelow, List.mem_filter, List.mem_range]

theorem bitsBelow_full (n : Nat) : bitsBelow n (fullMask n) = List.range n := by
  apply List.filter_eq_self.mpr
  intro i hi
  have : i < n := List.mem_range.mp hi
  simp [testBit_fullMask n i this]

theorem bitsBelow_full_length (n : Nat) :
    (bitsBelow n (fullMask n)).length = n := by
  rw [bitsBelow_full, List.length_range]

theorem nodup_filter_of_nodup {α : Type} {l : List α} {p : α → Bool}
    (h : l.Nodup) : (l.filter p).Nodup :=
  List.Sublist.nodup List.filter_sublist h

theorem nodup_bitsBelow (n univ : Nat) : (bitsBelow n univ).Nodup :=
  nodup_filter_of_nodup List.nodup_range

def maskOf : List Nat → Nat
  | [] => 0
  | i :: is => maskOf is ||| (2 ^ i)

theorem testBit_maskOf (bits : List Nat) (k : Nat) :
    Nat.testBit (maskOf bits) k = true ↔ k ∈ bits := by
  induction bits with
  | nil =>
      simp [maskOf]
  | cons i is ih =>
      simp only [maskOf, Nat.testBit_or, Bool.or_eq_true, List.mem_cons]
      constructor
      · intro h
        cases h with
        | inl hmask => exact Or.inr (ih.mp hmask)
        | inr hpow =>
            have : i = k := of_decide_eq_true (by
              rwa [Nat.testBit_two_pow] at hpow)
            exact Or.inl this.symm
      · intro h
        cases h with
        | inl hik =>
            subst hik
            exact Or.inr (by simp)
        | inr hmem => exact Or.inl (ih.mpr hmem)

theorem maskOf_full (n : Nat) : maskOf (List.range n) = fullMask n := by
  apply Nat.eq_of_testBit_eq
  intro k
  cases hk : Nat.testBit (maskOf (List.range n)) k
  · -- false: k not in range n, so k ≥ n, fullMask bit false
    have hnot : k ∉ List.range n := by
      intro hmem
      have := (testBit_maskOf (List.range n) k).mpr hmem
      simp [hk] at this
    have : n ≤ k := by
      have := mt List.mem_range.mpr hnot
      omega
    simp [testBit_fullMask_ge this]
  · have hmem : k ∈ List.range n := (testBit_maskOf (List.range n) k).mp hk
    have : k < n := List.mem_range.mp hmem
    simp [testBit_fullMask n k this]

/-! ## Combination generator -/

def submasksBits : List Nat → Nat → List Nat
  | _, 0 => [0]
  | [], _ + 1 => []
  | b :: bs, k + 1 =>
      (submasksBits bs k).map (fun m => m ||| (2 ^ b)) ++ submasksBits bs (k + 1)

theorem submasksBits_length (bits : List Nat) (k : Nat) :
    (submasksBits bits k).length = binom bits.length k := by
  induction bits generalizing k with
  | nil =>
      cases k with
      | zero => rfl
      | succ _k => rfl
  | cons _b bs ih =>
      cases k with
      | zero => rfl
      | succ k =>
          simp only [submasksBits, List.length_append, List.length_map, ih,
            List.length_cons, binom]

def sumSubmasks (f : Nat → Nat) : List Nat → Nat → Nat
  | _, 0 => f 0
  | [], _ + 1 => 0
  | b :: bs, k + 1 =>
      sumSubmasks (fun m => f (m ||| (2 ^ b))) bs k + sumSubmasks f bs (k + 1)

theorem sumSubmasks_eq_map_sum (f : Nat → Nat) (bits : List Nat) (k : Nat) :
    sumSubmasks f bits k = ((submasksBits bits k).map f).sum := by
  induction bits generalizing f k with
  | nil =>
      cases k with
      | zero => simp [sumSubmasks, submasksBits]
      | succ _k => simp [sumSubmasks, submasksBits]
  | cons b bs ih =>
      cases k with
      | zero => simp [sumSubmasks, submasksBits]
      | succ k =>
          simp only [sumSubmasks, submasksBits, List.map_append, List.sum_append,
            List.map_map]
          rw [ih, ih]
          rfl

theorem sum_map_const {α : Type} (c : Nat) (l : List α) :
    (l.map (fun _ => c)).sum = c * l.length := by
  induction l with
  | nil => simp
  | cons _x xs ih =>
      simp [List.map_cons, List.sum_cons, ih, Nat.mul_succ, Nat.add_comm]

theorem sumSubmasks_const (c : Nat) (bits : List Nat) (k : Nat) :
    sumSubmasks (fun _ => c) bits k = c * binom bits.length k := by
  rw [sumSubmasks_eq_map_sum, sum_map_const, submasksBits_length]

theorem sumSubmasks_add (f g : Nat → Nat) (bits : List Nat) (k : Nat) :
    sumSubmasks (fun x => f x + g x) bits k =
      sumSubmasks f bits k + sumSubmasks g bits k := by
  induction bits generalizing f g k with
  | nil =>
      cases k with
      | zero => simp [sumSubmasks]
      | succ _k => simp [sumSubmasks]
  | cons b bs ih =>
      cases k with
      | zero => simp [sumSubmasks]
      | succ k =>
          simp only [sumSubmasks]
          rw [ih, ih]
          omega

theorem sumSubmasks_le {f g : Nat → Nat} (bits : List Nat) (k : Nat)
    (h : ∀ x, f x ≤ g x) :
    sumSubmasks f bits k ≤ sumSubmasks g bits k := by
  induction bits generalizing f g k with
  | nil =>
      cases k with
      | zero => exact h 0
      | succ _k => simp [sumSubmasks]
  | cons b bs ih =>
      cases k with
      | zero => exact h 0
      | succ k =>
          simp only [sumSubmasks]
          exact Nat.add_le_add
            (ih (f := fun m => f (m ||| 2 ^ b)) (g := fun m => g (m ||| 2 ^ b))
              k (fun _ => h _))
            (ih (f := f) (g := g) (k + 1) h)

/-! ## Remaining bits after a generated submask -/

def remainingBits (bits : List Nat) (B : Nat) : List Nat :=
  bits.filter (fun i => !(Nat.testBit B i))

theorem mem_remainingBits {bits : List Nat} {B i : Nat} :
    i ∈ remainingBits bits B ↔ i ∈ bits ∧ Nat.testBit B i = false := by
  simp [remainingBits, List.mem_filter]

theorem remainingBits_length_cons_skip {b : Nat} {bs : List Nat} {B : Nat}
    (hb : Nat.testBit B b = false) :
    remainingBits (b :: bs) B = b :: remainingBits bs B := by
  simp [remainingBits, hb]

theorem remainingBits_length_cons_take {b : Nat} {bs : List Nat} {B : Nat}
    (hb : Nat.testBit B b = true) :
    remainingBits (b :: bs) B = remainingBits bs B := by
  simp [remainingBits, hb]

/-- A mask generated from `bits` uses only those bit positions. -/
theorem submasksBits_uses_only :
    ∀ (bits : List Nat) (k mask : Nat),
      mask ∈ submasksBits bits k →
        ∀ i, Nat.testBit mask i = true → i ∈ bits
  | _, 0, mask, hmask, i, hi => by
      simp [submasksBits] at hmask
      subst hmask
      simp at hi
  | [], _k + 1, mask, hmask, _, _ => by
      simp [submasksBits] at hmask
  | b :: bs, k + 1, mask, hmask, i, hi => by
      simp only [submasksBits, List.mem_append, List.mem_map] at hmask
      cases hmask with
      | inl htake =>
          obtain ⟨m, hm, rfl⟩ := htake
          simp only [Nat.testBit_or, Bool.or_eq_true] at hi
          cases hi with
          | inl hmbit =>
              exact List.mem_cons_of_mem b
                (submasksBits_uses_only bs k m hm i hmbit)
          | inr hpow =>
              have : b = i := of_decide_eq_true (by
                rwa [Nat.testBit_two_pow] at hpow)
              exact this ▸ List.mem_cons_self
      | inr hskip =>
          exact List.mem_cons_of_mem b
            (submasksBits_uses_only bs (k + 1) mask hskip i hi)

theorem testBit_or_two_pow_self {m b : Nat} :
    Nat.testBit (m ||| (2 ^ b)) b = true := by
  simp [Nat.testBit_or]

theorem testBit_or_two_pow_of_ne {m b i : Nat} (h : i ≠ b) :
    Nat.testBit (m ||| (2 ^ b)) i = Nat.testBit m i := by
  simp [Nat.testBit_or, Ne.symm h]

/-- Generated `k`-submasks set exactly `k` bits of a nodup bit list. -/
theorem submasksBits_card :
    ∀ (bits : List Nat) (k mask : Nat),
      bits.Nodup → mask ∈ submasksBits bits k →
        (bits.filter (fun i => Nat.testBit mask i)).length = k
  | _, 0, mask, _hnd, hmask => by
      simp [submasksBits] at hmask
      subst hmask
      simp
  | [], k + 1, _mask, _hnd, hmask => by
      simp [submasksBits] at hmask
  | b :: bs, k + 1, mask, hnd, hmask => by
      have hnd' : bs.Nodup := (List.nodup_cons.mp hnd).2
      have hb : b ∉ bs := (List.nodup_cons.mp hnd).1
      simp only [submasksBits, List.mem_append, List.mem_map] at hmask
      cases hmask with
      | inl htake =>
          obtain ⟨m, hm, rfl⟩ := htake
          have hbm : Nat.testBit m b = false := by
            cases hbit : Nat.testBit m b
            · rfl
            · have : b ∈ bs := submasksBits_uses_only bs k m hm b hbit
              exact absurd this hb
          have htail :
              bs.filter (fun i => Nat.testBit (m ||| 2 ^ b) i) =
                bs.filter (fun i => Nat.testBit m i) := by
            apply List.filter_congr
            intro i hi
            have : i ≠ b := fun heq => hb (heq ▸ hi)
            simp [testBit_or_two_pow_of_ne this]
          have hfilter :
              (b :: bs).filter (fun i => Nat.testBit (m ||| 2 ^ b) i) =
                b :: bs.filter (fun i => Nat.testBit m i) := by
            rw [List.filter_cons, testBit_or_two_pow_self, htail]
            simp
          rw [hfilter, List.length_cons, submasksBits_card bs k m hnd' hm]
      | inr hskip =>
          have hbmask : Nat.testBit mask b = false := by
            cases hbit : Nat.testBit mask b
            · rfl
            · have : b ∈ bs :=
                submasksBits_uses_only bs (k + 1) mask hskip b hbit
              exact absurd this hb
          simp only [List.filter_cons, hbmask]
          exact submasksBits_card bs (k + 1) mask hnd' hskip

theorem filter_bit_partition (bits : List Nat) (B : Nat) :
    (bits.filter (fun i => Nat.testBit B i)).length +
      (bits.filter (fun i => !(Nat.testBit B i))).length = bits.length := by
  induction bits with
  | nil => simp
  | cons a as ih =>
      cases hBbit : Nat.testBit B a
      · simp [hBbit]
        omega
      · simp [hBbit]
        omega

theorem remainingBits_length_of_submask {bits : List Nat} {k B : Nat}
    (hnd : bits.Nodup) (hB : B ∈ submasksBits bits k) :
    (remainingBits bits B).length = bits.length - k := by
  have hcard := submasksBits_card bits k B hnd hB
  have hpart := filter_bit_partition bits B
  unfold remainingBits at hpart ⊢
  omega

theorem nodup_map_on {α β : Type} {l : List α} {f : α → β}
    (hnd : l.Nodup)
    (hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons]
    constructor
    · intro hmem
      rw [List.mem_map] at hmem
      obtain ⟨b, hb, hfb⟩ := hmem
      have : a = b := hinj a (List.mem_cons_self) b
        (List.mem_cons_of_mem a hb) hfb.symm
      exact hnd.1 (this ▸ hb)
    · exact ih hnd.2 (fun x hx y hy hxy =>
        hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy)

theorem nodup_submasksBits :
    ∀ (bits : List Nat) (k : Nat), bits.Nodup → (submasksBits bits k).Nodup
  | _, 0, _ => by simp [submasksBits]
  | [], _k + 1, _ => by simp [submasksBits]
  | b :: bs, k + 1, hnd => by
      have hb : b ∉ bs := (List.nodup_cons.mp hnd).1
      have hnd' : bs.Nodup := (List.nodup_cons.mp hnd).2
      have htake : ((submasksBits bs k).map (fun m => m ||| 2 ^ b)).Nodup := by
        refine nodup_map_on (nodup_submasksBits bs k hnd') ?_
        intro a ha c hc heq
        have hab : Nat.testBit a b = false := by
          cases hbit : Nat.testBit a b
          · rfl
          · exact absurd (submasksBits_uses_only bs k a ha b hbit) hb
        have hcb : Nat.testBit c b = false := by
          cases hbit : Nat.testBit c b
          · rfl
          · exact absurd (submasksBits_uses_only bs k c hc b hbit) hb
        apply Nat.eq_of_testBit_eq
        intro i
        by_cases hib : i = b
        · subst hib; simp [hab, hcb]
        · have := congrArg (fun x => Nat.testBit x i) heq
          simpa [testBit_or_two_pow_of_ne hib] using this
      have hskip : (submasksBits bs (k + 1)).Nodup :=
        nodup_submasksBits bs (k + 1) hnd'
      refine List.nodup_append.mpr ⟨htake, hskip, ?_⟩
      intro x hx y hy hxy
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx
      have hxbit : Nat.testBit (m ||| 2 ^ b) b = true := testBit_or_two_pow_self
      have hybit : Nat.testBit y b = false := by
        cases hbit : Nat.testBit y b
        · rfl
        · exact absurd (submasksBits_uses_only bs (k + 1) y hy b hbit) hb
      subst hxy
      exact Bool.noConfusion (hxbit.symm.trans hybit)

theorem zero_not_mem_submasks_succ :
    ∀ (bits : List Nat) (k : Nat), (0 : Nat) ∉ submasksBits bits (k + 1)
  | [], _k => by simp [submasksBits]
  | b :: bs, k => by
      intro h
      simp only [submasksBits, List.mem_append, List.mem_map] at h
      cases h with
      | inl htake =>
          obtain ⟨m, _, hm⟩ := htake
          have hbit : Nat.testBit (m ||| 2 ^ b) b = true :=
            testBit_or_two_pow_self
          rw [hm] at hbit
          simp at hbit
      | inr hskip => exact zero_not_mem_submasks_succ bs k hskip

theorem mask_ne_zero_of_mem_submasks {bits : List Nat} {k mask : Nat}
    (hk : 1 ≤ k) (hmask : mask ∈ submasksBits bits k) : mask ≠ 0 := by
  intro h0
  subst h0
  cases k with
  | zero => omega
  | succ k => exact zero_not_mem_submasks_succ bits k hmask

theorem disj_mask_remaining {bits : List Nat} {B : Nat} :
    Disj B (maskOf (remainingBits bits B)) := by
  apply disj_of_not_both
  intro k hk
  have hrem : k ∈ remainingBits bits B :=
    (testBit_maskOf (remainingBits bits B) k).mp hk.2
  have : Nat.testBit B k = false := (mem_remainingBits.mp hrem).2
  simp [this] at hk

theorem remainingBits_nodup {bits : List Nat} {B : Nat} (hnd : bits.Nodup) :
    (remainingBits bits B).Nodup :=
  nodup_filter_of_nodup hnd

/-! ## Ordered partitions of a bit list into `r` blocks of size `m` -/

def partCount (m : Nat) : List Nat → Nat → Nat
  | _, 0 => 1
  | bits, r + 1 =>
      sumSubmasks (fun B => partCount m (remainingBits bits B) r) bits m

def partMiss (F : List Nat) (m : Nat) : List Nat → Nat → Nat
  | _, 0 => 0
  | bits, r + 1 =>
      sumSubmasks
        (fun B =>
          miss F B * partCount m (remainingBits bits B) r +
            partMiss F m (remainingBits bits B) r)
        bits m

def prodBinom (m : Nat) : Nat → Nat
  | 0 => 1
  | r + 1 => binom ((r + 1) * m) m * prodBinom m r

theorem partCount_eq (m : Nat) :
    ∀ (r : Nat) (bits : List Nat),
      bits.Nodup → bits.length = r * m →
        partCount m bits r = prodBinom m r
  | 0, bits, _hnd, hlen => by
      simp [partCount, prodBinom]
  | r + 1, bits, hnd, hlen => by
      simp only [partCount, prodBinom]
      have hconst :
          ∀ B ∈ submasksBits bits m,
            partCount m (remainingBits bits B) r = prodBinom m r := by
        intro B hB
        have hlen' : (remainingBits bits B).length = r * m := by
          have := remainingBits_length_of_submask hnd hB
          rw [this, hlen]
          have : (r + 1) * m = r * m + m := Nat.succ_mul r m
          omega
        exact partCount_eq m r (remainingBits bits B)
          (remainingBits_nodup hnd) hlen'
      -- sum of a constant
      have hsum :
          sumSubmasks (fun B => partCount m (remainingBits bits B) r) bits m =
            sumSubmasks (fun _ => prodBinom m r) bits m := by
        -- both sides expand equally by induction on bits, using hconst on generated masks
        -- Use list form
        rw [sumSubmasks_eq_map_sum, sumSubmasks_eq_map_sum]
        congr 1
        apply List.map_congr_left
        intro B hB
        exact hconst B hB
      rw [hsum, sumSubmasks_const, hlen, Nat.mul_comm]

theorem partCount_pos (m r : Nat) : 0 < prodBinom m r := by
  induction r with
  | zero => simp [prodBinom]
  | succ r ih =>
      simp only [prodBinom]
      have hle : m ≤ (r + 1) * m := Nat.le_mul_of_pos_left m (by omega)
      exact Nat.mul_pos (binom_pos _ _ hle) ih

/-! ## Packet sums on the `(5m+1)`-set -/

def ground (m : Nat) : List Nat := List.range (5 * m + 1)

theorem ground_nodup (m : Nat) : (ground m).Nodup := List.nodup_range

theorem ground_length (m : Nat) : (ground m).length = 5 * m + 1 :=
  List.length_range

def omittedM (F : List Nat) (m : Nat) : Nat :=
  sumSubmasks (miss F) (ground m) m

def omittedM1 (F : List Nat) (m : Nat) : Nat :=
  sumSubmasks (miss F) (ground m) (m + 1)

def packetCount (m : Nat) : Nat :=
  sumSubmasks
    (fun A => partCount m (remainingBits (ground m) A) 4)
    (ground m) (m + 1)

def packetMissSum (F : List Nat) (m : Nat) : Nat :=
  sumSubmasks
    (fun A =>
      miss F A * partCount m (remainingBits (ground m) A) 4 +
        partMiss F m (remainingBits (ground m) A) 4)
    (ground m) (m + 1)

theorem remainingBits_subset {bits : List Nat} {B i : Nat}
    (h : i ∈ remainingBits bits B) : i ∈ bits :=
  (mem_remainingBits.mp h).1

theorem remainingBits_trans {bits : List Nat} {A B i : Nat}
    (h : i ∈ remainingBits (remainingBits bits A) B) :
    i ∈ remainingBits bits A :=
  remainingBits_subset h

theorem disj_of_uses_remaining {bits : List Nat} {A B : Nat}
    (hB : ∀ i, Nat.testBit B i = true → i ∈ remainingBits bits A) :
    Disj A B := by
  apply disj_of_not_both
  intro k hk
  have : k ∈ remainingBits bits A := hB k hk.2
  have : Nat.testBit A k = false := (mem_remainingBits.mp this).2
  simp [this] at hk

theorem maskOf_testBit_remaining {bits : List Nat} {B i : Nat}
    (h : Nat.testBit (maskOf (remainingBits bits B)) i = true) :
    i ∈ remainingBits bits B :=
  (testBit_maskOf _ i).mp h

theorem submasks_length_eq_self {bits : List Nat} {m mask : Nat}
    (hnd : bits.Nodup) (hlen : bits.length = m)
    (hmask : mask ∈ submasksBits bits m) :
    mask = maskOf bits := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases hm : Nat.testBit mask i
  · cases hb : Nat.testBit (maskOf bits) i
    · rfl
    · have hi : i ∈ bits := (testBit_maskOf bits i).mp hb
      have hcard := submasksBits_card bits m mask hnd hmask
      -- every bit of bits is set in mask, else card < length = m
      have hall : ∀ j ∈ bits, Nat.testBit mask j = true := by
        intro j hj
        cases hbit : Nat.testBit mask j
        · -- card ≤ length-1
          have hle : (bits.filter (fun t => Nat.testBit mask t)).length ≤
              bits.length - 1 := by
            have hpart := filter_bit_partition bits mask
            have hpos : 1 ≤ (bits.filter (fun t => !(Nat.testBit mask t))).length := by
              have : j ∈ bits.filter (fun t => !(Nat.testBit mask t)) := by
                simp [List.mem_filter, hj, hbit]
              exact List.length_pos_of_mem this
            have hlenpos : 1 ≤ bits.length := List.length_pos_of_mem hj
            omega
          have hlenpos : 1 ≤ bits.length := List.length_pos_of_mem hj
          omega
        · rfl
      have : Nat.testBit mask i = true := hall i hi
      simp [hm] at this
  · have hi : i ∈ bits :=
      submasksBits_uses_only bits m mask hmask i hm
    have : Nat.testBit (maskOf bits) i = true := (testBit_maskOf bits i).mpr hi
    simp [this]

/-- Every ordered packet omits at least one block under `No5`. -/
theorem nested_packet_misses {F : List Nat} {m : Nat} (hm : 1 ≤ m)
    (hno5 : No5 F)
    {A B1 B2 B3 : Nat}
    (hA : A ∈ submasksBits (ground m) (m + 1))
    (hB1 : B1 ∈ submasksBits (remainingBits (ground m) A) m)
    (hB2 : B2 ∈ submasksBits
      (remainingBits (remainingBits (ground m) A) B1) m)
    (hB3 : B3 ∈ submasksBits
      (remainingBits (remainingBits (remainingBits (ground m) A) B1) B2) m) :
    let R3 := remainingBits
      (remainingBits (remainingBits (ground m) A) B1) B2
    let B4 := maskOf (remainingBits R3 B3)
    1 ≤ miss F A + miss F B1 + miss F B2 + miss F B3 + miss F B4 := by
  intro R3 B4
  by_cases hmiss : miss F A + miss F B1 + miss F B2 + miss F B3 + miss F B4 = 0
  · have hAin : A ∈ F := (miss_eq_zero_iff F A).mp (by omega)
    have hB1in : B1 ∈ F := (miss_eq_zero_iff F B1).mp (by omega)
    have hB2in : B2 ∈ F := (miss_eq_zero_iff F B2).mp (by omega)
    have hB3in : B3 ∈ F := (miss_eq_zero_iff F B3).mp (by omega)
    have hB4in : B4 ∈ F := (miss_eq_zero_iff F B4).mp (by omega)
    have hndG := ground_nodup m
    have hndA := remainingBits_nodup (B := A) hndG
    have hnd1 := remainingBits_nodup (B := B1) hndA
    have hnd2 := remainingBits_nodup (B := B2) hnd1
    have hnd3 := remainingBits_nodup (B := B3) hnd2
    have hA0 : A ≠ 0 := mask_ne_zero_of_mem_submasks (by omega) hA
    have hB10 : B1 ≠ 0 := mask_ne_zero_of_mem_submasks hm hB1
    have hB20 : B2 ≠ 0 := mask_ne_zero_of_mem_submasks hm hB2
    have hB30 : B3 ≠ 0 := mask_ne_zero_of_mem_submasks hm hB3
    have hlenA : (remainingBits (ground m) A).length = 4 * m := by
      have := remainingBits_length_of_submask hndG hA
      rw [this, ground_length]; omega
    have hlen1 : (remainingBits (remainingBits (ground m) A) B1).length = 3 * m := by
      have := remainingBits_length_of_submask hndA hB1
      rw [this, hlenA]; omega
    have hlen2 : R3.length = 2 * m := by
      have := remainingBits_length_of_submask hnd1 hB2
      rw [this, hlen1]; omega
    have hlen3 : (remainingBits R3 B3).length = m := by
      have := remainingBits_length_of_submask hnd2 hB3
      rw [this, hlen2]; omega
    have hB4mem : B4 ∈ submasksBits (remainingBits R3 B3) m := by
      -- remaining length m, unique m-submask is the full remaining mask
      have hself : maskOf (remainingBits R3 B3) ∈
          submasksBits (remainingBits R3 B3) m := by
        -- length m ⇒ C(m,m)=1 and the generator produces the full mask
        have hlen := hlen3
        have hposlen : 0 < (submasksBits (remainingBits R3 B3) m).length := by
          rw [submasksBits_length, hlen, binom_self]
          decide
        obtain ⟨w, hw⟩ := List.exists_mem_of_length_pos hposlen
        have : w = maskOf (remainingBits R3 B3) :=
          submasks_length_eq_self hnd3 hlen hw
        exact this ▸ hw
      exact hself
    have hB40 : B4 ≠ 0 := mask_ne_zero_of_mem_submasks hm hB4mem
    have dA1' : Disj A B1 :=
      disj_of_uses_remaining (bits := ground m) (A := A) (B := B1)
        (fun i hi => submasksBits_uses_only _ _ _ hB1 i hi)
    have dA2 : Disj A B2 :=
      disj_of_uses_remaining (bits := ground m) (A := A) (B := B2)
        (fun i hi => remainingBits_subset
          (submasksBits_uses_only _ _ _ hB2 i hi))
    have dA3 : Disj A B3 :=
      disj_of_uses_remaining (bits := ground m) (A := A) (B := B3)
        (fun i hi => remainingBits_subset (remainingBits_subset
          (submasksBits_uses_only _ _ _ hB3 i hi)))
    have dA4 : Disj A B4 :=
      disj_of_uses_remaining (bits := ground m) (A := A) (B := B4)
        (fun i hi => remainingBits_subset (remainingBits_subset
          (remainingBits_subset (maskOf_testBit_remaining hi))))
    have d12 : Disj B1 B2 :=
      disj_of_uses_remaining
        (bits := remainingBits (ground m) A) (A := B1) (B := B2)
        (fun i hi => submasksBits_uses_only _ _ _ hB2 i hi)
    have d13 : Disj B1 B3 :=
      disj_of_uses_remaining
        (bits := remainingBits (ground m) A) (A := B1) (B := B3)
        (fun i hi => remainingBits_subset
          (submasksBits_uses_only _ _ _ hB3 i hi))
    have d14 : Disj B1 B4 :=
      disj_of_uses_remaining
        (bits := remainingBits (ground m) A) (A := B1) (B := B4)
        (fun i hi => remainingBits_subset (remainingBits_subset
          (maskOf_testBit_remaining hi)))
    have d23 : Disj B2 B3 :=
      disj_of_uses_remaining (bits := remainingBits
        (remainingBits (ground m) A) B1) (A := B2) (B := B3)
        (fun i hi => submasksBits_uses_only _ _ _ hB3 i hi)
    have d24 : Disj B2 B4 :=
      disj_of_uses_remaining (bits := remainingBits
        (remainingBits (ground m) A) B1) (A := B2) (B := B4)
        (fun i hi => remainingBits_subset (maskOf_testBit_remaining hi))
    have d34 : Disj B3 B4 := disj_mask_remaining
    have nA1 := ne_of_disj_of_ne_zero dA1' hA0
    have nA2 := ne_of_disj_of_ne_zero dA2 hA0
    have nA3 := ne_of_disj_of_ne_zero dA3 hA0
    have nA4 := ne_of_disj_of_ne_zero dA4 hA0
    have n12 := ne_of_disj_of_ne_zero d12 hB10
    have n13 := ne_of_disj_of_ne_zero d13 hB10
    have n14 := ne_of_disj_of_ne_zero d14 hB10
    have n23 := ne_of_disj_of_ne_zero d23 hB20
    have n24 := ne_of_disj_of_ne_zero d24 hB20
    have n34 := ne_of_disj_of_ne_zero d34 hB30
    exact (hno5 A B1 B2 B3 B4 hAin hB1in hB2in hB3in hB4in
      dA1' dA2 dA3 dA4 d12 d13 d14 d23 d24 d34
      nA1 nA2 nA3 nA4 n12 n13 n14 n23 n24 n34).elim
  · have : 0 ≤ miss F A + miss F B1 + miss F B2 + miss F B3 + miss F B4 :=
      Nat.zero_le _
    omega

def PairwiseDisj : List Nat → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, Disj x y) ∧ PairwiseDisj xs

theorem pairwiseDisj_cons {x : Nat} {xs : List Nat}
    (h : PairwiseDisj (x :: xs)) :
    (∀ y ∈ xs, Disj x y) ∧ PairwiseDisj xs := h

/-- Five pairwise disjoint nonzero members of a `No5` family are impossible. -/
theorem no5_of_five {F : List Nat} (hno5 : No5 F)
    {a b c d e : Nat}
    (ha : a ∈ F) (hb : b ∈ F) (hc : c ∈ F) (hd : d ∈ F) (he : e ∈ F)
    (hab : Disj a b) (hac : Disj a c) (had : Disj a d) (hae : Disj a e)
    (hbc : Disj b c) (hbd : Disj b d) (hbe : Disj b e)
    (hcd : Disj c d) (hce : Disj c e) (hde : Disj d e)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0) (hd0 : d ≠ 0) :
    False :=
  hno5 a b c d e ha hb hc hd he hab hac had hae hbc hbd hbe hcd hce hde
    (ne_of_disj_of_ne_zero hab ha0) (ne_of_disj_of_ne_zero hac ha0)
    (ne_of_disj_of_ne_zero had ha0) (ne_of_disj_of_ne_zero hae ha0)
    (ne_of_disj_of_ne_zero hbc hb0) (ne_of_disj_of_ne_zero hbd hb0)
    (ne_of_disj_of_ne_zero hbe hb0) (ne_of_disj_of_ne_zero hcd hc0)
    (ne_of_disj_of_ne_zero hce hc0) (ne_of_disj_of_ne_zero hde hd0)

theorem partCount_one (m : Nat) (bits : List Nat) :
    partCount m bits 1 = binom bits.length m := by
  simp [partCount, partCount, sumSubmasks_const]

theorem partMiss_one (F : List Nat) (m : Nat) (bits : List Nat) :
    partMiss F m bits 1 = sumSubmasks (miss F) bits m := by
  simp [partMiss, partCount, Nat.mul_one, Nat.add_zero]

theorem five_pre_false {F : List Nat} (hno5 : No5 F) {pre : List Nat}
    (hlen : pre.length = 5)
    (hmem : ∀ x ∈ pre, x ∈ F)
    (hnz : ∀ x ∈ pre, x ≠ 0)
    (hpw : PairwiseDisj pre) : False := by
  match pre, hlen with
  | [a, b, c, d, e], _ =>
      have hp := hpw
      change (∀ y ∈ [b, c, d, e], Disj a y) ∧ PairwiseDisj [b, c, d, e] at hp
      have hab : Disj a b := hp.1 b (by simp)
      have hac : Disj a c := hp.1 c (by simp)
      have had : Disj a d := hp.1 d (by simp)
      have hae : Disj a e := hp.1 e (by simp)
      have hp2 := hp.2
      change (∀ y ∈ [c, d, e], Disj b y) ∧ PairwiseDisj [c, d, e] at hp2
      have hbc : Disj b c := hp2.1 c (by simp)
      have hbd : Disj b d := hp2.1 d (by simp)
      have hbe : Disj b e := hp2.1 e (by simp)
      have hp3 := hp2.2
      change (∀ y ∈ [d, e], Disj c y) ∧ PairwiseDisj [d, e] at hp3
      have hcd : Disj c d := hp3.1 d (by simp)
      have hce : Disj c e := hp3.1 e (by simp)
      have hp4 := hp3.2
      change (∀ y ∈ [e], Disj d y) ∧ PairwiseDisj [e] at hp4
      have hde : Disj d e := hp4.1 e (by simp)
      exact no5_of_five hno5
        (hmem a (by simp)) (hmem b (by simp)) (hmem c (by simp))
        (hmem d (by simp)) (hmem e (by simp))
        hab hac had hae hbc hbd hbe hcd hce hde
        (hnz a (by simp)) (hnz b (by simp)) (hnz c (by simp)) (hnz d (by simp))
  | [], h => cases h
  | [_], h => cases h
  | [_, _], h => cases h
  | [_, _, _], h => cases h
  | [_, _, _, _], h => cases h
  | _a :: _b :: _c :: _d :: _e :: _x :: _xs, h =>
      simp [List.length_cons] at h

theorem partMiss_ge_partCount_zero {F : List Nat} {m : Nat}
    (hno5 : No5 F) (bits : List Nat) (pre : List Nat)
    (hlenpre : pre.length + 0 = 5)
    (hmem : ∀ x ∈ pre, x ∈ F)
    (hnz : ∀ x ∈ pre, x ≠ 0)
    (hpw : PairwiseDisj pre) :
    partCount m bits 0 ≤ partMiss F m bits 0 :=
  (five_pre_false hno5 (by omega) hmem hnz hpw).elim

theorem sum_map_le {f g : Nat → Nat} :
    ∀ (l : List Nat), (∀ x ∈ l, f x ≤ g x) →
      (l.map f).sum ≤ (l.map g).sum
  | [], _ => by simp
  | x :: xs, h => by
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (h x (List.mem_cons_self))
        (sum_map_le xs (fun y hy => h y (List.mem_cons_of_mem x hy)))

theorem sumSubmasks_le_on {f g : Nat → Nat} (bits : List Nat) (k : Nat)
    (h : ∀ x ∈ submasksBits bits k, f x ≤ g x) :
    sumSubmasks f bits k ≤ sumSubmasks g bits k := by
  rw [sumSubmasks_eq_map_sum, sumSubmasks_eq_map_sum]
  exact sum_map_le _ h

theorem partMiss_ge_partCount' {F : List Nat} {m : Nat} (hm : 1 ≤ m)
    (hno5 : No5 F) :
    ∀ (r : Nat) (bits : List Nat) (pre : List Nat),
      bits.Nodup → bits.length = r * m →
      pre.length + r = 5 →
      (∀ x ∈ pre, x ∈ F) →
      (∀ x ∈ pre, x ≠ 0) →
      PairwiseDisj pre →
      (∀ x ∈ pre, ∀ i ∈ bits, Nat.testBit x i = false) →
        partCount m bits r ≤ partMiss F m bits r
  | 0, bits, pre, _hnd, _hlen, hlenpre, hmem, hnz, hpw, _hdisj =>
      partMiss_ge_partCount_zero hno5 bits pre hlenpre hmem hnz hpw
  | r + 1, bits, pre, hnd, hlen, hlenpre, hmem, hnz, hpw, hdisj => by
      simp only [partCount, partMiss]
      apply sumSubmasks_le_on
      intro B hB
      have hB0 : B ≠ 0 := mask_ne_zero_of_mem_submasks hm hB
      have hremLen : (remainingBits bits B).length = r * m := by
        have := remainingBits_length_of_submask hnd hB
        rw [this, hlen, Nat.succ_mul]
        omega
      by_cases hmiss : miss F B = 0
      · have hBin : B ∈ F := (miss_eq_zero_iff F B).mp hmiss
        have hpre' : (B :: pre).length + r = 5 := by
          simp [List.length_cons]; omega
        have hmem' : ∀ x ∈ B :: pre, x ∈ F := by
          intro x hx
          cases List.mem_cons.mp hx with
          | inl h => exact h ▸ hBin
          | inr h => exact hmem x h
        have hnz' : ∀ x ∈ B :: pre, x ≠ 0 := by
          intro x hx
          cases List.mem_cons.mp hx with
          | inl h => exact h ▸ hB0
          | inr h => exact hnz x h
        have hpw' : PairwiseDisj (B :: pre) := by
          refine ⟨?_, hpw⟩
          intro y hy
          apply disj_of_not_both
          intro k hk
          have hkB : k ∈ bits := submasksBits_uses_only bits m B hB k hk.1
          have : Nat.testBit y k = false := hdisj y hy k hkB
          simp [this] at hk
        have hdisj' :
            ∀ x ∈ B :: pre, ∀ i ∈ remainingBits bits B,
              Nat.testBit x i = false := by
          intro x hx i hi
          have hibits : i ∈ bits := remainingBits_subset hi
          cases List.mem_cons.mp hx with
          | inl h => subst h; exact (mem_remainingBits.mp hi).2
          | inr h => exact hdisj x h i hibits
        have ih := partMiss_ge_partCount' hm hno5 r (remainingBits bits B)
          (B :: pre) (remainingBits_nodup hnd) hremLen hpre' hmem' hnz' hpw'
          hdisj'
        simpa [hmiss] using ih
      · have hmiss1 : miss F B = 1 := by
          have := miss_le_one F B
          omega
        rw [hmiss1, Nat.one_mul]
        exact Nat.le_add_right _ _

theorem packetMissSum_ge {F : List Nat} {m : Nat} (hm : 1 ≤ m) (hno5 : No5 F) :
    packetCount m ≤ packetMissSum F m := by
  unfold packetCount packetMissSum
  apply sumSubmasks_le_on
  intro A hA
  have hA0 : A ≠ 0 := mask_ne_zero_of_mem_submasks (by omega) hA
  by_cases hmiss : miss F A = 0
  · have hAin : A ∈ F := (miss_eq_zero_iff F A).mp hmiss
    have hlen : (remainingBits (ground m) A).length = 4 * m := by
      have := remainingBits_length_of_submask (ground_nodup m) hA
      rw [this, ground_length]; omega
    have hdisjA : ∀ x ∈ [A], ∀ i ∈ remainingBits (ground m) A,
        Nat.testBit x i = false := by
      intro x hx i hi
      simp at hx; subst hx
      exact (mem_remainingBits.mp hi).2
    have hge := partMiss_ge_partCount' hm hno5 4
      (remainingBits (ground m) A) [A]
      (remainingBits_nodup (ground_nodup m)) hlen (by simp)
      (by intro x hx; simp at hx; exact hx ▸ hAin)
      (by intro x hx; simp at hx; exact hx ▸ hA0)
      (by simp [PairwiseDisj])
      hdisjA
    simpa [hmiss] using hge
  · have hmiss1 : miss F A = 1 := by
      have := miss_le_one F A
      omega
    rw [hmiss1, Nat.one_mul]
    exact Nat.le_add_right _ _

def omittedIn (F : List Nat) (bits : List Nat) (k : Nat) : Nat :=
  sumSubmasks (miss F) bits k

theorem mem_submasks_remaining_of_disj {bits : List Nat} {k B B' : Nat}
    (hB' : B' ∈ submasksBits bits k)
    (hdisj : Disj B B') :
    B' ∈ submasksBits (remainingBits bits B) k := by
  -- B' uses only bits of `bits` unset in B
  -- Prove by induction on the generator of B'.
  induction bits generalizing B' k with
  | nil =>
      cases k with
      | zero =>
          simp [submasksBits] at hB' ⊢
          subst hB'
          simp
      | succ _ => simp [submasksBits] at hB'
  | cons b bs ih =>
      cases k with
      | zero =>
          simp [submasksBits] at hB' ⊢
          subst hB'
          simp
      | succ k =>
          simp only [submasksBits, List.mem_append, List.mem_map] at hB'
          cases hB' with
          | inl htake =>
              obtain ⟨m0, hm0, rfl⟩ := htake
              have hbB' : Nat.testBit (m0 ||| 2 ^ b) b = true :=
                testBit_or_two_pow_self
              have hbB : Nat.testBit B b = false := by
                cases hbit : Nat.testBit B b
                · rfl
                · exact absurd ⟨hbit, hbB'⟩ (not_both_of_disj hdisj b)
              have hdisj' : Disj B m0 := by
                apply disj_of_not_both
                intro i hi
                have : i ≠ b := by
                  intro heq; subst heq
                  simp [hi.1] at hbB
                have hbit' : Nat.testBit (m0 ||| 2 ^ b) i = true := by
                  rw [testBit_or_two_pow_of_ne this]
                  exact hi.2
                exact not_both_of_disj hdisj i ⟨hi.1, hbit'⟩
              have hmem := ih hm0 hdisj'
              rw [remainingBits_length_cons_skip hbB]
              simp only [submasksBits, List.mem_append, List.mem_map]
              exact Or.inl ⟨m0, hmem, rfl⟩
          | inr hskip =>
              cases hbitB : Nat.testBit B b
              · have hdisj' : Disj B B' := hdisj
                have hmem := ih hskip hdisj'
                rw [remainingBits_length_cons_skip hbitB]
                simp only [submasksBits, List.mem_append]
                exact Or.inr hmem
              · have hmem := ih hskip hdisj
                rw [remainingBits_length_cons_take hbitB]
                exact hmem

theorem disj_comm {a b : Nat} : Disj a b ↔ Disj b a := by
  unfold Disj
  rw [Nat.and_comm]

theorem mem_submasks_of_remaining {bits : List Nat} {k B B' : Nat}
    (hB' : B' ∈ submasksBits (remainingBits bits B) k) :
    B' ∈ submasksBits bits k := by
  induction bits generalizing B' k with
  | nil =>
      simp [remainingBits] at hB'
      exact hB'
  | cons b bs ih =>
      cases hbit : Nat.testBit B b
      · rw [remainingBits_length_cons_skip hbit] at hB'
        cases k with
        | zero =>
            simp [submasksBits] at hB' ⊢
            exact hB'
        | succ k =>
            simp only [submasksBits, List.mem_append, List.mem_map] at hB' ⊢
            cases hB' with
            | inl htake =>
                obtain ⟨m0, hm0, rfl⟩ := htake
                exact Or.inl ⟨m0, ih hm0, rfl⟩
            | inr hskip =>
                exact Or.inr (ih hskip)
      · rw [remainingBits_length_cons_take hbit] at hB'
        cases k with
        | zero =>
            simp [submasksBits] at hB' ⊢
            exact hB'
        | succ k =>
            simp only [submasksBits, List.mem_append]
            exact Or.inr (ih hB')

theorem disj_of_mem_submasks_remaining {bits : List Nat} {k B B' : Nat}
    (hB' : B' ∈ submasksBits (remainingBits bits B) k) :
    Disj B B' := by
  apply disj_of_not_both
  intro i hi
  have hi' : i ∈ remainingBits bits B :=
    submasksBits_uses_only (remainingBits bits B) k B' hB' i hi.2
  have : Nat.testBit B i = false := (mem_remainingBits.mp hi').2
  simp [this] at hi

theorem mem_remaining_submasks_iff {bits : List Nat} {r B Y : Nat}
    (hY : Y ∈ submasksBits bits r) :
    Y ∈ submasksBits (remainingBits bits B) r ↔ Disj B Y := by
  constructor
  · intro h
    exact disj_of_mem_submasks_remaining h
  · intro hdisj
    exact mem_submasks_remaining_of_disj hY hdisj

theorem nodup_length_eq_of_mem_iff {l1 l2 : List Nat}
    (h1 : l1.Nodup) (h2 : l2.Nodup)
    (h : ∀ x, x ∈ l1 ↔ x ∈ l2) : l1.length = l2.length := by
  induction l1 generalizing l2 with
  | nil =>
      cases l2 with
      | nil => rfl
      | cons y ys =>
          have : y ∈ ([] : List Nat) := (h y).mpr List.mem_cons_self
          cases this
  | cons x xs ih =>
      have hx2 : x ∈ l2 := (h x).mp List.mem_cons_self
      have hndxs : xs.Nodup := (List.nodup_cons.mp h1).2
      have h2erase : (l2.erase x).Nodup := List.Nodup.erase x h2
      have hmem : ∀ z, z ∈ xs ↔ z ∈ l2.erase x := by
        intro z
        constructor
        · intro hz
          have hz2 : z ∈ l2 := (h z).mp (List.mem_cons_of_mem x hz)
          have hne : z ≠ x := by
            intro heq
            subst heq
            exact (List.nodup_cons.mp h1).1 hz
          exact (List.mem_erase_of_ne hne).mpr hz2
        · intro hz
          have hz2 : z ∈ l2 := List.mem_of_mem_erase hz
          have hzx : z ∈ x :: xs := (h z).mpr hz2
          cases List.mem_cons.mp hzx with
          | inl heq =>
              subst heq
              exact (List.Nodup.not_mem_erase h2 hz).elim
          | inr hxs => exact hxs
      have hlen := ih hndxs h2erase hmem
      have hlen2 : (l2.erase x).length + 1 = l2.length := by
        have := List.length_erase_of_mem hx2
        have : 1 ≤ l2.length := List.length_pos_of_mem hx2
        omega
      simp only [List.length_cons]
      omega

theorem partner_count {bits : List Nat} {k r Y : Nat}
    (hnd : bits.Nodup)
    (hY : Y ∈ submasksBits bits r) :
    ((submasksBits bits k).filter
        (fun X => decide (Y ∈ submasksBits (remainingBits bits X) r))).length
      = binom (bits.length - r) k := by
  have hiff :
      ∀ X, X ∈ (submasksBits bits k).filter
          (fun X => decide (Y ∈ submasksBits (remainingBits bits X) r))
        ↔ X ∈ submasksBits (remainingBits bits Y) k := by
    intro X
    constructor
    · intro hX
      have hmem := List.mem_filter.mp hX
      have hXin : X ∈ submasksBits bits k := hmem.1
      have hYrem : Y ∈ submasksBits (remainingBits bits X) r :=
        of_decide_eq_true hmem.2
      have hdisj : Disj X Y :=
        (mem_remaining_submasks_iff hY).mp hYrem
      have hdisj' : Disj Y X := (disj_comm).mp hdisj
      exact mem_submasks_remaining_of_disj hXin hdisj'
    · intro hX
      have hXin : X ∈ submasksBits bits k := mem_submasks_of_remaining hX
      have hdisjYX : Disj Y X := disj_of_mem_submasks_remaining hX
      have hdisj : Disj X Y := (disj_comm).mpr hdisjYX
      have hYrem : Y ∈ submasksBits (remainingBits bits X) r :=
        (mem_remaining_submasks_iff hY).mpr hdisj
      exact List.mem_filter.mpr ⟨hXin, decide_eq_true hYrem⟩
  have hndF :
      ((submasksBits bits k).filter
        (fun X => decide (Y ∈ submasksBits (remainingBits bits X) r))).Nodup :=
    nodup_filter_of_nodup (nodup_submasksBits bits k hnd)
  have hndR : (submasksBits (remainingBits bits Y) k).Nodup :=
    nodup_submasksBits _ _ (remainingBits_nodup hnd)
  have hlen := nodup_length_eq_of_mem_iff hndF hndR hiff
  rw [hlen, submasksBits_length, remainingBits_length_of_submask hnd hY]

theorem sum_map_add (f g : Nat → Nat) (l : List Nat) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      omega

theorem sum_map_mul_const (f : Nat → Nat) (c : Nat) (l : List Nat) :
    (l.map (fun x => f x * c)).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih, Nat.add_mul]

theorem sum_eq_single (U : List Nat) (y c : Nat)
    (hU : U.Nodup) (hy : y ∈ U) :
    (U.map (fun z => if z = y then c else 0)).sum = c := by
  induction U with
  | nil => cases hy
  | cons z zs ih =>
      have hnd : zs.Nodup := (List.nodup_cons.mp hU).2
      have hz : z ∉ zs := (List.nodup_cons.mp hU).1
      simp only [List.map_cons, List.sum_cons]
      by_cases hzy : z = y
      · subst hzy
        have hrest : (zs.map (fun w => if w = z then c else 0)).sum = 0 := by
          have : zs.map (fun w => if w = z then c else 0) = zs.map (fun _ => 0) := by
            apply List.map_congr_left
            intro w hw
            have : w ≠ z := by
              intro heq; subst heq; exact hz hw
            simp [this]
          rw [this, sum_map_const]
          simp
        simp [hrest]
      · have hy' : y ∈ zs := by
          cases List.mem_cons.mp hy with
          | inl h => exact absurd h.symm hzy
          | inr h => exact h
        simp [hzy, ih hnd hy']

theorem sum_indicator (U inner : List Nat) (f : Nat → Nat)
    (hU : U.Nodup) (hin : inner.Nodup)
    (hsub : ∀ y ∈ inner, y ∈ U) :
    (U.map (fun y => if y ∈ inner then f y else 0)).sum = (inner.map f).sum := by
  induction inner generalizing U with
  | nil =>
      have : U.map (fun y => if y ∈ ([] : List Nat) then f y else 0) =
          U.map (fun _ => 0) := by
        apply List.map_congr_left
        intro y _
        simp
      rw [this, sum_map_const]
      simp
  | cons y ys ih =>
      have hyU : y ∈ U := hsub y List.mem_cons_self
      have hys : ys.Nodup := (List.nodup_cons.mp hin).2
      have hy : y ∉ ys := (List.nodup_cons.mp hin).1
      have hsub' : ∀ z ∈ ys, z ∈ U := fun z hz =>
        hsub z (List.mem_cons_of_mem y hz)
      have hsplit :
          U.map (fun z => if z ∈ y :: ys then f z else 0) =
            U.map (fun z =>
              (if z ∈ ys then f z else 0) + (if z = y then f y else 0)) := by
        apply List.map_congr_left
        intro z _
        by_cases hzy : z = y
        · subst hzy
          simp [hy]
        · by_cases hzys : z ∈ ys
          · simp [hzy, hzys]
          · simp [hzy, hzys]
      rw [hsplit, sum_map_add, ih U hU hys hsub', sum_eq_single U y (f y) hU hyU]
      simp [List.map_cons, List.sum_cons, Nat.add_comm]

theorem length_filter_cons (p : Nat → Bool) (x : Nat) (xs : List Nat) :
    ((x :: xs).filter p).length =
      (xs.filter p).length + (if p x then 1 else 0) := by
  cases hp : p x <;> simp [List.filter, hp]

theorem sum_nested_count
    (Xs U : List Nat) (inner : Nat → List Nat) (f : Nat → Nat)
    (hU : U.Nodup)
    (hinner_nd : ∀ X ∈ Xs, (inner X).Nodup)
    (hinner_sub : ∀ X ∈ Xs, ∀ y ∈ inner X, y ∈ U) :
    (Xs.map (fun X => ((inner X).map f).sum)).sum
      = (U.map (fun y =>
          f y * (Xs.filter (fun X => decide (y ∈ inner X))).length)).sum := by
  induction Xs with
  | nil =>
      have : U.map (fun y =>
          f y * (([] : List Nat).filter (fun X => decide (y ∈ inner X))).length) =
          U.map (fun _ => 0) := by
        apply List.map_congr_left
        intro y _
        simp
      rw [this, sum_map_const]
      simp
  | cons X Xs ih =>
      have hndX : (inner X).Nodup := hinner_nd X List.mem_cons_self
      have hsubX : ∀ y ∈ inner X, y ∈ U :=
        hinner_sub X List.mem_cons_self
      have hinner_nd' : ∀ Z ∈ Xs, (inner Z).Nodup := fun Z hZ =>
        hinner_nd Z (List.mem_cons_of_mem X hZ)
      have hinner_sub' : ∀ Z ∈ Xs, ∀ y ∈ inner Z, y ∈ U := fun Z hZ =>
        hinner_sub Z (List.mem_cons_of_mem X hZ)
      have ih' := ih hinner_nd' hinner_sub'
      simp only [List.map_cons, List.sum_cons, ih']
      have hcount :
          U.map (fun y =>
              f y * ((X :: Xs).filter (fun Z => decide (y ∈ inner Z))).length) =
            U.map (fun y =>
              f y * (Xs.filter (fun Z => decide (y ∈ inner Z))).length +
                (if y ∈ inner X then f y else 0)) := by
        apply List.map_congr_left
        intro y _
        rw [length_filter_cons]
        by_cases hy : y ∈ inner X
        · simp [hy, Nat.mul_add]
        · simp [hy]
      rw [hcount, sum_map_add, sum_indicator U (inner X) f hU hndX hsubX]
      omega

theorem sumSubmasks_mul_const (f : Nat → Nat) (c : Nat) (bits : List Nat)
    (k : Nat) :
    sumSubmasks (fun x => f x * c) bits k = sumSubmasks f bits k * c := by
  rw [sumSubmasks_eq_map_sum, sumSubmasks_eq_map_sum, sum_map_mul_const]

theorem sumSubmasks_mul_left (c : Nat) (f : Nat → Nat) (bits : List Nat)
    (k : Nat) :
    sumSubmasks (fun x => c * f x) bits k = c * sumSubmasks f bits k := by
  have h :
      sumSubmasks (fun x => c * f x) bits k =
        sumSubmasks (fun x => f x * c) bits k := by
    rw [sumSubmasks_eq_map_sum, sumSubmasks_eq_map_sum]
    congr 1
    apply List.map_congr_left
    intro x _
    exact Nat.mul_comm c (f x)
  rw [h, sumSubmasks_mul_const, Nat.mul_comm]

theorem sum_omittedIn_remaining (F : List Nat) (bits : List Nat) (k r : Nat)
    (hnd : bits.Nodup) :
    sumSubmasks (fun X => omittedIn F (remainingBits bits X) r) bits k
      = binom (bits.length - r) k * omittedIn F bits r := by
  unfold omittedIn
  rw [sumSubmasks_eq_map_sum]
  have hinner :
      (submasksBits bits k).map
          (fun X => sumSubmasks (miss F) (remainingBits bits X) r) =
        (submasksBits bits k).map
          (fun X =>
            ((submasksBits (remainingBits bits X) r).map (miss F)).sum) := by
    apply List.map_congr_left
    intro X _
    exact sumSubmasks_eq_map_sum (miss F) (remainingBits bits X) r
  rw [hinner]
  have hswap :=
    sum_nested_count (submasksBits bits k) (submasksBits bits r)
      (fun X => submasksBits (remainingBits bits X) r) (miss F)
      (nodup_submasksBits bits r hnd)
      (fun X _ => nodup_submasksBits _ _ (remainingBits_nodup hnd))
      (fun X _ Y hY => mem_submasks_of_remaining hY)
  rw [hswap]
  have hconst :
      (submasksBits bits r).map
          (fun Y =>
            miss F Y *
              ((submasksBits bits k).filter
                (fun X =>
                  decide (Y ∈ submasksBits (remainingBits bits X) r))).length) =
        (submasksBits bits r).map
          (fun Y => miss F Y * binom (bits.length - r) k) := by
    apply List.map_congr_left
    intro Y hY
    rw [partner_count hnd hY]
  rw [hconst, sum_map_mul_const, sumSubmasks_eq_map_sum, Nat.mul_comm]

theorem packetCount_eq (m : Nat) (_hm : 1 ≤ m) :
    packetCount m = binom (5 * m + 1) (m + 1) * prodBinom m 4 := by
  unfold packetCount
  have hconst :
      ∀ A ∈ submasksBits (ground m) (m + 1),
        partCount m (remainingBits (ground m) A) 4 = prodBinom m 4 := by
    intro A hA
    have hlen : (remainingBits (ground m) A).length = 4 * m := by
      have := remainingBits_length_of_submask (ground_nodup m) hA
      rw [this, ground_length]
      omega
    exact partCount_eq m 4 _ (remainingBits_nodup (ground_nodup m)) hlen
  have hsum :
      sumSubmasks
          (fun A => partCount m (remainingBits (ground m) A) 4)
          (ground m) (m + 1) =
        sumSubmasks (fun _ => prodBinom m 4) (ground m) (m + 1) := by
    rw [sumSubmasks_eq_map_sum, sumSubmasks_eq_map_sum]
    congr 1
    apply List.map_congr_left
    intro A hA
    exact hconst A hA
  rw [hsum, sumSubmasks_const, ground_length, Nat.mul_comm]

theorem sumSubmasks_congr_on {f g : Nat → Nat} (bits : List Nat) (k : Nat)
    (h : ∀ x ∈ submasksBits bits k, f x = g x) :
    sumSubmasks f bits k = sumSubmasks g bits k := by
  rw [sumSubmasks_eq_map_sum, sumSubmasks_eq_map_sum]
  congr 1
  exact List.map_congr_left h

/-- Equal-block miss count: each omitted `m`-set is charged once per
block position. -/
theorem partMiss_eq (F : List Nat) (m : Nat) :
    ∀ (r : Nat) (bits : List Nat),
      bits.Nodup → bits.length = r * m →
        partMiss F m bits r =
          r * prodBinom m (r - 1) * omittedIn F bits m
  | 0, bits, _hnd, _hlen => by
      simp [partMiss]
  | r + 1, bits, hnd, hlen => by
      simp only [partMiss]
      have hremLen : ∀ B ∈ submasksBits bits m,
          (remainingBits bits B).length = r * m := by
        intro B hB
        have := remainingBits_length_of_submask hnd hB
        rw [this, hlen, Nat.succ_mul]
        omega
      cases r with
      | zero =>
          have hfun :
              ∀ B ∈ submasksBits bits m,
                miss F B * partCount m (remainingBits bits B) 0 +
                    partMiss F m (remainingBits bits B) 0 =
                  miss F B := by
            intro B _
            simp [partCount, partMiss]
          rw [sumSubmasks_congr_on bits m hfun]
          simp [omittedIn, prodBinom]
      | succ s =>
          have hfun :
              ∀ B ∈ submasksBits bits m,
                miss F B * partCount m (remainingBits bits B) (s + 1) +
                    partMiss F m (remainingBits bits B) (s + 1) =
                  miss F B * prodBinom m (s + 1) +
                    (s + 1) * prodBinom m s *
                      omittedIn F (remainingBits bits B) m := by
            intro B hB
            have hnd' := remainingBits_nodup (B := B) hnd
            have hlen' := hremLen B hB
            rw [partCount_eq m (s + 1) _ hnd' hlen',
              partMiss_eq F m (s + 1) _ hnd' hlen']
            simp
          rw [sumSubmasks_congr_on bits m hfun, sumSubmasks_add]
          have h1 :
              sumSubmasks (fun B => miss F B * prodBinom m (s + 1)) bits m =
                omittedIn F bits m * prodBinom m (s + 1) := by
            simpa [omittedIn] using
              sumSubmasks_mul_const (miss F) (prodBinom m (s + 1)) bits m
          have h2 :
              sumSubmasks
                  (fun B =>
                    (s + 1) * prodBinom m s *
                      omittedIn F (remainingBits bits B) m)
                  bits m =
                (s + 1) * prodBinom m s *
                  sumSubmasks
                    (fun B => omittedIn F (remainingBits bits B) m) bits m :=
            sumSubmasks_mul_left _ _ _ _
          rw [h1, h2]
          have hre :
              sumSubmasks
                  (fun B => omittedIn F (remainingBits bits B) m) bits m =
                binom (bits.length - m) m * omittedIn F bits m :=
            sum_omittedIn_remaining F bits m m hnd
          rw [hre, hlen]
          have hsub : (s + 1 + 1) * m - m = (s + 1) * m := by
            rw [Nat.succ_mul, Nat.add_sub_cancel]
          rw [hsub]
          have hpb : prodBinom m (s + 1) =
              binom ((s + 1) * m) m * prodBinom m s := rfl
          simp only [Nat.succ_sub_one]
          rw [hpb]
          let om := omittedIn F bits m
          let bn := binom ((s + 1) * m) m
          let pb := prodBinom m s
          have hL :
              om * (bn * pb) + (s + 1) * pb * (bn * om) =
                (s + 1 + 1) * (bn * pb) * om := by
            have e1 : om * (bn * pb) = bn * pb * om := Nat.mul_comm _ _
            have e2 : (s + 1) * pb * (bn * om) = (s + 1) * (bn * pb) * om := by
              rw [Nat.mul_assoc (s + 1) pb (bn * om)]
              rw [← Nat.mul_assoc pb bn om]
              rw [Nat.mul_comm pb bn]
              rw [← Nat.mul_assoc (s + 1) (bn * pb) om]
            rw [e1, e2]
            rw [← Nat.add_mul (bn * pb) ((s + 1) * (bn * pb)) om]
            have e3 : bn * pb + (s + 1) * (bn * pb) = (s + 1 + 1) * (bn * pb) := by
              rw [Nat.add_comm]
              exact (Nat.succ_mul (s + 1) (bn * pb)).symm
            rw [e3]
          exact hL

theorem packetMissSum_eq (F : List Nat) (m : Nat) (hm : 1 ≤ m) :
    packetMissSum F m =
      prodBinom m 4 * omittedM1 F m +
        4 * (binom (4 * m + 1) (m + 1) * prodBinom m 3) * omittedM F m := by
  unfold packetMissSum omittedM1 omittedM
  have hfun :
      ∀ A ∈ submasksBits (ground m) (m + 1),
        miss F A * partCount m (remainingBits (ground m) A) 4 +
            partMiss F m (remainingBits (ground m) A) 4 =
          miss F A * prodBinom m 4 +
            4 * prodBinom m 3 * omittedIn F (remainingBits (ground m) A) m := by
    intro A hA
    have hlen : (remainingBits (ground m) A).length = 4 * m := by
      have := remainingBits_length_of_submask (ground_nodup m) hA
      rw [this, ground_length]
      omega
    have hnd := remainingBits_nodup (B := A) (ground_nodup m)
    rw [partCount_eq m 4 _ hnd hlen, partMiss_eq F m 4 _ hnd hlen]
  rw [sumSubmasks_congr_on (ground m) (m + 1) hfun, sumSubmasks_add]
  have h1 :
      sumSubmasks (fun A => miss F A * prodBinom m 4) (ground m) (m + 1) =
        omittedM1 F m * prodBinom m 4 := by
    simpa [omittedM1] using
      sumSubmasks_mul_const (miss F) (prodBinom m 4) (ground m) (m + 1)
  have h2 :
      sumSubmasks
          (fun A =>
            4 * prodBinom m 3 * omittedIn F (remainingBits (ground m) A) m)
          (ground m) (m + 1) =
        4 * prodBinom m 3 *
          sumSubmasks
            (fun A => omittedIn F (remainingBits (ground m) A) m)
            (ground m) (m + 1) :=
    sumSubmasks_mul_left _ _ _ _
  rw [h1, h2]
  have hre :
      sumSubmasks
          (fun A => omittedIn F (remainingBits (ground m) A) m)
          (ground m) (m + 1) =
        binom ((ground m).length - m) (m + 1) * omittedIn F (ground m) m :=
    sum_omittedIn_remaining F (ground m) (m + 1) m (ground_nodup m)
  rw [hre, ground_length]
  have hsub : 5 * m + 1 - m = 4 * m + 1 := by omega
  rw [hsub]
  simp only [omittedM1, omittedIn]
  rw [Nat.mul_comm (sumSubmasks (miss F) (ground m) (m + 1)) (prodBinom m 4)]
  congr 1
  calc
    4 * prodBinom m 3 *
        (binom (4 * m + 1) (m + 1) * sumSubmasks (miss F) (ground m) m)
        = 4 * (prodBinom m 3 * binom (4 * m + 1) (m + 1)) *
            sumSubmasks (miss F) (ground m) m := by
          rw [← Nat.mul_assoc, Nat.mul_assoc 4]
    _ = 4 * (binom (4 * m + 1) (m + 1) * prodBinom m 3) *
            sumSubmasks (miss F) (ground m) m := by
          rw [Nat.mul_comm (prodBinom m 3)]

/-- **THEOREM.** Packet enumeration discharges the PR #385 interface:
every `No5` family on `5m+1` bits obeys the averaging inequality. -/
theorem packet_interface {F : List Nat} {m : Nat} (hm : 1 ≤ m) (hno5 : No5 F) :
    (m + 1) * binom (5 * m + 1) (m + 1)
      ≤ (m + 1) * omittedM1 F m + 4 * (4 * m + 1) * omittedM F m := by
  have hge := packetMissSum_ge hm hno5
  have hcount := packetCount_eq m hm
  have hmiss := packetMissSum_eq F m hm
  rw [hcount, hmiss] at hge
  -- cancel prodBinom m 3 > 0, then multiply by m+1 and cancel binom(4m,m)
  have hpb4 : prodBinom m 4 = binom (4 * m) m * prodBinom m 3 := rfl
  rw [hpb4] at hge
  have hpos3 : 0 < prodBinom m 3 := partCount_pos m 3
  have hge' :
      binom (5 * m + 1) (m + 1) * binom (4 * m) m
        ≤ binom (4 * m) m * omittedM1 F m +
            4 * binom (4 * m + 1) (m + 1) * omittedM F m := by
    have hrew :
        binom (5 * m + 1) (m + 1) * (binom (4 * m) m * prodBinom m 3) =
          (binom (5 * m + 1) (m + 1) * binom (4 * m) m) * prodBinom m 3 :=
      (Nat.mul_assoc _ _ _).symm
    have hrew2 :
        binom (4 * m) m * prodBinom m 3 * omittedM1 F m +
            4 * (binom (4 * m + 1) (m + 1) * prodBinom m 3) * omittedM F m =
          (binom (4 * m) m * omittedM1 F m +
              4 * binom (4 * m + 1) (m + 1) * omittedM F m) *
            prodBinom m 3 := by
      have e1 :
          binom (4 * m) m * prodBinom m 3 * omittedM1 F m =
            binom (4 * m) m * omittedM1 F m * prodBinom m 3 := by
        calc
          binom (4 * m) m * prodBinom m 3 * omittedM1 F m
              = binom (4 * m) m * (prodBinom m 3 * omittedM1 F m) :=
                Nat.mul_assoc _ _ _
          _ = binom (4 * m) m * (omittedM1 F m * prodBinom m 3) := by
                rw [Nat.mul_comm (prodBinom m 3)]
          _ = binom (4 * m) m * omittedM1 F m * prodBinom m 3 :=
                (Nat.mul_assoc _ _ _).symm
      have e2 :
          4 * (binom (4 * m + 1) (m + 1) * prodBinom m 3) * omittedM F m =
            4 * binom (4 * m + 1) (m + 1) * omittedM F m * prodBinom m 3 := by
        calc
          4 * (binom (4 * m + 1) (m + 1) * prodBinom m 3) * omittedM F m
              = 4 * binom (4 * m + 1) (m + 1) * prodBinom m 3 * omittedM F m := by
                rw [← Nat.mul_assoc]
          _ = 4 * binom (4 * m + 1) (m + 1) * (prodBinom m 3 * omittedM F m) :=
                Nat.mul_assoc _ _ _
          _ = 4 * binom (4 * m + 1) (m + 1) * (omittedM F m * prodBinom m 3) := by
                rw [Nat.mul_comm (prodBinom m 3)]
          _ = 4 * binom (4 * m + 1) (m + 1) * omittedM F m * prodBinom m 3 :=
                (Nat.mul_assoc _ _ _).symm
      rw [e1, e2, ← Nat.add_mul]
    rw [hrew, hrew2] at hge
    exact Nat.le_of_mul_le_mul_right hge hpos3
  have hmul := Nat.mul_le_mul_left (m + 1) hge'
  have hbin : binom (4 * m + 1) (m + 1) * (m + 1) =
      (4 * m + 1) * binom (4 * m) m :=
    binom_mul_succ (4 * m) m
  have hposb : 0 < binom (4 * m) m :=
    binom_pos (4 * m) m (Nat.le_mul_of_pos_left m (by decide : 0 < 4))
  apply Nat.le_of_mul_le_mul_right (c := binom (4 * m) m) ?_ hposb
  -- expand hmul
  have hL :
      (m + 1) * (binom (5 * m + 1) (m + 1) * binom (4 * m) m) =
        ((m + 1) * binom (5 * m + 1) (m + 1)) * binom (4 * m) m :=
    (Nat.mul_assoc _ _ _).symm
  have hR :
      (m + 1) *
          (binom (4 * m) m * omittedM1 F m +
            4 * binom (4 * m + 1) (m + 1) * omittedM F m) =
        ((m + 1) * omittedM1 F m + 4 * (4 * m + 1) * omittedM F m) *
          binom (4 * m) m := by
    have hbin' : (m + 1) * binom (4 * m + 1) (m + 1) =
        (4 * m + 1) * binom (4 * m) m := by
      rw [Nat.mul_comm, hbin]
    calc
      (m + 1) *
          (binom (4 * m) m * omittedM1 F m +
            4 * binom (4 * m + 1) (m + 1) * omittedM F m)
          = (m + 1) * (binom (4 * m) m * omittedM1 F m) +
              (m + 1) * (4 * binom (4 * m + 1) (m + 1) * omittedM F m) := by
            rw [Nat.mul_add]
      _ = (m + 1) * omittedM1 F m * binom (4 * m) m +
              4 * ((m + 1) * binom (4 * m + 1) (m + 1)) * omittedM F m := by
            congr 1
            · calc
                (m + 1) * (binom (4 * m) m * omittedM1 F m)
                    = (m + 1) * binom (4 * m) m * omittedM1 F m :=
                      (Nat.mul_assoc _ _ _).symm
                _ = binom (4 * m) m * (m + 1) * omittedM1 F m := by
                      rw [Nat.mul_comm (m + 1)]
                _ = binom (4 * m) m * ((m + 1) * omittedM1 F m) :=
                      Nat.mul_assoc _ _ _
                _ = (m + 1) * omittedM1 F m * binom (4 * m) m :=
                      Nat.mul_comm _ _
            · calc
                (m + 1) * (4 * binom (4 * m + 1) (m + 1) * omittedM F m)
                    = (m + 1) * 4 * binom (4 * m + 1) (m + 1) * omittedM F m := by
                      rw [← Nat.mul_assoc (m + 1), ← Nat.mul_assoc]
                _ = 4 * (m + 1) * binom (4 * m + 1) (m + 1) * omittedM F m := by
                      rw [Nat.mul_comm (m + 1) 4]
                _ = 4 * ((m + 1) * binom (4 * m + 1) (m + 1)) * omittedM F m := by
                      rw [Nat.mul_assoc 4]
      _ = (m + 1) * omittedM1 F m * binom (4 * m) m +
              4 * ((4 * m + 1) * binom (4 * m) m) * omittedM F m := by
            rw [hbin']
      _ = ((m + 1) * omittedM1 F m) * binom (4 * m) m +
              (4 * (4 * m + 1) * omittedM F m) * binom (4 * m) m := by
            congr 1
            calc
              4 * ((4 * m + 1) * binom (4 * m) m) * omittedM F m
                  = 4 * (4 * m + 1) * binom (4 * m) m * omittedM F m := by
                    rw [← Nat.mul_assoc]
              _ = 4 * (4 * m + 1) * (binom (4 * m) m * omittedM F m) :=
                    Nat.mul_assoc _ _ _
              _ = 4 * (4 * m + 1) * (omittedM F m * binom (4 * m) m) := by
                    rw [Nat.mul_comm (binom (4 * m) m)]
              _ = 4 * (4 * m + 1) * omittedM F m * binom (4 * m) m :=
                    (Nat.mul_assoc _ _ _).symm
      _ = ((m + 1) * omittedM1 F m + 4 * (4 * m + 1) * omittedM F m) *
            binom (4 * m) m := by
            rw [← Nat.add_mul]
  rw [← hL, ← hR]
  exact hmul

/-- Packet spine after the interface: `(16m+4)(om+om1)` form. -/
theorem packet_omission_bound {F : List Nat} {m : Nat} (hm : 1 ≤ m)
    (hno5 : No5 F) :
    (m + 1) * binom (5 * m + 1) (m + 1)
      ≤ (16 * m + 4) * (omittedM F m + omittedM1 F m) := by
  have h := packet_interface hm hno5
  have h1 : (m + 1) * omittedM1 F m ≤ (16 * m + 4) * omittedM1 F m :=
    Nat.mul_le_mul_right _ (by omega)
  have h2 : 4 * (4 * m + 1) * omittedM F m = (16 * m + 4) * omittedM F m := by
    rw [show 4 * (4 * m + 1) = 16 * m + 4 by omega]
  have h3 : (16 * m + 4) * omittedM F m + (16 * m + 4) * omittedM1 F m
      = (16 * m + 4) * (omittedM F m + omittedM1 F m) :=
    (Nat.mul_add _ _ _).symm
  omega

/-! ## Shifted / upset structure after compression -/

theorem testBit_of_sub {a b k : Nat} (h : Sub a b)
    (hk : Nat.testBit a k = true) : Nat.testBit b k = true := by
  unfold Sub at h
  have := congrArg (fun x => Nat.testBit x k) h
  simp [Nat.testBit_and, hk] at this
  exact this

theorem sub_of_testBit {a b : Nat}
    (h : ∀ k, Nat.testBit a k = true → Nat.testBit b k = true) : Sub a b := by
  unfold Sub
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and]
  cases ha : Nat.testBit a k
  · rfl
  · simp [h k ha]

theorem two_pow_lt_two_pow {i n : Nat} (h : i < n) : 2 ^ i < 2 ^ n :=
  Nat.pow_lt_pow_right (by decide) h

/-- Upset families omit a down-set. -/
theorem upset_omitted_down {n : Nat} {F : List Nat} (hup : Upset n F)
    {x y : Nat} (hx : x < 2 ^ n) (hsub : Sub y x) (hy : y ∈ F) : x ∈ F :=
  hup y hy x hx hsub

theorem upset_omitted_down_compl {n : Nat} {F : List Nat} (hup : Upset n F)
    {x y : Nat} (hx : x < 2 ^ n) (hsub : Sub y x) (hxF : x ∉ F) : y ∉ F := by
  intro hy
  exact hxF (upset_omitted_down hup hx hsub hy)

theorem xor_swap_involutive (x i j : Nat) :
    (x ^^^ (2 ^ i ^^^ 2 ^ j)) ^^^ (2 ^ i ^^^ 2 ^ j) = x := by
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/-- If the downward shift of `x` is omitted from a shifted family, then
`x` itself is omitted. Equivalently, omitted sets are closed under
shifting a set bit upward. -/
theorem shifted_omitted_up {n : Nat} {F : List Nat} (hsh : Shifted n F)
    {x i j : Nat} (hij : i < j) (hjn : j < n)
    (hj : Nat.testBit x j = true) (hi : Nat.testBit x i = false)
    (hswap : (x ^^^ (2 ^ i ^^^ 2 ^ j)) ∉ F) : x ∉ F := by
  intro hx
  exact hswap (hsh x hx i j hij hjn hj hi)

theorem shifted_singleton_down {n : Nat} {F : List Nat} (hsh : Shifted n F)
    {i j : Nat} (hij : i < j) (hjn : j < n) (hj : 2 ^ j ∈ F) : 2 ^ i ∈ F := by
  have hne : i ≠ j := Nat.ne_of_lt hij
  have hbitj : Nat.testBit (2 ^ j) j = true := by
    simp
  have hbiti : Nat.testBit (2 ^ j) i = false := by
    have : ¬ j = i := Ne.symm hne
    simp [this]
  have hswap : 2 ^ j ^^^ (2 ^ i ^^^ 2 ^ j) = 2 ^ i := by
    rw [Nat.xor_comm (2 ^ i) (2 ^ j), ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  have := hsh (2 ^ j) hj i j hij hjn hbitj hbiti
  rwa [hswap] at this

theorem not_disj_of_shared_bit {a b k : Nat}
    (ha : Nat.testBit a k = true) (hb : Nat.testBit b k = true) :
    ¬ Disj a b := by
  intro hd
  exact not_both_of_disj hd k ⟨ha, hb⟩

theorem two_pow_ne_two_pow {i j : Nat} (h : i ≠ j) : 2 ^ i ≠ 2 ^ j := by
  intro heq
  have hbit : Nat.testBit (2 ^ j) i = true := by
    rw [← heq]
    simp
  have : ¬ j = i := Ne.symm h
  simp [this] at hbit

theorem disj_two_pow {i j : Nat} (h : i ≠ j) : Disj (2 ^ i) (2 ^ j) := by
  apply disj_of_not_both
  intro k hk
  have hi : i = k := of_decide_eq_true (by
    have := hk.1
    rwa [Nat.testBit_two_pow] at this)
  have hj : j = k := of_decide_eq_true (by
    have := hk.2
    rwa [Nat.testBit_two_pow] at this)
  exact h (hi.trans hj.symm)

/-- Five present singletons already violate `No5`. -/
theorem five_singletons_not_no5 {n : Nat} {F : List Nat} (_hn : 5 ≤ n)
    (h : ∀ i, i < 5 → 2 ^ i ∈ F) : ¬ No5 F := by
  intro hno5
  have h0 := h 0 (by omega)
  have h1 := h 1 (by omega)
  have h2 := h 2 (by omega)
  have h3 := h 3 (by omega)
  have h4 := h 4 (by omega)
  exact hno5 (2 ^ 0) (2 ^ 1) (2 ^ 2) (2 ^ 3) (2 ^ 4) h0 h1 h2 h3 h4
    (disj_two_pow (by decide)) (disj_two_pow (by decide))
    (disj_two_pow (by decide)) (disj_two_pow (by decide))
    (disj_two_pow (by decide)) (disj_two_pow (by decide))
    (disj_two_pow (by decide)) (disj_two_pow (by decide))
    (disj_two_pow (by decide)) (disj_two_pow (by decide))
    (two_pow_ne_two_pow (by decide)) (two_pow_ne_two_pow (by decide))
    (two_pow_ne_two_pow (by decide)) (two_pow_ne_two_pow (by decide))
    (two_pow_ne_two_pow (by decide)) (two_pow_ne_two_pow (by decide))
    (two_pow_ne_two_pow (by decide)) (two_pow_ne_two_pow (by decide))
    (two_pow_ne_two_pow (by decide)) (two_pow_ne_two_pow (by decide))

/-- **THEOREM.** In a shifted `No5` family on `n ≥ 5` bits, the present
singletons form a prefix of length at most 4. -/
theorem shifted_singleton_prefix {n : Nat} {F : List Nat}
    (hn : 5 ≤ n) (hsh : Shifted n F) (hno5 : No5 F) :
    (∀ j, j < n → 2 ^ j ∈ F → ∀ i, i < j → 2 ^ i ∈ F) ∧
      ¬ (∀ i, i < 5 → 2 ^ i ∈ F) := by
  constructor
  · intro j hjn hj i hij
    exact shifted_singleton_down hsh hij hjn hj
  · intro hfive
    exact five_singletons_not_no5 hn hfive hno5

/-! ## Negative controls -/

def fullFamily (n : Nat) : List Nat := List.range (2 ^ n)

theorem mem_fullFamily {n x : Nat} : x ∈ fullFamily n ↔ x < 2 ^ n :=
  List.mem_range

theorem bits_of_ground_submask {m k mask : Nat}
    (hmask : mask ∈ submasksBits (ground m) k) :
    ∀ i, Nat.testBit mask i = true → i < 5 * m + 1 := by
  intro i hi
  have : i ∈ ground m := submasksBits_uses_only (ground m) k mask hmask i hi
  simpa [ground, List.mem_range] using this

theorem ground_submask_lt {m k mask : Nat}
    (hmask : mask ∈ submasksBits (ground m) k) :
    mask < 2 ^ (5 * m + 1) :=
  Nat.lt_pow_two_of_testBit mask (fun i hi =>
    Bool.eq_false_iff.mpr (fun htrue =>
      Nat.not_lt.mpr hi (bits_of_ground_submask hmask i htrue)))

theorem sumSubmasks_miss_zero {F : List Nat} {bits : List Nat} {k : Nat}
    (h : ∀ x ∈ submasksBits bits k, x ∈ F) :
    sumSubmasks (miss F) bits k = 0 := by
  rw [sumSubmasks_eq_map_sum]
  have : (submasksBits bits k).map (miss F) =
      (submasksBits bits k).map (fun _ => 0) := by
    apply List.map_congr_left
    intro x hx
    simp [miss, h x hx]
  rw [this, sum_map_const]
  simp

theorem fullFamily_omissions_zero (m : Nat) :
    omittedM (fullFamily (5 * m + 1)) m = 0 ∧
      omittedM1 (fullFamily (5 * m + 1)) m = 0 := by
  constructor
  · apply sumSubmasks_miss_zero
    intro x hx
    exact (mem_fullFamily).mpr (ground_submask_lt hx)
  · apply sumSubmasks_miss_zero
    intro x hx
    exact (mem_fullFamily).mpr (ground_submask_lt hx)

theorem fullFamily_not_no5 (m : Nat) (hm : 1 ≤ m) :
    ¬ No5 (fullFamily (5 * m + 1)) := by
  apply five_singletons_not_no5 (n := 5 * m + 1) (by omega)
  intro i hi
  apply (mem_fullFamily).mpr
  exact Nat.lt_of_lt_of_le (two_pow_lt_two_pow (by omega : i < 5 * m + 1))
    (Nat.le_refl _)

/-- Dropping `No5` falsifies the packet inequality: the full cube has
zero omissions in layers `m` and `m+1`. -/
theorem packet_needs_no5 {m : Nat} (hm : 1 ≤ m) :
    omittedM (fullFamily (5 * m + 1)) m = 0 ∧
      omittedM1 (fullFamily (5 * m + 1)) m = 0 ∧
        ¬ No5 (fullFamily (5 * m + 1)) ∧
          ¬ ((m + 1) * binom (5 * m + 1) (m + 1) ≤
              (m + 1) * 0 + 4 * (4 * m + 1) * 0) := by
  have hz := fullFamily_omissions_zero m
  refine ⟨hz.1, hz.2, fullFamily_not_no5 m hm, ?_⟩
  have hpos : 0 < binom (5 * m + 1) (m + 1) :=
    binom_pos _ _ (by omega)
  have : 0 < (m + 1) * binom (5 * m + 1) (m + 1) :=
    Nat.mul_pos (by omega) hpos
  omega

def star (n : Nat) : List Nat :=
  (fullFamily n).filter (fun x => Nat.testBit x (n - 1))

theorem mem_star {n x : Nat} :
    x ∈ star n ↔ x < 2 ^ n ∧ Nat.testBit x (n - 1) = true := by
  simp [star, fullFamily, List.mem_filter, List.mem_range]

theorem star_upset {n : Nat} (_hn : 1 ≤ n) : Upset n (star n) := by
  intro m hm m' hm' hsub
  have hmstar := (mem_star).mp hm
  have hbit : Nat.testBit m' (n - 1) = true :=
    testBit_of_sub hsub hmstar.2
  exact (mem_star).mpr ⟨hm', hbit⟩

theorem star_no5 {n : Nat} (_hn : 1 ≤ n) : No5 (star n) := by
  intro a b c d e ha hb _hc _hd _he hab
  have ha' := (mem_star).mp ha
  have hb' := (mem_star).mp hb
  exact (not_disj_of_shared_bit ha'.2 hb'.2 hab).elim

theorem star_not_shifted {n : Nat} (hn : 2 ≤ n) : ¬ Shifted n (star n) := by
  intro hsh
  have htop : 2 ^ (n - 1) ∈ star n := by
    apply (mem_star).mpr
    constructor
    · exact two_pow_lt_two_pow (Nat.sub_lt (by omega) (by decide))
    · simp
  have hshift := hsh (2 ^ (n - 1)) htop 0 (n - 1) (by omega) (by omega)
  have hbitj : Nat.testBit (2 ^ (n - 1)) (n - 1) = true := by
    simp
  have hbiti : Nat.testBit (2 ^ (n - 1)) 0 = false := by
    have : ¬ n - 1 = 0 := by omega
    simp [this]
  have hmem := hshift hbitj hbiti
  have hswap : 2 ^ (n - 1) ^^^ (2 ^ 0 ^^^ 2 ^ (n - 1)) = 2 ^ 0 := by
    rw [Nat.xor_comm (2 ^ 0) (2 ^ (n - 1)), ← Nat.xor_assoc, Nat.xor_self,
      Nat.zero_xor]
  rw [hswap] at hmem
  have hstar := (mem_star).mp hmem
  have hfalse : Nat.testBit (2 ^ 0) (n - 1) = false := by
    rw [Nat.testBit_two_pow]
    have : ¬ 0 = n - 1 := by omega
    simp [this]
  exact Bool.noConfusion (hfalse.symm.trans hstar.2)

/-- Dropping shiftedness falsifies the singleton-prefix theorem: the
star of the last bit is upset and `No5`, but its only singleton is
the last bit. -/
theorem unshifted_four_singletons :
    Upset 6 (star 6) ∧ No5 (star 6) ∧ ¬ Shifted 6 (star 6) ∧
      2 ^ 5 ∈ star 6 ∧ 2 ^ 0 ∉ star 6 := by
  refine ⟨star_upset (by decide), star_no5 (by decide),
    star_not_shifted (by decide), ?_, ?_⟩
  · apply (mem_star).mpr
    constructor
    · decide
    · decide
  · intro h
    have hstar := (mem_star).mp h
    have hfalse : Nat.testBit (2 ^ 0) 5 = false := by decide
    exact Bool.noConfusion (hfalse.symm.trans hstar.2)

/-! ## m = 4 packet-only gap -/

theorem binom_21_5 : binom 21 5 = 20349 := by decide

theorem packet_floor_m4 :
    68 * 1496 < 5 * binom 21 5 ∧ 5 * binom 21 5 ≤ 68 * 1497 := by
  decide

theorem candidate_size_m4 :
    1 + 21 + 210 + 1275 + 3060 = 4567 ∧
      2 ^ 21 - 4567 = 2092585 := by
  decide

/-- **FALSIFIER.** Packet constraints alone allow size `2095655`,
strictly above the candidate `|P| = 2092585`. -/
theorem packet_only_gap_m4 :
    2 ^ 21 - 1497 = 2095655 ∧
      2092585 < 2095655 ∧
        2095655 - 2092585 = 3070 := by
  decide

/-- Profile-LP integer ceiling recorded as arithmetic; the checker
recomputes the covering argument. Gap `2225` remains. -/
theorem profile_gap_m4 :
    2089605 + 4488 + 665 + 52 = 2094810 ∧
      2094810 - 2092585 = 2225 := by
  decide

/-- Kruskal–Katona down-set coupling of the packet floor still leaves
gap `2431`; checker recomputes the colex shadow sizes. -/
theorem kk_gap_m4 :
    1497 + 506 + 116 + 16 + 1 = 2136 ∧
      2 ^ 21 - 2136 = 2095016 ∧
        2095016 - 2092585 = 2431 := by
  decide

#print axioms packet_interface
#print axioms packet_omission_bound
#print axioms packetMissSum_ge
#print axioms nested_packet_misses
#print axioms upset_omitted_down_compl
#print axioms shifted_omitted_up
#print axioms shifted_singleton_prefix
#print axioms packet_needs_no5
#print axioms unshifted_four_singletons
#print axioms packet_only_gap_m4
#print axioms profile_gap_m4
#print axioms kk_gap_m4

end KleitmanS5Shifted
