/-!
# Kleitman s=5 general: compression spine for every n >= 5

Generalization of the n=16 compression machinery in
`novel/kleitman-e16-5/CertDefs.lean` (clone inherits the proof plan,
never the proof status; this file is re-proved here at general `n`).

**THEOREM (`compression_exists`).** For every `n >= 5`, every
no-5-matching family of `n`-bit masks has a shifted, upset,
no-5-matching family at least as large: replace `0` if present
(load-bearing `n >= 5`: five singleton masks exist), shift by
(i,j)-compression (termination by total set-bit-position weight
`cwt`), then upward closure (preserves shiftedness; preserves
`No5` because witnesses are nonzero, hence distinct when disjoint).

Corollary `compression_exists_5m1`: the `s=5`, `n=5m+1` ladder,
every `m >= 1` -- in particular the open rungs `m >= 4`
(`e(21,5)`, `e(26,5)`, ...) all reduce to shifted upset families.
This is the compression spine only: it does **not** bound shifted
upset families, so general `s=5, m>=4` maximality remains OPEN.
Next flip: a shifted/upset bound at `m=4` (LP-dual certificate
scaling, or layer coupling beyond the packet spine below).

Also `packet_omission_bound`: the general-m partition-packet spine.
Packets are partitions of the `(5m+1)`-set into blocks of sizes
`(m+1,m,m,m,m)`; an admissible family omits a block from each.
Averaging (interface hypothesis, counts verified independently in
`check_compression_general.py`) gives, for omitted `m`-sets `om`
and omitted `(m+1)`-sets `om1`,
`(m+1)*om1 + 4*(4m+1)*om >= (m+1)*C(5m+1,m+1)`, recovering
`o4 + 13*o3 >= 1820` at `m=3`. Formalizing packet enumeration in
Lean is the named residual wall, as at `m=3`.
-/

namespace KleitmanS5General

variable {n : Nat}

def Disj (a b : Nat) : Prop := a &&& b = 0

/-- Subset of masks: `Sub a b` iff every set bit of `a` is set in `b`. -/
def Sub (a b : Nat) : Prop := a &&& b = a

/-- No 5 pairwise disjoint distinct members. -/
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

/-- Shifted: closed under replacing a set bit `j` by an unset bit
`i < j`. -/
def Shifted (n : Nat) (F : List Nat) : Prop :=
  ∀ m, m ∈ F → ∀ i j, i < j → j < n →
    Nat.testBit m j = true → Nat.testBit m i = false →
    (m ^^^ (2 ^ i ^^^ 2 ^ j)) ∈ F

/-- Upset: closed under supersets (within the n-bit masks). -/
def Upset (n : Nat) (F : List Nat) : Prop :=
  ∀ m, m ∈ F → ∀ m', m' < 2 ^ n → Sub m m' → m' ∈ F

theorem nodup_filter_of_nodup {α : Type} {l : List α} {p : α → Bool}
    (h : l.Nodup) : (l.filter p).Nodup :=
  List.Sublist.nodup List.filter_sublist h

/-! ## Shift paths and validity specs -/

theorem not_both_of_disj {a b : Nat} (h : Disj a b) (k : Nat) :
    ¬ (Nat.testBit a k = true ∧ Nat.testBit b k = true) := by
  intro hab
  have h1 : Nat.testBit (a &&& b) k = true := by
    simp [Nat.testBit_and, hab.1, hab.2]
  rw [h] at h1
  simp at h1

def swap (i j m : Nat) : Nat := m ^^^ (2 ^ i ^^^ 2 ^ j)


theorem swap_swap (i j m : Nat) : swap i j (swap i j m) = m := by
  unfold swap
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem swap_inj {i j a b : Nat} (h : swap i j a = swap i j b) : a = b := by
  have := congrArg (swap i j) h
  rwa [swap_swap, swap_swap] at this

theorem testBit_swap_of_ne {i j m k : Nat} (hi : i ≠ k) (hj : j ≠ k) :
    Nat.testBit (swap i j m) k = Nat.testBit m k := by
  simp [swap, Nat.testBit_xor, Nat.testBit_two_pow_of_ne hi,
    Nat.testBit_two_pow_of_ne hj]

theorem testBit_swap_i {i j m : Nat} (h : i ≠ j) :
    Nat.testBit (swap i j m) i = !Nat.testBit m i := by
  simp [swap, Nat.testBit_xor, Nat.testBit_two_pow_self,
    Nat.testBit_two_pow_of_ne (Ne.symm h)]

theorem testBit_swap_j {i j m : Nat} (h : i ≠ j) :
    Nat.testBit (swap i j m) j = !Nat.testBit m j := by
  simp [swap, Nat.testBit_xor, Nat.testBit_two_pow_self,
    Nat.testBit_two_pow_of_ne h]

theorem swap_lt {i j m : Nat} (hi : i < n) (hj : j < n) (h : m < 2 ^ n) :
    swap i j m < 2 ^ n := by
  apply Nat.lt_pow_two_of_testBit
  intro k hk
  rw [testBit_swap_of_ne (by omega) (by omega)]
  apply Nat.testBit_lt_two_pow
  calc m < 2 ^ n := h
  _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk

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

theorem eq_zero_of_disj_self {a : Nat} (h : Disj a a) : a = 0 := by
  unfold Disj at h
  rwa [Nat.and_self] at h

/- Weight: sum of set-bit positions below n. -/
def cwt : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, m => cwt n m + (Nat.testBit m n).toNat * n

theorem cwt_swap_aux {i j m : Nat} (hij : i < j)
    (hj : Nat.testBit m j = true) (hi : Nat.testBit m i = false) :
    ∀ n, cwt n (swap i j m) + (if j < n then j else 0)
      = cwt n m + (if i < n then i else 0) := by
  intro n
  induction n with
  | zero => simp [cwt]
  | succ n ih =>
    have hbit : ∀ k, k ≠ i → k ≠ j →
        Nat.testBit (swap i j m) k = Nat.testBit m k :=
      fun k hk1 hk2 => testBit_swap_of_ne (Ne.symm hk1) (Ne.symm hk2)
    by_cases hn_i : n = i
    · rw [hn_i] at ih ⊢
      have h1 : Nat.testBit (swap i j m) i = true := by
        rw [testBit_swap_i (by omega), hi]; rfl
      have e1 : (if j < i + 1 then j else 0) = 0 := by
        simp [show ¬ (j < i + 1) by omega]
      have e2 : (if j < i then j else 0) = 0 := by
        simp [show ¬ (j < i) by omega]
      have e3 : (if i < i + 1 then i else 0) = i := by
        simp [show i < i + 1 by omega]
      have e4 : (if i < i then i else 0) = 0 := by
        simp [show ¬ (i < i) by omega]
      rw [e2, e4] at ih
      simp only [cwt, h1, hi, show (true).toNat = 1 from rfl, show (false).toNat = 0 from rfl]
      rw [e1, e3]
      omega
    · by_cases hn_j : n = j
      · rw [hn_j] at ih ⊢
        have h1 : Nat.testBit (swap i j m) j = false := by
          rw [testBit_swap_j (by omega), hj]; rfl
        have e1 : (if j < j + 1 then j else 0) = j := by
          simp [show j < j + 1 by omega]
        have e2 : (if j < j then j else 0) = 0 := by
          simp [show ¬ (j < j) by omega]
        have e3 : (if i < j + 1 then i else 0) = i := by
          simp [show i < j + 1 by omega]
        have e4 : (if i < j then i else 0) = i := by simp [hij]
        rw [e2, e4] at ih
        simp only [cwt, h1, hj, show (true).toNat = 1 from rfl, show (false).toNat = 0 from rfl]
        rw [e1, e3]
        omega
      · have hb := hbit n hn_i hn_j
        simp only [cwt, hb]
        have e1 : (if j < n + 1 then j else 0) = (if j < n then j else 0) := by
          by_cases hjn : j < n
          · simp [hjn, show j < n + 1 by omega]
          · simp [hjn, show ¬ j < n + 1 by omega]
        have e2 : (if i < n + 1 then i else 0) = (if i < n then i else 0) := by
          by_cases hin : i < n
          · simp [hin, show i < n + 1 by omega]
          · simp [hin, show ¬ i < n + 1 by omega]
        rw [e1, e2]
        omega

theorem cwt_swap_lt {i j m : Nat} (hij : i < j) (hjn : j < n)
    (hj : Nat.testBit m j = true) (hi : Nat.testBit m i = false) :
    cwt n (swap i j m) < cwt n m := by
  have h := cwt_swap_aux hij hj hi n
  simp only [hjn, show i < n by omega, ite_true] at h
  omega

/- List helpers -/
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

theorem sum_le_sum_nat {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a (List.mem_cons_self)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

theorem sum_lt_sum {α : Type} {l : List α} {f g : α → Nat} {m : α}
    (h : ∀ x ∈ l, f x ≤ g x) (hm : m ∈ l) (hlt : f m < g m) :
    (l.map f).sum < (l.map g).sum := by
  induction l with
  | nil => simp at hm
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    by_cases ham : a = m
    · subst ham
      have h2 := sum_le_sum_nat (l := l) (f := f) (g := g)
        (fun x hx => h x (List.mem_cons_of_mem a hx))
      omega
    · have hm' : m ∈ l := by
        cases List.mem_cons.mp hm with
        | inl h => exact absurd h.symm ham
        | inr h => exact h
      have h1 := h a (List.mem_cons_self)
      have h2 := ih (fun x hx => h x (List.mem_cons_of_mem a hx)) hm'
      omega

/- (i,j)-compression -/
section Compression
variable {i j : Nat} {F : List Nat}

def mov (i j : Nat) (F : List Nat) (m : Nat) : Bool :=
  Nat.testBit m j && !Nat.testBit m i && decide (swap i j m ∉ F)

def comp (i j : Nat) (F : List Nat) (m : Nat) : Nat :=
  if mov i j F m then swap i j m else m

theorem mov_spec {m : Nat} :
    mov i j F m = true ↔
      Nat.testBit m j = true ∧ Nat.testBit m i = false ∧ swap i j m ∉ F := by
  unfold mov
  simp [Bool.and_eq_true, and_assoc]

theorem comp_of_mov {m : Nat} (h : mov i j F m = true) :
    comp i j F m = swap i j m := by simp [comp, h]

theorem comp_of_not_mov {m : Nat} (h : mov i j F m = false) :
    comp i j F m = m := by simp [comp, h]

theorem comp_injOn (a b : Nat) (ha : a ∈ F) (hb : b ∈ F)
    (h : comp i j F a = comp i j F b) : a = b := by
  by_cases hma : mov i j F a = true
  · by_cases hmb : mov i j F b = true
    · rw [comp_of_mov hma, comp_of_mov hmb] at h
      exact swap_inj h
    · have hmb' : mov i j F b = false := by
        cases h' : mov i j F b with
        | false => rfl
        | true => exact absurd h' hmb
      rw [comp_of_mov hma, comp_of_not_mov hmb'] at h
      exact absurd (h ▸ hb) (mov_spec.mp hma).2.2
  · have hma' : mov i j F a = false := by
      cases h' : mov i j F a with
      | false => rfl
      | true => exact absurd h' hma
    by_cases hmb : mov i j F b = true
    · rw [comp_of_not_mov hma', comp_of_mov hmb] at h
      exact absurd (h.symm ▸ ha) (mov_spec.mp hmb).2.2
    · have hmb' : mov i j F b = false := by
        cases h' : mov i j F b with
        | false => rfl
        | true => exact absurd h' hmb
      rwa [comp_of_not_mov hma', comp_of_not_mov hmb'] at h

theorem comp_lt (hi : i < n) (hj : j < n)
    (hlt : ∀ m ∈ F, m < 2 ^ n) {m : Nat} (hm : m ∈ F) :
    comp i j F m < 2 ^ n := by
  by_cases hmov : mov i j F m = true
  · rw [comp_of_mov hmov]
    exact swap_lt hi hj (hlt m hm)
  · have h' : mov i j F m = false := by
      cases h'' : mov i j F m with
      | false => rfl
      | true => exact absurd h'' hmov
    rw [comp_of_not_mov h']
    exact hlt m hm

theorem cwt_comp_le (hij : i < j) (hjn : j < n) (m : Nat) :
    cwt n (comp i j F m) ≤ cwt n m := by
  by_cases hmov : mov i j F m = true
  · rw [comp_of_mov hmov]
    have hspec := mov_spec.mp hmov
    exact Nat.le_of_lt (cwt_swap_lt hij hjn hspec.1 hspec.2.1)
  · have h' : mov i j F m = false := by
      cases h'' : mov i j F m with
      | false => rfl
      | true => exact absurd h'' hmov
    rw [comp_of_not_mov h']
    exact Nat.le_refl _

theorem cwt_comp_lt_of_mov (hij : i < j) (hjn : j < n) {m : Nat}
    (hmov : mov i j F m = true) :
    cwt n (comp i j F m) < cwt n m := by
  rw [comp_of_mov hmov]
  have hspec := mov_spec.mp hmov
  exact cwt_swap_lt hij hjn hspec.1 hspec.2.1

theorem comp_ne_zero (hij : i < j) {m : Nat} (hm : m ≠ 0) :
    comp i j F m ≠ 0 := by
  by_cases hmov : mov i j F m = true
  · rw [comp_of_mov hmov]
    intro hzero
    have hspec := mov_spec.mp hmov
    have hbit : Nat.testBit (swap i j m) i = true := by
      rw [testBit_swap_i (by omega), hspec.2.1]; rfl
    rw [hzero] at hbit
    simp at hbit
  · have h' : mov i j F m = false := by
      cases h'' : mov i j F m with
      | false => rfl
      | true => exact absurd h'' hmov
    rw [comp_of_not_mov h']
    exact hm

/- Representative of a compressed-family member back in F. -/
def rep (i j : Nat) (x : Nat) : Nat :=
  if Nat.testBit x i = Nat.testBit x j then x else swap i j x

theorem rep_bit_i (hij : i ≠ j) (x : Nat) :
    Nat.testBit (rep i j x) i = Nat.testBit x j := by
  unfold rep
  by_cases h : Nat.testBit x i = Nat.testBit x j
  · simp only [h, ite_true]
  · simp only [h, ite_false]
    rw [testBit_swap_i hij]
    cases hi : Nat.testBit x i <;> cases hj : Nat.testBit x j <;> simp_all

theorem rep_bit_j (hij : i ≠ j) (x : Nat) :
    Nat.testBit (rep i j x) j = Nat.testBit x i := by
  unfold rep
  by_cases h : Nat.testBit x i = Nat.testBit x j
  · simp only [h, ite_true]
  · simp only [h, ite_false]
    rw [testBit_swap_j hij]
    cases hi : Nat.testBit x i <;> cases hj : Nat.testBit x j <;> simp_all

theorem rep_bit_of_ne {x k : Nat} (hi : k ≠ i) (hj : k ≠ j) :
    Nat.testBit (rep i j x) k = Nat.testBit x k := by
  unfold rep
  by_cases h : Nat.testBit x i = Nat.testBit x j
  · simp only [h, ite_true]
  · simp only [h, ite_false]
    exact testBit_swap_of_ne (Ne.symm hi) (Ne.symm hj)

theorem rep_eq_zero {x : Nat} (hij : i ≠ j) (h : rep i j x = 0) : x = 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hki : k = i
  · subst hki
    have := rep_bit_j hij x
    rw [h] at this
    simp only [Nat.zero_testBit] at this
    rw [Nat.zero_testBit]
    exact this.symm
  · by_cases hkj : k = j
    · subst hkj
      have := rep_bit_i hij x
      rw [h] at this
      simp only [Nat.zero_testBit] at this
      rw [Nat.zero_testBit]
      exact this.symm
    · have := rep_bit_of_ne (x := x) hki hkj
      rw [h] at this
      simp only [Nat.zero_testBit] at this
      rw [Nat.zero_testBit]
      exact this.symm

/-- Facts about a member `x` of the compressed family, given a distinguished
compressed member `a ∉ F` disjoint from (or equal to) `x`. -/
theorem rep_mem (hij : i < j) {a x : Nat}
    (haG : a ∈ F.map (comp i j F)) (haF : a ∉ F)
    (hxG : x ∈ F.map (comp i j F))
    (hax : x = a ∨ Disj a x) :
    rep i j x ∈ F := by
  have hij' : i ≠ j := by omega
  -- distinguished compressed member has bits i=true, j=false, swap a ∈ F
  obtain ⟨ma, hmaF, hma⟩ := List.mem_map.mp haG
  have hmov_a : mov i j F ma = true := by
    apply Classical.byContradiction; intro hcon
    have h' : mov i j F ma = false := by
      cases h'' : mov i j F ma with
      | false => rfl
      | true => exact absurd h'' hcon
    rw [comp_of_not_mov h'] at hma
    exact haF (hma ▸ hmaF)
  have hspec_a := mov_spec.mp hmov_a
  have ha_eq : a = swap i j ma := by rw [← hma, comp_of_mov hmov_a]
  have hai : Nat.testBit a i = true := by
    rw [ha_eq, testBit_swap_i hij', hspec_a.2.1]; rfl
  have haj : Nat.testBit a j = false := by
    rw [ha_eq, testBit_swap_j hij', hspec_a.1]; rfl
  have hswap_a : swap i j a ∈ F := by
    rw [ha_eq, swap_swap]; exact hmaF
  obtain ⟨mx, hmxF, hmx⟩ := List.mem_map.mp hxG
  unfold rep
  by_cases hbits : Nat.testBit x i = Nat.testBit x j
  · simp only [hbits, ite_true]
    -- x ∈ F, else x compressed with unequal bits
    apply Classical.byContradiction; intro hxF
    have hmov_x : mov i j F mx = true := by
      apply Classical.byContradiction; intro hcon
      have h' : mov i j F mx = false := by
        cases h'' : mov i j F mx with
        | false => rfl
        | true => exact absurd h'' hcon
      rw [comp_of_not_mov h'] at hmx
      exact hxF (hmx ▸ hmxF)
    have hspec_x := mov_spec.mp hmov_x
    have hx_eq : x = swap i j mx := by rw [← hmx, comp_of_mov hmov_x]
    have hxi : Nat.testBit x i = true := by
      rw [hx_eq, testBit_swap_i hij', hspec_x.2.1]; rfl
    have hxj : Nat.testBit x j = false := by
      rw [hx_eq, testBit_swap_j hij', hspec_x.1]; rfl
    rw [hxi, hxj] at hbits
    exact Bool.noConfusion hbits
  · simp only [hbits, ite_false]
    -- unequal bits: show swap x ∈ F
    cases hxi : Nat.testBit x i <;> cases hxj : Nat.testBit x j
    · exact absurd (by rw [hxi, hxj]) hbits
    · -- i=false, j=true: x unmoved, swap x ∈ F
      by_cases hmov_x : mov i j F mx = true
      · have hspec_x := mov_spec.mp hmov_x
        have hx_eq : x = swap i j mx := by rw [← hmx, comp_of_mov hmov_x]
        have : Nat.testBit x i = true := by
          rw [hx_eq, testBit_swap_i hij', hspec_x.2.1]; rfl
        rw [hxi] at this; exact Bool.noConfusion this
      · have h' : mov i j F mx = false := by
          cases h'' : mov i j F mx with
          | false => rfl
          | true => exact absurd h'' hmov_x
        rw [comp_of_not_mov h'] at hmx
        -- x = mx ∈ F and mov x = false with bits j/i gives swap x ∈ F
        have hxF : x ∈ F := hmx ▸ hmxF
        apply Classical.byContradiction; intro hswap
        have : mov i j F x = true := mov_spec.mpr ⟨hxj, hxi, hswap⟩
        rw [← hmx] at this
        rw [h'] at this
        exact Bool.noConfusion this
    · -- i=true, j=false
      cases hax with
      | inl hxa =>
        rw [hxa]; exact hswap_a
      | inr hdisj =>
        exact absurd ⟨hai, hxi⟩ (not_both_of_disj hdisj i)
    · exact absurd (by rw [hxi, hxj]) hbits

theorem rep_disj (hij : i < j) {a x y : Nat}
    (haG : a ∈ F.map (comp i j F)) (_haF : a ∉ F)
    (hxG : x ∈ F.map (comp i j F)) (hyG : y ∈ F.map (comp i j F))
    (_hax : x = a ∨ Disj a x) (_hay : y = a ∨ Disj a y)
    (hxy : Disj x y) (hne : x ≠ y) :
    Disj (rep i j x) (rep i j y) ∧ rep i j x ≠ rep i j y := by
  have hij' : i ≠ j := by omega
  have hdisj : Disj (rep i j x) (rep i j y) := by
    apply disj_of_not_both
    intro k hboth
    by_cases hki : k = i
    · subst hki
      rw [rep_bit_i hij', rep_bit_i hij'] at hboth
      exact not_both_of_disj hxy j hboth
    · by_cases hkj : k = j
      · subst hkj
        rw [rep_bit_j hij', rep_bit_j hij'] at hboth
        exact not_both_of_disj hxy i hboth
      · rw [rep_bit_of_ne hki hkj, rep_bit_of_ne hki hkj] at hboth
        exact not_both_of_disj hxy k hboth
  refine ⟨hdisj, fun heq => ?_⟩
  have hx0 : x = 0 := by
    apply rep_eq_zero hij'
    apply eq_zero_of_disj_self
    rw [← heq] at hdisj
    exact hdisj
  have hy0 : y = 0 := by
    apply rep_eq_zero hij'
    apply eq_zero_of_disj_self
    rw [heq] at hdisj
    exact hdisj
  exact hne (by rw [hx0, hy0])

theorem no5_comp (hij : i < j) (hno5 : No5 F) :
    No5 (F.map (comp i j F)) := by
  intro a b c d e ha hb hc hd he
    hab hac had hae hbc hbd hbe hcd hce hde
    hne_ab hne_ac hne_ad hne_ae hne_bc hne_bd hne_be
    hne_cd hne_ce hne_de
  by_cases haF : a ∈ F
  · by_cases hbF : b ∈ F
    · by_cases hcF : c ∈ F
      · by_cases hdF : d ∈ F
        · by_cases heF : e ∈ F
          · exact hno5 a b c d e haF hbF hcF hdF heF hab hac had hae hbc hbd hbe hcd hce hde hne_ab hne_ac hne_ad hne_ae hne_bc hne_bd hne_be hne_cd hne_ce hne_de
          · -- distinguished e
            have hrel_a : a = e ∨ Disj e a := Or.inr (by unfold Disj at hae ⊢; rw [Nat.and_comm] at hae; exact hae)
            have hrel_b : b = e ∨ Disj e b := Or.inr (by unfold Disj at hbe ⊢; rw [Nat.and_comm] at hbe; exact hbe)
            have hrel_c : c = e ∨ Disj e c := Or.inr (by unfold Disj at hce ⊢; rw [Nat.and_comm] at hce; exact hce)
            have hrel_d : d = e ∨ Disj e d := Or.inr (by unfold Disj at hde ⊢; rw [Nat.and_comm] at hde; exact hde)
            have hrel_e : e = e ∨ Disj e e := Or.inl rfl
            exact hno5 (rep i j a) (rep i j b) (rep i j c) (rep i j d) (rep i j e)
                (rep_mem hij he heF ha hrel_a)
                (rep_mem hij he heF hb hrel_b)
                (rep_mem hij he heF hc hrel_c)
                (rep_mem hij he heF hd hrel_d)
                (rep_mem hij he heF he hrel_e)
                (rep_disj hij he heF ha hb hrel_a hrel_b hab hne_ab).1
                (rep_disj hij he heF ha hc hrel_a hrel_c hac hne_ac).1
                (rep_disj hij he heF ha hd hrel_a hrel_d had hne_ad).1
                (rep_disj hij he heF ha he hrel_a hrel_e hae hne_ae).1
                (rep_disj hij he heF hb hc hrel_b hrel_c hbc hne_bc).1
                (rep_disj hij he heF hb hd hrel_b hrel_d hbd hne_bd).1
                (rep_disj hij he heF hb he hrel_b hrel_e hbe hne_be).1
                (rep_disj hij he heF hc hd hrel_c hrel_d hcd hne_cd).1
                (rep_disj hij he heF hc he hrel_c hrel_e hce hne_ce).1
                (rep_disj hij he heF hd he hrel_d hrel_e hde hne_de).1
                (rep_disj hij he heF ha hb hrel_a hrel_b hab hne_ab).2
                (rep_disj hij he heF ha hc hrel_a hrel_c hac hne_ac).2
                (rep_disj hij he heF ha hd hrel_a hrel_d had hne_ad).2
                (rep_disj hij he heF ha he hrel_a hrel_e hae hne_ae).2
                (rep_disj hij he heF hb hc hrel_b hrel_c hbc hne_bc).2
                (rep_disj hij he heF hb hd hrel_b hrel_d hbd hne_bd).2
                (rep_disj hij he heF hb he hrel_b hrel_e hbe hne_be).2
                (rep_disj hij he heF hc hd hrel_c hrel_d hcd hne_cd).2
                (rep_disj hij he heF hc he hrel_c hrel_e hce hne_ce).2
                (rep_disj hij he heF hd he hrel_d hrel_e hde hne_de).2
        · -- distinguished d
          have hrel_a : a = d ∨ Disj d a := Or.inr (by unfold Disj at had ⊢; rw [Nat.and_comm] at had; exact had)
          have hrel_b : b = d ∨ Disj d b := Or.inr (by unfold Disj at hbd ⊢; rw [Nat.and_comm] at hbd; exact hbd)
          have hrel_c : c = d ∨ Disj d c := Or.inr (by unfold Disj at hcd ⊢; rw [Nat.and_comm] at hcd; exact hcd)
          have hrel_d : d = d ∨ Disj d d := Or.inl rfl
          have hrel_e : e = d ∨ Disj d e := Or.inr hde
          exact hno5 (rep i j a) (rep i j b) (rep i j c) (rep i j d) (rep i j e)
              (rep_mem hij hd hdF ha hrel_a)
              (rep_mem hij hd hdF hb hrel_b)
              (rep_mem hij hd hdF hc hrel_c)
              (rep_mem hij hd hdF hd hrel_d)
              (rep_mem hij hd hdF he hrel_e)
              (rep_disj hij hd hdF ha hb hrel_a hrel_b hab hne_ab).1
              (rep_disj hij hd hdF ha hc hrel_a hrel_c hac hne_ac).1
              (rep_disj hij hd hdF ha hd hrel_a hrel_d had hne_ad).1
              (rep_disj hij hd hdF ha he hrel_a hrel_e hae hne_ae).1
              (rep_disj hij hd hdF hb hc hrel_b hrel_c hbc hne_bc).1
              (rep_disj hij hd hdF hb hd hrel_b hrel_d hbd hne_bd).1
              (rep_disj hij hd hdF hb he hrel_b hrel_e hbe hne_be).1
              (rep_disj hij hd hdF hc hd hrel_c hrel_d hcd hne_cd).1
              (rep_disj hij hd hdF hc he hrel_c hrel_e hce hne_ce).1
              (rep_disj hij hd hdF hd he hrel_d hrel_e hde hne_de).1
              (rep_disj hij hd hdF ha hb hrel_a hrel_b hab hne_ab).2
              (rep_disj hij hd hdF ha hc hrel_a hrel_c hac hne_ac).2
              (rep_disj hij hd hdF ha hd hrel_a hrel_d had hne_ad).2
              (rep_disj hij hd hdF ha he hrel_a hrel_e hae hne_ae).2
              (rep_disj hij hd hdF hb hc hrel_b hrel_c hbc hne_bc).2
              (rep_disj hij hd hdF hb hd hrel_b hrel_d hbd hne_bd).2
              (rep_disj hij hd hdF hb he hrel_b hrel_e hbe hne_be).2
              (rep_disj hij hd hdF hc hd hrel_c hrel_d hcd hne_cd).2
              (rep_disj hij hd hdF hc he hrel_c hrel_e hce hne_ce).2
              (rep_disj hij hd hdF hd he hrel_d hrel_e hde hne_de).2
      · -- distinguished c
        have hrel_a : a = c ∨ Disj c a := Or.inr (by unfold Disj at hac ⊢; rw [Nat.and_comm] at hac; exact hac)
        have hrel_b : b = c ∨ Disj c b := Or.inr (by unfold Disj at hbc ⊢; rw [Nat.and_comm] at hbc; exact hbc)
        have hrel_c : c = c ∨ Disj c c := Or.inl rfl
        have hrel_d : d = c ∨ Disj c d := Or.inr hcd
        have hrel_e : e = c ∨ Disj c e := Or.inr hce
        exact hno5 (rep i j a) (rep i j b) (rep i j c) (rep i j d) (rep i j e)
            (rep_mem hij hc hcF ha hrel_a)
            (rep_mem hij hc hcF hb hrel_b)
            (rep_mem hij hc hcF hc hrel_c)
            (rep_mem hij hc hcF hd hrel_d)
            (rep_mem hij hc hcF he hrel_e)
            (rep_disj hij hc hcF ha hb hrel_a hrel_b hab hne_ab).1
            (rep_disj hij hc hcF ha hc hrel_a hrel_c hac hne_ac).1
            (rep_disj hij hc hcF ha hd hrel_a hrel_d had hne_ad).1
            (rep_disj hij hc hcF ha he hrel_a hrel_e hae hne_ae).1
            (rep_disj hij hc hcF hb hc hrel_b hrel_c hbc hne_bc).1
            (rep_disj hij hc hcF hb hd hrel_b hrel_d hbd hne_bd).1
            (rep_disj hij hc hcF hb he hrel_b hrel_e hbe hne_be).1
            (rep_disj hij hc hcF hc hd hrel_c hrel_d hcd hne_cd).1
            (rep_disj hij hc hcF hc he hrel_c hrel_e hce hne_ce).1
            (rep_disj hij hc hcF hd he hrel_d hrel_e hde hne_de).1
            (rep_disj hij hc hcF ha hb hrel_a hrel_b hab hne_ab).2
            (rep_disj hij hc hcF ha hc hrel_a hrel_c hac hne_ac).2
            (rep_disj hij hc hcF ha hd hrel_a hrel_d had hne_ad).2
            (rep_disj hij hc hcF ha he hrel_a hrel_e hae hne_ae).2
            (rep_disj hij hc hcF hb hc hrel_b hrel_c hbc hne_bc).2
            (rep_disj hij hc hcF hb hd hrel_b hrel_d hbd hne_bd).2
            (rep_disj hij hc hcF hb he hrel_b hrel_e hbe hne_be).2
            (rep_disj hij hc hcF hc hd hrel_c hrel_d hcd hne_cd).2
            (rep_disj hij hc hcF hc he hrel_c hrel_e hce hne_ce).2
            (rep_disj hij hc hcF hd he hrel_d hrel_e hde hne_de).2
    · -- distinguished b
      have hrel_a : a = b ∨ Disj b a := Or.inr (by unfold Disj at hab ⊢; rw [Nat.and_comm] at hab; exact hab)
      have hrel_b : b = b ∨ Disj b b := Or.inl rfl
      have hrel_c : c = b ∨ Disj b c := Or.inr hbc
      have hrel_d : d = b ∨ Disj b d := Or.inr hbd
      have hrel_e : e = b ∨ Disj b e := Or.inr hbe
      exact hno5 (rep i j a) (rep i j b) (rep i j c) (rep i j d) (rep i j e)
          (rep_mem hij hb hbF ha hrel_a)
          (rep_mem hij hb hbF hb hrel_b)
          (rep_mem hij hb hbF hc hrel_c)
          (rep_mem hij hb hbF hd hrel_d)
          (rep_mem hij hb hbF he hrel_e)
          (rep_disj hij hb hbF ha hb hrel_a hrel_b hab hne_ab).1
          (rep_disj hij hb hbF ha hc hrel_a hrel_c hac hne_ac).1
          (rep_disj hij hb hbF ha hd hrel_a hrel_d had hne_ad).1
          (rep_disj hij hb hbF ha he hrel_a hrel_e hae hne_ae).1
          (rep_disj hij hb hbF hb hc hrel_b hrel_c hbc hne_bc).1
          (rep_disj hij hb hbF hb hd hrel_b hrel_d hbd hne_bd).1
          (rep_disj hij hb hbF hb he hrel_b hrel_e hbe hne_be).1
          (rep_disj hij hb hbF hc hd hrel_c hrel_d hcd hne_cd).1
          (rep_disj hij hb hbF hc he hrel_c hrel_e hce hne_ce).1
          (rep_disj hij hb hbF hd he hrel_d hrel_e hde hne_de).1
          (rep_disj hij hb hbF ha hb hrel_a hrel_b hab hne_ab).2
          (rep_disj hij hb hbF ha hc hrel_a hrel_c hac hne_ac).2
          (rep_disj hij hb hbF ha hd hrel_a hrel_d had hne_ad).2
          (rep_disj hij hb hbF ha he hrel_a hrel_e hae hne_ae).2
          (rep_disj hij hb hbF hb hc hrel_b hrel_c hbc hne_bc).2
          (rep_disj hij hb hbF hb hd hrel_b hrel_d hbd hne_bd).2
          (rep_disj hij hb hbF hb he hrel_b hrel_e hbe hne_be).2
          (rep_disj hij hb hbF hc hd hrel_c hrel_d hcd hne_cd).2
          (rep_disj hij hb hbF hc he hrel_c hrel_e hce hne_ce).2
          (rep_disj hij hb hbF hd he hrel_d hrel_e hde hne_de).2
  · -- distinguished a
    have hrel_a : a = a ∨ Disj a a := Or.inl rfl
    have hrel_b : b = a ∨ Disj a b := Or.inr hab
    have hrel_c : c = a ∨ Disj a c := Or.inr hac
    have hrel_d : d = a ∨ Disj a d := Or.inr had
    have hrel_e : e = a ∨ Disj a e := Or.inr hae
    exact hno5 (rep i j a) (rep i j b) (rep i j c) (rep i j d) (rep i j e)
        (rep_mem hij ha haF ha hrel_a)
        (rep_mem hij ha haF hb hrel_b)
        (rep_mem hij ha haF hc hrel_c)
        (rep_mem hij ha haF hd hrel_d)
        (rep_mem hij ha haF he hrel_e)
        (rep_disj hij ha haF ha hb hrel_a hrel_b hab hne_ab).1
        (rep_disj hij ha haF ha hc hrel_a hrel_c hac hne_ac).1
        (rep_disj hij ha haF ha hd hrel_a hrel_d had hne_ad).1
        (rep_disj hij ha haF ha he hrel_a hrel_e hae hne_ae).1
        (rep_disj hij ha haF hb hc hrel_b hrel_c hbc hne_bc).1
        (rep_disj hij ha haF hb hd hrel_b hrel_d hbd hne_bd).1
        (rep_disj hij ha haF hb he hrel_b hrel_e hbe hne_be).1
        (rep_disj hij ha haF hc hd hrel_c hrel_d hcd hne_cd).1
        (rep_disj hij ha haF hc he hrel_c hrel_e hce hne_ce).1
        (rep_disj hij ha haF hd he hrel_d hrel_e hde hne_de).1
        (rep_disj hij ha haF ha hb hrel_a hrel_b hab hne_ab).2
        (rep_disj hij ha haF ha hc hrel_a hrel_c hac hne_ac).2
        (rep_disj hij ha haF ha hd hrel_a hrel_d had hne_ad).2
        (rep_disj hij ha haF ha he hrel_a hrel_e hae hne_ae).2
        (rep_disj hij ha haF hb hc hrel_b hrel_c hbc hne_bc).2
        (rep_disj hij ha haF hb hd hrel_b hrel_d hbd hne_bd).2
        (rep_disj hij ha haF hb he hrel_b hrel_e hbe hne_be).2
        (rep_disj hij ha haF hc hd hrel_c hrel_d hcd hne_cd).2
        (rep_disj hij ha haF hc he hrel_c hrel_e hce hne_ce).2
        (rep_disj hij ha haF hd he hrel_d hrel_e hde hne_de).2

end Compression

def totalCWt (n : Nat) (F : List Nat) : Nat := (F.map (cwt n)).sum

theorem shifted_exists_aux :
    ∀ W : Nat, ∀ F : List Nat, totalCWt n F = W →
      F.Nodup → (∀ m ∈ F, m < 2 ^ n) → No5 F → 0 ∉ F →
      ∃ G : List Nat, G.Nodup ∧ (∀ m ∈ G, m < 2 ^ n) ∧ No5 G ∧
        Shifted n G ∧ 0 ∉ G ∧ G.length = F.length := by
  intro W
  induction W using Nat.strongRecOn with
  | _ W ih =>
    intro F hW hnd hlt hno5 h0
    by_cases hshift : Shifted n F
    · exact ⟨F, hnd, hlt, hno5, hshift, h0, rfl⟩
    · -- extract a violating triple
      have hex : ∃ m, m ∈ F ∧ ∃ i j, i < j ∧ j < n ∧
          Nat.testBit m j = true ∧ Nat.testBit m i = false ∧
          swap i j m ∉ F := by
        apply Classical.byContradiction; intro hcon
        apply hshift
        intro m hm i j hij hjn hbitj hbiti
        apply Classical.byContradiction; intro hnot
        exact hcon ⟨m, hm, i, j, hij, hjn, hbitj, hbiti, hnot⟩
      obtain ⟨m, hmF, i, j, hij, hjn, hbitj, hbiti, hnot⟩ := hex
      have hmov_m : mov i j F m = true :=
        mov_spec.mpr ⟨hbitj, hbiti, hnot⟩
      have hGnd : (F.map (comp i j F)).Nodup :=
        nodup_map_on hnd (fun a ha b hb hab => comp_injOn a b ha hb hab)
      have hGlt : ∀ x ∈ F.map (comp i j F), x < 2 ^ n := by
        intro x hx
        obtain ⟨y, hyF, hy⟩ := List.mem_map.mp hx
        rw [← hy]
        exact comp_lt (by omega) hjn hlt hyF
      have hGno5 : No5 (F.map (comp i j F)) := no5_comp hij hno5
      have hG0 : 0 ∉ F.map (comp i j F) := by
        intro hx
        obtain ⟨y, hyF, hy⟩ := List.mem_map.mp hx
        have hy0 : y ≠ 0 := fun h => h0 (h ▸ hyF)
        exact comp_ne_zero hij hy0 hy
      have hGlen : (F.map (comp i j F)).length = F.length :=
        List.length_map _
      have hwt_lt : totalCWt n (F.map (comp i j F)) < totalCWt n F := by
        unfold totalCWt
        rw [List.map_map]
        apply sum_lt_sum (m := m)
        · intro x _
          exact cwt_comp_le hij hjn x
        · exact hmF
        · exact cwt_comp_lt_of_mov hij hjn hmov_m
      obtain ⟨H, hHnd, hHlt, hHno5, hHshift, hH0, hHlen⟩ :=
        ih (totalCWt n (F.map (comp i j F))) (by omega)
          (F.map (comp i j F)) rfl hGnd hGlt hGno5 hG0
      exact ⟨H, hHnd, hHlt, hHno5, hHshift, hH0, by rw [hHlen, hGlen]⟩

/-- Shifting existence, preserving `0 ∉ F`. -/
theorem shifted_exists (F : List Nat) (hnd : F.Nodup)
    (hlt : ∀ m ∈ F, m < 2 ^ n) (hno5 : No5 F) (h0 : 0 ∉ F) :
    ∃ G : List Nat, G.Nodup ∧ (∀ m ∈ G, m < 2 ^ n) ∧ No5 G ∧
      Shifted n G ∧ 0 ∉ G ∧ G.length = F.length :=
  shifted_exists_aux (totalCWt n F) F rfl hnd hlt hno5 h0

/-! ## Replacing `0` and upward closure -/

theorem no5_cons_erase_zero {F : List Nat} {B : Nat}
    (hnd : F.Nodup) (hno5 : No5 F) (h0 : 0 ∈ F) :
    No5 (B :: F.erase 0) := by
  intro a b c d e ha hb hc hd he
    hab hac had hae hbc hbd hbe hcd hce hde
    hne_ab hne_ac hne_ad hne_ae hne_bc hne_bd hne_be
    hne_cd hne_ce hne_de
  have hmem : ∀ x ∈ B :: F.erase 0, x = B ∨ (x ≠ 0 ∧ x ∈ F) := by
    intro x hx
    cases List.mem_cons.mp hx with
    | inl h => exact Or.inl h
    | inr h =>
        have h' := hnd.mem_erase_iff.mp h
        exact Or.inr ⟨h'.1, h'.2⟩
  have ha' := hmem a ha
  have hb' := hmem b hb
  have hc' := hmem c hc
  have hd' := hmem d hd
  have he' := hmem e he
  by_cases haB : a = B
  · -- a is the replacement mask
    have hbne : b ≠ B := fun h => hne_ab (by rw [h, haB])
    have hb0 : b ≠ 0 := by
      cases hb' with
      | inl h => exact absurd h hbne
      | inr h => exact h.1
    have hbF : b ∈ F := by
      cases hb' with
      | inl h => exact absurd h hbne
      | inr h => exact h.2
    have hcne : c ≠ B := fun h => hne_ac (by rw [h, haB])
    have hc0 : c ≠ 0 := by
      cases hc' with
      | inl h => exact absurd h hcne
      | inr h => exact h.1
    have hcF : c ∈ F := by
      cases hc' with
      | inl h => exact absurd h hcne
      | inr h => exact h.2
    have hdne : d ≠ B := fun h => hne_ad (by rw [h, haB])
    have hd0 : d ≠ 0 := by
      cases hd' with
      | inl h => exact absurd h hdne
      | inr h => exact h.1
    have hdF : d ∈ F := by
      cases hd' with
      | inl h => exact absurd h hdne
      | inr h => exact h.2
    have hene : e ≠ B := fun h => hne_ae (by rw [h, haB])
    have he0 : e ≠ 0 := by
      cases he' with
      | inl h => exact absurd h hene
      | inr h => exact h.1
    have heF : e ∈ F := by
      cases he' with
      | inl h => exact absurd h hene
      | inr h => exact h.2
    exact hno5 0 b c d e h0 hbF hcF hdF heF
      (by simp [Disj]) (by simp [Disj]) (by simp [Disj]) (by simp [Disj]) hbc hbd hbe hcd hce hde
      (Ne.symm hb0) (Ne.symm hc0) (Ne.symm hd0) (Ne.symm he0) hne_bc hne_bd hne_be hne_cd hne_ce hne_de
  · by_cases hbB : b = B
    · -- b is the replacement mask
      have hane : a ≠ B := fun h => hne_ab (by rw [h, hbB])
      have ha0 : a ≠ 0 := by
        cases ha' with
        | inl h => exact absurd h hane
        | inr h => exact h.1
      have haF : a ∈ F := by
        cases ha' with
        | inl h => exact absurd h hane
        | inr h => exact h.2
      have hcne : c ≠ B := fun h => hne_bc (by rw [h, hbB])
      have hc0 : c ≠ 0 := by
        cases hc' with
        | inl h => exact absurd h hcne
        | inr h => exact h.1
      have hcF : c ∈ F := by
        cases hc' with
        | inl h => exact absurd h hcne
        | inr h => exact h.2
      have hdne : d ≠ B := fun h => hne_bd (by rw [h, hbB])
      have hd0 : d ≠ 0 := by
        cases hd' with
        | inl h => exact absurd h hdne
        | inr h => exact h.1
      have hdF : d ∈ F := by
        cases hd' with
        | inl h => exact absurd h hdne
        | inr h => exact h.2
      have hene : e ≠ B := fun h => hne_be (by rw [h, hbB])
      have he0 : e ≠ 0 := by
        cases he' with
        | inl h => exact absurd h hene
        | inr h => exact h.1
      have heF : e ∈ F := by
        cases he' with
        | inl h => exact absurd h hene
        | inr h => exact h.2
      exact hno5 0 a c d e h0 haF hcF hdF heF
        (by simp [Disj]) (by simp [Disj]) (by simp [Disj]) (by simp [Disj]) hac had hae hcd hce hde
        (Ne.symm ha0) (Ne.symm hc0) (Ne.symm hd0) (Ne.symm he0) hne_ac hne_ad hne_ae hne_cd hne_ce hne_de
    · by_cases hcB : c = B
      · -- c is the replacement mask
        have hane : a ≠ B := fun h => hne_ac (by rw [h, hcB])
        have ha0 : a ≠ 0 := by
          cases ha' with
          | inl h => exact absurd h hane
          | inr h => exact h.1
        have haF : a ∈ F := by
          cases ha' with
          | inl h => exact absurd h hane
          | inr h => exact h.2
        have hbne : b ≠ B := fun h => hne_bc (by rw [h, hcB])
        have hb0 : b ≠ 0 := by
          cases hb' with
          | inl h => exact absurd h hbne
          | inr h => exact h.1
        have hbF : b ∈ F := by
          cases hb' with
          | inl h => exact absurd h hbne
          | inr h => exact h.2
        have hdne : d ≠ B := fun h => hne_cd (by rw [h, hcB])
        have hd0 : d ≠ 0 := by
          cases hd' with
          | inl h => exact absurd h hdne
          | inr h => exact h.1
        have hdF : d ∈ F := by
          cases hd' with
          | inl h => exact absurd h hdne
          | inr h => exact h.2
        have hene : e ≠ B := fun h => hne_ce (by rw [h, hcB])
        have he0 : e ≠ 0 := by
          cases he' with
          | inl h => exact absurd h hene
          | inr h => exact h.1
        have heF : e ∈ F := by
          cases he' with
          | inl h => exact absurd h hene
          | inr h => exact h.2
        exact hno5 0 a b d e h0 haF hbF hdF heF
          (by simp [Disj]) (by simp [Disj]) (by simp [Disj]) (by simp [Disj]) hab had hae hbd hbe hde
          (Ne.symm ha0) (Ne.symm hb0) (Ne.symm hd0) (Ne.symm he0) hne_ab hne_ad hne_ae hne_bd hne_be hne_de
      · by_cases hdB : d = B
        · -- d is the replacement mask
          have hane : a ≠ B := fun h => hne_ad (by rw [h, hdB])
          have ha0 : a ≠ 0 := by
            cases ha' with
            | inl h => exact absurd h hane
            | inr h => exact h.1
          have haF : a ∈ F := by
            cases ha' with
            | inl h => exact absurd h hane
            | inr h => exact h.2
          have hbne : b ≠ B := fun h => hne_bd (by rw [h, hdB])
          have hb0 : b ≠ 0 := by
            cases hb' with
            | inl h => exact absurd h hbne
            | inr h => exact h.1
          have hbF : b ∈ F := by
            cases hb' with
            | inl h => exact absurd h hbne
            | inr h => exact h.2
          have hcne : c ≠ B := fun h => hne_cd (by rw [h, hdB])
          have hc0 : c ≠ 0 := by
            cases hc' with
            | inl h => exact absurd h hcne
            | inr h => exact h.1
          have hcF : c ∈ F := by
            cases hc' with
            | inl h => exact absurd h hcne
            | inr h => exact h.2
          have hene : e ≠ B := fun h => hne_de (by rw [h, hdB])
          have he0 : e ≠ 0 := by
            cases he' with
            | inl h => exact absurd h hene
            | inr h => exact h.1
          have heF : e ∈ F := by
            cases he' with
            | inl h => exact absurd h hene
            | inr h => exact h.2
          exact hno5 0 a b c e h0 haF hbF hcF heF
            (by simp [Disj]) (by simp [Disj]) (by simp [Disj]) (by simp [Disj]) hab hac hae hbc hbe hce
            (Ne.symm ha0) (Ne.symm hb0) (Ne.symm hc0) (Ne.symm he0) hne_ab hne_ac hne_ae hne_bc hne_be hne_ce
        · by_cases heB : e = B
          · -- e is the replacement mask
            have hane : a ≠ B := fun h => hne_ae (by rw [h, heB])
            have ha0 : a ≠ 0 := by
              cases ha' with
              | inl h => exact absurd h hane
              | inr h => exact h.1
            have haF : a ∈ F := by
              cases ha' with
              | inl h => exact absurd h hane
              | inr h => exact h.2
            have hbne : b ≠ B := fun h => hne_be (by rw [h, heB])
            have hb0 : b ≠ 0 := by
              cases hb' with
              | inl h => exact absurd h hbne
              | inr h => exact h.1
            have hbF : b ∈ F := by
              cases hb' with
              | inl h => exact absurd h hbne
              | inr h => exact h.2
            have hcne : c ≠ B := fun h => hne_ce (by rw [h, heB])
            have hc0 : c ≠ 0 := by
              cases hc' with
              | inl h => exact absurd h hcne
              | inr h => exact h.1
            have hcF : c ∈ F := by
              cases hc' with
              | inl h => exact absurd h hcne
              | inr h => exact h.2
            have hdne : d ≠ B := fun h => hne_de (by rw [h, heB])
            have hd0 : d ≠ 0 := by
              cases hd' with
              | inl h => exact absurd h hdne
              | inr h => exact h.1
            have hdF : d ∈ F := by
              cases hd' with
              | inl h => exact absurd h hdne
              | inr h => exact h.2
            exact hno5 0 a b c d h0 haF hbF hcF hdF
              (by simp [Disj]) (by simp [Disj]) (by simp [Disj]) (by simp [Disj]) hab hac had hbc hbd hcd
              (Ne.symm ha0) (Ne.symm hb0) (Ne.symm hc0) (Ne.symm hd0) hne_ab hne_ac hne_ad hne_bc hne_bd hne_cd
          · have haF : a ∈ F := by
              cases ha' with
              | inl h => exact absurd h haB
              | inr h => exact h.2
            have hbF : b ∈ F := by
              cases hb' with
              | inl h => exact absurd h hbB
              | inr h => exact h.2
            have hcF : c ∈ F := by
              cases hc' with
              | inl h => exact absurd h hcB
              | inr h => exact h.2
            have hdF : d ∈ F := by
              cases hd' with
              | inl h => exact absurd h hdB
              | inr h => exact h.2
            have heF : e ∈ F := by
              cases he' with
              | inl h => exact absurd h heB
              | inr h => exact h.2
            exact hno5 a b c d e haF hbF hcF hdF heF hab hac had hae hbc hbd hbe hcd hce hde hne_ab hne_ac hne_ad hne_ae hne_bc hne_bd hne_be hne_cd hne_ce hne_de

/-- If `0 ∈ F`, replace it by an absent nonzero mask `B` (one must
exist, else five singletons violate `No5`): same size, still `No5`
(any 5-matching using `B` gives a 4-matching in `F`, which with `0`
violates `No5 F`), and now `0 ∉ F₁`. -/
theorem exists_no_zero_of_no5 (hn : 5 ≤ n) (F : List Nat) (hnd : F.Nodup)
    (hlt : ∀ m ∈ F, m < 2 ^ n) (hno5 : No5 F) :
    ∃ F₁ : List Nat, F₁.Nodup ∧ (∀ m ∈ F₁, m < 2 ^ n) ∧ No5 F₁ ∧
      0 ∉ F₁ ∧ F₁.length = F.length := by
  by_cases h0 : 0 ∈ F
  · by_cases hex : ∃ B, B < 2 ^ n ∧ B ≠ 0 ∧ B ∉ F
    · obtain ⟨B, hBlt, hB0, hBF⟩ := hex
      refine ⟨B :: F.erase 0, ?_, ?_, no5_cons_erase_zero hnd hno5 h0, ?_, ?_⟩
      · rw [List.nodup_cons]
        exact ⟨fun h => hBF (List.mem_of_mem_erase h),
          List.Nodup.erase 0 hnd⟩
      · intro x hx
        cases List.mem_cons.mp hx with
        | inl h => rw [h]; exact hBlt
        | inr h => exact hlt x (List.mem_of_mem_erase h)
      · intro hx
        cases List.mem_cons.mp hx with
        | inl h => exact hB0 h.symm
        | inr h => exact (hnd.mem_erase_iff.mp h).1 rfl
      · have hlen : (F.erase 0).length = F.length - 1 :=
          List.length_erase_of_mem h0
        have hpos : 0 < F.length := by
          cases F with
          | nil => simp at h0
          | cons a F => simp
        simp only [List.length_cons]
        omega
    · exfalso
      have hmem : ∀ B, B < 2 ^ n → B ≠ 0 → B ∈ F := by
        intro B hBlt hB0
        apply Classical.byContradiction
        intro hBF
        exact hex ⟨B, hBlt, hB0, hBF⟩
      have h32 : (32 : Nat) ≤ 2 ^ n := by
        have h : (2 : Nat) ^ 5 ≤ 2 ^ n :=
          Nat.pow_le_pow_right (by decide) hn
        omega
      exact hno5 1 2 4 8 16
        (hmem 1 (by omega) (by decide)) (hmem 2 (by omega) (by decide))
        (hmem 4 (by omega) (by decide)) (hmem 8 (by omega) (by decide))
        (hmem 16 (by omega) (by decide))
        (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
        (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact ⟨F, hnd, hlt, hno5, h0, rfl⟩

/-- Upward closure within the n-bit masks. -/
def upsetClosure (n : Nat) (G : List Nat) : List Nat :=
  (List.range (2 ^ n)).filter
    (fun B => decide (∃ A ∈ G, A &&& B = A))

theorem mem_upsetClosure {G : List Nat} {B : Nat} :
    B ∈ upsetClosure n G ↔ B < 2 ^ n ∧ ∃ A ∈ G, Sub A B := by
  simp only [upsetClosure, List.mem_filter, List.mem_range,
    decide_eq_true_eq, Sub]

theorem upsetClosure_nodup (G : List Nat) : (upsetClosure n G).Nodup :=
  nodup_filter_of_nodup List.nodup_range

theorem subset_upsetClosure {G : List Nat}
    (hlt : ∀ m ∈ G, m < 2 ^ n) : ∀ m ∈ G, m ∈ upsetClosure n G := by
  intro m hm
  rw [mem_upsetClosure]
  exact ⟨hlt m hm, m, hm, by unfold Sub; exact Nat.and_self m⟩

theorem length_le_upsetClosure {G : List Nat}
    (hnd : G.Nodup) (hlt : ∀ m ∈ G, m < 2 ^ n) :
    G.length ≤ (upsetClosure n G).length :=
  List.Nodup.length_le_of_subset hnd (subset_upsetClosure hlt)

theorem sub_trans {a b c : Nat} (hab : Sub a b) (hbc : Sub b c) :
    Sub a c := by
  unfold Sub at hab hbc ⊢
  calc a &&& c = (a &&& b) &&& c := by rw [hab]
    _ = a &&& (b &&& c) := Nat.and_assoc a b c
    _ = a := by rw [hbc, hab]

theorem upsetClosure_upset (G : List Nat) : Upset n (upsetClosure n G) := by
  intro B hB C hClt hBC
  obtain ⟨-, A, hAG, hAB⟩ := mem_upsetClosure.mp hB
  rw [mem_upsetClosure]
  exact ⟨hClt, A, hAG, sub_trans hAB hBC⟩

theorem testBit_of_sub {a b k : Nat} (h : Sub a b)
    (ha : Nat.testBit a k = true) : Nat.testBit b k = true := by
  have h1 : Nat.testBit (a &&& b) k = true := by
    unfold Sub at h
    rw [h]; exact ha
  rw [Nat.testBit_and] at h1
  simp only [Bool.and_eq_true] at h1
  exact h1.2

theorem sub_of_testBit {a b : Nat}
    (h : ∀ k, Nat.testBit a k = true → Nat.testBit b k = true) :
    Sub a b := by
  unfold Sub
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and]
  cases ha : Nat.testBit a k with
  | false => rfl
  | true =>
      have hb := h k ha
      rw [hb]
      rfl

theorem upsetClosure_shifted {G : List Nat} (hshift : Shifted n G) :
    Shifted n (upsetClosure n G) := by
  intro B hB i j hij hjn hbj hbi
  obtain ⟨hBlt, A, hAG, hAB⟩ := mem_upsetClosure.mp hB
  rw [mem_upsetClosure]
  refine ⟨swap_lt (by omega) hjn hBlt, ?_⟩
  by_cases hAj : Nat.testBit A j = true
  · -- shift the witness `A` down as well
    have hAi : Nat.testBit A i = false := by
      cases hai : Nat.testBit A i with
      | false => rfl
      | true =>
          have := testBit_of_sub hAB hai
          rw [hbi] at this
          exact Bool.noConfusion this
    refine ⟨swap i j A, hshift A hAG i j hij hjn hAj hAi, ?_⟩
    apply sub_of_testBit
    intro k hk
    show Nat.testBit (swap i j B) k = true
    by_cases hki : k = i
    · subst hki
      rw [testBit_swap_i (by omega), hbi]
      rfl
    · by_cases hkj : k = j
      · subst hkj
        rw [testBit_swap_j (by omega), hAj] at hk
        exact Bool.noConfusion hk
      · have hkA : Nat.testBit A k = true := by
          have h := @testBit_swap_of_ne i j A k (by omega) (by omega)
          rw [h] at hk
          exact hk
        have hkB : Nat.testBit B k = true := testBit_of_sub hAB hkA
        have h := @testBit_swap_of_ne i j B k (by omega) (by omega)
        rw [h]
        exact hkB
  · -- `j ∉ A`, so `A` itself is still a subset of the shifted `B`
    have hAj' : Nat.testBit A j = false := by
      cases h : Nat.testBit A j with
      | false => rfl
      | true => exact absurd h hAj
    refine ⟨A, hAG, ?_⟩
    apply sub_of_testBit
    intro k hk
    show Nat.testBit (swap i j B) k = true
    by_cases hki : k = i
    · subst hki
      rw [testBit_swap_i (by omega), hbi]
      rfl
    · by_cases hkj : k = j
      · subst hkj
        rw [hAj'] at hk
        exact Bool.noConfusion hk
      · have hkB : Nat.testBit B k = true := testBit_of_sub hAB hk
        have h := @testBit_swap_of_ne i j B k (by omega) (by omega)
        rw [h]
        exact hkB

theorem upsetClosure_no5 {G : List Nat} (hno5 : No5 G) (h0 : 0 ∉ G) :
    No5 (upsetClosure n G) := by
  intro B1 B2 B3 B4 B5 hB1 hB2 hB3 hB4 hB5
    h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
    hne12 hne13 hne14 hne15 hne23 hne24 hne25 hne34 hne35 hne45
  obtain ⟨-, A1, hA1, hsub1⟩ := mem_upsetClosure.mp hB1
  obtain ⟨-, A2, hA2, hsub2⟩ := mem_upsetClosure.mp hB2
  obtain ⟨-, A3, hA3, hsub3⟩ := mem_upsetClosure.mp hB3
  obtain ⟨-, A4, hA4, hsub4⟩ := mem_upsetClosure.mp hB4
  obtain ⟨-, A5, hA5, hsub5⟩ := mem_upsetClosure.mp hB5
  have hdisj : ∀ {X Y a b : Nat}, Sub a X → Sub b Y → Disj X Y →
      Disj a b := by
    intro X Y a b ha hb hXY
    apply disj_of_not_both
    intro k hk
    exact not_both_of_disj hXY k
      ⟨testBit_of_sub ha hk.1, testBit_of_sub hb hk.2⟩
  have hne : ∀ {a b : Nat}, a ∈ G → Disj a b → a ≠ b := by
    intro a b ha hab heq
    apply h0
    have ha0 : a = 0 := by
      apply eq_zero_of_disj_self
      rw [← heq] at hab
      exact hab
    rw [ha0] at ha
    exact ha
  exact hno5 A1 A2 A3 A4 A5 hA1 hA2 hA3 hA4 hA5
    (hdisj hsub1 hsub2 h12) (hdisj hsub1 hsub3 h13)
    (hdisj hsub1 hsub4 h14) (hdisj hsub1 hsub5 h15)
    (hdisj hsub2 hsub3 h23) (hdisj hsub2 hsub4 h24)
    (hdisj hsub2 hsub5 h25)
    (hdisj hsub3 hsub4 h34) (hdisj hsub3 hsub5 h35)
    (hdisj hsub4 hsub5 h45)
    (hne hA1 (hdisj hsub1 hsub2 h12))
    (hne hA1 (hdisj hsub1 hsub3 h13))
    (hne hA1 (hdisj hsub1 hsub4 h14))
    (hne hA1 (hdisj hsub1 hsub5 h15))
    (hne hA2 (hdisj hsub2 hsub3 h23))
    (hne hA2 (hdisj hsub2 hsub4 h24))
    (hne hA2 (hdisj hsub2 hsub5 h25))
    (hne hA3 (hdisj hsub3 hsub4 h34))
    (hne hA3 (hdisj hsub3 hsub5 h35))
    (hne hA4 (hdisj hsub4 hsub5 h45))

/-- **Compression existence.**  Every no-5-matching family has a
shifted, upset, no-5-matching family at least as large: replace `0`
if present, shift by (i,j)-compression, then take upward closure
(which preserves shiftedness, and preserves `No5` because the
witnesses are nonzero, hence distinct when disjoint). -/
theorem compression_exists (hn : 5 ≤ n) (F : List Nat) (hnd : F.Nodup)
    (hlt : ∀ m ∈ F, m < 2 ^ n) (hno5 : No5 F) :
    ∃ G : List Nat, G.Nodup ∧ (∀ m ∈ G, m < 2 ^ n) ∧ No5 G ∧
      Shifted n G ∧ Upset n G ∧ F.length ≤ G.length := by
  obtain ⟨F₁, hF₁nd, hF₁lt, hF₁no5, hF₁0, hF₁len⟩ :=
    exists_no_zero_of_no5 hn F hnd hlt hno5
  obtain ⟨G, hGnd, hGlt, hGno5, hGshift, hG0, hGlen⟩ :=
    shifted_exists F₁ hF₁nd hF₁lt hF₁no5 hF₁0
  refine ⟨upsetClosure n G, upsetClosure_nodup G, ?_,
    upsetClosure_no5 hGno5 hG0, upsetClosure_shifted hGshift,
    upsetClosure_upset G, ?_⟩
  · intro x hx
    exact (mem_upsetClosure.mp hx).1
  · have h1 : F.length = G.length := by rw [← hF₁len, ← hGlen]
    rw [h1]
    exact length_le_upsetClosure hGnd hGlt


/-- **The s=5 ladder.**  Every rung `n = 5m+1`, `m >= 1` (open
rungs `m >= 4` included) reduces to shifted upset families. -/
theorem compression_exists_5m1 {m : Nat} (hm : 1 ≤ m)
    (F : List Nat) (hnd : F.Nodup)
    (hlt : ∀ x ∈ F, x < 2 ^ (5 * m + 1)) (hno5 : No5 F) :
    ∃ G : List Nat, G.Nodup ∧ (∀ x ∈ G, x < 2 ^ (5 * m + 1)) ∧
      No5 G ∧ Shifted (5 * m + 1) G ∧ Upset (5 * m + 1) G ∧
      F.length ≤ G.length :=
  compression_exists (n := 5 * m + 1) (by omega) F hnd hlt hno5

/-! ## General-m partition-packet spine -/

/-- Pascal binomial. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- **Packet omission bound (general m).**  From the packet
averaging interface `(m+1)*om1 + 4*(4m+1)*om >= (m+1)*C(5m+1,m+1)`
(block sizes `(m+1,m,m,m,m)`; coefficient ratio
`4*(4m+1)/(m+1)`, total packets per fixed `(m+1)`-block
`C(5m+1,m+1)`), layers `m,m+1` together omit enough that
`(16m+4) * (om + om1) >= (m+1) * C(5m+1,m+1)`. -/
theorem packet_omission_bound {m om om1 : Nat}
    (hpacket : (m + 1) * binom (5 * m + 1) (m + 1)
      ≤ (m + 1) * om1 + 4 * (4 * m + 1) * om) :
    (m + 1) * binom (5 * m + 1) (m + 1) ≤ (16 * m + 4) * (om + om1) := by
  have h1 : (m + 1) * om1 ≤ (16 * m + 4) * om1 :=
    Nat.mul_le_mul_right om1 (by omega)
  have h2 : 4 * (4 * m + 1) * om = (16 * m + 4) * om := by
    rw [show 4 * (4 * m + 1) = 16 * m + 4 by omega]
  have h3 : (16 * m + 4) * om + (16 * m + 4) * om1
      = (16 * m + 4) * (om + om1) := (Nat.mul_add _ _ _).symm
  omega

/-- Recovery of the m=3 packet inequality constants:
`C(16,4) = 1820` and ratio `4*(4*3+1)/(3+1) = 13`. -/
theorem packet_m3 : binom 16 4 = 1820 ∧ 4 * (4 * 3 + 1) = 4 * 13 := by
  decide

/-- **Falsifier / boundary at m=3.**  `om=139, om1=0` violates the
packet interface; `om=140` saturates the layer bound
`(16*3+4)*140 = 4*1820`.  Constants load-bearing. -/
theorem packet_boundary_m3 :
    ¬ ((3 + 1) * binom 16 4 ≤ (3 + 1) * 0 + 4 * (4 * 3 + 1) * 139) ∧
    (16 * 3 + 4) * 140 = (3 + 1) * binom 16 4 := by decide

/-- Candidate `P` omission profile in layers m,m+1 is
`(C(5m-2,m), 0)`; it satisfies the packet interface at the
certified rungs m=1..4 (finite controls; general proof is the
binomial-inequality wall, checked computationally to m=8). -/
theorem packet_candidate_controls :
    (∀ m ∈ [1, 2, 3, 4],
      (m + 1) * binom (5 * m + 1) (m + 1)
        ≤ 4 * (4 * m + 1) * binom (5 * m - 2) m) := by decide

#print axioms compression_exists
#print axioms compression_exists_5m1
#print axioms packet_omission_bound
#print axioms packet_boundary_m3

end KleitmanS5General
