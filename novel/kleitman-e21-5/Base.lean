/- Adapted from Svyable/500 novel/kleitman-e16-5/CertDefs.lean. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace K21
/-- Popcount, as the number of set bits among positions `0..20`. -/
def pc (m : Nat) : Nat :=
  ((List.range 21).filter (fun k => Nat.testBit m k)).length

theorem pc_eq_sum (m : Nat) :
    pc m = ((List.range 21).map
      (fun k => if Nat.testBit m k then 1 else 0)).sum := by
  unfold pc
  have gen : ∀ l : List Nat,
      (l.filter (fun k => Nat.testBit m k)).length =
        (l.map (fun k => if Nat.testBit m k then 1 else 0)).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
        by_cases ha : Nat.testBit m a = true
        · simp [List.filter, ha, ih]; omega
        · have ha' : Nat.testBit m a = false := by
            cases h : Nat.testBit m a with
            | true => exact absurd h ha
            | false => rfl
          simp [List.filter, ha', ih]
  exact gen (List.range 21)

/-- Table popcount over the 21 bit positions; kernel-friendly form of
`pc` for masks `< 2097152`, used inside the `Bool` checks. -/
def pcFast (m : Nat) : Nat :=
  (Nat.testBit m 0).toNat + (Nat.testBit m 1).toNat +
  (Nat.testBit m 2).toNat + (Nat.testBit m 3).toNat +
  (Nat.testBit m 4).toNat + (Nat.testBit m 5).toNat +
  (Nat.testBit m 6).toNat + (Nat.testBit m 7).toNat +
  (Nat.testBit m 8).toNat + (Nat.testBit m 9).toNat +
  (Nat.testBit m 10).toNat + (Nat.testBit m 11).toNat +
  (Nat.testBit m 12).toNat + (Nat.testBit m 13).toNat +
  (Nat.testBit m 14).toNat + (Nat.testBit m 15).toNat + (Nat.testBit m 16).toNat + (Nat.testBit m 17).toNat + (Nat.testBit m 18).toNat + (Nat.testBit m 19).toNat + (Nat.testBit m 20).toNat

theorem pcFast_eq_pc {m : Nat} (_hm : m < 2097152) : pcFast m = pc m := by
  rw [pc_eq_sum]
  have hr16 : List.range 21 =
      [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] := rfl
  rw [hr16]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have e : ∀ k, (Nat.testBit m k).toNat =
      (if Nat.testBit m k then 1 else 0) := by
    intro k
    cases Nat.testBit m k <;> rfl
  unfold pcFast
  rw [e 0, e 1, e 2, e 3, e 4, e 5, e 6, e 7, e 8, e 9, e 10, e 11,
    e 12, e 13, e 14, e 15, e 16, e 17, e 18, e 19, e 20]
  omega

/-- Candidate weight `w(E) = |E| + |E ∩ {0,1,2}|`. -/
def wt (m : Nat) : Nat := pc m + pc (m &&& 7)

/-- The candidate `P = {E : |E| + |E ∩ {0,1,2}| ≥ 5}`. -/
def P : List Nat :=
  (List.range 2097152).filter (fun m => decide (5 ≤ wt m))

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
def Shifted (F : List Nat) : Prop :=
  ∀ m, m ∈ F → ∀ i j, i < j → j < 21 →
    Nat.testBit m j = true → Nat.testBit m i = false →
    (m ^^^ (2 ^ i ^^^ 2 ^ j)) ∈ F

/-- Upset: closed under supersets (within the 21-bit masks). -/
def Upset (F : List Nat) : Prop :=
  ∀ m, m ∈ F → ∀ m', m' < 2097152 → Sub m m' → m' ∈ F
def oneStepB (m m' : Nat) : Bool :=
  let d := m ^^^ m'
  let j := Nat.log2 d
  let i := Nat.log2 (d ^^^ 2 ^ j)
  decide (i < j ∧ j < 21 ∧ Nat.testBit m j = true ∧
    Nat.testBit m i = false ∧ m' = m ^^^ (2 ^ i ^^^ 2 ^ j))

/-- Shift-down chain test: `chainB a p w` says `w` is reached from
`a` by successive one-step shift-downs through the intermediate
masks `p` (possibly `w = a` with `p = []`). -/
def chainB : Nat → List Nat → Nat → Bool
  | a, [], w => (a == w) || oneStepB a w
  | a, b :: rest, w => oneStepB a b && chainB b rest w

def disjB (a b : Nat) : Bool := (a &&& b) == 0
theorem nodup_filter_of_nodup {α : Type} {l : List α} {p : α → Bool}
    (h : l.Nodup) : (l.filter p).Nodup :=
  List.Sublist.nodup List.filter_sublist h

/-! ## Shift paths and validity specs -/

theorem oneStepB_spec {m m' : Nat} (h : oneStepB m m' = true) :
    ∃ i j, i < j ∧ j < 21 ∧ Nat.testBit m j = true ∧
      Nat.testBit m i = false ∧ m' = m ^^^ (2 ^ i ^^^ 2 ^ j) := by
  unfold oneStepB at h
  exact ⟨_, _, of_decide_eq_true h⟩

theorem chainB_mem {F : List Nat} {a w : Nat} {p : List Nat}
    (h : chainB a p w = true) (hshift : Shifted F) (ha : a ∈ F) :
    w ∈ F := by
  induction p generalizing a with
  | nil =>
      simp only [chainB, Bool.or_eq_true, beq_iff_eq] at h
      cases h with
      | inl h => rw [← h]; exact ha
      | inr h =>
          have ⟨i, j, hij, hj, hbj, hbi, hbeq⟩ := oneStepB_spec h
          rw [hbeq]
          exact hshift a ha i j hij hj hbj hbi
  | cons b rest ih =>
      simp only [chainB, Bool.and_eq_true] at h
      have ⟨i, j, hij, hj, hbj, hbi, hbeq⟩ := oneStepB_spec h.1
      have hb : b ∈ F := by
        rw [hbeq]; exact hshift a ha i j hij hj hbj hbi
      exact ih h.2 hb

theorem disj_of_disjB {a b : Nat} (h : disjB a b = true) : Disj a b := by
  simp only [disjB, beq_iff_eq] at h
  exact h

theorem ne_of_disj {a b : Nat} (h : Disj a b) (ha : a ≠ 0) : a ≠ b := by
  intro hab
  subst hab
  apply ha
  have hh := h
  unfold Disj at hh
  simp [Nat.and_self] at hh
  exact hh

theorem sum_le_length {α : Type} (l : List α) (f : α → Nat)
    (h : ∀ a ∈ l, f a ≤ 1) : (l.map f).sum ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h1 := h a (List.mem_cons_self)
      have h2 := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
      omega

theorem pc_le_21 (m : Nat) : pc m ≤ 21 := by
  rw [pc_eq_sum]
  have h := sum_le_length (List.range 21)
    (fun k => if Nat.testBit m k then 1 else 0) (by
      intro k _
      by_cases hk : Nat.testBit m k = true <;> simp [hk])
  simpa using h

theorem pc_and_le (m n : Nat) : pc (m &&& n) ≤ pc n := by
  unfold pc
  apply List.Nodup.length_le_of_subset
    (nodup_filter_of_nodup List.nodup_range)
  intro k hk
  simp only [List.mem_filter] at hk ⊢
  refine ⟨hk.1, ?_⟩
  rw [Nat.testBit_and] at hk
  simp only [Bool.and_eq_true] at hk
  exact hk.2.2

theorem not_both_of_disj {a b : Nat} (h : Disj a b) (k : Nat) :
    ¬ (Nat.testBit a k = true ∧ Nat.testBit b k = true) := by
  intro hab
  have h1 : Nat.testBit (a &&& b) k = true := by
    simp [Nat.testBit_and, hab.1, hab.2]
  rw [h] at h1
  simp at h1

theorem sum_add_map_nat {α : Type} (l : List α) (f g : α → Nat) :
    (l.map (fun a => f a + g a)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih]; omega

theorem sum_map_congr_nat {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ a ∈ l, f a = g a) : (l.map f).sum = (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [h a (List.mem_cons_self),
        ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem pc_or_of_disj {a b : Nat} (h : Disj a b) :
    pc (a ||| b) = pc a + pc b := by
  rw [pc_eq_sum, pc_eq_sum, pc_eq_sum, ← sum_add_map_nat]
  apply sum_map_congr_nat
  intro k _
  rw [Nat.testBit_or]
  by_cases ha : Nat.testBit a k = true
  · have hb : Nat.testBit b k = false := by
      cases hbb : Nat.testBit b k with
      | false => rfl
      | true => exact absurd ⟨ha, hbb⟩ (not_both_of_disj h k)
    simp [ha, hb]
  · have ha' : Nat.testBit a k = false := by
      cases haa : Nat.testBit a k with
      | true => exact absurd haa ha
      | false => rfl
    by_cases hb : Nat.testBit b k = true <;> simp [ha', hb]

theorem disj_and7 {a b : Nat} (h : Disj a b) :
    Disj (a &&& 7) (b &&& 7) := by
  unfold Disj at h ⊢
  have heq : (a &&& 7) &&& (b &&& 7) = (a &&& b) &&& 7 := by
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [Nat.testBit_and]
    cases Nat.testBit a k <;> cases Nat.testBit b k <;>
      cases Nat.testBit 7 k <;> rfl
  rw [heq, h]
  simp

theorem or_and7 (a b : Nat) :
    (a ||| b) &&& 7 = (a &&& 7) ||| (b &&& 7) := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_and, Nat.testBit_or]
  cases Nat.testBit a k <;> cases Nat.testBit b k <;>
    cases Nat.testBit 7 k <;> rfl

theorem wt_or_of_disj {a b : Nat} (h : Disj a b) :
    wt (a ||| b) = wt a + wt b := by
  unfold wt
  rw [pc_or_of_disj h, or_and7, pc_or_of_disj (disj_and7 h)]
  omega

theorem disj_or_left {a b c : Nat} (hac : Disj a c) (hbc : Disj b c) :
    Disj (a ||| b) c := by
  unfold Disj at hac hbc ⊢
  have heq : (a ||| b) &&& c = (a &&& c) ||| (b &&& c) := by
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [Nat.testBit_and, Nat.testBit_or]
    cases Nat.testBit a k <;> cases Nat.testBit b k <;>
      cases Nat.testBit c k <;> rfl
  rw [heq, hac, hbc]
  simp

/-- Total ground weight `19 < 20 = 5 * 4`. -/
theorem wt_le_24 (m : Nat) : wt m ≤ 24 := by
  unfold wt
  have h1 := pc_le_21 m
  have h2 : pc (m &&& 7) ≤ 3 := by
    have h := pc_and_le m 7
    have hpc7 : pc 7 = 3 := by decide
    omega
  omega

theorem mem_P {m : Nat} (h : m ∈ P) : m < 2097152 ∧ 5 ≤ wt m := by
  simp only [P, List.mem_filter, List.mem_range, decide_eq_true_eq] at h
  exact h

theorem P_nodup : P.Nodup := nodup_filter_of_nodup List.nodup_range

theorem P_no5 : No5 P := by
  intro a b c d e ha hb hc hd he
    hab hac had hae hbc hbd hbe hcd hce hde _ _ _ _ _ _ _ _ _ _
  have hwa := (mem_P ha).2
  have hwb := (mem_P hb).2
  have hwc := (mem_P hc).2
  have hwd := (mem_P hd).2
  have hwe := (mem_P he).2
  have hsum : wt (a ||| b ||| c ||| d ||| e) =
      wt a + wt b + wt c + wt d + wt e := by
    rw [wt_or_of_disj
        (disj_or_left (disj_or_left (disj_or_left hae hbe) hce) hde),
      wt_or_of_disj (disj_or_left (disj_or_left had hbd) hcd),
      wt_or_of_disj (disj_or_left hac hbc), wt_or_of_disj hab]
  have hle := wt_le_24 (a ||| b ||| c ||| d ||| e)
  omega

/-! ## Exact counts by DP

`countGE` (cloned from `E16Five.lean`) counts sub-vectors with
weighted score at least `t` by recursion on the weight list; the
bridge lemma identifies it with the filtered mask count, where the
head weight is the top bit.  Kernel `decide` on `countGE` is fast
(Nat additions only), unlike a per-mask popcount scan. -/

def countGE : List Nat → Nat → Nat
  | [], t => if t = 0 then 1 else 0
  | w :: ws, t => countGE ws t + countGE ws (t - w)

/-- Weighted score of a mask: head weight applies to bit
`ws.length`, then recurse on the lower bits. -/
def wsumW : List Nat → Nat → Nat
  | [], _ => 0
  | w :: ws, m =>
      (if Nat.testBit m ws.length then w else 0) + wsumW ws m

theorem wsumW_congr {ws : List Nat} {a b : Nat}
    (h : ∀ k, k < ws.length → Nat.testBit a k = Nat.testBit b k) :
    wsumW ws a = wsumW ws b := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
      simp only [wsumW, List.length_cons] at h ⊢
      rw [h ws.length (by omega),
        ih (fun k hk => h k (by omega))]

theorem length_filter_map {α β : Type} (l : List α) (f : α → β)
    (p : β → Bool) :
    ((l.map f).filter p).length = (l.filter (fun x => p (f x))).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      by_cases hp : p (f a) = true
      · simp [List.map_cons, hp, ih]
      · have hp' : p (f a) = false := by
          cases h : p (f a) with
          | true => exact absurd h hp
          | false => rfl
        simp [List.map_cons, hp', ih]

theorem countGE_eq_filter_length_range :
    ∀ (ws : List Nat) (t : Nat),
      countGE ws t =
        ((List.range (2 ^ ws.length)).filter
          (fun m => decide (t ≤ wsumW ws m))).length := by
  intro ws
  induction ws with
  | nil =>
      intro t
      cases t with
      | zero => rfl
      | succ t => simp [countGE, wsumW]
  | cons w ws ih =>
      intro t
      have hpow : (2 : Nat) ^ (w :: ws).length =
          2 ^ ws.length + 2 ^ ws.length := by
        simp only [List.length_cons, Nat.pow_succ]
        omega
      rw [hpow, List.range_add, List.filter_append, List.length_append,
        length_filter_map]
      have e1 : ((List.range (2 ^ ws.length)).filter
            (fun m => decide (t ≤ wsumW (w :: ws) m))).length =
          countGE ws t := by
        rw [ih t]
        apply congrArg List.length
        apply List.filter_congr
        intro m hm
        have hm' : m < 2 ^ ws.length := List.mem_range.mp hm
        have hbit : Nat.testBit m ws.length = false :=
          Nat.testBit_lt_two_pow hm'
        simp [wsumW, hbit]
      have e2 : ((List.range (2 ^ ws.length)).filter
            (fun m => decide (t ≤ wsumW (w :: ws) (2 ^ ws.length + m)))).length =
          countGE ws (t - w) := by
        rw [ih (t - w)]
        apply congrArg List.length
        apply List.filter_congr
        intro m hm
        have hm' : m < 2 ^ ws.length := List.mem_range.mp hm
        have hor : 2 ^ ws.length + m = 2 ^ ws.length ||| m := by
          simpa using Nat.two_pow_add_eq_or_of_lt (a := 1) hm'
        have hbit : Nat.testBit (2 ^ ws.length + m) ws.length = true := by
          rw [hor, Nat.testBit_or, Nat.testBit_two_pow_self]
          rfl
        have hlow : wsumW ws (2 ^ ws.length + m) = wsumW ws m := by
          apply wsumW_congr
          intro k hk
          rw [hor, Nat.testBit_or,
            Nat.testBit_two_pow_of_ne (show ws.length ≠ k by omega)]
          simp
        have hiff : (t ≤ wsumW (w :: ws) (2 ^ ws.length + m)) ↔
            (t - w ≤ wsumW ws m) := by
          simp only [wsumW, hbit, ite_true, hlow]
          omega
        simp only [decide_eq_decide]
        exact hiff
      rw [e1, e2]
      rfl

/-- Weights for `wt`: bits `15..3` weight 1, bits `2,1,0` weight 2
(head of the list is the top bit). -/
def weightsP : List Nat := [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2]

theorem wsumW_weightsP (m : Nat) :
    wsumW weightsP m = pcFast m + pcFast (m &&& 7) := by
  have e : ∀ (k w : Nat), (if Nat.testBit m k then w else 0) =
      w * (Nat.testBit m k).toNat := by
    intro k w
    cases Nat.testBit m k <;> simp
  simp only [weightsP, wsumW, List.length_cons, List.length_nil,
    Nat.reduceAdd]
  rw [e 20 1, e 19 1, e 18 1, e 17 1, e 16 1, e 15 1, e 14 1, e 13 1, e 12 1, e 11 1, e 10 1, e 9 1, e 8 1,
    e 7 1, e 6 1, e 5 1, e 4 1, e 3 1, e 2 2, e 1 2, e 0 2]
  unfold pcFast
  simp only [Nat.testBit_and,
    show Nat.testBit 7 0 = true from rfl,
    show Nat.testBit 7 1 = true from rfl,
    show Nat.testBit 7 2 = true from rfl,
    show Nat.testBit 7 3 = false from rfl,
    show Nat.testBit 7 4 = false from rfl,
    show Nat.testBit 7 5 = false from rfl,
    show Nat.testBit 7 6 = false from rfl,
    show Nat.testBit 7 7 = false from rfl,
    show Nat.testBit 7 8 = false from rfl,
    show Nat.testBit 7 9 = false from rfl,
    show Nat.testBit 7 10 = false from rfl,
    show Nat.testBit 7 11 = false from rfl,
    show Nat.testBit 7 12 = false from rfl,
    show Nat.testBit 7 13 = false from rfl,
    show Nat.testBit 7 14 = false from rfl,
    show Nat.testBit 7 16 = false from rfl,
    show Nat.testBit 7 17 = false from rfl,
    show Nat.testBit 7 18 = false from rfl,
    show Nat.testBit 7 19 = false from rfl,
    show Nat.testBit 7 20 = false from rfl,
    show Nat.testBit 7 15 = false from rfl,
    Bool.and_true, Bool.and_false, Bool.toNat_false]
  omega

theorem P_length : P.length = 2092585 := by
  have hcount : countGE weightsP 5 = 2092585 := by decide +kernel
  rw [countGE_eq_filter_length_range] at hcount
  have hlen : weightsP.length = 21 := rfl
  rw [hlen] at hcount
  have h216 : (2 : Nat) ^ 21 = 2097152 := by decide
  rw [h216] at hcount
  rw [← hcount]
  apply congrArg List.length
  apply List.filter_congr
  intro m hm
  have hm' : m < 2097152 := List.mem_range.mp hm
  have hwt : wsumW weightsP m = wt m := by
    rw [wsumW_weightsP, pcFast_eq_pc hm',
      pcFast_eq_pc (by
        have h := Nat.and_le_right (n := m) (m := 7)
        omega)]
    rfl
  simp only [decide_eq_decide]
  rw [hwt]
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

theorem swap_lt {i j m : Nat} (hi : i < 21) (hj : j < 21) (h : m < 2097152) :
    swap i j m < 2097152 := by
  have h14 : swap i j m < 2 ^ 21 := by
    apply Nat.lt_pow_two_of_testBit
    intro k hk
    rw [testBit_swap_of_ne (by omega) (by omega)]
    apply Nat.testBit_lt_two_pow
    calc m < 2097152 := h
    _ = 2 ^ 21 := by decide
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  calc swap i j m < 2 ^ 21 := h14
  _ = 2097152 := by decide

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

theorem cwt_swap_lt {i j m : Nat} (hij : i < j) (hj16 : j < 21)
    (hj : Nat.testBit m j = true) (hi : Nat.testBit m i = false) :
    cwt 21 (swap i j m) < cwt 21 m := by
  have h := cwt_swap_aux hij hj hi 21
  simp only [hj16, show i < 21 by omega, ite_true] at h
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

theorem comp_lt (hi : i < 21) (hj : j < 21)
    (hlt : ∀ m ∈ F, m < 2097152) {m : Nat} (hm : m ∈ F) :
    comp i j F m < 2097152 := by
  by_cases hmov : mov i j F m = true
  · rw [comp_of_mov hmov]
    exact swap_lt hi hj (hlt m hm)
  · have h' : mov i j F m = false := by
      cases h'' : mov i j F m with
      | false => rfl
      | true => exact absurd h'' hmov
    rw [comp_of_not_mov h']
    exact hlt m hm

theorem cwt_comp_le (hij : i < j) (hj16 : j < 21) (m : Nat) :
    cwt 21 (comp i j F m) ≤ cwt 21 m := by
  by_cases hmov : mov i j F m = true
  · rw [comp_of_mov hmov]
    have hspec := mov_spec.mp hmov
    exact Nat.le_of_lt (cwt_swap_lt hij hj16 hspec.1 hspec.2.1)
  · have h' : mov i j F m = false := by
      cases h'' : mov i j F m with
      | false => rfl
      | true => exact absurd h'' hmov
    rw [comp_of_not_mov h']
    exact Nat.le_refl _

theorem cwt_comp_lt_of_mov (hij : i < j) (hj16 : j < 21) {m : Nat}
    (hmov : mov i j F m = true) :
    cwt 21 (comp i j F m) < cwt 21 m := by
  rw [comp_of_mov hmov]
  have hspec := mov_spec.mp hmov
  exact cwt_swap_lt hij hj16 hspec.1 hspec.2.1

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

def totalCWt (F : List Nat) : Nat := (F.map (cwt 21)).sum

theorem shifted_exists_aux :
    ∀ W : Nat, ∀ F : List Nat, totalCWt F = W →
      F.Nodup → (∀ m ∈ F, m < 2097152) → No5 F → 0 ∉ F →
      ∃ G : List Nat, G.Nodup ∧ (∀ m ∈ G, m < 2097152) ∧ No5 G ∧
        Shifted G ∧ 0 ∉ G ∧ G.length = F.length := by
  intro W
  induction W using Nat.strongRecOn with
  | _ W ih =>
    intro F hW hnd hlt hno5 h0
    by_cases hshift : Shifted F
    · exact ⟨F, hnd, hlt, hno5, hshift, h0, rfl⟩
    · -- extract a violating triple
      have hex : ∃ m, m ∈ F ∧ ∃ i j, i < j ∧ j < 21 ∧
          Nat.testBit m j = true ∧ Nat.testBit m i = false ∧
          swap i j m ∉ F := by
        apply Classical.byContradiction; intro hcon
        apply hshift
        intro m hm i j hij hj16 hbitj hbiti
        apply Classical.byContradiction; intro hnot
        exact hcon ⟨m, hm, i, j, hij, hj16, hbitj, hbiti, hnot⟩
      obtain ⟨m, hmF, i, j, hij, hj16, hbitj, hbiti, hnot⟩ := hex
      have hmov_m : mov i j F m = true :=
        mov_spec.mpr ⟨hbitj, hbiti, hnot⟩
      have hGnd : (F.map (comp i j F)).Nodup :=
        nodup_map_on hnd (fun a ha b hb hab => comp_injOn a b ha hb hab)
      have hGlt : ∀ x ∈ F.map (comp i j F), x < 2097152 := by
        intro x hx
        obtain ⟨y, hyF, hy⟩ := List.mem_map.mp hx
        rw [← hy]
        exact comp_lt (by omega) hj16 hlt hyF
      have hGno5 : No5 (F.map (comp i j F)) := no5_comp hij hno5
      have hG0 : 0 ∉ F.map (comp i j F) := by
        intro hx
        obtain ⟨y, hyF, hy⟩ := List.mem_map.mp hx
        have hy0 : y ≠ 0 := fun h => h0 (h ▸ hyF)
        exact comp_ne_zero hij hy0 hy
      have hGlen : (F.map (comp i j F)).length = F.length :=
        List.length_map _
      have hwt_lt : totalCWt (F.map (comp i j F)) < totalCWt F := by
        unfold totalCWt
        rw [List.map_map]
        apply sum_lt_sum (m := m)
        · intro x _
          exact cwt_comp_le hij hj16 x
        · exact hmF
        · exact cwt_comp_lt_of_mov hij hj16 hmov_m
      obtain ⟨H, hHnd, hHlt, hHno5, hHshift, hH0, hHlen⟩ :=
        ih (totalCWt (F.map (comp i j F))) (by omega)
          (F.map (comp i j F)) rfl hGnd hGlt hGno5 hG0
      exact ⟨H, hHnd, hHlt, hHno5, hHshift, hH0, by rw [hHlen, hGlen]⟩

/-- Shifting existence, preserving `0 ∉ F`. -/
theorem shifted_exists (F : List Nat) (hnd : F.Nodup)
    (hlt : ∀ m ∈ F, m < 2097152) (hno5 : No5 F) (h0 : 0 ∉ F) :
    ∃ G : List Nat, G.Nodup ∧ (∀ m ∈ G, m < 2097152) ∧ No5 G ∧
      Shifted G ∧ 0 ∉ G ∧ G.length = F.length :=
  shifted_exists_aux (totalCWt F) F rfl hnd hlt hno5 h0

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
theorem exists_no_zero_of_no5 (F : List Nat) (hnd : F.Nodup)
    (hlt : ∀ m ∈ F, m < 2097152) (hno5 : No5 F) :
    ∃ F₁ : List Nat, F₁.Nodup ∧ (∀ m ∈ F₁, m < 2097152) ∧ No5 F₁ ∧
      0 ∉ F₁ ∧ F₁.length = F.length := by
  by_cases h0 : 0 ∈ F
  · by_cases hex : ∃ B, B < 2097152 ∧ B ≠ 0 ∧ B ∉ F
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
      have hmem : ∀ B, B < 2097152 → B ≠ 0 → B ∈ F := by
        intro B hBlt hB0
        apply Classical.byContradiction
        intro hBF
        exact hex ⟨B, hBlt, hB0, hBF⟩
      exact hno5 1 2 4 8 16
        (hmem 1 (by decide) (by decide)) (hmem 2 (by decide) (by decide))
        (hmem 4 (by decide) (by decide)) (hmem 8 (by decide) (by decide))
        (hmem 16 (by decide) (by decide))
        (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
        (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact ⟨F, hnd, hlt, hno5, h0, rfl⟩

end K21
