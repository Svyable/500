/-!
# General-m Kleitman construction count (s = 4, n = 4m+1)

Core Lean only.  The construction is represented by characteristic
vectors (lists of Bool): first two positions are the special points
{0,1}, remaining positions ordinary.  `Pvec m` is
`{E : |E| + |E ∩ {0,1}| ≥ m+1}` in this representation.
Main theorem: `Pvec_length` — closed-form count for every `m`,
in terms of binomial tail sums.  No upper bound is claimed here;
the LP-dual upper bound at general m is the named wall
(see GENERAL-M.md in novel/e18-4-kleitman).
-/

namespace KleitmanGeneral

/-- Pascal binomial coefficient. -/
def binom : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | a + 1, k + 1 => binom a k + binom a (k + 1)

theorem binom_zero_right (a : Nat) : binom a 0 = 1 := by
  cases a <;> rfl

theorem binom_succ_succ (a k : Nat) :
    binom (a + 1) (k + 1) = binom a k + binom a (k + 1) := rfl

theorem binom_eq_zero_of_lt : ∀ {a k : Nat}, a < k → binom a k = 0 := by
  intro a
  induction a with
  | zero =>
      intro k hk
      cases k with
      | zero => omega
      | succ k => rfl
  | succ a ih =>
      intro k hk
      cases k with
      | zero => omega
      | succ k =>
          rw [binom_succ_succ, ih (by omega), ih (by omega)]

/-- `sumTo n f = f 0 + ... + f (n-1)`. -/
def sumTo : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumTo n f + f n

theorem sumTo_congr {n : Nat} {f g : Nat → Nat}
    (h : ∀ k, k < n → f k = g k) : sumTo n f = sumTo n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [sumTo]
      rw [ih (fun k hk => h k (by omega)), h n (by omega)]

theorem sumTo_add (n : Nat) (f g : Nat → Nat) :
    sumTo n (fun k => f k + g k) = sumTo n f + sumTo n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumTo]; omega

theorem sumTo_succ_left (n : Nat) (f : Nat → Nat) :
    sumTo (n + 1) f = f 0 + sumTo n (fun k => f (k + 1)) := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih =>
      have h1 : sumTo (n + 1 + 1) f = sumTo (n + 1) f + f (n + 1) := rfl
      have h2 : sumTo (n + 1) (fun k => f (k + 1)) =
          sumTo n (fun k => f (k + 1)) + f (n + 1) := rfl
      omega

/-- Binomial tail sum `S a t = ∑_{k=t}^{a} binom a k`. -/
def tailSum (a t : Nat) : Nat :=
  sumTo (a + 1) (fun k => if t ≤ k then binom a k else 0)

theorem tailSum_recurrence (a t : Nat) :
    tailSum (a + 1) t = tailSum a t + tailSum a (t - 1) := by
  unfold tailSum
  -- Split off k = 0 on the left.
  rw [sumTo_succ_left (a + 1)
    (fun k => if t ≤ k then binom (a + 1) k else 0)]
  -- The shifted sum splits by Pascal.
  have hsplit : sumTo (a + 1)
        (fun k => (if t ≤ k + 1 then binom (a + 1) (k + 1) else 0)) =
      sumTo (a + 1) (fun k => if t - 1 ≤ k then binom a k else 0) +
      sumTo (a + 1) (fun k => if t ≤ k + 1 then binom a (k + 1) else 0) := by
    rw [← sumTo_add]
    apply sumTo_congr
    intro k _
    by_cases hk : t ≤ k + 1
    · have hk' : t - 1 ≤ k := by omega
      simp only [hk, hk', ite_true, binom_succ_succ]
    · have hk' : ¬ t - 1 ≤ k := by omega
      simp only [hk, hk', ite_false, Nat.add_zero]
  rw [hsplit]
  -- The second shifted sum plus the k=0 term is tailSum a t.
  have hshift : (if t ≤ 0 then binom (a + 1) 0 else 0) +
        sumTo (a + 1) (fun k => if t ≤ k + 1 then binom a (k + 1) else 0) =
      sumTo (a + 1) (fun k => if t ≤ k then binom a k else 0) := by
    have hleft := sumTo_succ_left a (fun k => if t ≤ k then binom a k else 0)
    have hlast : sumTo (a + 2) (fun k => if t ≤ k then binom a k else 0) =
        sumTo (a + 1) (fun k => if t ≤ k then binom a k else 0) +
        (if t ≤ a + 1 then binom a (a + 1) else 0) := rfl
    have hzero : binom a (a + 1) = 0 := binom_eq_zero_of_lt (by omega)
    have h00 : (if t ≤ 0 then binom (a + 1) 0 else 0) =
        (if t ≤ 0 then binom a 0 else 0) := by
      rw [binom_zero_right, binom_zero_right]
    have hcong : sumTo (a + 1)
          (fun k => if t ≤ k + 1 then binom a (k + 1) else 0) =
        sumTo a (fun k => if t ≤ k + 1 then binom a (k + 1) else 0) := by
      have h1 : sumTo (a + 1)
            (fun k => if t ≤ k + 1 then binom a (k + 1) else 0) =
          sumTo a (fun k => if t ≤ k + 1 then binom a (k + 1) else 0) +
          (if t ≤ a + 1 then binom a (a + 1) else 0) := rfl
      rw [hzero] at h1
      simp only [ite_self, Nat.add_zero] at h1
      exact h1
    omega
  omega

/-- All characteristic vectors of length `a`. -/
def allVec : Nat → List (List Bool)
  | 0 => [[]]
  | a + 1 => (allVec a).map (false :: ·) ++ (allVec a).map (true :: ·)

def trueCount : List Bool → Nat
  | [] => 0
  | b :: v => b.toNat + trueCount v

/-- Number of length-`a` vectors with at least `t` true entries. -/
def countVec (a t : Nat) : Nat :=
  ((allVec a).filter (fun v => decide (t ≤ trueCount v))).length

theorem filter_map_cons_length (l : List (List Bool)) (b : Bool)
    (p : List Bool → Bool) :
    ((l.map (b :: ·)).filter p).length =
      (l.filter (fun v => p (b :: v))).length := by
  induction l with
  | nil => rfl
  | cons v l ih =>
      simp only [List.map_cons, List.filter_cons]
      by_cases h : p (b :: v) = true <;> simp [h, ih]

theorem countVec_recurrence (a t : Nat) :
    countVec (a + 1) t = countVec a t + countVec a (t - 1) := by
  unfold countVec
  have hvec : allVec (a + 1) =
      (allVec a).map (false :: ·) ++ (allVec a).map (true :: ·) := rfl
  rw [hvec, List.filter_append, List.length_append,
    filter_map_cons_length, filter_map_cons_length]
  congr 1
  · apply congrArg List.length
    apply List.filter_congr
    intro v _
    simp [trueCount]
  · apply congrArg List.length
    apply List.filter_congr
    intro v _
    have h : (t ≤ trueCount (true :: v)) ↔ (t - 1 ≤ trueCount v) := by
      simp only [trueCount, Bool.toNat_true]
      omega
    simp only [decide_eq_decide]
    exact h

theorem countVec_eq_tailSum : ∀ (a t : Nat), countVec a t = tailSum a t := by
  intro a
  induction a with
  | zero =>
      intro t
      by_cases ht : t ≤ 0
      · have ht0 : t = 0 := by omega
        subst ht0
        decide
      · simp only [countVec, allVec, trueCount, tailSum, sumTo,
          List.filter_cons, List.filter_nil]
        simp [ht]
  | succ a ih =>
      intro t
      rw [countVec_recurrence, tailSum_recurrence, ih t, ih (t - 1)]

/-- Score of a vector whose first two entries are special:
`|E| + |E ∩ {0,1}|`. -/
def score : List Bool → Nat
  | x :: y :: v => trueCount (x :: y :: v) + x.toNat + y.toNat
  | v => trueCount v

/-- The Kleitman construction at general `m`, `n = 4m+1`, `s = 4`:
vectors of length `4m+1` with score at least `m+1`.  The first two
positions are the special points; the remaining `4m-1` are ordinary.
Stated via `a + 2` ordinary-plus-special decomposition in
`countP_eq` below to avoid truncated subtraction in the length. -/
def Pvec (m : Nat) : List (List Bool) :=
  (allVec (4 * m + 1)).filter (fun v => decide (m + 1 ≤ score v))

/-- General decomposition: with `a` ordinary positions after the two
special ones and threshold `t`, the count is
`S a t + 2·S a (t-2) + S a (t-4)`. -/
theorem countP_eq (a t : Nat) :
    ((allVec (a + 2)).filter (fun v => decide (t ≤ score v))).length =
      tailSum a t + 2 * tailSum a (t - 2) + tailSum a (t - 4) := by
  have hsplit : allVec (a + 2) =
      ((allVec a).map (fun v => false :: false :: v)) ++
      ((allVec a).map (fun v => false :: true :: v)) ++
      ((allVec a).map (fun v => true :: false :: v)) ++
      ((allVec a).map (fun v => true :: true :: v)) := by
    have e1 : allVec (a + 2) =
        (allVec (a + 1)).map (false :: ·) ++
        (allVec (a + 1)).map (true :: ·) := rfl
    have e2 : allVec (a + 1) =
        (allVec a).map (false :: ·) ++ (allVec a).map (true :: ·) := rfl
    rw [e1, e2]
    simp only [List.map_append, List.map_map, Function.comp_def,
      List.append_assoc]
  rw [hsplit]
  simp only [List.filter_append, List.length_append]
  have hterm : ∀ (x y : Bool),
      (((allVec a).map (fun v => x :: y :: v)).filter
        (fun v => decide (t ≤ score v))).length =
        countVec a (t - 2 * (x.toNat + y.toNat)) := by
    intro x y
    have h1 : ((allVec a).map (fun v => x :: y :: v)) =
        ((allVec a).map (y :: ·)).map (x :: ·) := by
      rw [List.map_map]; rfl
    rw [h1, filter_map_cons_length, filter_map_cons_length]
    unfold countVec
    apply congrArg List.length
    apply List.filter_congr
    intro v _
    have hscore : score (x :: y :: v) =
        trueCount v + 2 * (x.toNat + y.toNat) := by
      simp only [score, trueCount]; omega
    rw [hscore]
    have hiff : (t ≤ trueCount v + 2 * (x.toNat + y.toNat)) ↔
        (t - 2 * (x.toNat + y.toNat) ≤ trueCount v) := by omega
    simp only [decide_eq_decide]
    exact hiff
  rw [hterm false false, hterm false true, hterm true false,
    hterm true true, countVec_eq_tailSum, countVec_eq_tailSum,
    countVec_eq_tailSum, countVec_eq_tailSum]
  simp
  omega

/-- Closed-form count of the general-`m` construction `P` at
`n = 4m+1`, `s = 4`, for `m ≥ 1` (so `4m+1 = (4m-1) + 2`):
`|P| = S(4m-1, m+1) + 2·S(4m-1, m-1) + S(4m-1, m-3)`,
where `S a t = ∑_{k=t}^{a} binom a k`. -/
theorem Pvec_length {m : Nat} (hm : 1 ≤ m) :
    (Pvec m).length =
      tailSum (4 * m - 1) (m + 1) + 2 * tailSum (4 * m - 1) (m - 1) +
        tailSum (4 * m - 1) (m - 3) := by
  unfold Pvec
  have hlen : 4 * m + 1 = (4 * m - 1) + 2 := by omega
  rw [hlen, countP_eq]
  have e1 : m + 1 - 2 = m - 1 := by omega
  have e2 : m + 1 - 4 = m - 3 := by omega
  rw [e1, e2]

/-- Sanity controls at the certified rungs (kernel `decide`):
the formula reproduces `|P|` at `m = 3` (e13) and `m = 4` (e17). -/
theorem Pvec_length_m3 : (Pvec 3).length = 7936 := by
  rw [Pvec_length (by omega)]; decide

theorem Pvec_length_m4 : (Pvec 4).length = 128888 := by
  rw [Pvec_length (by omega)]; decide

/-- The `m = 5` candidate count (n = 21): formula value, not an
upper bound.  `e(21,4) = 2078148` is CANDIDATE until the LP-dual
upper bound closes (promotion test T5). -/
theorem Pvec_length_m5 : (Pvec 5).length = 2078148 := by
  rw [Pvec_length (by omega)]; decide

/-- Weighted score with `s` special positions remaining (weight 2),
then ordinary positions (weight 1). -/
def wscore : Nat → List Bool → Nat
  | _, [] => 0
  | 0, b :: v => b.toNat + wscore 0 v
  | s + 1, b :: v => 2 * b.toNat + wscore s v

theorem wscore_zero_eq_trueCount (v : List Bool) :
    wscore 0 v = trueCount v := by
  induction v with
  | nil => rfl
  | cons b v ih => simp only [wscore, trueCount, ih]

theorem score_eq_wscore {v : List Bool} (h : 2 ≤ v.length) :
    score v = wscore 2 v := by
  cases v with
  | nil => simp at h
  | cons x v =>
      cases v with
      | nil => simp at h
      | cons y v =>
          simp only [score, trueCount, wscore, wscore_zero_eq_trueCount]
          omega

theorem allVec_length {a : Nat} {v : List Bool} (h : v ∈ allVec a) :
    v.length = a := by
  induction a generalizing v with
  | zero =>
      simp only [allVec, List.mem_singleton] at h
      rw [h]; rfl
  | succ a ih =>
      have hvec : allVec (a + 1) =
          (allVec a).map (false :: ·) ++ (allVec a).map (true :: ·) := rfl
      rw [hvec, List.mem_append] at h
      rcases h with h | h <;>
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
          simp [ih hu]

/-- Pointwise disjointness of characteristic vectors. -/
def DisjVec : List Bool → List Bool → Prop
  | [], _ => True
  | _ :: _, [] => True
  | a :: v, b :: w => ¬ (a = true ∧ b = true) ∧ DisjVec v w

def orVec : List Bool → List Bool → List Bool
  | [], w => w
  | v, [] => v
  | a :: v, b :: w => (a || b) :: orVec v w

theorem orVec_length {v w : List Bool} (h : v.length = w.length) :
    (orVec v w).length = v.length := by
  induction v generalizing w with
  | nil =>
      cases w with
      | nil => rfl
      | cons b w => simp at h
  | cons a v ih =>
      cases w with
      | nil => simp at h
      | cons b w =>
          simp only [orVec, List.length_cons] at h ⊢
          rw [ih (by omega)]

theorem wscore_or_of_disj : ∀ (s : Nat) {v w : List Bool},
    DisjVec v w → v.length = w.length →
    wscore s (orVec v w) = wscore s v + wscore s w := by
  intro s v
  induction v generalizing s with
  | nil =>
      intro w _ _
      cases w <;> simp [orVec, wscore]
  | cons a v ih =>
      intro w hdisj hlen
      cases w with
      | nil => simp at hlen
      | cons b w =>
          have hlen' : v.length = w.length := by
            simp only [List.length_cons] at hlen; omega
          obtain ⟨hhead, hdisj'⟩ := hdisj
          cases s with
          | zero =>
              simp only [orVec, wscore]
              rw [ih 0 hdisj' hlen']
              cases a <;> cases b <;> simp_all <;> omega
          | succ s =>
              simp only [orVec, wscore]
              rw [ih s hdisj' hlen']
              cases a <;> cases b <;> simp_all <;> omega

theorem disjVec_or_left : ∀ {a b c : List Bool},
    DisjVec a c → DisjVec b c → a.length = c.length →
    b.length = c.length → DisjVec (orVec a b) c := by
  intro a
  induction a with
  | nil =>
      intro b c _ hb _ _
      cases b <;> cases c <;> simp_all [orVec, DisjVec]
  | cons x a ih =>
      intro b c hac hbc hlen1 hlen2
      cases b with
      | nil =>
          cases c with
          | nil => simp [orVec, DisjVec]
          | cons z c => simp at hlen2
      | cons y b =>
          cases c with
          | nil => simp at hlen1
          | cons z c =>
              obtain ⟨hac1, hac2⟩ := hac
              obtain ⟨hbc1, hbc2⟩ := hbc
              simp only [List.length_cons] at hlen1 hlen2
              refine ⟨?_, ih hac2 hbc2 (by omega) (by omega)⟩
              intro h
              cases x <;> cases y <;> cases z <;> simp_all

theorem wscore_le_allTrue : ∀ (s : Nat) {v : List Bool},
    wscore s v ≤ wscore s (List.replicate v.length true) := by
  intro s v
  induction v generalizing s with
  | nil => simp [wscore]
  | cons b v ih =>
      cases s with
      | zero =>
          simp only [List.length_cons, List.replicate_succ, wscore]
          have h := ih (s := 0)
          cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
      | succ s =>
          simp only [List.length_cons, List.replicate_succ, wscore]
          have h := ih (s := s)
          cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

theorem wscore_zero_replicate (n : Nat) :
    wscore 0 (List.replicate n true) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [List.replicate_succ, wscore, Bool.toNat_true]
      omega

theorem wscore_two_replicate {m : Nat} (hm : 1 ≤ m) :
    wscore 2 (List.replicate (4 * m + 1) true) = 4 * m + 3 := by
  have h1 : List.replicate (4 * m + 1) true =
      true :: true :: List.replicate (4 * m - 1) true := by
    have e : 4 * m + 1 = (4 * m - 1) + 2 := by omega
    rw [e]
    simp [List.replicate_succ]
  rw [h1]
  simp only [wscore, Bool.toNat_true]
  rw [wscore_zero_replicate]
  omega

/-- The general-`m` construction has no 4 pairwise disjoint members
(weight argument: each member has score `≥ m+1`, total ground
weight `4m+3 < 4(m+1)`).  Distinctness is not needed as a
hypothesis: a member disjoint from itself would have score 0. -/
theorem Pvec_no4 {m : Nat} (hm : 1 ≤ m) :
    ∀ a b c d, a ∈ Pvec m → b ∈ Pvec m → c ∈ Pvec m → d ∈ Pvec m →
      DisjVec a b → DisjVec a c → DisjVec a d →
      DisjVec b c → DisjVec b d → DisjVec c d → False := by
  intro a b c d ha hb hc hd hab hac had hbc hbd hcd
  have hmem : ∀ v ∈ Pvec m, v.length = 4 * m + 1 ∧ m + 1 ≤ wscore 2 v := by
    intro v hv
    unfold Pvec at hv
    simp only [List.mem_filter, decide_eq_true_eq] at hv
    have hlen := allVec_length hv.1
    refine ⟨hlen, ?_⟩
    rw [← score_eq_wscore (by omega)]
    exact hv.2
  obtain ⟨hlena, hsa⟩ := hmem a ha
  obtain ⟨hlenb, hsb⟩ := hmem b hb
  obtain ⟨hlenc, hsc⟩ := hmem c hc
  obtain ⟨hlend, hsd⟩ := hmem d hd
  have eab : a.length = b.length := by omega
  have eac : a.length = c.length := by omega
  have ead : a.length = d.length := by omega
  have ebc : b.length = c.length := by omega
  have ebd : b.length = d.length := by omega
  have ecd : c.length = d.length := by omega
  have lo1 : (orVec a b).length = 4 * m + 1 := by
    rw [orVec_length eab, hlena]
  have lo2 : (orVec (orVec a b) c).length = 4 * m + 1 := by
    rw [orVec_length (by omega), lo1]
  have lo3 : (orVec (orVec (orVec a b) c) d).length = 4 * m + 1 := by
    rw [orVec_length (by omega), lo2]
  have d1 : DisjVec (orVec a b) c := disjVec_or_left hac hbc eac ebc
  have d2 : DisjVec (orVec (orVec a b) c) d :=
    disjVec_or_left (disjVec_or_left had hbd ead ebd) hcd (by omega) ecd
  have hsum : wscore 2 (orVec (orVec (orVec a b) c) d) =
      wscore 2 a + wscore 2 b + wscore 2 c + wscore 2 d := by
    rw [wscore_or_of_disj 2 d2 (by omega),
      wscore_or_of_disj 2 d1 (by omega),
      wscore_or_of_disj 2 hab eab]
  have hle := wscore_le_allTrue 2 (v := orVec (orVec (orVec a b) c) d)
  have hlenor : (orVec (orVec (orVec a b) c) d).length = 4 * m + 1 := lo3
  rw [hlenor, wscore_two_replicate hm] at hle
  omega

#print axioms Pvec_no4

end KleitmanGeneral

#print axioms KleitmanGeneral.Pvec_length
#print axioms KleitmanGeneral.Pvec_length_m5
