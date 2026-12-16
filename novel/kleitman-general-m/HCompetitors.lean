/-!
# Kleitman `s = 4`, `n = 4m+1`: the `H^k` competitors, eliminated in Lean

Core Lean only, self-contained.  Companion to `GeneralP.lean` (the
construction `P = {E : |E| + |E ∩ {0,1}| ≥ m+1}`, count + no-4) and
to `novel/e18-4-kleitman/GENERAL-M.md` (bridge statement, LP wall).

The two-valued-weight competitors from GENERAL-M §2 are, for
`k = 0..m`,

  `H^k = {E ⊆ [4m+1] : k·|E| + |E ∩ A_k| ≥ m(k+1)}`,  `|A_k| = 4m-k-1`,

i.e. weight `k+1` on `A_k`, weight `k` off it, threshold `m(k+1)`,
ground weight `4m(k+1) - 1 < 4·m(k+1)`.  Until now their sizes and
the `P`-margin over them were **COMPUTATIONAL** (binomial sums in
GENERAL-M §2).  This file certifies, in Lean:

* `Wfam_no4_of_total_lt` — **THEOREM, uniform mechanism**: any
  weighted family `{v : wsum ws v ≥ t}` with `wtotal ws < 4t` has
  no 4 pairwise disjoint members.  `P` and every `H^k` are
  instances; distinctness is not needed.
* `Hfam_no4` — **THEOREM, all `m`, all `k` with `k+1 ≤ 4m`**:
  `H^k` has no 4 pairwise disjoint members, via the exact ground
  weight `Hweights_total : wtotal = 4·m(k+1) - 1`.
* Exact counts by a proved DP (`countGE_eq_filter_length`: the
  recursion counts the filtered characteristic vectors), then
  kernel `decide` on the DP: `|P|` and `|H^k|` for `m = 3,4,5,6`,
  every `k ≤ m`, with margins `12, 120, 1140, 10626`
  (`P_beats_H_m3/m4/m5/m6`).  So at the next two rungs past the
  certified `e17` (`m = 5`: `n = 21`; `m = 6`: `n = 25`) the
  candidate `P` strictly beats **every** two-valued competitor
  `H^k`, in Lean, not just by binomial-sum computation.

**Exact wall (unchanged).**  This is competitor elimination, not
the upper bound: `e(21,4) = 2078148` remains **CANDIDATE**.  The
shifted-LP gap at `m = 5` (reported 2535) / uniform dual is still
the wall (GENERAL-M §3–§5, promotion test T5).  No claim that `P`
beats arbitrary weighted families, and no priority claim: the
`H^k` families and margins are classical/cited (GENERAL-M §2);
what is new here is the Lean certification.  Clone inherits the
plan, never the status.
-/

namespace KleitmanH

/-- All characteristic vectors of length `a`. -/
def allVec : Nat → List (List Bool)
  | 0 => [[]]
  | a + 1 => (allVec a).map (false :: ·) ++ (allVec a).map (true :: ·)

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

/-- Weighted score of a characteristic vector. -/
def wsum : List Nat → List Bool → Nat
  | [], _ => 0
  | _ :: _, [] => 0
  | w :: ws, b :: v => (if b then w else 0) + wsum ws v

/-- Total ground weight. -/
def wtotal : List Nat → Nat
  | [] => 0
  | w :: ws => w + wtotal ws

theorem wtotal_append (xs ys : List Nat) :
    wtotal (xs ++ ys) = wtotal xs + wtotal ys := by
  induction xs with
  | nil => simp [wtotal]
  | cons w xs ih => simp only [List.cons_append, wtotal, ih]; omega

theorem wtotal_replicate (n a : Nat) :
    wtotal (List.replicate n a) = n * a := by
  induction n with
  | zero => simp [wtotal]
  | succ n ih =>
      simp only [List.replicate_succ, wtotal, ih, Nat.succ_mul]
      omega

/-- DP count of sub-vectors with weighted score at least `t`:
skip the head weight, or take it and lower the threshold. -/
def countGE : List Nat → Nat → Nat
  | [], t => if t = 0 then 1 else 0
  | w :: ws, t => countGE ws t + countGE ws (t - w)

theorem filter_map_cons_length (l : List (List Bool)) (b : Bool)
    (p : List Bool → Bool) :
    ((l.map (b :: ·)).filter p).length =
      (l.filter (fun v => p (b :: v))).length := by
  induction l with
  | nil => rfl
  | cons v l ih =>
      simp only [List.map_cons, List.filter_cons]
      by_cases h : p (b :: v) = true <;> simp [h, ih]

/-- The DP counts exactly the filtered characteristic vectors.
This is the bridge that makes the `decide` counts below counts of
families, not of an unrelated recursion. -/
theorem countGE_eq_filter_length :
    ∀ (ws : List Nat) (t : Nat),
      countGE ws t =
        ((allVec ws.length).filter
          (fun v => decide (t ≤ wsum ws v))).length := by
  intro ws
  induction ws with
  | nil =>
      intro t
      cases t with
      | zero => rfl
      | succ t => simp [countGE, allVec, wsum]
  | cons w ws ih =>
      intro t
      have hvec : allVec (w :: ws).length =
          (allVec ws.length).map (false :: ·) ++
            (allVec ws.length).map (true :: ·) := rfl
      rw [hvec, List.filter_append, List.length_append,
        filter_map_cons_length, filter_map_cons_length]
      have e1 : ((allVec ws.length).filter
            (fun v => decide (t ≤ wsum (w :: ws) (false :: v)))).length =
          countGE ws t := by
        rw [ih t]
        apply congrArg List.length
        apply List.filter_congr
        intro v _
        simp [wsum]
      have e2 : ((allVec ws.length).filter
            (fun v => decide (t ≤ wsum (w :: ws) (true :: v)))).length =
          countGE ws (t - w) := by
        rw [ih (t - w)]
        apply congrArg List.length
        apply List.filter_congr
        intro v _
        have h : (t ≤ wsum (w :: ws) (true :: v)) ↔
            (t - w ≤ wsum ws v) := by
          simp only [wsum, ite_true]
          omega
        simp only [decide_eq_decide]
        exact h
      rw [e1, e2]
      rfl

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

theorem wsum_or_of_disj :
    ∀ (ws : List Nat) {v u : List Bool},
      DisjVec v u → v.length = ws.length → u.length = ws.length →
      wsum ws (orVec v u) = wsum ws v + wsum ws u := by
  intro ws
  induction ws with
  | nil =>
      intro v u _ hv hu
      cases v <;> cases u <;> simp_all [wsum]
  | cons w ws ih =>
      intro v u hdisj hv hu
      cases v with
      | nil => simp at hv
      | cons a v =>
          cases u with
          | nil => simp at hu
          | cons b u =>
              obtain ⟨hhead, hdisj'⟩ := hdisj
              simp only [List.length_cons] at hv hu
              simp only [orVec, wsum]
              rw [ih hdisj' (by omega) (by omega)]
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

theorem wsum_le_wtotal :
    ∀ (ws : List Nat) {v : List Bool},
      v.length = ws.length → wsum ws v ≤ wtotal ws := by
  intro ws
  induction ws with
  | nil =>
      intro v hv
      cases v <;> simp_all [wsum, wtotal]
  | cons w ws ih =>
      intro v hv
      cases v with
      | nil => simp at hv
      | cons b v =>
          simp only [List.length_cons] at hv
          have h := ih (v := v) (by omega)
          simp only [wsum, wtotal]
          cases b <;> simp <;> omega

/-- The weighted family `{v : wsum ws v ≥ t}` as a list of
characteristic vectors. -/
def Wfam (ws : List Nat) (t : Nat) : List (List Bool) :=
  (allVec ws.length).filter (fun v => decide (t ≤ wsum ws v))

theorem Wfam_length (ws : List Nat) (t : Nat) :
    (Wfam ws t).length = countGE ws t :=
  (countGE_eq_filter_length ws t).symm

/-- **Uniform mechanism.**  Any weighted family whose total ground
weight is `< 4t` has no 4 pairwise disjoint members.  Both `P`
(total `4m+3 < 4(m+1)`) and every `H^k`
(total `4m(k+1)-1 < 4·m(k+1)`) are instances.  Distinctness is
not needed: a member disjoint from itself has score `0`. -/
theorem Wfam_no4_of_total_lt {ws : List Nat} {t : Nat}
    (h : wtotal ws < 4 * t) :
    ∀ a b c d, a ∈ Wfam ws t → b ∈ Wfam ws t → c ∈ Wfam ws t →
      d ∈ Wfam ws t → DisjVec a b → DisjVec a c → DisjVec a d →
      DisjVec b c → DisjVec b d → DisjVec c d → False := by
  intro a b c d ha hb hc hd hab hac had hbc hbd hcd
  have hmem : ∀ v ∈ Wfam ws t,
      v.length = ws.length ∧ t ≤ wsum ws v := by
    intro v hv
    unfold Wfam at hv
    simp only [List.mem_filter, decide_eq_true_eq] at hv
    exact ⟨allVec_length hv.1, hv.2⟩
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
  have lo1 : (orVec a b).length = ws.length := by
    rw [orVec_length eab, hlena]
  have lo2 : (orVec (orVec a b) c).length = ws.length := by
    rw [orVec_length (by omega), lo1]
  have lo3 : (orVec (orVec (orVec a b) c) d).length = ws.length := by
    rw [orVec_length (by omega), lo2]
  have d1 : DisjVec (orVec a b) c := disjVec_or_left hac hbc eac ebc
  have d2 : DisjVec (orVec (orVec a b) c) d :=
    disjVec_or_left (disjVec_or_left had hbd ead ebd) hcd (by omega) ecd
  have hsum : wsum ws (orVec (orVec (orVec a b) c) d) =
      wsum ws a + wsum ws b + wsum ws c + wsum ws d := by
    rw [wsum_or_of_disj ws d2 lo2 hlend,
      wsum_or_of_disj ws d1 lo1 hlenc,
      wsum_or_of_disj ws hab hlena hlenb]
  have hle := wsum_le_wtotal ws lo3
  omega

/-- Weights of `P` at `n = 4m+1`: two special points of weight 2,
`4m-1` ordinary points of weight 1.  Threshold `m+1`. -/
def Pweights (m : Nat) : List Nat :=
  List.replicate 2 2 ++ List.replicate (4 * m - 1) 1

/-- Weights of `H^k` at `n = 4m+1`: `4m-k-1` points of weight
`k+1`, `k+2` points of weight `k`.  Threshold `m(k+1)`. -/
def Hweights (m k : Nat) : List Nat :=
  List.replicate (4 * m - k - 1) (k + 1) ++ List.replicate (k + 2) k

def Pfam (m : Nat) : List (List Bool) := Wfam (Pweights m) (m + 1)

def Hfam (m k : Nat) : List (List Bool) :=
  Wfam (Hweights m k) (m * (k + 1))

theorem Pweights_length {m : Nat} (hm : 1 ≤ m) :
    (Pweights m).length = 4 * m + 1 := by
  simp only [Pweights, List.length_append, List.length_replicate]
  omega

theorem Pweights_total {m : Nat} (hm : 1 ≤ m) :
    wtotal (Pweights m) = 4 * m + 3 := by
  simp only [Pweights, wtotal_append, wtotal_replicate]
  omega

theorem Hweights_length {m k : Nat} (hk : k + 1 ≤ 4 * m) :
    (Hweights m k).length = 4 * m + 1 := by
  simp only [Hweights, List.length_append, List.length_replicate]
  omega

/-- Exact ground weight of `H^k`: one below `4` times threshold.
The `-1` is the whole no-4 mechanism; at total `= 4t` the weight
argument dies (falsifier control in `check_h.py`). -/
theorem Hweights_total_aux {A k m : Nat} (hA : A + k + 1 = 4 * m) :
    A * (k + 1) + (k + 2) * k = 4 * (m * (k + 1)) - 1 := by
  have hthr : 4 * (m * (k + 1)) =
      A * k + A + (k * k + 2 * k) + 1 := by
    have e : 4 * (m * (k + 1)) = (4 * m) * (k + 1) := by
      rw [Nat.mul_assoc]
    rw [e, ← hA]
    simp only [Nat.add_mul, Nat.mul_succ, Nat.one_mul]
    omega
  have htot : A * (k + 1) + (k + 2) * k =
      A * k + A + (k * k + 2 * k) := by
    simp only [Nat.mul_succ, Nat.add_mul]
  omega

theorem Hweights_total {m k : Nat} (hk : k + 1 ≤ 4 * m) :
    wtotal (Hweights m k) = 4 * (m * (k + 1)) - 1 := by
  simp only [Hweights, wtotal_append, wtotal_replicate]
  exact Hweights_total_aux (by omega)

/-- `P` has no 4 pairwise disjoint members, every `m ≥ 1`
(re-derived as an instance of the uniform mechanism; cf.
`Pvec_no4` in `GeneralP.lean`). -/
theorem Pfam_no4 {m : Nat} (hm : 1 ≤ m) :
    ∀ a b c d, a ∈ Pfam m → b ∈ Pfam m → c ∈ Pfam m → d ∈ Pfam m →
      DisjVec a b → DisjVec a c → DisjVec a d →
      DisjVec b c → DisjVec b d → DisjVec c d → False :=
  Wfam_no4_of_total_lt (by rw [Pweights_total hm]; omega)

/-- **Every `H^k` has no 4 pairwise disjoint members**, every
`m`, every `k` with `k+1 ≤ 4m` (in particular every `k ≤ m`,
`m ≥ 1`).  Previously computational/cited only in this repo. -/
theorem Hfam_no4 {m k : Nat} (hk : k + 1 ≤ 4 * m) :
    ∀ a b c d, a ∈ Hfam m k → b ∈ Hfam m k → c ∈ Hfam m k →
      d ∈ Hfam m k → DisjVec a b → DisjVec a c → DisjVec a d →
      DisjVec b c → DisjVec b d → DisjVec c d → False := by
  apply Wfam_no4_of_total_lt
  rw [Hweights_total hk]
  have hp : 1 ≤ m * (k + 1) := by
    apply Nat.mul_pos <;> omega
  omega

/-- Exact counts, `m = 3` (`n = 13`, certified rung control):
`|P| = 7936`, `|H^k| = 7924, 7924, 7897, 7870`. -/
theorem Pfam_length_m3 : (Pfam 3).length = 7936 := by
  rw [Pfam, Wfam_length]; decide

theorem Hfam_length_m3 : ∀ k ≤ 3, (Hfam 3 k).length + 12 ≤ 7936 := by
  intro k hk
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;>
    · rw [Hfam, Wfam_length]; decide

/-- Exact counts, `m = 4` (`n = 17`, certified rung control):
`|P| = 128888`, best `|H^k| = 128768`, margin `120`. -/
theorem Pfam_length_m4 : (Pfam 4).length = 128888 := by
  rw [Pfam, Wfam_length]; decide

theorem Hfam_length_m4 : ∀ k ≤ 4, (Hfam 4 k).length + 120 ≤ 128888 := by
  intro k hk
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;>
    · rw [Hfam, Wfam_length]; decide

/-- **Headline, `m = 5` (`n = 21`, next rung): `|P| = 2078148`
and every competitor `H^k`, `k ≤ 5`, is at least `1140` smaller.**
Competitor elimination only — `e(21,4) = 2078148` is still
CANDIDATE, LP-dual upper bound is the wall. -/
theorem Pfam_length_m5 : (Pfam 5).length = 2078148 := by
  rw [Pfam, Wfam_length]; decide

theorem Hfam_length_m5 : ∀ k ≤ 5, (Hfam 5 k).length + 1140 ≤ 2078148 := by
  intro k hk
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;>
    · rw [Hfam, Wfam_length]; decide

/-- Stretch rung, `m = 6` (`n = 25`): `|P| = 33386850`, every
`H^k`, `k ≤ 6`, at least `10626` smaller.  Finite rung, not a
uniform margin theorem. -/
theorem Pfam_length_m6 : (Pfam 6).length = 33386850 := by
  rw [Pfam, Wfam_length]; decide

theorem Hfam_length_m6 :
    ∀ k ≤ 6, (Hfam 6 k).length + 10626 ≤ 33386850 := by
  intro k hk
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by
    omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · rw [Hfam, Wfam_length]; decide

/-- `P` beats every `H^k` at `m = 5`, stated against `|P|` itself
(not the numeral), so the margin cannot drift from the count. -/
theorem P_beats_H_m5 :
    ∀ k ≤ 5, (Hfam 5 k).length + 1140 ≤ (Pfam 5).length := by
  intro k hk
  rw [Pfam_length_m5]
  exact Hfam_length_m5 k hk

theorem P_beats_H_m6 :
    ∀ k ≤ 6, (Hfam 6 k).length + 10626 ≤ (Pfam 6).length := by
  intro k hk
  rw [Pfam_length_m6]
  exact Hfam_length_m6 k hk

/-- Boundary control: the margin is sharp at `m = 5` — `H^0`
attains it exactly, so `1140` cannot be improved. -/
theorem Hfam_m5_margin_sharp : (Hfam 5 0).length + 1140 = 2078148 := by
  rw [Hfam, Wfam_length]; decide

#print axioms Wfam_no4_of_total_lt
#print axioms Hfam_no4
#print axioms Hweights_total
#print axioms P_beats_H_m5
#print axioms P_beats_H_m6
#print axioms Hfam_m5_margin_sharp

end KleitmanH
