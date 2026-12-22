/-!
# Kleitman `s = 5`, `n = 5m+1`: the `e(16,5)` probe (`m = 3`)

Core Lean only, self-contained.  Clone of the plan (never the status) of
`novel/kleitman-general-m/HCompetitors.lean` (`s = 4`): characteristic
vectors, a DP count proved equal to the filtered family, and the uniform
weighted mechanism.  Here `n = 5m+1`, i.e. in Chi–Kupavskii–Sokolov–Wang
notation (arXiv:2612.09792) `c = 1`, `ell = 4`, so the candidate
`P = {E : |E| + |E ∩ L| ≥ m+1}`, `|L| = ell - 1 = 3`, has three marked
points of weight 2 and threshold `m+1`.  The two-valued competitors are
`H^k = {E : k|E| + |E ∩ A_k| ≥ m(k+1)}`, `|A_k| = 5m-k-1`.

Certified here, in Lean:

* `Wfam_no5_of_total_lt` — any weighted family with total ground weight
  `< 5t` has no 5 pairwise disjoint members (distinctness not needed).
* `Pfam5_no5`, `Hfam5_no5` — `P` and every `H^k` are admissible,
  all `m`, via exact ground weights `5m+4 < 5(m+1)` and
  `5m(k+1)-1 < 5·m(k+1)`.
* Exact counts by kernel `decide` on the proved DP: `|P| = 60, 2008,
  65116` at `m = 1, 2, 3`, with `H^k` margins `0, 0, 4`; stretch rung
  `m = 4`: `|P| = 2092585`, margin `73` over `k ≤ 4`.  At `m = 3`
  the margin is exactly `4`, attained by `H^0` and `H^1`, and every
  extended two-valued competitor `k ≤ 14` is also at least `4` smaller.
* Boundary falsifier: four marked points (total weight `20 = 5t`)
  give a strictly larger family (`65185 > 65116`) that DOES contain
  five pairwise disjoint members, so three marked points and the
  strict `< 5t` are both load-bearing.

**Exact wall.**  This is candidate + competitor elimination, not the
upper bound: `e(16,5) = 65116` is **CANDIDATE**.  The size-profile LP
bound is `65323` (gap `207`; see README), so an LP/compression
certificate must close a gap of 207, equivalently force 420 omissions
in a shifted upset extremizer.  No priority claim: `P`/`H^k` are the
classical Chi–Wang candidates; what is new here is the Lean probe.
-/

namespace KleitmanE165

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

/-- **Uniform mechanism, `s = 5`.**  Any weighted family whose total
ground weight is `< 5t` has no 5 pairwise disjoint members. -/
theorem Wfam_no5_of_total_lt {ws : List Nat} {t : Nat}
    (h : wtotal ws < 5 * t) :
    ∀ a b c d e, a ∈ Wfam ws t → b ∈ Wfam ws t → c ∈ Wfam ws t →
      d ∈ Wfam ws t → e ∈ Wfam ws t →
      DisjVec a b → DisjVec a c → DisjVec a d → DisjVec a e →
      DisjVec b c → DisjVec b d → DisjVec b e →
      DisjVec c d → DisjVec c e → DisjVec d e → False := by
  intro a b c d e ha hb hc hd he hab hac had hae hbc hbd hbe hcd hce hde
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
  obtain ⟨hlene, hse⟩ := hmem e he
  have lo1 : (orVec a b).length = ws.length := by
    rw [orVec_length (by omega), hlena]
  have lo2 : (orVec (orVec a b) c).length = ws.length := by
    rw [orVec_length (by omega), lo1]
  have lo3 : (orVec (orVec (orVec a b) c) d).length = ws.length := by
    rw [orVec_length (by omega), lo2]
  have lo4 : (orVec (orVec (orVec (orVec a b) c) d) e).length =
      ws.length := by
    rw [orVec_length (by omega), lo3]
  have d1 : DisjVec (orVec a b) c :=
    disjVec_or_left hac hbc (by omega) (by omega)
  have d2 : DisjVec (orVec (orVec a b) c) d :=
    disjVec_or_left (disjVec_or_left had hbd (by omega) (by omega))
      hcd (by omega) (by omega)
  have d3 : DisjVec (orVec (orVec (orVec a b) c) d) e :=
    disjVec_or_left
      (disjVec_or_left (disjVec_or_left hae hbe (by omega) (by omega))
        hce (by omega) (by omega)) hde (by omega) (by omega)
  have hsum : wsum ws (orVec (orVec (orVec (orVec a b) c) d) e) =
      wsum ws a + wsum ws b + wsum ws c + wsum ws d + wsum ws e := by
    rw [wsum_or_of_disj ws d3 lo3 hlene,
      wsum_or_of_disj ws d2 lo2 hlend,
      wsum_or_of_disj ws d1 lo1 hlenc,
      wsum_or_of_disj ws hab hlena hlenb]
  have hle := wsum_le_wtotal ws lo4
  omega

/-- Weights of `P` at `n = 5m+1`: three marked points of weight 2,
`5m-2` ordinary points of weight 1.  Threshold `m+1`. -/
def Pweights5 (m : Nat) : List Nat :=
  List.replicate 3 2 ++ List.replicate (5 * m - 2) 1

/-- Weights of `H^k` at `n = 5m+1`: `5m-k-1` points of weight
`k+1`, `k+2` points of weight `k`.  Threshold `m(k+1)`. -/
def Hweights5 (m k : Nat) : List Nat :=
  List.replicate (5 * m - k - 1) (k + 1) ++ List.replicate (k + 2) k

def Pfam5 (m : Nat) : List (List Bool) := Wfam (Pweights5 m) (m + 1)

def Hfam5 (m k : Nat) : List (List Bool) :=
  Wfam (Hweights5 m k) (m * (k + 1))

theorem Pweights5_length {m : Nat} (hm : 1 ≤ m) :
    (Pweights5 m).length = 5 * m + 1 := by
  simp only [Pweights5, List.length_append, List.length_replicate]
  omega

theorem Pweights5_total {m : Nat} (hm : 1 ≤ m) :
    wtotal (Pweights5 m) = 5 * m + 4 := by
  simp only [Pweights5, wtotal_append, wtotal_replicate]
  omega

theorem Hweights5_length {m k : Nat} (hk : k + 1 ≤ 5 * m) :
    (Hweights5 m k).length = 5 * m + 1 := by
  simp only [Hweights5, List.length_append, List.length_replicate]
  omega

/-- Exact ground weight of `H^k`: one below `5` times threshold. -/
theorem Hweights5_total_aux {A k m : Nat} (hA : A + k + 1 = 5 * m) :
    A * (k + 1) + (k + 2) * k = 5 * (m * (k + 1)) - 1 := by
  have hthr : 5 * (m * (k + 1)) =
      A * k + A + (k * k + 2 * k) + 1 := by
    have e : 5 * (m * (k + 1)) = (5 * m) * (k + 1) := by
      rw [Nat.mul_assoc]
    rw [e, ← hA]
    simp only [Nat.add_mul, Nat.mul_succ, Nat.one_mul]
    omega
  have htot : A * (k + 1) + (k + 2) * k =
      A * k + A + (k * k + 2 * k) := by
    simp only [Nat.mul_succ, Nat.add_mul]
  omega

theorem Hweights5_total {m k : Nat} (hk : k + 1 ≤ 5 * m) :
    wtotal (Hweights5 m k) = 5 * (m * (k + 1)) - 1 := by
  simp only [Hweights5, wtotal_append, wtotal_replicate]
  exact Hweights5_total_aux (by omega)

/-- `P` has no 5 pairwise disjoint members, every `m ≥ 1`. -/
theorem Pfam5_no5 {m : Nat} (hm : 1 ≤ m) :
    ∀ a b c d e, a ∈ Pfam5 m → b ∈ Pfam5 m → c ∈ Pfam5 m →
      d ∈ Pfam5 m → e ∈ Pfam5 m →
      DisjVec a b → DisjVec a c → DisjVec a d → DisjVec a e →
      DisjVec b c → DisjVec b d → DisjVec b e →
      DisjVec c d → DisjVec c e → DisjVec d e → False :=
  Wfam_no5_of_total_lt (by rw [Pweights5_total hm]; omega)

/-- Every `H^k` has no 5 pairwise disjoint members. -/
theorem Hfam5_no5 {m k : Nat} (hk : k + 1 ≤ 5 * m) :
    ∀ a b c d e, a ∈ Hfam5 m k → b ∈ Hfam5 m k → c ∈ Hfam5 m k →
      d ∈ Hfam5 m k → e ∈ Hfam5 m k →
      DisjVec a b → DisjVec a c → DisjVec a d → DisjVec a e →
      DisjVec b c → DisjVec b d → DisjVec b e →
      DisjVec c d → DisjVec c e → DisjVec d e → False := by
  apply Wfam_no5_of_total_lt
  rw [Hweights5_total hk]
  have hp : 1 ≤ m * (k + 1) := Nat.mul_pos (by omega) (by omega)
  omega

/-- Exact counts, `m = 1` (`n = 6`, boundary control): margin `0`. -/
theorem Pfam5_length_m1 : (Pfam5 1).length = 60 := by
  rw [Pfam5, Wfam_length]; decide

theorem Hfam5_length_m1 : ∀ k ≤ 1, (Hfam5 1 k).length ≤ 60 := by
  intro k hk
  have : k = 0 ∨ k = 1 := by omega
  rcases this with rfl | rfl <;> · rw [Hfam5, Wfam_length]; decide

/-- Exact counts, `m = 2` (`n = 11`, boundary control): margin `0`. -/
theorem Pfam5_length_m2 : (Pfam5 2).length = 2008 := by
  rw [Pfam5, Wfam_length]; decide

theorem Hfam5_length_m2 : ∀ k ≤ 2, (Hfam5 2 k).length ≤ 2008 := by
  intro k hk
  have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases this with rfl | rfl | rfl <;> · rw [Hfam5, Wfam_length]; decide

/-- **Headline, `m = 3` (`n = 16`): `|P| = 65116` and every
candidate competitor `H^k`, `k ≤ 3`, is at least `4` smaller.**
Competitor elimination only — `e(16,5) = 65116` is CANDIDATE. -/
theorem Pfam5_length_m3 : (Pfam5 3).length = 65116 := by
  rw [Pfam5, Wfam_length]; decide

theorem Hfam5_length_m3 :
    ∀ k ≤ 3, (Hfam5 3 k).length + 4 ≤ 65116 := by
  intro k hk
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;>
    · rw [Hfam5, Wfam_length]; decide

/-- Extended two-valued competitors at `m = 3`: even `k ≤ 14`
(beyond the candidate range `k ≤ m`) stay at least `4` below `P`. -/
theorem Hfam5_length_m3_extended :
    ∀ k ≤ 14, (Hfam5 3 k).length + 4 ≤ 65116 := by
  intro k hk
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨
      k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨
      k = 14 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · rw [Hfam5, Wfam_length]; decide

/-- Margin `4` is sharp at `m = 3`: `H^0` (and `H^1`) attain it. -/
theorem Hfam5_m3_margin_sharp :
    (Hfam5 3 0).length + 4 = 65116 ∧
    (Hfam5 3 1).length + 4 = 65116 := by
  constructor <;> rw [Hfam5, Wfam_length] <;> decide

theorem P_beats_H_m3 :
    ∀ k ≤ 3, (Hfam5 3 k).length + 4 ≤ (Pfam5 3).length := by
  intro k hk
  rw [Pfam5_length_m3]
  exact Hfam5_length_m3 k hk

/-- Stretch rung, `m = 4` (`n = 21`): margin grows to `73`. -/
theorem Pfam5_length_m4 : (Pfam5 4).length = 2092585 := by
  rw [Pfam5, Wfam_length]; decide

theorem Hfam5_length_m4 :
    ∀ k ≤ 4, (Hfam5 4 k).length + 73 ≤ 2092585 := by
  intro k hk
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;>
    · rw [Hfam5, Wfam_length]; decide


def disjB : List Bool → List Bool → Bool
  | [], _ => true
  | _ :: _, [] => true
  | a :: v, b :: w => !(a && b) && disjB v w

theorem disjVec_of_disjB : ∀ {v w : List Bool},
    disjB v w = true → DisjVec v w := by
  intro v
  induction v with
  | nil => intro w _; trivial
  | cons a v ih =>
      intro w h
      cases w with
      | nil => trivial
      | cons b w =>
          simp only [disjB, Bool.and_eq_true] at h
          refine ⟨?_, ih h.2⟩
          intro hab
          rw [hab.1, hab.2] at h
          simp at h

/-- **Boundary falsifier.**  Four marked points of weight 2 (total
weight `20 = 5t`, `t = 4`) give a larger family, `65185 > 65116`,
but it contains five pairwise disjoint members
`{0,1}, {2,3}, {4,5,6,7}, {8,9,10,11}, {12,13,14,15}` (scores
`4,4,4,4,4`).  So `H` beats `P` exactly when the strict budget
`< 5t` is violated: the falsifier the probe had to survive. -/
def fourMarkedWeights : List Nat :=
  List.replicate 4 2 ++ List.replicate 12 1

theorem fourMarked_count :
    (Wfam fourMarkedWeights 4).length = 65185 := by
  rw [Wfam_length]; decide

theorem fourMarked_total : wtotal fourMarkedWeights = 20 := by decide

theorem fourMarked_has_five_disjoint :
    let ws := fourMarkedWeights
    let a : List Bool :=
      [true, true, false, false, false, false, false, false,
       false, false, false, false, false, false, false, false]
    let b : List Bool :=
      [false, false, true, true, false, false, false, false,
       false, false, false, false, false, false, false, false]
    let c : List Bool :=
      [false, false, false, false, true, true, true, true,
       false, false, false, false, false, false, false, false]
    let d : List Bool :=
      [false, false, false, false, false, false, false, false,
       true, true, true, true, false, false, false, false]
    let e : List Bool :=
      [false, false, false, false, false, false, false, false,
       false, false, false, false, true, true, true, true]
    4 ≤ wsum ws a ∧ 4 ≤ wsum ws b ∧ 4 ≤ wsum ws c ∧
    4 ≤ wsum ws d ∧ 4 ≤ wsum ws e ∧
    DisjVec a b ∧ DisjVec a c ∧ DisjVec a d ∧ DisjVec a e ∧
    DisjVec b c ∧ DisjVec b d ∧ DisjVec b e ∧
    DisjVec c d ∧ DisjVec c e ∧ DisjVec d e := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first | decide | (apply disjVec_of_disjB; decide)

#print axioms Wfam_no5_of_total_lt
#print axioms Pfam5_no5
#print axioms Hfam5_no5
#print axioms P_beats_H_m3
#print axioms Hfam5_m3_margin_sharp
#print axioms fourMarked_has_five_disjoint

end KleitmanE165
