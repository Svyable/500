import Init

/-!
Restricted dilate sums `a + 2*b` with `a ≠ b`.

For a finite set `A` of integers with `|A| = k ≥ 4`,
`|{a + 2*b : a, b ∈ A, a ≠ b}| ≥ 3*k - 4`.
The bound is sharp: every `k`-term arithmetic progression attains it.
The hypothesis `k ≥ 4` and the constant `3*k - 4` are both necessary.
-/

namespace RestrictedDilate

/-! ### Sorted finite sets -/

/-- A finite integer set, stored in strictly increasing order. -/
def IsSet (A : List Int) : Prop := A.Pairwise (· < ·)

theorem pairwise_ne_of_sorted {A : List Int} (h : IsSet A) : A.Pairwise (· ≠ ·) :=
  h.imp (fun hlt => Int.ne_of_lt hlt)

theorem nodup_of_sorted {A : List Int} (h : IsSet A) : A.Nodup :=
  pairwise_ne_of_sorted h

theorem head_mem {A : List Int} (hA : A ≠ []) : A.head hA ∈ A := by
  cases A with
  | nil => cases hA rfl
  | cons a as => simp

theorem head_le_of_sorted {A : List Int} (hs : IsSet A) (hA : A ≠ []) {x : Int}
    (hx : x ∈ A) : A.head hA ≤ x := by
  cases A with
  | nil => cases hA rfl
  | cons a as =>
    simp at hx
    cases hx with
    | inl heq => simp [heq]
    | inr hmem =>
      have hp : (a :: as).Pairwise (· < ·) := hs
      exact Int.le_of_lt ((List.pairwise_cons.mp hp).1 x hmem)

theorem getLast_mem {A : List Int} (hA : A ≠ []) : A.getLast hA ∈ A :=
  List.getLast_mem hA

theorem le_getLast_of_sorted {A : List Int} (hs : IsSet A) (hA : A ≠ []) {x : Int}
    (hx : x ∈ A) : x ≤ A.getLast hA := by
  induction A generalizing x with
  | nil => cases hA rfl
  | cons a as ih =>
    cases as with
    | nil =>
      simp at hx
      simp [hx]
    | cons b bs =>
      have hp : (a :: b :: bs).Pairwise (· < ·) := hs
      have htail : (b :: bs).Pairwise (· < ·) := (List.pairwise_cons.mp hp).2
      have hx' : x = a ∨ x ∈ b :: bs := by simpa using hx
      cases hx' with
      | inl heq =>
        have hlastMem : (b :: bs).getLast (by simp) ∈ b :: bs := List.getLast_mem (by simp)
        have hlt : a < (b :: bs).getLast (by simp) :=
          (List.pairwise_cons.mp hp).1 _ hlastMem
        have hle : (b :: bs).getLast (by simp) ≤ (a :: b :: bs).getLast (by simp) := by
          have := ih htail (by simp) (x := (b :: bs).getLast (by simp)) hlastMem
          simp
        simp [heq]
        exact Int.le_of_lt (Int.lt_of_lt_of_le hlt hle)
      | inr hmem =>
        have := ih htail (by simp) hmem
        simp [this]

/-! ### Duplicate removal -/

theorem nodup_eraseDups (xs : List Int) : xs.eraseDups.Nodup := by
  match xs with
  | [] => simp
  | a :: as =>
    rw [List.eraseDups_cons, List.nodup_cons]
    constructor
    · intro hmem
      have hmem' : a ∈ as.filter (fun b => !b == a) := (List.mem_eraseDups).1 hmem
      have hf := (List.mem_filter.mp hmem').2
      simp at hf
    · exact nodup_eraseDups (as.filter fun b => !b == a)
termination_by xs.length
decreasing_by
  simp
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem length_le_of_nodup_subset {xs ys : List Int} (hn : xs.Nodup)
    (hsub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    have hx : x ∈ ys := hsub x (by simp)
    have hnodup : xs.Nodup := (List.nodup_cons.mp hn).2
    have hxnot : x ∉ xs := (List.nodup_cons.mp hn).1
    have hsub' : ∀ y ∈ xs, y ∈ ys.erase x := by
      intro y hy
      have hyx : y ≠ x := by
        intro heq
        exact hxnot (heq ▸ hy)
      exact (List.mem_erase_of_ne hyx).2 (hsub y (by simp [hy]))
    have ih' := ih hnodup hsub'
    have hlen : (ys.erase x).length = ys.length - 1 := List.length_erase_of_mem hx
    have hpos : 0 < ys.length := List.length_pos_of_mem hx
    simp
    omega

/-! ### Restricted dilate sumset -/

/-- All restricted sums `a + 2*b` with `a ≠ b`, duplicates retained. -/
def rawSums (A : List Int) : List Int :=
  A.flatMap fun a => (A.filter fun b => b ≠ a).map fun b => a + 2 * b

def rlist (A : List Int) : List Int := (rawSums A).eraseDups

def rcard (A : List Int) : Nat := (rlist A).length

theorem mem_filter_ne {A : List Int} {a b : Int} :
    b ∈ A.filter (fun t => t ≠ a) ↔ b ∈ A ∧ b ≠ a := by
  simp [List.mem_filter]

theorem mem_rawSums {A : List Int} {x : Int} :
    x ∈ rawSums A ↔ ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ x = a + 2 * b := by
  constructor
  · intro hx
    simp [rawSums] at hx
    rcases hx with ⟨a, ha, b, hbne, hx⟩
    refine ⟨a, ha, b, hbne.1, ?_, hx.symm⟩
    intro hab
    exact hbne.2 hab.symm
  · intro hx
    rcases hx with ⟨a, ha, b, hb, hne, hx⟩
    simp [rawSums]
    refine ⟨a, ha, b, ⟨hb, ?_⟩, hx.symm⟩
    intro hba
    exact hne hba.symm

theorem mem_rlist {A : List Int} {x : Int} : x ∈ rlist A ↔ x ∈ rawSums A := by
  simp [rlist, List.mem_eraseDups]

theorem rlist_nodup (A : List Int) : (rlist A).Nodup :=
  nodup_eraseDups _

theorem length_le_rcard {A xs : List Int} (hn : xs.Nodup)
    (hmem : ∀ x ∈ xs, x ∈ rawSums A) : xs.length ≤ rcard A := by
  apply length_le_of_nodup_subset hn
  intro x hx
  exact (mem_rlist).2 (hmem x hx)

theorem raw_of_pair {A : List Int} {a b : Int} (ha : a ∈ A) (hb : b ∈ A) (hne : a ≠ b) :
    a + 2 * b ∈ rawSums A :=
  mem_rawSums.2 ⟨a, ha, b, hb, hne, rfl⟩

theorem rcard_eq_of_mem {A B : List Int}
    (h : ∀ x, x ∈ rawSums A ↔ x ∈ rawSums B) : rcard A = rcard B := by
  apply Nat.le_antisymm
  · apply length_le_of_nodup_subset (rlist_nodup A)
    intro x hx
    have hxraw : x ∈ rawSums A := (mem_rlist).1 hx
    exact (mem_rlist).2 ((h x).1 hxraw)
  · apply length_le_of_nodup_subset (rlist_nodup B)
    intro x hx
    have hxraw : x ∈ rawSums B := (mem_rlist).1 hx
    exact (mem_rlist).2 ((h x).2 hxraw)

/-! ### Intervals and attainment -/

/-- The interval `{0, 1, ..., k-1}`. -/
def interval (k : Nat) : List Int := (List.range k).map Int.ofNat

theorem mem_interval {k : Nat} {x : Int} :
    x ∈ interval k ↔ ∃ n : Nat, n < k ∧ x = (n : Int) := by
  constructor
  · intro hx
    simp [interval] at hx
    rcases hx with ⟨n, hn, hx⟩
    exact ⟨n, hn, hx.symm⟩
  · intro hx
    rcases hx with ⟨n, hn, hx⟩
    simp [interval]
    exact ⟨n, hn, hx.symm⟩

theorem interval_sorted (k : Nat) : IsSet (interval k) := by
  induction k with
  | zero => simp [interval, IsSet]
  | succ k ih =>
    have hpair : (interval (k + 1)).Pairwise (· < ·) := by
      -- `interval (k+1) = interval k ++ [k]`
      have hsplit : interval (k + 1) = interval k ++ [(k : Int)] := by
        simp [interval, List.range_succ]
      rw [hsplit, List.pairwise_append]
      refine ⟨ih, by simp, ?_⟩
      intro x hx y hy
      simp at hy
      subst hy
      rcases (mem_interval.1 hx) with ⟨n, hn, rfl⟩
      exact Int.ofNat_lt.2 hn
    exact hpair

theorem interval_length (k : Nat) : (interval k).length = k := by
  simp [interval]

theorem interval_sum_bounds {k : Nat} (_hk : 2 ≤ k) {a b : Int}
    (ha : a ∈ interval k) (hb : b ∈ interval k) (hne : a ≠ b) :
    1 ≤ a + 2 * b ∧ a + 2 * b ≤ 3 * ((k : Int) - 1) - 1 := by
  rcases mem_interval.1 ha with ⟨na, hna, rfl⟩
  rcases mem_interval.1 hb with ⟨nb, hnb, rfl⟩
  have hna' : (na : Int) ≤ (k : Int) - 1 := by omega
  have hnb' : (nb : Int) ≤ (k : Int) - 1 := by omega
  have hna0 : (0 : Int) ≤ na := by omega
  have hnb0 : (0 : Int) ≤ nb := by omega
  constructor
  · -- minimum restricted sum on an interval of length ≥ 2 is 1
    cases na with
    | zero =>
      have : nb ≠ 0 := by
        intro h
        apply hne
        simp [h]
      have : 1 ≤ nb := Nat.succ_le_of_lt (Nat.pos_of_ne_zero this)
      omega
    | succ na =>
      cases nb with
      | zero => omega
      | succ nb => omega
  · omega

theorem interval_sum_mem {k : Nat} (hk : 4 ≤ k) {v : Int}
    (hlo : 1 ≤ v) (hhi : v ≤ 3 * ((k : Int) - 1) - 1) :
    v ∈ rawSums (interval k) := by
  let n : Int := (k : Int) - 1
  have hn : 3 ≤ n := by omega
  have hkpos : 0 < k := by omega
  -- three explicit witnesses
  by_cases h1 : v ≤ n
  · -- v = v + 2*0
    have hv0 : 0 ≤ v := by omega
    let m := v.toNat
    have hm : (m : Int) = v := Int.toNat_of_nonneg hv0
    have hmk : m < k := by
      have : (m : Int) < k := by omega
      exact Int.ofNat_lt.1 this
    have h0 : (0 : Int) ∈ interval k := mem_interval.2 ⟨0, hkpos, rfl⟩
    have hvmem : v ∈ interval k := mem_interval.2 ⟨m, hmk, hm.symm⟩
    have hne : v ≠ 0 := by omega
    simpa using raw_of_pair hvmem h0 hne
  · by_cases h2 : v ≤ 2 * n
    · -- n < v ≤ 2n
      have hvn : n < v := Int.not_le.1 h1
      cases Int.emod_two_eq v with
      | inl heven =>
        -- v = 0 + 2*(v/2)
        have hdiv : v / 2 * 2 = v := Int.ediv_mul_cancel_of_emod_eq_zero heven
        have hb0 : 0 ≤ v / 2 := by
          have : 0 ≤ v := by omega
          exact Int.ediv_nonneg this (by omega)
        let m := (v / 2).toNat
        have hm : (m : Int) = v / 2 := Int.toNat_of_nonneg hb0
        have hmk : m < k := by
          have : v / 2 ≤ n := by
            have : v ≤ 2 * n := h2
            omega
          have : (m : Int) < k := by omega
          exact Int.ofNat_lt.1 this
        have h0 : (0 : Int) ∈ interval k := mem_interval.2 ⟨0, hkpos, rfl⟩
        have hbmem : v / 2 ∈ interval k := mem_interval.2 ⟨m, hmk, hm.symm⟩
        have hne : (0 : Int) ≠ v / 2 := by
          have : 0 < v / 2 := by omega
          omega
        have hsum : (0 : Int) + 2 * (v / 2) = v := by omega
        simpa [hsum] using raw_of_pair h0 hbmem hne
      | inr hodd =>
        -- v = 1 + 2*((v-1)/2)
        have hodd' : (v - 1) % 2 = 0 := by omega
        have hdiv : (v - 1) / 2 * 2 = v - 1 := Int.ediv_mul_cancel_of_emod_eq_zero hodd'
        have hb0 : 0 ≤ (v - 1) / 2 := Int.ediv_nonneg (by omega) (by omega)
        let m := ((v - 1) / 2).toNat
        have hm : (m : Int) = (v - 1) / 2 := Int.toNat_of_nonneg hb0
        have hmk : m < k := by
          have : (v - 1) / 2 ≤ n := by omega
          have : (m : Int) < k := by omega
          exact Int.ofNat_lt.1 this
        have h1mem : (1 : Int) ∈ interval k := mem_interval.2 ⟨1, by omega, rfl⟩
        have hbmem : (v - 1) / 2 ∈ interval k := mem_interval.2 ⟨m, hmk, hm.symm⟩
        have hne : (1 : Int) ≠ (v - 1) / 2 := by
          -- v ≥ n+1 ≥ 4 and v odd, so (v-1)/2 ≥ 2
          have : 2 ≤ (v - 1) / 2 := by omega
          omega
        have hsum : (1 : Int) + 2 * ((v - 1) / 2) = v := by omega
        simpa [hsum] using raw_of_pair h1mem hbmem hne
    · -- 2n < v ≤ 3n-1, witness (v-2n, n)
      have hv : 2 * n < v := Int.not_le.1 h2
      have ha0 : 0 ≤ v - 2 * n := by omega
      let m := (v - 2 * n).toNat
      have hm : (m : Int) = v - 2 * n := Int.toNat_of_nonneg ha0
      have hmk : m < k := by
        have : v - 2 * n ≤ n - 1 := by omega
        have : (m : Int) < k := by omega
        exact Int.ofNat_lt.1 this
      have hn0 : 0 ≤ n := by omega
      let nk := n.toNat
      have hnk : (nk : Int) = n := Int.toNat_of_nonneg hn0
      have hnkk : nk < k := by
        have : n < k := by omega
        exact Int.ofNat_lt.1 (by omega)
      have hamem : v - 2 * n ∈ interval k := mem_interval.2 ⟨m, hmk, hm.symm⟩
      have hbmem : n ∈ interval k := mem_interval.2 ⟨nk, hnkk, hnk.symm⟩
      have hne : v - 2 * n ≠ n := by omega
      have hsum : (v - 2 * n) + 2 * n = v := by omega
      simpa [hsum] using raw_of_pair hamem hbmem hne

theorem interval_rcard {k : Nat} (hk : 4 ≤ k) : rcard (interval k) = 3 * k - 4 := by
  -- lower bound: the `3k-4` consecutive integers `1, ..., 3k-4` all occur
  let vals : List Int := (List.range (3 * k - 4)).map fun i => ((i + 1 : Nat) : Int)
  have hnodup : vals.Nodup := by
    -- consecutive integers, hence duplicate-free
    have hpair : vals.Pairwise (· ≠ ·) :=
      List.Pairwise.map (fun i : Nat => Int.ofNat (i + 1))
        (fun a b hne heq => hne (by
          have := Int.ofNat_inj.1 heq
          omega))
        List.nodup_range
    exact hpair
  have hmem : ∀ x ∈ vals, x ∈ rawSums (interval k) := by
    intro x hx
    simp [vals] at hx
    rcases hx with ⟨i, hi, hx⟩
    have hlo : 1 ≤ x := by omega
    have hhi : x ≤ 3 * ((k : Int) - 1) - 1 := by omega
    have := interval_sum_mem hk hlo hhi
    simpa [hx] using this
  have hlow : vals.length ≤ rcard (interval k) := length_le_rcard hnodup hmem
  have hlen : vals.length = 3 * k - 4 := by simp [vals]
  -- upper bound: every restricted sum lies in that same interval of integers
  have hupp : rcard (interval k) ≤ 3 * k - 4 := by
    have hsub : ∀ x ∈ rlist (interval k), x ∈ vals := by
      intro x hx
      have hxraw : x ∈ rawSums (interval k) := (mem_rlist).1 hx
      rcases mem_rawSums.1 hxraw with ⟨a, ha, b, hb, hne, hxeq⟩
      have hbnd := interval_sum_bounds (k := k) (by omega) ha hb hne
      have hx0 : 0 ≤ x - 1 := by omega
      let i := (x - 1).toNat
      have hi : (i : Int) = x - 1 := Int.toNat_of_nonneg hx0
      have hilt : i < 3 * k - 4 := by
        have hcast : (i : Int) < ((3 * k - 4 : Nat) : Int) := by omega
        exact Int.ofNat_lt.1 hcast
      simp [vals]
      refine ⟨i, hilt, ?_⟩
      omega
    have := length_le_of_nodup_subset (rlist_nodup (interval k)) hsub
    have hlenv : vals.length = 3 * k - 4 := hlen
    simpa [rcard, hlenv] using this
  omega

/-! ### Translation and even dilation -/

def shift (t : Int) (A : List Int) : List Int := A.map (· + t)

theorem mem_shift {t : Int} {A : List Int} {x : Int} :
    x ∈ shift t A ↔ x - t ∈ A := by
  constructor
  · intro hx
    simp [shift] at hx
    rcases hx with ⟨y, hy, rfl⟩
    simpa using hy
  · intro hx
    simp [shift]
    exact ⟨x - t, hx, by omega⟩

theorem shift_sorted {t : Int} {A : List Int} (h : IsSet A) : IsSet (shift t A) := by
  induction A with
  | nil => simp [shift, IsSet]
  | cons a as ih =>
    have hp : (a :: as).Pairwise (· < ·) := h
    have htail : IsSet as := (List.pairwise_cons.mp hp).2
    change (shift t (a :: as)).Pairwise (· < ·)
    simp only [shift, List.map_cons, List.pairwise_cons]
    constructor
    · intro y hy
      have hy' : y - t ∈ as := (mem_shift (t := t) (A := as)).1 hy
      have hlt : a < y - t := (List.pairwise_cons.mp hp).1 _ hy'
      omega
    · exact ih htail

theorem raw_shift {t : Int} {A : List Int} {x : Int} :
    x ∈ rawSums (shift t A) ↔ x - 3 * t ∈ rawSums A := by
  constructor
  · intro hx
    rcases mem_rawSums.1 hx with ⟨a, ha, b, hb, hne, hx⟩
    have ha' : a - t ∈ A := (mem_shift).1 ha
    have hb' : b - t ∈ A := (mem_shift).1 hb
    have hne' : a - t ≠ b - t := by omega
    refine mem_rawSums.2 ⟨a - t, ha', b - t, hb', hne', ?_⟩
    omega
  · intro hx
    rcases mem_rawSums.1 hx with ⟨a, ha, b, hb, hne, hx⟩
    have ha' : a + t ∈ shift t A := (mem_shift).2 (by simpa using ha)
    have hb' : b + t ∈ shift t A := (mem_shift).2 (by simpa using hb)
    have hne' : a + t ≠ b + t := by omega
    refine mem_rawSums.2 ⟨a + t, ha', b + t, hb', hne', ?_⟩
    omega

theorem rcard_shift (t : Int) (A : List Int) : rcard (shift t A) = rcard A := by
  apply Nat.le_antisymm
  · -- inject rlist (shift) into rlist A by subtracting 3t
    let f := fun x : Int => x - 3 * t
    have hnodup : ((rlist (shift t A)).map f).Nodup :=
      List.Pairwise.map f
        (fun a b hne heq => hne (by dsimp [f] at heq; omega))
        (rlist_nodup _)
    have hsub : ∀ y ∈ (rlist (shift t A)).map f, y ∈ rlist A := by
      intro y hy
      simp at hy
      rcases hy with ⟨x, hx, rfl⟩
      have hxraw : x ∈ rawSums (shift t A) := (mem_rlist).1 hx
      exact (mem_rlist).2 ((raw_shift).1 hxraw)
    have hlen := length_le_of_nodup_subset hnodup hsub
    simpa [rcard] using hlen
  · let f := fun x : Int => x + 3 * t
    have hnodup : ((rlist A).map f).Nodup :=
      List.Pairwise.map f
        (fun a b hne heq => hne (by dsimp [f] at heq; omega))
        (rlist_nodup _)
    have hsub : ∀ y ∈ (rlist A).map f, y ∈ rlist (shift t A) := by
      intro y hy
      simp at hy
      rcases hy with ⟨x, hx, rfl⟩
      have hxraw : x ∈ rawSums A := (mem_rlist).1 hx
      have : (x + 3 * t) - 3 * t ∈ rawSums A := by simpa using hxraw
      exact (mem_rlist).2 ((raw_shift).2 this)
    have hlen := length_le_of_nodup_subset hnodup hsub
    simpa [rcard] using hlen

def allEven (A : List Int) : Bool := A.all fun x => x % 2 == 0

def halfList (A : List Int) : List Int := A.map fun x => x / 2

theorem allEven_iff {A : List Int} : allEven A = true ↔ ∀ x ∈ A, x % 2 = 0 := by
  simp [allEven, List.all_eq_true]

theorem half_sorted {A : List Int} (hs : IsSet A) (he : allEven A = true) :
    IsSet (halfList A) := by
  induction A with
  | nil => simp [halfList, IsSet]
  | cons a as ih =>
    have hp : (a :: as).Pairwise (· < ·) := hs
    have htail : IsSet as := (List.pairwise_cons.mp hp).2
    have he' : allEven as = true := by
      simp [allEven] at he ⊢
      exact he.2
    have hae : a % 2 = 0 := by
      have := (allEven_iff.1 he) a (by simp)
      exact this
    change (halfList (a :: as)).Pairwise (· < ·)
    simp only [halfList, List.map_cons, List.pairwise_cons]
    constructor
    · intro y hy
      simp at hy
      rcases hy with ⟨z, hz, rfl⟩
      have hzlt : a < z := (List.pairwise_cons.mp hp).1 z hz
      have hze : z % 2 = 0 := (allEven_iff.1 he) z (by simp [hz])
      have ha2 : a / 2 * 2 = a := Int.ediv_mul_cancel_of_emod_eq_zero hae
      have hz2 : z / 2 * 2 = z := Int.ediv_mul_cancel_of_emod_eq_zero hze
      omega
    · exact ih htail he'

theorem raw_half {A : List Int} (he : allEven A = true) {x : Int} :
    x ∈ rawSums (halfList A) ↔ 2 * x ∈ rawSums A := by
  constructor
  · intro hx
    rcases mem_rawSums.1 hx with ⟨a, ha, b, hb, hne, hx⟩
    simp [halfList] at ha hb
    rcases ha with ⟨a0, ha0, rfl⟩
    rcases hb with ⟨b0, hb0, rfl⟩
    have hae : a0 % 2 = 0 := (allEven_iff.1 he) a0 ha0
    have hbe : b0 % 2 = 0 := (allEven_iff.1 he) b0 hb0
    have ha2 : a0 / 2 * 2 = a0 := Int.ediv_mul_cancel_of_emod_eq_zero hae
    have hb2 : b0 / 2 * 2 = b0 := Int.ediv_mul_cancel_of_emod_eq_zero hbe
    have hne' : a0 ≠ b0 := by
      intro h
      apply hne
      omega
    refine mem_rawSums.2 ⟨a0, ha0, b0, hb0, hne', ?_⟩
    omega
  · intro hx
    rcases mem_rawSums.1 hx with ⟨a, ha, b, hb, hne, hx⟩
    have hae : a % 2 = 0 := (allEven_iff.1 he) a ha
    have hbe : b % 2 = 0 := (allEven_iff.1 he) b hb
    have ha2 : a / 2 * 2 = a := Int.ediv_mul_cancel_of_emod_eq_zero hae
    have hb2 : b / 2 * 2 = b := Int.ediv_mul_cancel_of_emod_eq_zero hbe
    have ha' : a / 2 ∈ halfList A := by
      simp [halfList]
      exact ⟨a, ha, rfl⟩
    have hb' : b / 2 ∈ halfList A := by
      simp [halfList]
      exact ⟨b, hb, rfl⟩
    have hne' : a / 2 ≠ b / 2 := by
      intro h
      apply hne
      omega
    refine mem_rawSums.2 ⟨a / 2, ha', b / 2, hb', hne', ?_⟩
    omega

theorem nodup_map_half {xs : List Int} (hnd : xs.Nodup) (he : ∀ x ∈ xs, x % 2 = 0) :
    (xs.map fun x => x / 2).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx : x % 2 = 0 := he x (by simp)
    have hxs : ∀ y ∈ xs, y % 2 = 0 := fun y hy => he y (by simp [hy])
    have hnd' : xs.Nodup := (List.nodup_cons.mp hnd).2
    have hxnot : x ∉ xs := (List.nodup_cons.mp hnd).1
    simp only [List.map_cons, List.nodup_cons]
    constructor
    · intro hmem
      have hmem' : ∃ y, y ∈ xs ∧ y / 2 = x / 2 := by
        simpa using hmem
      rcases hmem' with ⟨y, hy, hyx⟩
      have hye : y % 2 = 0 := hxs y hy
      have hx2 : x / 2 * 2 = x := Int.ediv_mul_cancel_of_emod_eq_zero hx
      have hy2 : y / 2 * 2 = y := Int.ediv_mul_cancel_of_emod_eq_zero hye
      have hxy : x = y := by omega
      exact hxnot (hxy ▸ hy)
    · exact ih hnd' hxs

theorem rcard_half {A : List Int} (he : allEven A = true) :
    rcard (halfList A) = rcard A := by
  apply Nat.le_antisymm
  · let f := fun x : Int => 2 * x
    have hnodup : ((rlist (halfList A)).map f).Nodup :=
      List.Pairwise.map f
        (fun a b hne heq => hne (by dsimp [f] at heq; omega))
        (rlist_nodup _)
    have hsub : ∀ y ∈ (rlist (halfList A)).map f, y ∈ rlist A := by
      intro y hy
      simp at hy
      rcases hy with ⟨x, hx, rfl⟩
      exact (mem_rlist).2 ((raw_half he).1 ((mem_rlist).1 hx))
    have hlen := length_le_of_nodup_subset hnodup hsub
    simpa [rcard] using hlen
  · -- every restricted sum of an all-even set is even, so halving is injective on `rlist A`
    have hevenSum : ∀ x ∈ rlist A, x % 2 = 0 := by
      intro x hx
      have hxraw : x ∈ rawSums A := (mem_rlist).1 hx
      rcases mem_rawSums.1 hxraw with ⟨a, ha, b, hb, hne, hxeq⟩
      have hae : a % 2 = 0 := (allEven_iff.1 he) a ha
      have hbe : b % 2 = 0 := (allEven_iff.1 he) b hb
      omega
    let f := fun x : Int => x / 2
    have hnodup' : ((rlist A).map f).Nodup :=
      nodup_map_half (rlist_nodup A) hevenSum
    have hsub : ∀ y ∈ (rlist A).map f, y ∈ rlist (halfList A) := by
      intro y hy
      simp at hy
      rcases hy with ⟨x, hx, rfl⟩
      have hxraw : x ∈ rawSums A := (mem_rlist).1 hx
      have hxeven : x % 2 = 0 := hevenSum x hx
      have hx2 : x / 2 * 2 = x := Int.ediv_mul_cancel_of_emod_eq_zero hxeven
      have : 2 * (x / 2) ∈ rawSums A := by
        have : 2 * (x / 2) = x := by omega
        simpa [this] using hxraw
      exact (mem_rlist).2 ((raw_half he).2 this)
    have hlen := length_le_of_nodup_subset hnodup' hsub
    simpa [rcard] using hlen

/-! ### Normalization -/

def diameter (A : List Int) : Nat :=
  match A with
  | [] => 0
  | a :: as => (((a :: as).getLast (by simp)) - a).toNat

theorem diameter_half_lt {A : List Int} (hs : IsSet A) (he : allEven A = true)
    (hlen : 2 ≤ A.length) (hhead : A.head (by
      intro h; subst h; simp at hlen) = 0) :
    diameter (halfList A) < diameter A := by
  match A with
  | [] => simp at hlen
  | a :: as =>
    have hne : a :: as ≠ [] := by simp
    have hlastMem : (a :: as).getLast hne ∈ a :: as := List.getLast_mem hne
    have hlastEven : ((a :: as).getLast hne) % 2 = 0 := (allEven_iff.1 he) _ hlastMem
    have ha0 : a = 0 := by simpa using hhead
    have hlastGe : a ≤ (a :: as).getLast hne :=
      le_getLast_of_sorted hs hne (by simp)
    -- length ≥ 2 and sorted forces a positive even last element
    have hlastPos : 0 < (a :: as).getLast hne := by
      cases as with
      | nil => simp at hlen
      | cons b bs =>
        have hb : a < b := (List.pairwise_cons.mp hs).1 b (by simp)
        have hble : b ≤ (a :: b :: bs).getLast (by simp) :=
          le_getLast_of_sorted hs (by simp) (by simp)
        omega
    have hdiam : diameter (a :: as) = ((a :: as).getLast hne).toNat := by
      simp [diameter, ha0]
    have hmapNe : halfList (a :: as) ≠ [] := by simp [halfList]
    have hhalfDiam : diameter (halfList (a :: as)) =
        (((a :: as).getLast hne) / 2).toNat := by
      have hlast := List.getLast_map (f := fun x : Int => x / 2) (l := a :: as) hmapNe
      -- unfold diameter on the halved cons cell
      change (((halfList (a :: as)).getLast hmapNe) -
          (halfList (a :: as)).head hmapNe).toNat =
        (((a :: as).getLast hne) / 2).toNat
      have hhead0 : (halfList (a :: as)).head hmapNe = 0 := by
        simp [halfList, ha0]
      simp only [halfList] at hlast hhead0 ⊢
      rw [hlast, hhead0]
      simp
    have hdiv : ((a :: as).getLast hne) / 2 * 2 = (a :: as).getLast hne :=
      Int.ediv_mul_cancel_of_emod_eq_zero hlastEven
    have hhalfNonneg : 0 ≤ ((a :: as).getLast hne) / 2 := by omega
    have hlastNonneg : 0 ≤ (a :: as).getLast hne := by omega
    rw [hhalfDiam, hdiam]
    have hto1 : ((((a :: as).getLast hne) / 2).toNat : Int) =
        ((a :: as).getLast hne) / 2 := Int.toNat_of_nonneg hhalfNonneg
    have hto2 : ((((a :: as).getLast hne).toNat : Int)) =
        (a :: as).getLast hne := Int.toNat_of_nonneg hlastNonneg
    omega

/-- Repeatedly halve while the set is even and has at least two elements. -/
def normalizeFuel : Nat → List Int → List Int
  | 0, A => A
  | fuel + 1, A =>
    if allEven A && decide (2 ≤ A.length) then
      normalizeFuel fuel (halfList A)
    else
      A

def translate0 (A : List Int) : List Int :=
  match A with
  | [] => []
  | a :: _ => shift (-a) A

def normalize (A : List Int) : List Int :=
  let B := translate0 A
  normalizeFuel (diameter B) B

theorem translate0_sorted {A : List Int} (hs : IsSet A) : IsSet (translate0 A) := by
  cases A with
  | nil => simp [translate0, IsSet]
  | cons a as =>
    simpa [translate0] using shift_sorted (t := -a) hs

theorem translate0_length (A : List Int) : (translate0 A).length = A.length := by
  cases A <;> simp [translate0, shift]

theorem translate0_rcard (A : List Int) : rcard (translate0 A) = rcard A := by
  cases A with
  | nil => simp [translate0, rcard, rlist, rawSums]
  | cons a as => simpa [translate0] using rcard_shift (-a) (a :: as)

theorem translate0_head {A : List Int} (hA : A ≠ []) :
    (translate0 A).head (by
      cases A with
      | nil => cases hA rfl
      | cons a as => simp [translate0, shift]) = 0 := by
  cases A with
  | nil => cases hA rfl
  | cons a as =>
    simp [translate0, shift]
    omega

theorem half_length (A : List Int) : (halfList A).length = A.length := by
  simp [halfList]

theorem normalizeFuel_length (fuel : Nat) (A : List Int) :
    (normalizeFuel fuel A).length = A.length := by
  induction fuel generalizing A with
  | zero => simp [normalizeFuel]
  | succ fuel ih =>
    simp [normalizeFuel]
    split
    · rw [ih, half_length]
    · rfl

theorem normalizeFuel_sorted (fuel : Nat) {A : List Int} (hs : IsSet A)
    (heHead : ∀ hA : A ≠ [], A.head hA = 0) :
    IsSet (normalizeFuel fuel A) := by
  induction fuel generalizing A with
  | zero => simpa [normalizeFuel] using hs
  | succ fuel ih =>
    unfold normalizeFuel
    split
    · rename_i hcond
      have hand := Bool.and_eq_true_iff.1 hcond
      have he : allEven A = true := hand.1
      have hA : A ≠ [] := by
        have hlen : 2 ≤ A.length := of_decide_eq_true hand.2
        intro hnil
        subst hnil
        simp at hlen
      have hhalfHead : ∀ hB : halfList A ≠ [], (halfList A).head hB = 0 := by
        intro hB
        have hhead : A.head hA = 0 := heHead hA
        have := List.head_map (f := fun x : Int => x / 2) (l := A) hB
        simp [halfList, this, hhead]
      exact ih (half_sorted hs he) hhalfHead
    · exact hs

theorem normalizeFuel_rcard (fuel : Nat) (A : List Int) :
    rcard (normalizeFuel fuel A) = rcard A := by
  induction fuel generalizing A with
  | zero => simp [normalizeFuel]
  | succ fuel ih =>
    unfold normalizeFuel
    split
    · rename_i hcond
      have hand := Bool.and_eq_true_iff.1 hcond
      have he : allEven A = true := hand.1
      rw [ih, rcard_half he]
    · rfl

end RestrictedDilate
