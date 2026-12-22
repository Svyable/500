import Init

namespace DistinctSums

/-- Each subset occurs once, by first excluding and then including the head. -/
def sums : List Nat → List Nat
  | [] => [0]
  | x :: xs => sums xs ++ (sums xs).map (x + ·)

def Fits (n N : Nat) (xs : List Nat) : Prop :=
  xs.length = n ∧ xs.Pairwise (· < ·) ∧ (∀ x ∈ xs, 0 < x ∧ x ≤ N) ∧ (sums xs).Nodup

def mask : List Nat → Nat
  | [] => 1
  | x :: xs => mask xs ||| (mask xs <<< x)

theorem bit (xs : List Nat) (i : Nat) : (mask xs).testBit i = true ↔ i ∈ sums xs := by
  induction xs generalizing i with
  | nil =>
    cases i with
    | zero => decide
    | succ i => simp [mask, sums, Nat.testBit_succ, show 1 / 2 = 0 by decide]
  | cons x xs ih =>
    simp only [mask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, ih, sums, List.mem_append, List.mem_map]
    apply or_congr Iff.rfl
    constructor
    · rintro ⟨h, hm⟩
      exact ⟨i - x, hm, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨by omega, by simpa using hj⟩

def free (x : Nat) (xs : List Nat) : Bool :=
  (mask xs &&& (mask xs <<< x)) == 0

theorem step (x : Nat) (xs : List Nat) :
    (sums (x :: xs)).Nodup ↔ (sums xs).Nodup ∧ free x xs = true := by
  rw [sums, List.nodup_append, free, beq_iff_eq]
  constructor
  · rintro ⟨h, _, hd⟩
    refine ⟨h, Nat.eq_of_testBit_eq fun i => ?_⟩
    simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit]
    apply Bool.eq_false_iff.mpr
    intro he
    simp only [Bool.and_eq_true, bit, decide_eq_true_eq] at he
    obtain ⟨hi, hl, hm⟩ := he
    exact hd i hi (x + (i - x)) (List.mem_map.mpr ⟨_, hm, rfl⟩) (by omega)
  · rintro ⟨h, he⟩
    refine ⟨h, List.pairwise_map.mpr (h.imp fun hab eq => hab (Nat.add_left_cancel eq)), ?_⟩
    intro i hi j hj eq
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hj
    subst i
    have bad := congrArg (fun m : Nat => m.testBit (x + k)) he
    simp [Nat.testBit_and, Nat.testBit_shiftLeft, (bit _ _).mpr hi, (bit _ _).mpr hk] at bad

def good : List Nat → Bool
  | [] => true
  | x :: xs => good xs && free x xs

theorem good_iff (xs : List Nat) : good xs = true ↔ (sums xs).Nodup := by
  induction xs with
  | nil => simp [good, sums]
  | cons x xs ih => rw [good, Bool.and_eq_true, ih, step]

def candidates (N : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (candidates N n).flatMap fun xs =>
      ((List.range (xs.headD (N+1))).filter fun x => free x xs).map (· :: xs)

theorem cover {n N : Nat} {xs : List Nat} (h : Fits n N xs) : xs ∈ candidates N n := by
  induction xs generalizing n with
  | nil =>
    have e : n = 0 := h.1.symm
    simp [e, candidates]
  | cons x xs ih =>
    obtain ⟨rfl, ho, hb, hs⟩ := h
    rw [List.length_cons, candidates, List.mem_flatMap]
    obtain ⟨ha, ht⟩ := List.pairwise_cons.mp ho
    obtain ⟨hn, hf⟩ := (step x xs).mp hs
    refine ⟨xs, ih ⟨rfl, ht, fun y hy => hb y (by simp [hy]), hn⟩,
      List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨List.mem_range.mpr ?_, hf⟩, rfl⟩⟩
    cases xs with
    | nil => exact Nat.lt_succ_of_le (hb x (by simp)).2
    | cons y ys => exact ha y (by simp)

def scan : Nat → Nat → Nat → List Nat → List (List Nat)
  | 0, _, _, xs => [xs]
  | k+1, u, m, xs => (List.range u).flatMap fun x =>
      if m &&& (m <<< x) == 0 then scan k x (m ||| (m <<< x)) (x::xs) else []

theorem liftScan {N n : Nat} {xs : List Nat} (h : xs ∈ candidates N n) :
    ∀ (k : Nat) (ys : List Nat), ys ∈ scan k (xs.headD (N+1)) (mask xs) xs →
      ys ∈ scan (k+n) (N+1) 1 [] := by
  induction n generalizing xs with
  | zero =>
    simp [candidates] at h
    subst xs
    exact fun _ _ he => he
  | succ n ih =>
    rw [candidates, List.mem_flatMap] at h
    obtain ⟨zs, hz, hm⟩ := h
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
    obtain ⟨hr, hf⟩ := List.mem_filter.mp hx
    intro k ys he
    rw [show k + (n + 1) = k + 1 + n by omega]
    apply ih hz
    rw [scan, List.mem_flatMap]
    refine ⟨x, hr, ?_⟩
    unfold free at hf
    rw [ite_eq_left hf]
    exact he

theorem fastCover {N n : Nat} {xs : List Nat} (h : Fits n N xs) :
    xs ∈ scan n (N+1) 1 [] := by
  simpa using liftScan (cover h) 0 xs (by simp [scan])

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def layer (x : Nat) := if (1 : Nat) &&& (1 <<< x) == 0 then
  scan 5 x (1 ||| (1 <<< x)) [x] else []

theorem addLayer (x : Nat) : scan 6 (x+1) 1 [] = scan 6 x 1 [] ++ layer x := by
  rw [scan, List.range_succ, List.flatMap_append, scan]
  simp [layer]

theorem base : scan 6 14 1 [] = [] := by decide +kernel
theorem L14 : layer 14 = [] := by decide +kernel
theorem L15 : layer 15 = [] := by decide +kernel
theorem L16 : layer 16 = [] := by decide +kernel
theorem L17 : layer 17 = [] := by decide +kernel
theorem L18 : layer 18 = [] := by decide +kernel
theorem L19 : layer 19 = [] := by decide +kernel
theorem L20 : layer 20 = [] := by decide +kernel
theorem L21 : layer 21 = [] := by decide +kernel
theorem L22 : layer 22 = [] := by decide +kernel
theorem L23 : layer 23 = [] := by decide +kernel
theorem L24 : layer 24 = [[11,17,20,22,23,24]] := by decide +kernel

theorem six : scan 6 25 1 [] = [[11,17,20,22,23,24]] := by
  rw [addLayer 24, L24,
      addLayer 23, L23,
      addLayer 22, L22,
      addLayer 21, L21,
      addLayer 20, L20,
      addLayer 19, L19,
      addLayer 18, L18,
      addLayer 17, L17,
      addLayer 16, L16,
      addLayer 15, L15,
      addLayer 14, L14, base]
  rfl

theorem five : candidates 13 5 = [[3,6,11,12,13],[6,9,11,12,13]] := by decide +kernel
theorem nine : (sums [77,117,137,148,154,157,159,160,161]).Nodup :=
  (good_iff _).mp (by decide +kernel)

theorem classifyFive (xs : List Nat) :
    Fits 5 13 xs ↔ xs = [3,6,11,12,13] ∨ xs = [6,9,11,12,13] := by
  constructor
  · intro h
    have m := cover h
    rw [five] at m
    simpa using m
  · rintro (rfl | rfl) <;> unfold Fits <;> rw [← good_iff] <;>
      refine ⟨by decide, by decide, ?_, by decide +kernel⟩ <;> simp <;> omega

theorem classifySix (xs : List Nat) :
    Fits 6 24 xs ↔ xs = [11,17,20,22,23,24] := by
  constructor
  · intro h
    have m := fastCover h
    rw [six] at m
    simpa using m
  · rintro rfl
    unfold Fits
    rw [← good_iff]
    exact ⟨by decide, by decide, by simp <;> omega, by decide +kernel⟩

theorem mono {n N M : Nat} {xs : List Nat} (h : Fits n N xs) (le : N ≤ M) :
    Fits n M xs :=
  ⟨h.1, h.2.1, fun x hx => ⟨(h.2.2.1 x hx).1, Nat.le_trans (h.2.2.1 x hx).2 le⟩, h.2.2.2⟩

theorem leastFive (N : Nat) : (∃ xs, Fits 5 N xs) ↔ 13 ≤ N := by
  constructor
  · rintro ⟨xs, h⟩
    by_cases le : N ≤ 13
    · have hm : 13 ∈ xs := by
        rcases (classifyFive xs).mp (mono h le) with rfl | rfl <;> simp
      exact (h.2.2.1 _ hm).2
    · omega
  · exact fun le => ⟨_, mono ((classifyFive _).mpr (.inl rfl)) le⟩

theorem leastSix (N : Nat) : (∃ xs, Fits 6 N xs) ↔ 24 ≤ N := by
  constructor
  · rintro ⟨xs, h⟩
    by_cases le : N ≤ 24
    · have hm : 24 ∈ xs := by rw [(classifySix xs).mp (mono h le)]; simp
      exact (h.2.2.1 _ hm).2
    · omega
  · exact fun le => ⟨_, mono ((classifySix _).mpr rfl) le⟩

theorem nineUpper : ∃ xs, Fits 9 161 xs :=
  ⟨[77,117,137,148,154,157,159,160,161], by decide, by decide, by simp <;> omega, nine⟩

#print axioms classifyFive
#print axioms classifySix
#print axioms leastFive
#print axioms leastSix
#print axioms nineUpper

end DistinctSums
