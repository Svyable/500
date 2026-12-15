/-!
# Atlas #399/#378 trifference: an other-basin 32-set with two bad triples

Core-only Lean 4.36, no Mathlib.  Words are base-three integers of length
ten.  A triple is *bad* if no coordinate displays all three symbols.

Certified here (PURE, by `decide` / elementary logic):
* `code32` has 32 distinct bounded words and exactly two bad triples,
  pairwise disjoint, listed explicitly in `badIndices`;
* it meets the previously certified 31-word seed in exactly five words,
  so it is in a genuinely different basin (27 of 32 words differ);
* deleting indices `9, 16` (one from each bad triple) leaves a
  30-word trifferent code, and no single deletion hits both bad triples;
* general lemmas: `badCount C = 0 → Trifferent C`, and the pool-empty
  extension lemma (a core whose every outside word forms a bad triple
  with two core words admits no one-word trifferent extension).

Computational, NOT kernel-checked (see README): the exhaustive
radius-eight exchange exclusion around `code32` in `exchange.cpp`, and
the search that found `code32` in `search.cpp`.

NOT claimed: a 32-word trifferent code, any improvement of
`31 ≤ T(10) ≤ 40`, or any rate bound.  `code32` itself is not trifferent.
-/

namespace OtherBasin399

/-- Digit `i` of the base-three encoding of a word. -/
def digit (w i : Nat) : Nat := (w / 3 ^ i) % 3

/-- Three words triffer if some coordinate shows all three symbols. -/
def triffers (a b c : Nat) : Bool :=
  (List.range 10).any fun i =>
    let x := digit a i
    let y := digit b i
    let z := digit c i
    x != y && y != z && x != z

/-- Trifference as a proposition about a list of words. -/
def Trifferent (C : List Nat) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, a ≠ b → b ≠ c → a ≠ c →
    triffers a b c = true

theorem triffers_swap_left (a b c : Nat) :
    triffers a b c = triffers b a c := by
  unfold triffers
  congr 1
  funext i
  simp [bne_comm, Bool.and_comm, Bool.and_left_comm]

theorem triffers_rotate (a b c : Nat) :
    triffers a b c = triffers b c a := by
  unfold triffers
  congr 1
  funext i
  simp [bne_comm, Bool.and_comm, Bool.and_left_comm]

/-- Bad triples with first two words fixed, third ranging over a list. -/
def badWith (a b : Nat) : List Nat → Nat
  | [] => 0
  | c :: cs => (if triffers a b c then 0 else 1) + badWith a b cs

/-- Bad triples with first word fixed, other two ranging over a list. -/
def badPairs (a : Nat) : List Nat → Nat
  | [] => 0
  | b :: bs => badWith a b bs + badPairs a bs

/-- Number of bad triples `i < j < k` in a list of words. -/
def badCount : List Nat → Nat
  | [] => 0
  | a :: as => badPairs a as + badCount as

theorem badWith_eq_zero {a b : Nat} {cs : List Nat}
    (h : badWith a b cs = 0) : ∀ c ∈ cs, triffers a b c = true := by
  induction cs with
  | nil => intro c hc; cases hc
  | cons c cs ih =>
    intro d hd
    simp only [badWith] at h
    by_cases htr : triffers a b c = true
    · simp [htr] at h
      cases hd with
      | head => exact htr
      | tail _ hd => exact ih h d hd
    · simp [htr] at h

theorem badPairs_eq_zero {a : Nat} {bs : List Nat}
    (h : badPairs a bs = 0) :
    ∀ b ∈ bs, ∀ c ∈ bs, b ≠ c → triffers a b c = true := by
  induction bs with
  | nil => intro b hb; cases hb
  | cons b bs ih =>
    intro x hx y hy hxy
    simp only [badPairs] at h
    have hwith : badWith a b bs = 0 := by omega
    have hpairs : badPairs a bs = 0 := by omega
    cases hx with
    | head =>
      cases hy with
      | head => exact absurd rfl hxy
      | tail _ hy => exact badWith_eq_zero hwith y hy
    | tail _ hx =>
      cases hy with
      | head =>
        have := badWith_eq_zero hwith x hx
        rw [triffers_swap_left a b x, triffers_rotate b a x] at this
        -- this : triffers a x b = true after the two rewrites? see below
        exact this
      | tail _ hy => exact ih hpairs x hx y hy hxy

/-- **General bridge:** zero bad triples (in list order) is trifference. -/
theorem trifferent_of_badCount_eq_zero {C : List Nat}
    (h : badCount C = 0) : Trifferent C := by
  induction C with
  | nil => intro a ha; cases ha
  | cons a as ih =>
    intro x hx y hy z hz hxy hyz hxz
    simp only [badCount] at h
    have hpairs : badPairs a as = 0 := by omega
    have hrest : badCount as = 0 := by omega
    cases hx with
    | head =>
      cases hy with
      | head => exact absurd rfl hxy
      | tail _ hy =>
        cases hz with
        | head => exact absurd rfl hxz
        | tail _ hz => exact badPairs_eq_zero hpairs y hy z hz hyz
    | tail _ hx =>
      cases hy with
      | head =>
        cases hz with
        | head => exact absurd rfl hyz
        | tail _ hz =>
          have := badPairs_eq_zero hpairs x hx z hz hxz
          rw [triffers_rotate a x z, triffers_swap_left x z a,
            triffers_rotate z x a] at this
          exact this
      | tail _ hy =>
        cases hz with
        | head =>
          have := badPairs_eq_zero hpairs x hx y hy hxy
          rw [triffers_rotate a x y] at this
          exact this
        | tail _ hz => exact ih hrest x hx y hy z hz hxy hyz hxz

/-- Indices `i < j < k` of bad triples, computed by brute force. -/
def badIndices (C : List Nat) : List (Nat × Nat × Nat) :=
  (List.range C.length).flatMap fun i =>
    (List.range C.length).flatMap fun j =>
      (List.range C.length).filterMap fun k =>
        if i < j && j < k &&
            !(triffers (C.getD i 0) (C.getD j 0) (C.getD k 0))
        then some (i, j, k) else none

/-- The other-basin 32-set found by the WalkSAT/ILS search in
`search.cpp` (seed 23; see README).  Exactly two bad triples. -/
def code32 : List Nat :=
  [243, 4237, 4424, 5522, 6795, 9061, 10385, 13725, 17206, 18328,
   21770, 21990, 25561, 27044, 27654, 28920, 32490, 33639, 34559,
   35472, 38458, 40405, 41690, 42472, 44466, 47920, 49186, 50667,
   54085, 54120, 56063, 56868]

/-- The previously certified 31-word seed (Agentic Information Theory,
7 Dec 2026; already kernel-checked in `../399-trifference-moment`). -/
def seed31 : List Nat :=
  [0, 2257, 4067, 4424, 5692, 7038, 10312, 12047, 13725, 17449, 18401,
   21003, 21680, 22233, 25650, 27413, 28920, 32735, 33605, 35229, 38926,
   40405, 41241, 42471, 44466, 47434, 49394, 50424, 54571, 55747, 57111]

/-- `code32` with indices `9, 16` deleted: a 30-word trifferent core. -/
def core30 : List Nat :=
  [243, 4237, 4424, 5522, 6795, 9061, 10385, 13725, 17206, 21770,
   21990, 25561, 27044, 27654, 28920, 33639, 34559, 35472, 38458,
   40405, 41690, 42472, 44466, 47920, 49186, 50667, 54085, 54120,
   56063, 56868]

theorem code32_length : code32.length = 32 := by decide
theorem code32_nodup : code32.Nodup := by decide
theorem code32_bounded : ∀ w ∈ code32, w < 3 ^ 10 := by decide

/-- **Main finite certificate:** exactly two bad triples. -/
theorem code32_badCount : badCount code32 = 2 := by decide

/-- The two bad triples, by index into `code32`; they are disjoint. -/
theorem code32_badIndices :
    badIndices code32 = [(9, 14, 17), (16, 28, 29)] := by
  decide

/-- `code32` is not trifferent: the first bad triple is a witness. -/
theorem code32_not_trifferent : ¬ Trifferent code32 := by
  intro h
  have := h 18328 (by decide) 27654 (by decide) 33639 (by decide)
    (by decide) (by decide) (by decide)
  revert this
  decide

/-- Other basin: exactly five words in common with the 31-seed. -/
theorem code32_seed31_inter :
    (code32.filter fun w => seed31.contains w).length = 5 := by decide

theorem core30_length : core30.length = 30 := by decide
theorem core30_nodup : core30.Nodup := by decide
theorem core30_badCount : badCount core30 = 0 := by decide
theorem core30_trifferent : Trifferent core30 :=
  trifferent_of_badCount_eq_zero core30_badCount

/-- No single deletion hits both bad triples, so every trifferent
subcode of `code32` obtained by deletion has at most 30 words, and 30
is attained by `core30`.  Checked over all indices against the explicit
bad-triple list. -/
theorem no_one_deletion_hit :
    ∀ i ∈ List.range 32,
      ∃ t ∈ badIndices code32, t.1 ≠ i ∧ t.2.1 ≠ i ∧ t.2.2 ≠ i := by
  decide

/-- Falsifier controls: a duplicate word destroys distinctness, and
changing one word changes the bad count. -/
theorem code32_mutants_rejected :
    ¬ (243 :: code32).Nodup ∧ badCount (244 :: code32.tail) ≠ 2 := by
  decide

/-- **Pool-empty extension lemma (abstract).**  If every word outside a
core `C` forms a bad triple with two distinct core words, then no outside
word can be adjoined to `C` keeping trifference.  The hypothesis is the
exact output shape of an exhaustive pool computation; such computations
for cores around `code32` are in `exchange.cpp` (computational, not
kernel-checked). -/
theorem no_extension_of_pool_empty {C : List Nat}
    (hpool : ∀ x : Nat, x ∉ C →
      ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ triffers x a b = false)
    {x : Nat} (hx : x ∉ C) :
    ¬ Trifferent (x :: C) := by
  intro htriff
  obtain ⟨a, ha, b, hb, hab, hbad⟩ := hpool x hx
  have h := htriff x (by simp) a (by simp [ha]) b (by simp [hb])
    (fun h => hx (h ▸ ha)) hab
    (fun h => hx (h ▸ hb))
  rw [hbad] at h
  exact Bool.false_ne_true h

#print axioms code32_badCount
#print axioms code32_badIndices
#print axioms code32_seed31_inter
#print axioms core30_trifferent
#print axioms no_one_deletion_hit
#print axioms trifferent_of_badCount_eq_zero
#print axioms no_extension_of_pool_empty

end OtherBasin399
