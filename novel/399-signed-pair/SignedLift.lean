/-!
# Exact signed obstruction for complementary doubled ternary words
All lengths and arbitrary coordinate types. No cyclicity, moments, or
external classification are needed for this equivalence.
-/
namespace Atlas399.SignedLift

inductive Edge where
  | ab | ac | bc
  deriving DecidableEq

def edgeValue (e : Edge) (u v w : Bool) : Bool :=
  match e with
  | .ab => u != v
  | .ac => u != w
  | .bc => v != w

/-- Heavy is 2. A copy choice flips the two light labels and fixes heavy. -/
def copy (a : Fin 3) (u : Bool) : Fin 3 :=
  if a = 2 then 2 else if (a == 1) != u then 1 else 0

def rainbow (a b c : Fin 3) : Prop := a ≠ b ∧ a ≠ c ∧ b ≠ c

/-- A singleton-heavy coordinate imposes one equality constraint on the
    XOR of the two light copy choices if we want to avoid a rainbow. -/
def constraint (a b c : Fin 3) : Option (Edge × Bool) :=
  if a = 2 ∧ b ≠ 2 ∧ c ≠ 2 then some (.bc, (b == 1) != (c == 1))
  else if b = 2 ∧ a ≠ 2 ∧ c ≠ 2 then some (.ac, (a == 1) != (c == 1))
  else if c = 2 ∧ a ≠ 2 ∧ b ≠ 2 then some (.ab, (a == 1) != (b == 1))
  else none

theorem fin3_cases (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  exact (show ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 by decide) a

/-- Exact local semantic bridge, not just a necessary constraint. -/
theorem local_exact (a b c : Fin 3) (u v w : Bool) :
    (¬ rainbow (copy a u) (copy b v) (copy c w)) ↔
      (match constraint a b c with
       | none => True
       | some (e,s) => edgeValue e u v w = s) := by
  rcases fin3_cases a with rfl | rfl | rfl <;>
    rcases fin3_cases b with rfl | rfl | rfl <;>
    rcases fin3_cases c with rfl | rfl | rfl <;>
    cases u <;> cases v <;> cases w <;>
    simp [rainbow, copy, constraint, edgeValue] <;> decide

def Sat6 (p q r s t z : Prop) (u v w : Bool) : Prop :=
  (p → edgeValue .ab u v w = false) ∧
  (q → edgeValue .ab u v w = true) ∧
  (r → edgeValue .ac u v w = false) ∧
  (s → edgeValue .ac u v w = true) ∧
  (t → edgeValue .bc u v w = false) ∧
  (z → edgeValue .bc u v w = true)

/-- A contradictory parallel edge, or an odd-parity triangle. -/
def Ob6 (p q r s t z : Prop) : Prop :=
  (p ∧ q) ∨ (r ∧ s) ∨ (t ∧ z) ∨
  (p ∧ r ∧ z) ∨ (p ∧ s ∧ t) ∨ (q ∧ r ∧ t) ∨ (q ∧ s ∧ z)

theorem flags_exact (p q r s t z : Bool) :
    (¬ ∃ u v w : Bool, Sat6 (p = true) (q = true) (r = true)
      (s = true) (t = true) (z = true) u v w) ↔
    Ob6 (p = true) (q = true) (r = true) (s = true) (t = true) (z = true) := by
  cases p <;> cases q <;> cases r <;> cases s <;> cases t <;> cases z <;>
    unfold Sat6 Ob6 edgeValue <;> decide

/-- Propositional version; six arbitrary coordinate-existence predicates. -/
theorem prop_exact (p q r s t z : Prop) :
    (¬ ∃ u v w : Bool, Sat6 p q r s t z u v w) ↔ Ob6 p q r s t z := by
  classical
  simpa only [decide_eq_true_eq] using
    flags_exact (decide p) (decide q) (decide r) (decide s) (decide t) (decide z)

variable {ι : Type}

def occurs (a b c : ι → Fin 3) (e : Edge) (s : Bool) : Prop :=
  ∃ i, constraint (a i) (b i) (c i) = some (e,s)

def Satisfies (P : Edge → Bool → Prop) (u v w : Bool) : Prop :=
  ∀ e s, P e s → edgeValue e u v w = s

theorem sat6_iff (P : Edge → Bool → Prop) (u v w : Bool) :
    Satisfies P u v w ↔ Sat6 (P .ab false) (P .ab true)
      (P .ac false) (P .ac true) (P .bc false) (P .bc true) u v w := by
  constructor
  · intro h
    exact ⟨h .ab false, h .ab true, h .ac false, h .ac true, h .bc false, h .bc true⟩
  · intro h e s
    cases e <;> cases s
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2.1
    · exact h.2.2.2.2.1
    · exact h.2.2.2.2.2

theorem no_rainbow_iff (a b c : ι → Fin 3) (u v w : Bool) :
    (∀ i, ¬ rainbow (copy (a i) u) (copy (b i) v) (copy (c i) w)) ↔
    Satisfies (occurs a b c) u v w := by
  constructor
  · intro h e s ⟨i, hi⟩
    have hh := (local_exact (a i) (b i) (c i) u v w).mp (h i)
    rw [hi] at hh
    exact hh
  · intro h i
    apply (local_exact (a i) (b i) (c i) u v w).mpr
    cases hc : constraint (a i) (b i) (c i) with
    | none => trivial
    | some p =>
      rcases p with ⟨e,s⟩
      exact h e s ⟨i,hc⟩

/-- Every choice of one word from each of three complementary pairs
    has a rainbow iff the signed singleton constraints have an
    opposite-sign parallel pair or an odd triangle. -/
theorem all_copies_iff (a b c : ι → Fin 3) :
    (∀ u v w : Bool, ∃ i, rainbow (copy (a i) u) (copy (b i) v) (copy (c i) w)) ↔
    Ob6 (occurs a b c .ab false) (occurs a b c .ab true)
        (occurs a b c .ac false) (occurs a b c .ac true)
        (occurs a b c .bc false) (occurs a b c .bc true) := by
  classical
  have h : (∀ u v w : Bool, ∃ i, rainbow (copy (a i) u) (copy (b i) v) (copy (c i) w)) ↔
      ¬ ∃ u v w : Bool, Sat6 (occurs a b c .ab false) (occurs a b c .ab true)
        (occurs a b c .ac false) (occurs a b c .ac true)
        (occurs a b c .bc false) (occurs a b c .bc true) u v w := by
    constructor
    · intro hall ⟨u,v,w,hs⟩
      obtain ⟨i, hi⟩ := hall u v w
      exact ((no_rainbow_iff a b c u v w).mpr
        ((sat6_iff (occurs a b c) u v w).mpr hs) i) hi
    · intro hn u v w
      apply Classical.byContradiction
      intro hx
      have hh : ∀ i, ¬ rainbow (copy (a i) u) (copy (b i) v) (copy (c i) w) :=
        fun i hi => hx ⟨i,hi⟩
      exact hn ⟨u,v,w,(sat6_iff (occurs a b c) u v w).mp
        ((no_rainbow_iff a b c u v w).mp hh)⟩
  exact h.trans (prop_exact _ _ _ _ _ _)

/-- For two distinct copies of A and one of B, rainbow is equivalent
    to B heavy and A light at that coordinate. -/
theorem mixed_local (a b : Fin 3) (u v w : Bool) (huv : u ≠ v) :
    rainbow (copy a u) (copy a v) (copy b w) ↔ a ≠ 2 ∧ b = 2 := by
  rcases fin3_cases a with rfl | rfl | rfl <;>
    rcases fin3_cases b with rfl | rfl | rfl <;>
    cases u <;> cases v <;> cases w <;>
    simp [rainbow, copy] at * <;> decide

theorem swap23 {a b c : Fin 3} (h : rainbow a b c) : rainbow a c b :=
  ⟨h.2.1, h.1, Ne.symm h.2.2⟩

theorem cycle {a b c : Fin 3} (h : rainbow a b c) : rainbow c a b :=
  ⟨Ne.symm h.2.1, Ne.symm h.2.2, h.1⟩

theorem bool_no_three (u v w : Bool) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    False := by
  cases u <;> cases v <;> cases w <;> simp_all

variable {α : Type}

/-- A pair-family specifies one ternary representative per label, and
    the two indexed words at a label are its light-swapped copies. -/
def PairedTrifferent (f : α → ι → Fin 3) : Prop :=
  ∀ p q r : α × Bool, p ≠ q → p ≠ r → q ≠ r →
    ∃ i, rainbow (copy (f p.1 i) p.2) (copy (f q.1 i) q.2) (copy (f r.1 i) r.2)

/-- Ordered support noncontainment: every B has a heavy coordinate
    at which A is light, for each distinct ordered pair (A,B). -/
def SupportAntichain (f : α → ι → Fin 3) : Prop :=
  ∀ a b, a ≠ b → ∃ i, f a i ≠ 2 ∧ f b i = 2

def SignedTriangles (f : α → ι → Fin 3) : Prop :=
  ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
    Ob6 (occurs (f a) (f b) (f c) .ab false) (occurs (f a) (f b) (f c) .ab true)
        (occurs (f a) (f b) (f c) .ac false) (occurs (f a) (f b) (f c) .ac true)
        (occurs (f a) (f b) (f c) .bc false) (occurs (f a) (f b) (f c) .bc true)

/-- Complete characterization of a complementary paired trifferent
    indexed code, for arbitrary label and coordinate types. -/
theorem paired_iff (f : α → ι → Fin 3) :
    PairedTrifferent f ↔ SupportAntichain f ∧ SignedTriangles f := by
  classical
  constructor
  · intro h
    constructor
    · intro a b hab
      obtain ⟨i, hi⟩ := h (a,false) (a,true) (b,false) (by simp)
        (fun he => hab (congrArg Prod.fst he))
        (fun he => hab (congrArg Prod.fst he))
      exact ⟨i,(mixed_local (f a i) (f b i) false true false (by decide)).mp hi⟩
    · intro a b c hab hac hbc
      apply (all_copies_iff (f a) (f b) (f c)).mp
      intro u v w
      exact h (a,u) (b,v) (c,w) (fun he => hab (congrArg Prod.fst he))
        (fun he => hac (congrArg Prod.fst he)) (fun he => hbc (congrArg Prod.fst he))
  · intro ⟨ha,hs⟩ p q r hpq hpr hqr
    rcases p with ⟨a,u⟩
    rcases q with ⟨b,v⟩
    rcases r with ⟨c,w⟩
    by_cases hab : a = b
    · subst b
      have huv : u ≠ v := fun h => hpq (by cases h; rfl)
      by_cases hac : a = c
      · subst c
        exact False.elim (bool_no_three u v w huv
          (fun h => hpr (by cases h; rfl)) (fun h => hqr (by cases h; rfl)))
      · obtain ⟨i, hi⟩ := ha a c hac
        exact ⟨i,(mixed_local (f a i) (f c i) u v w huv).mpr hi⟩
    · by_cases hac : a = c
      · subst c
        have huw : u ≠ w := fun h => hpr (by cases h; rfl)
        obtain ⟨i,hi⟩ := ha a b hab
        exact ⟨i,swap23 ((mixed_local (f a i) (f b i) u w v huw).mpr hi)⟩
      · by_cases hbc : b = c
        · subst c
          have hvw : v ≠ w := fun h => hqr (by cases h; rfl)
          obtain ⟨i,hi⟩ := ha b a (Ne.symm hab)
          exact ⟨i,cycle ((mixed_local (f b i) (f a i) v w u hvw).mpr hi)⟩
        · exact (all_copies_iff (f a) (f b) (f c)).mpr (hs a b c hab hac hbc) u v w

/-- Rainbow at one specified coordinate of a complementary triple. -/
def At (a b c : ι → Fin 3) (i : ι) (u v w : Bool) : Prop :=
  rainbow (copy (a i) u) (copy (b i) v) (copy (c i) w)

theorem failure_equation (a b c : ι → Fin 3) {i : ι} {e : Edge} {s : Bool}
    (hi : constraint (a i) (b i) (c i) = some (e,s))
    (u v w : Bool) (h : ¬ At a b c i u v w) : edgeValue e u v w = s := by
  have he := (local_exact (a i) (b i) (c i) u v w).mp h
  rw [hi] at he
  exact he

theorem xor_triangle (u v w : Bool) :
    (edgeValue .ab u v w != edgeValue .ac u v w) = edgeValue .bc u v w := by
  cases u <;> cases v <;> cases w <;> decide

def ThreeCertificate (a b c : ι → Fin 3) : Prop :=
  ∃ i j k, ∀ u v w : Bool, At a b c i u v w ∨ At a b c j u v w ∨ At a b c k u v w

theorem parallel_certificate (a b c : ι → Fin 3) (e : Edge)
    (h0 : occurs a b c e false) (h1 : occurs a b c e true) :
    ThreeCertificate a b c := by
  classical
  obtain ⟨i, hi⟩ := h0
  obtain ⟨j, hj⟩ := h1
  refine ⟨i,j,i,?_⟩
  intro u v w
  by_cases h : At a b c i u v w
  · exact Or.inl h
  · right
    left
    apply Classical.byContradiction
    intro hn
    exact (by decide : false ≠ true)
      ((failure_equation a b c hi u v w h).symm.trans
        (failure_equation a b c hj u v w hn))

theorem triangle_certificate (a b c : ι → Fin 3) (p q r : Bool)
    (hp : occurs a b c .ab p) (hq : occurs a b c .ac q) (hr : occurs a b c .bc r)
    (hodd : (p != q) ≠ r) : ThreeCertificate a b c := by
  classical
  obtain ⟨i,hi⟩ := hp
  obtain ⟨j,hj⟩ := hq
  obtain ⟨k,hk⟩ := hr
  refine ⟨i,j,k,?_⟩
  intro u v w
  by_cases h : At a b c i u v w
  · exact Or.inl h
  · right
    by_cases hh : At a b c j u v w
    · exact Or.inl hh
    · right
      apply Classical.byContradiction
      intro hn
      have hxor := xor_triangle u v w
      rw [failure_equation a b c hi u v w h,
        failure_equation a b c hj u v w hh,
        failure_equation a b c hk u v w hn] at hxor
      exact hodd hxor

/-- An arbitrary-length complementary triple that works for all eight
    copy selections has a certificate on at most three coordinates. -/
theorem three_coordinate_iff (a b c : ι → Fin 3) :
    (∀ u v w : Bool, ∃ i, At a b c i u v w) ↔ ThreeCertificate a b c := by
  constructor
  · intro h
    have hh := (all_copies_iff a b c).mp h
    rcases hh with h | h | h | h | h | h | h
    · exact parallel_certificate a b c .ab h.1 h.2
    · exact parallel_certificate a b c .ac h.1 h.2
    · exact parallel_certificate a b c .bc h.1 h.2
    · exact triangle_certificate a b c false false true h.1 h.2.1 h.2.2 (by decide)
    · exact triangle_certificate a b c false true false h.1 h.2.1 h.2.2 (by decide)
    · exact triangle_certificate a b c true false false h.1 h.2.1 h.2.2 (by decide)
    · exact triangle_certificate a b c true true true h.1 h.2.1 h.2.2 (by decide)
  · rintro ⟨i,j,k,h⟩ u v w
    rcases h u v w with hi | hj | hk
    · exact ⟨i,hi⟩
    · exact ⟨j,hj⟩
    · exact ⟨k,hk⟩

def Avoid (p : Option (Edge × Bool)) (u v w : Bool) : Prop :=
  match p with
  | none => True
  | some (e,s) => edgeValue e u v w = s

def Opposite (p q : Option (Edge × Bool)) : Prop :=
  match p,q with
  | some (e,s), some (f,t) => e = f ∧ s ≠ t
  | _,_ => False

/-- Two constraints are inconsistent exactly when parallel with opposite signs. -/
theorem two_flags_exact (p q : Option (Edge × Bool)) :
    (¬ ∃ u v w : Bool, Avoid p u v w ∧ Avoid q u v w) ↔ Opposite p q := by
  cases p with
  | none =>
    cases q with
    | none => unfold Avoid Opposite; decide
    | some q =>
      rcases q with ⟨e,s⟩
      cases e <;> cases s <;> unfold Avoid Opposite edgeValue <;> decide
  | some p =>
    rcases p with ⟨e,s⟩
    cases q with
    | none => cases e <;> cases s <;> unfold Avoid Opposite edgeValue <;> decide
    | some q =>
      rcases q with ⟨f,t⟩
      cases e <;> cases f <;> cases s <;> cases t <;>
        unfold Avoid Opposite edgeValue <;> decide

/-- The exact two-coordinate boundary of the three-coordinate theorem. -/
theorem two_coordinate_iff (a b c : ι → Fin 3) (i j : ι) :
    (∀ u v w : Bool, At a b c i u v w ∨ At a b c j u v w) ↔
    Opposite (constraint (a i) (b i) (c i)) (constraint (a j) (b j) (c j)) := by
  classical
  have h : (∀ u v w : Bool, At a b c i u v w ∨ At a b c j u v w) ↔
    ¬ ∃ u v w : Bool, Avoid (constraint (a i) (b i) (c i)) u v w ∧
      Avoid (constraint (a j) (b j) (c j)) u v w := by
    constructor
    · intro h ⟨u,v,w,hi,hj⟩
      rcases h u v w with h | h
      · exact ((local_exact (a i) (b i) (c i) u v w).mpr hi) h
      · exact ((local_exact (a j) (b j) (c j) u v w).mpr hj) h
    · intro h u v w
      by_cases hi : At a b c i u v w
      · exact Or.inl hi
      · right
        apply Classical.byContradiction
        intro hj
        exact h ⟨u,v,w,(local_exact (a i) (b i) (c i) u v w).mp hi,
          (local_exact (a j) (b j) (c j) u v w).mp hj⟩
  exact h.trans (two_flags_exact _ _)

/-- Three coordinates can be necessary: one singleton heavy owner at each
    coordinate, with signs 0,0,1 on the three edges. -/
def sharpA (i : Fin 3) : Fin 3 := if i = 0 then 2 else 0
def sharpB (i : Fin 3) : Fin 3 := if i = 1 then 2 else 0
def sharpC (i : Fin 3) : Fin 3 := if i = 2 then 2 else if i = 0 then 1 else 0

theorem sharp_three : ThreeCertificate sharpA sharpB sharpC := by
  apply triangle_certificate sharpA sharpB sharpC false false true
  · exact ⟨2,by decide⟩
  · exact ⟨1,by decide⟩
  · exact ⟨0,by decide⟩
  · decide

theorem sharp_not_two : ¬ ∃ i j, ∀ u v w : Bool, At sharpA sharpB sharpC i u v w ∨
    At sharpA sharpB sharpC j u v w := by
  rintro ⟨i,j,h⟩
  have hh := (two_coordinate_iff sharpA sharpB sharpC i j).mp h
  rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases fin3_cases j with rfl | rfl | rfl <;>
    simp [Opposite, constraint, sharpA, sharpB, sharpC] at hh

end Atlas399.SignedLift

#print axioms Atlas399.SignedLift.local_exact
#print axioms Atlas399.SignedLift.flags_exact
#print axioms Atlas399.SignedLift.all_copies_iff


#print axioms Atlas399.SignedLift.paired_iff

#print axioms Atlas399.SignedLift.three_coordinate_iff

#print axioms Atlas399.SignedLift.two_coordinate_iff
#print axioms Atlas399.SignedLift.sharp_three
#print axioms Atlas399.SignedLift.sharp_not_two
