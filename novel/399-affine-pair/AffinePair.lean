/-!
# Arbitrary equal-heavy-support pairs: affine four-coordinate certificate.
The light labels of the two copies may agree or differ independently.
-/
namespace Atlas399.AffinePair

def bit (n i : Nat) : Bool := (n / 2 ^ i) % 2 == 1

/-- Row r encodes three binary coefficients in its low bits, RHS in bit 3. -/
def holds (r : Fin 16) (x : Fin 8) : Bool :=
  (((bit r.val 0 && bit x.val 0) != (bit r.val 1 && bit x.val 1)) !=
    (bit r.val 2 && bit x.val 2)) == bit r.val 3

/- Two nonredundant affine equations in three bits leave at most two points.
The hypotheses exclude a tautological first equation and an entailed second. -/
def common (p q : Fin 16) : List (Fin 8) :=
  (List.finRange 8).filter fun z => holds p z && holds q z

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem two_rows_count :
    ∀ p q : Fin 16,
      ((List.finRange 8).any fun a => !holds p a) = true →
      ((List.finRange 8).any fun b => holds p b && !holds q b) = true →
      (common p q).length ≤ 2 := by decide

theorem two_rows_small (p q : Fin 16) (a b : Fin 8)
      (ha : holds p a = false) (hb : holds p b = true) (hqb : holds q b = false) :
      ∃ x y : Fin 8, ∀ z : Fin 8,
        holds p z = true → holds q z = true → z = x ∨ z = y := by
  have ha' : ((List.finRange 8).any fun a => !holds p a) = true := by
    apply List.any_eq_true.mpr
    exact ⟨a, by simp, by simp [ha]⟩
  have hb' : ((List.finRange 8).any fun b => holds p b && !holds q b) = true := by
    apply List.any_eq_true.mpr
    exact ⟨b, by simp, by simp [hb,hqb]⟩
  have hlen := two_rows_count p q ha' hb'
  have hmem (z : Fin 8) (hp : holds p z = true) (hq : holds q z = true) :
      z ∈ common p q := by simp [common,hp,hq]
  generalize hs : common p q = L at hlen
  cases L with
  | nil =>
    refine ⟨0,0,?_⟩
    intro z hp hq
    have hm := hmem z hp hq
    rw [hs] at hm
    simp at hm
  | cons x xs =>
    cases xs with
    | nil =>
      refine ⟨x,x,?_⟩
      intro z hp hq
      have hm := hmem z hp hq
      rw [hs] at hm
      simp at hm
      exact Or.inl hm
    | cons y ys =>
      cases ys with
      | nil =>
        refine ⟨x,y,?_⟩
        intro z hp hq
        have hm := hmem z hp hq
        rw [hs] at hm
        simpa using hm
      | cons z zs => simp at hlen

def maskBit (b : Bool) : Nat := if b then 1 else 0

def mkRow (p q r s : Bool) : Fin 16 :=
  ⟨maskBit p + 2 * maskBit q + 4 * maskBit r + 8 * maskBit s,
    by cases p <;> cases q <;> cases r <;> cases s <;> decide⟩

/-- Heavy stays fixed. A true flip bit exchanges the light labels in copy 1. -/
def copy (a : Fin 3) (d u : Bool) : Fin 3 :=
  if a = 2 then 2 else if (a == 1) != (d && u) then 1 else 0

def rainbow (a b c : Fin 3) : Prop := a ≠ b ∧ a ≠ c ∧ b ≠ c

def row (a b c : Fin 3) (d e f : Bool) : Fin 16 :=
  if a = 2 ∧ b ≠ 2 ∧ c ≠ 2 then mkRow false e f ((b == 1) != (c == 1))
  else if b = 2 ∧ a ≠ 2 ∧ c ≠ 2 then mkRow d false f ((a == 1) != (c == 1))
  else if c = 2 ∧ a ≠ 2 ∧ b ≠ 2 then mkRow d e false ((a == 1) != (b == 1))
  else 0

theorem fin3_cases (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 :=
  (show ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 by decide) a

def At {ι : Type} (a b c : ι → Fin 3) (d e f : ι → Bool) (i : ι) (x : Fin 8) : Prop :=
  rainbow (copy (a i) (d i) (bit x.val 0))
    (copy (b i) (e i) (bit x.val 1)) (copy (c i) (f i) (bit x.val 2))

/- Exact correspondence between the rainbow failure and one affine row. -/
set_option maxHeartbeats 0 in
theorem local_exact (a b c : Fin 3) (d e f : Bool) (x : Fin 8) :
    (¬ rainbow (copy a d (bit x.val 0)) (copy b e (bit x.val 1))
      (copy c f (bit x.val 2))) ↔ holds (row a b c d e f) x = true := by
  rcases fin3_cases a with rfl | rfl | rfl <;>
    rcases fin3_cases b with rfl | rfl | rfl <;>
    rcases fin3_cases c with rfl | rfl | rfl <;>
    cases d <;> cases e <;> cases f <;>
    unfold rainbow <;> revert x <;> decide

theorem local_rainbow (a b c : Fin 3) (d e f : Bool) (x : Fin 8) :
    rainbow (copy a d (bit x.val 0)) (copy b e (bit x.val 1))
      (copy c f (bit x.val 2)) ↔ holds (row a b c d e f) x = false := by
  have h := local_exact a b c d e f x
  constructor
  · intro hr
    cases he : holds (row a b c d e f) x with
    | false => rfl
    | true => exact False.elim ((h.mpr he) hr)
  · intro he
    apply Classical.byContradiction
    intro hn
    have ht := h.mp hn
    rw [he] at ht
    contradiction

variable {ι : Type}

/-- A certificate consisting of at most four coordinates (indices may repeat). -/
def FourCertificate (a b c : ι → Fin 3) (d e f : ι → Bool) : Prop :=
  ∃ i j k l, ∀ x : Fin 8, At a b c d e f i x ∨ At a b c d e f j x ∨
      At a b c d e f k x ∨ At a b c d e f l x

/-- The new theorem has no cyclicity, finite-coordinate, balance, or
complementarity hypothesis. Only each pair's heavy symbol is preserved. -/
theorem four_coordinate_iff (a b c : ι → Fin 3) (d e f : ι → Bool) :
    (∀ x : Fin 8, ∃ i, At a b c d e f i x) ↔ FourCertificate a b c d e f := by
  classical
  let R := fun i => row (a i) (b i) (c i) (d i) (e i) (f i)
  have hsem (i : ι) (x : Fin 8) : At a b c d e f i x ↔ holds (R i) x = false :=
    local_rainbow (a i) (b i) (c i) (d i) (e i) (f i) x
  constructor
  · intro h
    obtain ⟨i, hi⟩ := h 0
    by_cases hsingle : ∃ x : Fin 8, holds (R i) x = true
    · obtain ⟨b0, hb0⟩ := hsingle
      obtain ⟨j, hj⟩ := h b0
      obtain ⟨x,y,hsmall⟩ := two_rows_small (R i) (R j) 0 b0
        ((hsem i 0).mp hi) hb0 ((hsem j b0).mp hj)
      obtain ⟨k,hk⟩ := h x
      obtain ⟨l,hl⟩ := h y
      refine ⟨i,j,k,l,?_⟩
      intro z
      cases hi' : holds (R i) z with
      | false => exact Or.inl ((hsem i z).mpr hi')
      | true =>
        cases hj' : holds (R j) z with
        | false => exact Or.inr (Or.inl ((hsem j z).mpr hj'))
        | true =>
          rcases hsmall z hi' hj' with rfl | rfl
          · exact Or.inr (Or.inr (Or.inl hk))
          · exact Or.inr (Or.inr (Or.inr hl))
    · refine ⟨i,i,i,i,?_⟩
      intro z
      apply Or.inl
      apply (hsem i z).mpr
      cases hz : holds (R i) z with
      | false => rfl
      | true => exact False.elim (hsingle ⟨z,hz⟩)
  · rintro ⟨i,j,k,l,h⟩ x
    rcases h x with hi | hj | hk | hl
    · exact ⟨i,hi⟩
    · exact ⟨j,hj⟩
    · exact ⟨k,hk⟩
    · exact ⟨l,hl⟩

/-- The flip representation is exact for arbitrary equal-heavy pairs. -/
theorem copy_zero (a b : Fin 3) :
    copy a (a != b) false = a := by
  rcases fin3_cases a with rfl | rfl | rfl <;>
    rcases fin3_cases b with rfl | rfl | rfl <;> decide

theorem copy_one (a b : Fin 3) (h : a = 2 ↔ b = 2) :
    copy a (a != b) true = b := by
  rcases fin3_cases a with rfl | rfl | rfl <;>
    rcases fin3_cases b with rfl | rfl | rfl <;>
    simp at h <;> decide

def RawAt (A B C : Bool → ι → Fin 3) (i : ι) (x : Fin 8) : Prop :=
  rainbow (A (bit x.val 0) i) (B (bit x.val 1) i) (C (bit x.val 2) i)

def RawFourCertificate (A B C : Bool → ι → Fin 3) : Prop :=
  ∃ i j k l, ∀ x : Fin 8, RawAt A B C i x ∨ RawAt A B C j x ∨
    RawAt A B C k x ∨ RawAt A B C l x

theorem represent (A : Bool → ι → Fin 3)
    (hA : ∀ i, A false i = 2 ↔ A true i = 2) (i : ι) (u : Bool) :
    copy (A false i) (A false i != A true i) u = A u i := by
  cases u
  · exact copy_zero _ _
  · exact copy_one _ _ (hA i)

/-- Actual word-pair endpoint: only heavy support must agree within each pair. -/
theorem raw_four_coordinate_iff (A B C : Bool → ι → Fin 3)
    (hA : ∀ i, A false i = 2 ↔ A true i = 2)
    (hB : ∀ i, B false i = 2 ↔ B true i = 2)
    (hC : ∀ i, C false i = 2 ↔ C true i = 2) :
    (∀ x : Fin 8, ∃ i, RawAt A B C i x) ↔ RawFourCertificate A B C := by
  have h := four_coordinate_iff (A false) (B false) (C false)
    (fun i => A false i != A true i) (fun i => B false i != B true i)
    (fun i => C false i != C true i)
  simpa only [FourCertificate, At, represent A hA, represent B hB,
    represent C hC, RawAt, RawFourCertificate] using h

/-! Sharpness: the no-rainbow rows are x=0, x+y=0, y+z=0, z=1.
They are jointly inconsistent, and deletion of any one makes them consistent.
The six words themselves form a trifferent code. -/

def sharpA (i : Fin 4) : Fin 3 := [0,0,2,1].getD i.val 0
def sharpB (i : Fin 4) : Fin 3 := [2,0,0,2].getD i.val 0
def sharpC (i : Fin 4) : Fin 3 := [0,2,0,0].getD i.val 0
def sharpD (i : Fin 4) : Bool := i == 0 || i == 1
def sharpE (i : Fin 4) : Bool := i == 1 || i == 2
def sharpF (i : Fin 4) : Bool := i == 2 || i == 3

theorem sharp_all : ∀ x : Fin 8, ∃ i : Fin 4,
    At sharpA sharpB sharpC sharpD sharpE sharpF i x := by
  unfold At rainbow
  decide

theorem sharp_no_three : ∀ i j k : Fin 4, ∃ x : Fin 8,
    ¬ At sharpA sharpB sharpC sharpD sharpE sharpF i x ∧
    ¬ At sharpA sharpB sharpC sharpD sharpE sharpF j x ∧
    ¬ At sharpA sharpB sharpC sharpD sharpE sharpF k x := by
  unfold At rainbow
  decide

theorem sharp_four : FourCertificate sharpA sharpB sharpC sharpD sharpE sharpF :=
  (four_coordinate_iff _ _ _ _ _ _).mp sharp_all

/-- The actual six distinct indexed words in the sharp example. -/
def sharpWord (p : Fin 6) (i : Fin 4) : Fin 3 :=
  if p.val < 2 then copy (sharpA i) (sharpD i) (bit p.val 0)
  else if p.val < 4 then copy (sharpB i) (sharpE i) (bit p.val 0)
  else copy (sharpC i) (sharpF i) (bit p.val 0)

theorem sharp_distinct : ∀ p q : Fin 6, p ≠ q →
    ∃ i : Fin 4, sharpWord p i ≠ sharpWord q i := by decide

theorem sharp_code : ∀ p q r : Fin 6, p ≠ q → p ≠ r → q ≠ r →
    ∃ i : Fin 4, rainbow (sharpWord p i) (sharpWord q i) (sharpWord r i) := by
  unfold rainbow
  decide

def encode (u v w : Bool) : Fin 8 :=
  ⟨maskBit u + 2 * maskBit v + 4 * maskBit w,
    by cases u <;> cases v <;> cases w <;> decide⟩

theorem encode_bits (u v w : Bool) :
    bit (encode u v w).val 0 = u ∧ bit (encode u v w).val 1 = v ∧
    bit (encode u v w).val 2 = w := by
  cases u <;> cases v <;> cases w <;> decide

theorem raw_all_choices (A B C : Bool → ι → Fin 3) :
    (∀ x : Fin 8, ∃ i, RawAt A B C i x) ↔
    (∀ u v w : Bool, ∃ i, rainbow (A u i) (B v i) (C w i)) := by
  constructor
  · intro h u v w
    obtain ⟨i, hi⟩ := h (encode u v w)
    have hb := encode_bits u v w
    unfold RawAt at hi
    rw [hb.1,hb.2.1,hb.2.2] at hi
    exact ⟨i,hi⟩
  · intro h x
    exact h (bit x.val 0) (bit x.val 1) (bit x.val 2)

/-- Semantic characterization when both words of one pair are selected. -/
theorem mixed_base (a0 a1 b : Fin 3) (ha : a0 = 2 ↔ a1 = 2) :
    rainbow a0 a1 b ↔ a0 ≠ a1 ∧ a0 ≠ 2 ∧ b = 2 := by
  rcases fin3_cases a0 with rfl | rfl | rfl <;>
    rcases fin3_cases a1 with rfl | rfl | rfl <;>
    rcases fin3_cases b with rfl | rfl | rfl <;>
    simp at ha <;> unfold rainbow <;> decide

theorem swap12 {a b c : Fin 3} (h : rainbow a b c) : rainbow b a c :=
  ⟨Ne.symm h.1,h.2.2,h.2.1⟩
theorem swap23 {a b c : Fin 3} (h : rainbow a b c) : rainbow a c b :=
  ⟨h.2.1,h.1,Ne.symm h.2.2⟩
theorem cycle {a b c : Fin 3} (h : rainbow a b c) : rainbow c a b :=
  ⟨Ne.symm h.2.1,Ne.symm h.2.2,h.1⟩

theorem mixed_raw (A B : Bool → Fin 3)
    (ha : A false = 2 ↔ A true = 2)
    (hb : B false = 2 ↔ B true = 2)
    (u v w : Bool) (huv : u ≠ v) :
    rainbow (A u) (A v) (B w) ↔ A false ≠ A true ∧ A false ≠ 2 ∧ B false = 2 := by
  have hswap (b : Fin 3) : rainbow (A true) (A false) b ↔ rainbow (A false) (A true) b :=
    ⟨swap12,swap12⟩
  cases u <;> cases v <;> cases w <;> simp at huv
  · exact mixed_base _ _ _ ha
  · rw [mixed_base _ _ _ ha, ← hb]
  · rw [hswap, mixed_base _ _ _ ha]
  · rw [hswap, mixed_base _ _ _ ha, ← hb]

theorem bool_no_three (u v w : Bool) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    False := by
  cases u <;> cases v <;> cases w <;> simp_all

variable {α : Type}

def EqualHeavy (F : α → Bool → ι → Fin 3) : Prop :=
  ∀ a i, F a false i = 2 ↔ F a true i = 2

def PairedTrifferent (F : α → Bool → ι → Fin 3) : Prop :=
  ∀ p q r : α × Bool, p ≠ q → p ≠ r → q ≠ r →
    ∃ i, rainbow (F p.1 p.2 i) (F q.1 q.2 i) (F r.1 r.2 i)

def MixedWitness (F : α → Bool → ι → Fin 3) : Prop :=
  ∀ a b, a ≠ b → ∃ i, F a false i ≠ F a true i ∧
    F a false i ≠ 2 ∧ F b false i = 2

def CrossFour (F : α → Bool → ι → Fin 3) : Prop :=
  ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
    RawFourCertificate (F a) (F b) (F c)

/-- Whole indexed paired-code characterization without complementarity.
The local mixed condition replaces mere support antichain, and four
coordinates replace the complementary three-coordinate certificate. -/
theorem paired_iff (F : α → Bool → ι → Fin 3) (hF : EqualHeavy F) :
    PairedTrifferent F ↔ MixedWitness F ∧ CrossFour F := by
  classical
  have hmix (a b : α) (i : ι) (u v w : Bool) (huv : u ≠ v) :
      rainbow (F a u i) (F a v i) (F b w i) ↔
        F a false i ≠ F a true i ∧ F a false i ≠ 2 ∧ F b false i = 2 :=
    mixed_raw (fun t => F a t i) (fun t => F b t i) (hF a i) (hF b i) u v w huv
  have hcross (a b c : α) :
      (∀ u v w : Bool, ∃ i, rainbow (F a u i) (F b v i) (F c w i)) ↔
        RawFourCertificate (F a) (F b) (F c) :=
    (raw_all_choices (F a) (F b) (F c)).symm.trans
      (raw_four_coordinate_iff (F a) (F b) (F c) (hF a) (hF b) (hF c))
  constructor
  · intro h
    constructor
    · intro a b hab
      obtain ⟨i,hi⟩ := h (a,false) (a,true) (b,false) (by simp)
        (fun he => hab (congrArg Prod.fst he)) (fun he => hab (congrArg Prod.fst he))
      exact ⟨i,(hmix a b i false true false (by decide)).mp hi⟩
    · intro a b c hab hac hbc
      apply (hcross a b c).mp
      intro u v w
      exact h (a,u) (b,v) (c,w) (fun he => hab (congrArg Prod.fst he))
        (fun he => hac (congrArg Prod.fst he)) (fun he => hbc (congrArg Prod.fst he))
  · intro ⟨hm,hc⟩ p q r hpq hpr hqr
    rcases p with ⟨a,u⟩
    rcases q with ⟨b,v⟩
    rcases r with ⟨c,w⟩
    by_cases hab : a = b
    · subst b
      have huv : u ≠ v := fun he => hpq (by cases he; rfl)
      by_cases hac : a = c
      · subst c
        exact False.elim (bool_no_three u v w huv
          (fun he => hpr (by cases he; rfl)) (fun he => hqr (by cases he; rfl)))
      · obtain ⟨i,hi⟩ := hm a c hac
        exact ⟨i,(hmix a c i u v w huv).mpr hi⟩
    · by_cases hac : a = c
      · subst c
        have huw : u ≠ w := fun he => hpr (by cases he; rfl)
        obtain ⟨i,hi⟩ := hm a b hab
        exact ⟨i,swap23 ((hmix a b i u w v huw).mpr hi)⟩
      · by_cases hbc : b = c
        · subst c
          have hvw : v ≠ w := fun he => hqr (by cases he; rfl)
          obtain ⟨i,hi⟩ := hm b a (Ne.symm hab)
          exact ⟨i,cycle ((hmix b a i v w u hvw).mpr hi)⟩
        · exact (hcross a b c).mpr (hc a b c hab hac hbc) u v w

end Atlas399.AffinePair

#print axioms Atlas399.AffinePair.two_rows_small
#print axioms Atlas399.AffinePair.local_exact
#print axioms Atlas399.AffinePair.four_coordinate_iff


#print axioms Atlas399.AffinePair.raw_four_coordinate_iff
#print axioms Atlas399.AffinePair.sharp_all
#print axioms Atlas399.AffinePair.sharp_no_three
#print axioms Atlas399.AffinePair.sharp_four
#print axioms Atlas399.AffinePair.sharp_distinct
#print axioms Atlas399.AffinePair.sharp_code

#print axioms Atlas399.AffinePair.paired_iff
