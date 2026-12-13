import Lean

/-!
Atlas #339: an exact block incompatibility cut for shifted uniform families.

Edges are increasing vectors of positive vertex labels (one-based). For a
family on [n], membership is a predicate on these vectors; the shifted
condition below is precisely componentwise downward closure among valid
vectors. The theorem applies to arbitrary rank r with 3*r <= n.

This is a reusable clique cut, not an upper bound for the full matching
conjecture. No computational oracle or external library is required.
-/
namespace ProofAtlas500.Matching

abbrev Edge (r : Nat) := Fin r → Nat

def Valid {r : Nat} (n : Nat) (a : Edge r) : Prop :=
  (∀ k, 1 ≤ a k ∧ a k ≤ n) ∧
    (∀ k l, k.val < l.val → a k < a l)

def Shifted {r : Nat} (n : Nat) (F : Edge r → Prop) : Prop :=
  ∀ {a b : Edge r}, F a → Valid n b → (∀ k, b k ≤ a k) → F b

def Apart {r : Nat} (a b : Edge r) : Prop :=
  ∀ k l, a k ≠ b l

def NoThree {r : Nat} (F : Edge r → Prop) : Prop :=
  ∀ {a b c : Edge r}, F a → F b → F c →
    Apart a b → Apart a c → Apart b c → False

def InBlocks {r : Nat} (a : Edge r) : Prop :=
  ∀ k, 3 * k.val + 1 ≤ a k ∧ a k ≤ 3 * k.val + 3

def Upper {r : Nat} (a : Edge r) : Prop :=
  ∀ k, 3 * k.val + 2 ≤ a k ∧ a k ≤ 3 * k.val + 3

def low {r : Nat} : Edge r := fun k => 3 * k.val + 1

def complement {r : Nat} (b : Edge r) : Edge r :=
  fun k => if b k = 3 * k.val + 2 then 3 * k.val + 3 else 3 * k.val + 2

def seed {r : Nat} (i : Fin r) : Edge r :=
  fun k => if k = i then 3 * k.val + 2 else 3 * k.val + 3

theorem valid_blocks {r n : Nat} {a : Edge r} (hn : 3 * r ≤ n)
    (ha : InBlocks a) : Valid n a := by
  constructor
  · intro k
    have hk := ha k
    have hkr := k.isLt
    constructor <;> omega
  · intro k l h
    have hk := ha k
    have hl := ha l
    omega

theorem block_disjoint {r : Nat} {a b : Edge r}
    (ha : InBlocks a) (hb : InBlocks b)
    (hne : ∀ k, a k ≠ b k) : Apart a b := by
  intro k l h
  by_cases e : k = l
  · subst l
    exact hne k h
  · have v : k.val ≠ l.val := fun he => e (Fin.ext he)
    have hk := ha k
    have hl := hb l
    omega

theorem upper_blocks {r : Nat} {a : Edge r} (ha : Upper a) :
    InBlocks a := by
  intro k
  have hk := ha k
  constructor <;> omega

theorem low_blocks {r : Nat} : InBlocks (low : Edge r) := by
  intro k
  unfold low
  constructor <;> omega

theorem complement_blocks {r : Nat} (b : Edge r) :
    InBlocks (complement b) := by
  intro k
  by_cases h : b k = 3 * k.val + 2 <;> simp [complement, h] <;> omega

theorem seed_upper {r : Nat} (i : Fin r) : Upper (seed i) := by
  intro k
  by_cases h : k = i <;> simp [seed, h] <;> omega

/-- If both vectors choose from the upper two slots in each block, and
their lower-slot defect sets are disjoint, then they cannot both belong
to a shifted family with no three pairwise disjoint members. -/
theorem upper_pair_forbidden {r n : Nat} {F : Edge r → Prop}
    {a b : Edge r} (hn : 3 * r ≤ n) (hs : Shifted n F)
    (hm : NoThree F) (ha : Upper a) (hb : Upper b)
    (hcover : ∀ k, a k = 3 * k.val + 3 ∨ b k = 3 * k.val + 3)
    (hFa : F a) (hFb : F b) : False := by
  have hlowLe : ∀ k, (low : Edge r) k ≤ a k := by
    intro k
    have hk := ha k
    unfold low
    omega
  have hcompLe : ∀ k, complement b k ≤ a k := by
    intro k
    have hk := ha k
    have hc := hcover k
    by_cases h : b k = 3 * k.val + 2 <;> simp [complement, h] <;> omega
  have hlowF : F low := hs hFa (valid_blocks hn low_blocks) hlowLe
  have hcompF : F (complement b) :=
    hs hFa (valid_blocks hn (complement_blocks b)) hcompLe
  have hlc : Apart (low : Edge r) (complement b) := by
    apply block_disjoint low_blocks (complement_blocks b)
    intro k
    by_cases h : b k = 3 * k.val + 2 <;> simp [low, complement, h] <;> omega
  have hlb : Apart (low : Edge r) b := by
    apply block_disjoint low_blocks (upper_blocks hb)
    intro k
    have hk := hb k
    unfold low
    omega
  have hcb : Apart (complement b) b := by
    apply block_disjoint (complement_blocks b) (upper_blocks hb)
    intro k
    have hk := hb k
    by_cases h : b k = 3 * k.val + 2 <;> simp [complement, h] <;> omega
  exact hm hlowF hcompF hFb hlc hlb hcb

/-- Every distinct pair among the r singleton-defect seeds conflicts.
Equivalently, at most one seed can be a member of the family. -/
theorem seed_clique {r n : Nat} {F : Edge r → Prop}
    (hn : 3 * r ≤ n) (hs : Shifted n F) (hm : NoThree F)
    {i j : Fin r} (hi : F (seed i)) (hj : F (seed j)) : i = j := by
  by_cases h : i = j
  · exact h
  · have hc : ∀ k, seed i k = 3 * k.val + 3 ∨ seed j k = 3 * k.val + 3 := by
      intro k
      by_cases hki : k = i
      · right
        have hkj : k ≠ j := fun he => h (hki.symm.trans he)
        simp [seed, hkj]
      · left
        simp [seed, hki]
    exact (upper_pair_forbidden hn hs hm (seed_upper i) (seed_upper j) hc hi hj).elim

/-- The exact seven-variable clique cut on the 22-vertex base case. -/
theorem rank_seven_clique (F : Edge 7 → Prop) (hs : Shifted 22 F)
    (hm : NoThree F) :
    ∀ i j : Fin 7, F (seed i) → F (seed j) → i = j := by
  intro i j hi hj
  exact seed_clique (n := 22) (by decide) hs hm hi hj

#print axioms upper_pair_forbidden
#print axioms seed_clique
#print axioms rank_seven_clique

end ProofAtlas500.Matching
