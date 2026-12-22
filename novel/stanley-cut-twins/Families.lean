import Release

namespace CutTwins.Families
open CutTwins Tree Graph Graph.Painted

/-- An entire class at prescribed order, indexed by all binary words of length l. -/
def ClassAt (v m l : Nat) : Prop :=
  ∃ F : List Bool → Tree,
    (∀ a, a.length = l → size (F a) = v ∧
      (∀ x y, Reach (full (F a)) x y) ∧ AcyclicByPeeling (F a) ∧
      (∀ x : V (F a), (neighbours x).length ≤ 3)) ∧
    ∀ a b, a.length = l → b.length = l →
      (Nonempty (UnrootedIso (F a) (F b)) → a = b) ∧
      ∀ k ≤ m, ∀ parts, partitionCoeff (F a) k parts = partitionCoeff (F b) k parts

def pad : Nat → Tree
  | 0 => leaf
  | i+1 => fork leaf (pad i)

theorem padSize (p : Nat) : size (pad p) = 2*p+1 := by
  induction p with
  | zero => rfl
  | succ i ih => rw [pad, size, size, ih]; omega

def word (n p : Nat) : List Bool → Tree
  | [] => pad p
  | b :: bs => fork (bit n b) (word n p bs)

theorem order (n p : Nat) (a : List Bool) :
    size (word n p a) = 2*p+1 + a.length * (8*4^n) := by
  induction a with
  | nil => simp [word, padSize]
  | cons x xs ih =>
    rw [word, size, ih, List.length_cons, Nat.succ_mul xs.length]
    have := bitSize n x
    omega

theorem readWord {n p : Nat} (big : 8*4^n ≤ 2*p+1) {a b : List Bool}
    (len : a.length = b.length) (e : iso (word n p a) (word n p b)) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp at len ⊢
  | cons x xs ih =>
    cases b with
    | nil => simp at len
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at len
      rw [word, word, iso] at e
      rcases e with ⟨h,t⟩ | ⟨h,_⟩
      · rw [bitApart h, ih len t]
      · have eq := isoSize h
        rw [order] at eq
        have := bitSize n x
        omega

theorem agree (n p : Nat) {a b : List Bool} (len : a.length = b.length) :
    EqualScores (word n p a) (word n p b) (depth n) := by
  refine ⟨by rw [order,order,len],?_⟩
  intro m w
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact fun _ _ _ => rfl
    | cons => simp at len
  | cons x xs ih =>
    cases b with
    | nil => simp at len
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at len
      simp only [word, score]
      apply joinNear _ (ih len)
      cases x <;> cases y
      · exact fun _ _ _ => rfl
      · exact fun c k hk => (sharpNear (m := m) (w := w) n c k hk).symm
      · exact sharpNear n
      · exact fun _ _ _ => rfl

theorem atOrder (n m l p : Nat) (deep : m+2 ≤ 2^(n+1)) (big : 8*4^n ≤ 2*p+1) :
    ClassAt (2*p+1 + l*(8*4^n)) m l := by
  refine ⟨word n p, ?_, ?_⟩
  · intro a ha
    exact ⟨by rw [order,ha], ordinary_subcubic_tree _⟩
  intro a b ha hb
  have len := ha.trans hb.symm
  constructor
  · rintro ⟨e⟩
    exact readWord big len e.to_tree_iso
  · intro k hk parts
    have := depth_formula n
    exact partitionCoeff_of_score (agree n p len) k (by omega) parts

/-- Every odd order above the threshold works, without any divisibility
condition on the number of blocks. -/
theorem everyOdd (m l v : Nat) (odd : v % 2 = 1)
    (room : (l+1)*(8*(m+1)^2) ≤ v) : ClassAt v m l := by
  have bracket (j : Nat) : ∃ n : Nat, 2^n ≤ j+1 ∧ j+2 ≤ 2^(n+1) := by
    induction j with
    | zero => exact ⟨0,by decide,by decide⟩
    | succ j ih =>
      obtain ⟨n,lo,hi⟩ := ih
      by_cases h : j+3 ≤ 2^(n+1)
      · exact ⟨n,by omega,h⟩
      · refine ⟨n+1,by omega,?_⟩
        rw [Nat.pow_succ 2 (n+1)]
        omega
  obtain ⟨n,lo,hi⟩ := bracket m
  have small : 4^n ≤ (m+1)^2 := by
    rw [show 4 = 2*2 by decide, Nat.mul_pow, Nat.pow_two]
    exact Nat.mul_le_mul lo lo
  have fit := Nat.le_trans (Nat.mul_le_mul_left (l+1) (Nat.mul_le_mul_left 8 small)) room
  rw [Nat.succ_mul l] at fit
  have even : l*(8*4^n) = 8*(l*4^n) := Nat.mul_left_comm _ _ _
  let p := (v - l*(8*4^n))/2
  have eq : v = 2*p+1 + l*(8*4^n) := by unfold p; omega
  rw [eq]
  exact atOrder n m l p hi (by omega)

open CutTwins.Release

/-- At exactly one vertex below the prediction, at least 2^(2^r)
unrooted isomorphism classes have a single common restricted polynomial. -/
theorem belowPrediction (r m : Nat) (hm : 26 + 4*r ≤ m) :
    ClassAt (predicted m - 1) m (2^r) := by
  have h := scaled_bound (r+2) m (by omega)
  rw [Nat.pow_add, Nat.pow_two 2, Nat.mul_comm (2^r), Nat.mul_assoc] at h
  have hp : 1 ≤ 2^r := Nat.pow_pos (by decide)
  have hq := Nat.mul_le_mul (show 1 ≤ m+1 by omega) (show 1 ≤ m+1 by omega)
  have grow := Nat.mul_le_mul_right (8*((m+1)*(m+1))) hp
  apply everyOdd
  · have e : 2 ≤ 2^(m/2) := by
      obtain ⟨j,hj⟩ : ∃ j, m/2 = j+1 := ⟨m/2-1,by omega⟩
      rw [hj,Nat.pow_succ]
      have : 0 < 2^j := Nat.pow_pos (by decide)
      omega
    unfold predicted
    obtain ⟨j,hj⟩ : ∃ j, m/2 = j+1 := ⟨m/2-1,by omega⟩
    rw [hj,Nat.pow_succ] at e ⊢
    split <;> omega
  · rw [Nat.pow_two (m+1), Nat.add_mul]
    omega

theorem ninetyFourBits : ClassAt 194561 30 94 :=
  atOrder 4 30 94 1024 (by decide) (by decide)

#print axioms everyOdd
#print axioms belowPrediction
#print axioms ninetyFourBits
end CutTwins.Families
