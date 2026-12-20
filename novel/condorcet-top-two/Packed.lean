import Init
namespace TopTwo

-- Base 2^48. Slot 8*i+j represents a first and second choice.
def base : Nat := 281474976710656
def dropSlots (x : Nat) : Nat → Nat
  | 0 => x
  | i+1 => dropSlots x i / base

def slot (x i : Nat) := dropSlots x i % base

structure Row where
  word : Nat
  rhs : Nat
  lim : Nat
  deriving Inhabited

def dot (w : List Nat) (x : Nat) := (w.map (slot x)).sum

def Holds (w : List Nat) (r : Row) : Prop :=
  (∀ i < 64, slot r.word i ≤ r.lim) ∧ 2 * dot w r.word ≤ r.rhs * w.length

def join (k : Nat) (a b : Row) : Row :=
  ⟨k*a.word+b.word,k*a.rhs+b.rhs,k*a.lim+b.lim⟩

theorem slot_join {w : List Nat} {a b : Row} {k : Nat} (ha : Holds w a)
    (hb : Holds w b) (hl : (join k a b).lim < base) (i : Nat) (hi : i < 64) :
    slot (join k a b).word i = k * slot a.word i + slot b.word i := by
  have small (j : Nat) (hj : j < 64) : k * slot a.word j + slot b.word j < base :=
    Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_left k (ha.1 j hj)) (hb.1 j hj)) hl
  have aux (j : Nat) (hj : j < 64) :
      k * dropSlots a.word j + dropSlots b.word j =
      (k * slot a.word j + slot b.word j) +
        base * (k * dropSlots a.word (j+1) + dropSlots b.word (j+1)) := by
    simp only [dropSlots,slot]
    conv => lhs; arg 1; arg 2; rw [← Nat.mod_add_div (dropSlots a.word j) base]
    conv => lhs; arg 2; rw [← Nat.mod_add_div (dropSlots b.word j) base]
    simp only [Nat.mul_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  have hd : dropSlots (join k a b).word i =
      k * dropSlots a.word i + dropSlots b.word i := by
    induction i with
    | zero => rfl
    | succ j ih =>
      rw [dropSlots, ih (by omega), aux j (by omega),
        Nat.add_mul_div_left _ _ (show 0 < base by decide),
        Nat.div_eq_of_lt (small j (by omega)), Nat.zero_add]
  unfold slot at *
  rw [hd, aux i hi, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (small i hi)]

theorem dot_linear {x y z k : Nat} (f : ∀ i < 64, slot z i = k*slot x i + slot y i)
    {w : List Nat} (hw : ∀ i ∈ w, i < 64) : dot w z = k*dot w x + dot w y := by
  induction w with
  | nil => simp [dot]
  | cons i t ih =>
    simp only [dot, List.map_cons, List.sum_cons] at *
    rw [f i (hw i (by simp)), ih (fun j h => hw j (by simp [h])), Nat.mul_add]
    omega

theorem holds_join {w : List Nat} (hw : ∀ i ∈ w, i < 64) {a b : Row} {k : Nat}
    (ha : Holds w a) (hb : Holds w b) (hl : (join k a b).lim < base) :
    Holds w (join k a b) := by
  have h := slot_join ha hb hl
  constructor
  · intro i hi
    rw [h i hi]
    exact Nat.add_le_add (Nat.mul_le_mul_left k (ha.1 i hi)) (hb.1 i hi)
  · rw [dot_linear h hw, Nat.mul_add, Nat.mul_left_comm 2 k]
    change _ ≤ (k*a.rhs+b.rhs)*w.length
    rw [Nat.add_mul, Nat.mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_left k ha.2) hb.2

def terminal (r : Row) : Bool :=
  (List.range 64).all fun i => decide (r.rhs < 2 * slot r.word i)

theorem impossible {w : List Nat} (hw : ∀ i ∈ w, i < 64) (hn : w ≠ [])
    {r : Row} (h : Holds w r) (hf : terminal r = true) : False := by
  have bound (v : List Nat) (hv : ∀ i ∈ v, i < 64) :
      (r.rhs+1)*v.length ≤ 2*dot v r.word := by
    induction v with
    | nil => simp [dot]
    | cons i t ih =>
      have hi := of_decide_eq_true (List.all_eq_true.mp hf i (List.mem_range.mpr (hv i (by simp))))
      have ht := ih (fun j h => hv j (by simp [h]))
      change r.rhs < 2 * slot r.word i at hi
      simp only [dot, List.map_cons, List.sum_cons, List.length_cons,
        Nat.mul_add, Nat.mul_one] at ht ⊢
      omega
  have hle := Nat.le_trans (bound w hw) h.2
  rw [Nat.add_mul, Nat.one_mul] at hle
  have : w.length > 0 := by cases w <;> simp_all
  omega
end TopTwo
