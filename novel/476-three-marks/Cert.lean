import Symmetry
import Lookup
namespace ThreeMarks.DP
open Equiv Finset
structure Data where
  a : ℕ
  x : ℕ
  y : ℕ

def Data.A (d : Data) : Grid := fun i => get (d.a >>> (18*i.val))
def Data.u (d : Data) : Row := get d.x
def Data.v (d : Data) : Row := get d.y

structure Node (k : ℕ) where
  d : Data
  value : ℤ
  ok : F k d.A d.u d.v = value

def fits (k : D) (d : Data) (j x : D) : Prop :=
  (hole k j → x = d.u k) ∧
  ∀ i : D, i.val < k.val → d.A i j ≠ (if hole k j then d.v k else x)
instance (k : D) (d : Data) (j x : D) : Decidable (fits k d j x) := by unfold fits; infer_instance

def allow (m : ℕ) (j x : D) : Bool := ((m >>> (6*j.val+x.val)) % 2) == 1
def Valid (k : D) (d : Data) (m : ℕ) : Prop :=
  ∀ j x, allow m j x = true ↔ fits k d j x
instance (k : D) (d : Data) (m : ℕ) : Decidable (Valid k d m) := by unfold Valid; infer_instance

def row (r : Ix) : Row := get (rd r)
def alive (m : ℕ) (r : Ix) : Bool :=
  let a := fun j => allow m j (row r j)
  a 0 && a 1 && a 2 && a 3 && a 4 && a 5

def next (k : D) (d : Data) (r : Ix) : Grid := Function.update d.A k (put k d.v (row r))
def branch (k : D) (d : Data) (r : Ix) : ℤ := parity r * F (k.val+1) (next k d r) d.u d.v

lemma contribution {k : D} {d : Data} {m : ℕ} (h : Valid k d m) (r : Ix) :
    sg1 (perm r) * gate k d.u (perm r) *
      F (k.val+1) (Function.update d.A k (put k d.v (perm r))) d.u d.v =
    if alive m r then branch k d r else 0 := by
  have e : ⇑(perm r) = row r := funext (lut r)
  rw [sign_lut, e]
  have a : alive m r = true ↔ ∀ j, fits k d j (row r j) := by
    unfold Valid at h
    simp only [alive, Bool.and_eq_true, h]
    let f := fun j => fits k d j (row r j)
    have eq (g : D → Prop) : (((((g 0 ∧ g 1) ∧ g 2) ∧ g 3) ∧ g 4) ∧ g 5) ↔ ∀ j, g j := by
      simp [Fin.forall_fin_succ, and_assoc]
    exact eq f
  rw [if_congr a rfl rfl]
  split
  · next yes =>
    have g : gate k d.u (row r) = 1 := by
      by_cases b : k < 3
      · simp [gate, bit, b, (yes k).1 ⟨rfl,b⟩]
      · simp [gate, b]
    rw [g, mul_one]
    rfl
  · next no =>
    obtain ⟨j,bad⟩ := not_forall.mp no
    by_cases ok : hole k j → row r j = d.u k
    · have fail := not_forall.mp (fun hh => bad ⟨ok,hh⟩)
      obtain ⟨i,hi⟩ := fail
      obtain ⟨lt,eq⟩ := not_imp.mp hi
      have z : F (k.val+1) (Function.update d.A k (put k d.v (row r))) d.u d.v = 0 := by
        apply zero _ _ _ _ i k j (Nat.lt_succ_of_lt lt) (Nat.lt_succ_self _) (Fin.ne_of_lt lt)
        rw [Function.update_self, Function.update_of_ne (Fin.ne_of_lt lt)]
        exact not_not.mp eq
      rw [z, mul_zero]
    · obtain ⟨⟨rfl,b⟩,ne⟩ := not_imp.mp ok
      simp [gate, b, bit, ne]

def live (m : ℕ) : List Ix := (List.finRange 720).filter (alive m)

theorem expand_live {k : D} {d : Data} {m : ℕ} (h : Valid k d m) :
    F k.val d.A d.u d.v = ((live m).map (branch k d)).sum := by
  rw [step, ← Equiv.sum_comp perm, ← List.toFinset_finRange 720,
      List.sum_toFinset _ (List.nodup_finRange 720)]
  simp only [contribution h, live]
  generalize List.finRange 720 = l
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases e : alive m x <;> simp [e, ih]

def lanes (t : ℕ) (j : D) : Ix := Fin.ofNat 720 ((t >>> (10*j.val)) % 1024)

structure Edge (n : ℕ) where
  r : Ix
  s : Ix
  c : Ix
  t : ℕ
  child : Node n

def works (k : D) (d : Data) (e : Edge (k.val+1)) : Bool := decide (
  ∀ i : D, if i.val < k.val+1 then
    ∀ j : D, next k d e.r i j =
      row e.s (e.child.d.A (row (lanes e.t j) i) (row e.c j))
  else (∀ j : D, row (lanes e.t j) i = i) ∧
    (i < 3 → row e.c i = i ∧ d.u i = row e.s (e.child.d.u i) ∧ d.v i = row e.s (e.child.d.v i)))

def price {n : ℕ} (e : Edge n) : ℤ :=
  parity e.r *
    (((List.finRange 6).map (fun j => parity (lanes e.t j))).prod *
    ((List.finRange 6).map (fun i => if i.val < n then (1 : ℤ) else parity e.s * parity e.c)).prod *
    e.child.value)

lemma works_ok (k : D) (d : Data) (e : Edge (k.val+1)) (h : works k d e) :
    branch k d e.r = price e := by
  unfold works at h
  have a := of_decide_eq_true h
  have g (r : Ix) : ⇑(perm r) = row r := funext (lut r)
  have rel : Rel (k.val+1) (next k d e.r) e.child.d.A d.u d.v e.child.d.u e.child.d.v
      (perm e.s) (perm e.c) (fun j => perm (lanes e.t j)) := by
    constructor
    · intro i hi
      have v := a i
      rw [ite_eq_right (not_lt.mpr hi)] at v
      intro j
      rw [g]
      exact v.1 j
    · intro i hi j
      have v := a i
      rw [ite_eq_left hi] at v
      simp only [g]
      exact v j
    · intro i hi
      have v := a i
      rw [ite_eq_right (not_lt.mpr hi)] at v
      simp only [g]
      exact v.2
  rw [branch, symmetry rel, e.child.ok]
  have parity_eq (r : Ix) : (Perm.sign (perm r) : ℤ) = parity r := sign_lut r
  unfold price factorSign sg
  simp only [Int.cast_id, parity_eq, sign_lut, ← List.prod_toFinset _ (List.nodup_finRange 6),
    List.toFinset_finRange]

def certify (k : D) (d : Data) (m : ℕ) (out : ℤ) (es : List (Edge (k.val+1)))
    (mask : Valid k d m)
    (cover : live m = es.map Edge.r)
    (moves : es.all (works k d) = true)
    (total : (es.map price).sum = out) : Node k.val where
  d := d
  value := out
  ok := by
    rw [expand_live mask, cover, List.map_map, ← total]
    apply congrArg List.sum
    exact List.map_congr_left fun e he => works_ok k d e (List.all_eq_true.mp moves e he)

end ThreeMarks.DP
namespace ThreeMarks.DP

def endNode : Node 6 where
  d := ⟨0xb6db649246db6d2492249240000,0,0⟩
  value := 1
  ok := by
    rw [terminal _ _ _ (fun _ => 1) (by decide +kernel)]
    simp [sg]
end ThreeMarks.DP
