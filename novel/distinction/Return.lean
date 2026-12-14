import Core
import Capacity
set_option autoImplicit false
namespace Distinction.Return
open Distinction.Capacity Distinction.Quantum
variable {d : Nat}

-- Integer bins of a bounded signal are finite even if the signal is not.
private theorem bins (M : Rat) (positive : 0 < M) :
    ∃ l : List Int, ∀ x : Rat, -1 ≤ x → x ≤ 1 → (M*x).floor ∈ l := by
  let b := M.ceil
  refine ⟨(List.range (2*b+1).toNat).map (fun n : Nat => (n:Int)-b),?_⟩
  intro x lo hi
  have u := Rat.mul_le_mul_of_nonneg_left hi (Rat.le_of_lt positive)
  have v := Rat.mul_le_mul_of_nonneg_left lo (Rat.le_of_lt positive)
  have t : M ≤ (b:Rat) := Rat.le_ceil
  have ub := Rat.floor_le (M*x)
  have lb := Rat.lt_floor_add_one (M*x)
  have top : (M*x).floor ≤ b := Rat.intCast_le_intCast.mp (by grind)
  have bot : -b < (M*x).floor+1 := Rat.intCast_lt_intCast.mp (by grind)
  apply List.mem_map.mpr
  exact ⟨((M*x).floor+b).toNat,List.mem_range.mpr (by omega),by omega⟩

private theorem codes {A : Type} (l : List Int) (idx : List A) :
    ∃ c : List (List Int), ∀ f : A → Int, (∀ i, f i ∈ l) → idx.map f ∈ c := by
  induction idx with
  | nil => exact ⟨[[]],by simp⟩
  | cons x xs ih =>
    obtain ⟨c,h⟩ := ih
    refine ⟨l.flatMap (fun a => c.map (fun t => a::t)),?_⟩
    intro f hf
    exact List.mem_flatMap.mpr ⟨f x,hf x,List.mem_map.mpr ⟨xs.map f,h f hf,rfl⟩⟩

def gap (x y : Fin d → Rat) := all (fun r => (x r-y r)*(x r-y r))

private theorem close_bin (x y M : Rat) (e : (M*x).floor = (M*y).floor) :
    M*M*((x-y)*(x-y)) ≤ 1 := by
  have a := Rat.floor_le (M*x)
  have b := Rat.lt_floor_add_one (M*x)
  rw [e] at a b
  have c := Rat.floor_le (M*y)
  have f := Rat.lt_floor_add_one (M*y)
  have g := Rat.mul_nonneg (show 0 ≤ 1+M*x-M*y by grind) (show 0 ≤ 1-M*x+M*y by grind)
  grind

theorem near_pair (x : Nat → Fin d → Rat)
    (bounded : ∀ i r, -1 ≤ x i r ∧ x i r ≤ 1) (M : Rat) (pos : 0 < M) :
    ∃ i j, i < j ∧ M*M*gap (x i) (x j) ≤ d := by
  obtain ⟨l,h⟩ := bins M pos
  obtain ⟨c,covers⟩ := codes l (List.finRange d)
  let f := fun i r => (M*x i r).floor
  obtain ⟨i,j,lt,eq⟩ := repeats c (fun i => (List.finRange d).map (f i))
    (fun i => covers _ (fun r => h _ (bounded i r).1 (bounded i r).2))
  have same : ∀ r, f i r = f j r := by
    intro r
    exact (List.map_inj_left.mp eq r (List.mem_finRange r))
  refine ⟨i,j,lt,?_⟩
  unfold gap all
  rw [← scale]
  have u := mono (List.finRange d) _ (fun _ => 1) (fun r => close_bin (x i r) (x j r) M (same r))
  rwa [constant,List.length_finRange,Rat.mul_one] at u

-- Stationary distances hold along every orbit of a fixed linear isometry.
theorem returns (x : Nat → Fin d → Rat)
    (bounded : ∀ i r, -1 ≤ x i r ∧ x i r ≤ 1)
    (iso : ∀ i j, gap (x (i+1)) (x (j+1)) = gap (x i) (x j))
    (ε : Rat) (pos : 0 < ε) : ∃ n, 0 < n ∧ gap (x 0) (x n) < ε := by
  let M := ((d:Rat)+1)*ε⁻¹ + 1
  have nn : (0:Rat) ≤ d := Rat.natCast_le_natCast.mpr (Nat.zero_le d)
  have w := Rat.mul_pos (show 0 < (d:Rat)+1 by grind) (Rat.inv_pos.mpr pos)
  have m : 1 < M := by unfold M; grind
  have e := Rat.mul_inv_cancel _ (Rat.ne_of_gt pos)
  have t : M*ε = (d:Rat)+1+ε := by unfold M; grind
  have u := Rat.mul_lt_mul_of_pos_right m (show 0 < M*ε by grind)
  obtain ⟨i,j,lt,b⟩ := near_pair x bounded M (by grind)
  have transport (r n : Nat) : gap (x r) (x (r+n)) = gap (x 0) (x n) := by
    induction r with
    | zero => simp
    | succ r ih => rw [Nat.succ_add,iso,ih]
  refine ⟨j-i,by omega,?_⟩
  rw [← transport i, show i+(j-i) = j by omega]
  exact Rat.lt_of_mul_lt_mul_left (c := M*M) (by grind)
    (Rat.mul_nonneg (by grind) (by grind))

theorem no_arrow (x : Nat → Fin d → Rat)
    (bounded : ∀ i r, -1 ≤ x i r ∧ x i r ≤ 1)
    (iso : ∀ i j, gap (x (i+1)) (x (j+1)) = gap (x i) (x j))
    (s : Nat → Rat) (monoScore : ∀ i j, i ≤ j → s i ≤ s j)
    (continuous : ∀ δ : Rat, 0 < δ → ∃ ε : Rat, 0 < ε ∧
      ∀ n, gap (x 0) (x n) < ε → s n < s 0 + δ) (j : Nat) : s j = s 0 := by
  have low := monoScore 0 j (Nat.zero_le _)
  by_cases h : s 0 < s j
  · obtain ⟨ε,pos,small⟩ := continuous (s j-s 0) (by grind)
    have skip (a b t : Nat) : gap (x (a+t)) (x (b+t)) = gap (x a) (x b) := by
      induction t with
      | zero => rfl
      | succ t ih => rw [Nat.add_succ,Nat.add_succ,iso,ih]
    obtain ⟨n,hn,e⟩ := returns (fun i => x (i*j)) (fun i => bounded _)
      (by intro a b; simp only [Nat.succ_mul]; apply skip) ε pos
    rw [Nat.zero_mul] at e
    have je : j ≤ n*j := by simpa using Nat.mul_le_mul_right j hn
    have := monoScore j _ je
    have := small _ e
    grind
  · grind
end Distinction.Return
