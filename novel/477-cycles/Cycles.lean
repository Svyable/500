import Pendant
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Pendant
open Finset

/-- Positive labels off the root's neighborhood on cycles of length one or two. -/
def short (n : ℕ) (u : ℕ → ℕ) :=
  (Icc 1 n).filter fun x => u x ≠ 0 ∧ weight u (weight u x) = x

private theorem pairSq (x a b y : ℕ) (pb : b ≠ 0)
    (e : x-a+(a-x) = y) (t : y-b+(b-y) = x) :
    2*(x^2+y^2) ≤ a^2+b^2 := by
  have hx : a=x+y ∨ x=a+y := by omega
  have hy : b=x+y ∨ y=b+x := by omega
  rcases hx with l|l <;> rcases hy with r|r
  · rw [l,r]; nlinarith
  · rw [l,r]; nlinarith
  · rw [r,l]; nlinarith
  · omega

private theorem squares (n : ℕ) : 6 * (∑ x ∈ Icc 1 n, x^2) = n*(n+1)*(2*n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have eq : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext x
      simp
      omega
    rw [eq,sum_insert (by simp),Nat.mul_add,ih]
    ring

/-- No tree condition is needed. We use only the bounds on parents and
edge weights. In a graceful tree the weight function permutes [1,n]. -/
theorem shortEnergy (n : ℕ) (u : ℕ → ℕ)
    (bound : ∀ x ∈ Icc 1 n, u x ≤ n ∧ weight u x ∈ Icc 1 n) :
    2 * (∑ x ∈ short n u, x^2) ≤ ∑ x ∈ short n u, (u x)^2 := by
  let s := short n u
  have data (x) (a : x ∈ s) : u x ≠ 0 ∧ weight u (weight u x) = x :=
    (mem_filter.mp a).2
  have maps (x) (a : x ∈ s) : weight u x ∈ s := by
    obtain ⟨l,e⟩ := data x a
    refine mem_filter.mpr ⟨(bound _ (mem_filter.mp a).1).2,?_,by rw [e]⟩
    intro z
    have w : weight u (weight u x) = weight u x := by
      unfold weight at z
      simp [weight,z]
    have eq : weight u x = x := w.symm.trans e
    rw [eq] at z
    exact l z
  have perm (f : ℕ → ℕ) : ∑ x ∈ s, f (weight u x) = ∑ x ∈ s, f x := by
    refine sum_bij (fun i _ => weight u i) maps ?_ ?_ (fun _ _ => rfl)
    · intro i hi j hj e
      have t := (data i hi).2
      rw [e,(data j hj).2] at t
      exact t.symm
    exact fun x a => ⟨weight u x,maps x a,(data x a).2⟩
  have pair (x) (a : x ∈ s) :
      2*(x^2+(weight u x)^2) ≤ (u x)^2+(u (weight u x))^2 :=
    pairSq _ _ _ _ (data _ (maps x a)).1 rfl (data x a).2
  have h := sum_le_sum pair
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,perm (fun x => x^2),perm (fun x => (u x)^2)] at h
  change 2 * (∑ x ∈ s, x^2) ≤ ∑ x ∈ s, (u x)^2
  omega

private theorem repeats (s : Finset ℕ) (n : ℕ) (u : ℕ → ℕ)
    (h : ∀ i ∈ s, u i ≤ n) :
    ∑ i ∈ s, (u i)^2 ≤ (∑ y ∈ s.image u, y^2) + (s.card - (s.image u).card)*n^2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have l := ih fun i hi => h i (mem_insert_of_mem hi)
    have b := Nat.pow_le_pow_left (h a (mem_insert_self _ _)) 2
    have c : (s.image u).card ≤ s.card := card_image_le
    rw [sum_insert ha,image_insert,card_insert_of_notMem ha]
    by_cases e : u a ∈ s.image u
    · rw [insert_eq_of_mem e,show s.card+1-(s.image u).card = s.card-(s.image u).card+1 by omega,
        Nat.succ_mul]
      omega
    rw [sum_insert e,card_insert_of_notMem e,Nat.add_sub_add_right]
    omega

/-- A short cycle away from the hub consumes twice its square mass in
parent labels. Repeating a parent can pay at most n² of this cost. -/
theorem cycleBudget (n : ℕ) (u : ℕ → ℕ)
    (bound : ∀ x ∈ Icc 1 n, u x ≤ n ∧ weight u x ∈ Icc 1 n) :
    let s := short n u
    n*(n+1)*(2*n+1) ≤ 6*(2*(n-s.card) + (s.card-(s.image u).card))*n^2 := by
  let s := short n u
  have sub : s ⊆ Icc 1 n := filter_subset _ _
  have sub' : s.image u ⊆ Icc 1 n := by
    intro x hx
    obtain ⟨y,a,rfl⟩ := mem_image.mp hx
    exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero (mem_filter.mp a).2.1,(bound _ (sub a)).1⟩
  have top := repeats s n u (fun i a => (bound _ (sub a)).1)
  have low := shortEnergy n u bound
  have incl := sum_le_sum_of_subset (f := fun x => x^2) sub'
  have miss := sum_le_card_nsmul (Icc 1 n \ s) (fun x => x^2) (n^2)
    (fun i a => Nat.pow_le_pow_left (mem_Icc.mp (mem_sdiff.mp a).1).2 2)
  rw [smul_eq_mul,card_sdiff_of_subset sub,Nat.card_Icc,Nat.add_sub_cancel] at miss
  have all := sum_sdiff (f := fun x => x^2) sub
  have sq := squares n
  change n*(n+1)*(2*n+1) ≤ 6*(2*(n-s.card) + (s.card-(s.image u).card))*n^2
  rw [← sq,Nat.mul_assoc 6,Nat.add_mul,Nat.mul_assoc 2]
  change 2 * (∑ x ∈ s, x^2) ≤ ∑ x ∈ s, u x ^ 2 at low
  omega

/-- A zero-rooted path has at most two children at zero. Every other
parent occurs at most once, whichever vertex received label zero. -/
theorem pathPressure (n : ℕ) (u : ℕ → ℕ) (pos : 0 < n)
    (bound : ∀ x ∈ Icc 1 n, u x ≤ n ∧ weight u x ∈ Icc 1 n)
    (root : ((Icc 1 n).filter fun i => u i = 0).card ≤ 2)
    (thin : ∀ i ∈ Icc 1 n, ∀ j ∈ Icc 1 n, u i ≠ 0 → u i = u j → i = j) :
    n + 1 < 12 + 6*((Icc 1 n).filter fun x => weight u (weight u x) ≠ x).card := by
  let s := short n u
  have sub : s ⊆ Icc 1 n := filter_subset _ _
  have inj : Set.InjOn u ↑s := fun i a j b => thin i (sub a) j (sub b) (mem_filter.mp a).2.1
  have h := cycleBudget n u bound
  dsimp only at h
  rw [card_image_iff.mpr inj,Nat.sub_self,Nat.add_zero] at h
  have lt : n + 1 < 6*(n-s.card) := by
    by_contra! bad
    have c := Nat.mul_le_mul_right (n^2) bad
    change n*(n+1)*(2*n+1) ≤ 6*(2*(n-s.card))*n^2 at h
    nlinarith [Nat.mul_pos pos pos]
  let a := (Icc 1 n).filter fun i => u i = 0
  let b := (Icc 1 n).filter fun i => weight u (weight u i) ≠ i
  have cover : Icc 1 n \ s ⊆ a ∪ b := by
    intro i hi
    obtain ⟨t,e⟩ := mem_sdiff.mp hi
    by_cases z : u i = 0
    · exact mem_union_left _ (mem_filter.mpr ⟨t,z⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨t,fun w => e (mem_filter.mpr ⟨t,z,w⟩)⟩)
  have cc := (card_le_card cover).trans (card_union_le a b)
  rw [card_sdiff_of_subset sub,Nat.card_Icc,Nat.add_sub_cancel] at cc
  change a.card ≤ 2 at root
  change n + 1 < 12+6*b.card
  omega

/-- An obstruction independent of the degree sequence. In a rooted graceful
tree L counts nonzero leaves, r counts root neighbors, and B counts labels
in weight cycles of length at least three. -/
theorem leafPressure (n : ℕ) (u : ℕ → ℕ) (pos : 0 < n)
    (bound : ∀ x ∈ Icc 1 n, u x ≤ n ∧ weight u x ∈ Icc 1 n) :
    let t := Icc 1 n
    let L := (t \ t.image u).card
    let r := (t.filter fun i => u i = 0).card
    let B := (t.filter fun i => weight u (weight u i) ≠ i).card
    n + 2 ≤ 3*(L + r + 2*B) := by
  let t := Icc 1 n
  let s := short n u
  let a := t.filter fun i => u i = 0
  let b := t.filter fun i => weight u (weight u i) ≠ i
  let l := t \ t.image u
  have sub : s ⊆ t := filter_subset _ _
  have count : t.card = n := by simp [t]
  have covers : t \ s ⊆ a ∪ b := by
    intro i hi
    obtain ⟨h,e⟩ := mem_sdiff.mp hi
    by_cases z : u i = 0
    · exact mem_union_left _ (mem_filter.mpr ⟨h,z⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨h,fun w => e (mem_filter.mpr ⟨h,z,w⟩)⟩)
  have p := (card_le_card covers).trans (card_union_le a b)
  rw [card_sdiff_of_subset sub,count] at p
  have covers' : t ⊆ l ∪ (s.image u ∪ b.image u) := by
    intro x hx
    by_cases e : x ∈ t.image u
    · obtain ⟨i,h,rfl⟩ := mem_image.mp e
      have nz : u i ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hx).1
      apply mem_union_right
      by_cases eq : weight u (weight u i) = i
      · exact mem_union_left _ (mem_image_of_mem u (mem_filter.mpr ⟨h,nz,eq⟩))
      exact mem_union_right _ (mem_image_of_mem u (mem_filter.mpr ⟨h,eq⟩))
    exact mem_union_left _ (mem_sdiff.mpr ⟨hx,e⟩)
  have q := (card_le_card covers').trans (card_union_le _ _)
  have y := card_union_le (s.image u) (b.image u)
  have z : (b.image u).card ≤ b.card := card_image_le
  have small : (s.image u).card ≤ s.card := card_image_le
  have ss := card_le_card sub
  have cost : 2*(n-s.card) + (s.card - (s.image u).card) ≤ l.card + a.card + 2*b.card := by omega
  have top := Nat.mul_le_mul_right (n^2) (Nat.mul_le_mul_left 6 cost)
  have total := le_trans (cycleBudget n u bound) top
  change n+2 ≤ 3*(l.card+a.card+2*b.card)
  by_contra! bad
  have c := Nat.mul_le_mul_right (n^2) (show 3*(l.card+a.card+2*b.card) ≤ n+1 by omega)
  nlinarith [Nat.mul_pos pos pos]

#print axioms shortEnergy
#print axioms cycleBudget
#print axioms pathPressure
#print axioms leafPressure
end Pendant
