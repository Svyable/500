import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Atlas 378 — joint failure counts and block alteration

Lean 4.36.0 + mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
Run with lake env lean Joint.lean from that mathlib checkout.

This is an integer, ordered-triple version of the independent sampling
method in Bhandari and Khetan, §2.1, Lemma 2.2 (arXiv:2611.33212v1).
It loses a constant in size. It does not formalize their overlapping
constraints or improve their Theorem 1.1. See also Yuan and Zhu
(arXiv:2611.11262) for the improvement over Körner–Marton via 9-ary hashing.

Given a table with q labels and d columns, count all b ordered triples
missed jointly, with replacement. Sample 2m rows of n labels. For each
distinct triple of indices, exchanging those three rows with free rows
bounds the fraction of bad samples by (b/q³)^n. Erase the first index of
every bad triple. If 8m² b^n ≤ q^(3n), at least m indices survive.
For m ≥ 3, faithful gives injectivity. Thus for b < q³, rounding m down
from (q³/b)^(n/2)/√8 and padding by fewer than d columns gives a lower
exponential base (q³/b)^(1/(2d)). This limiting interpretation is written.

The punctured tetra table (x,y,x+y) has a genuine mixed witness on
0,1,4 and fails on 0,1,3. Its base (81/37)^(1/6) is about 1.139499.
The explicit integer subfamily below already beats the iid ternary
alteration base √(9/7). The full tetra table still does better.

At length 11, repeating any label forces failure. The three equality
events each have q² triples and all intersections have q triples, so
b ≥ 3q² - 2q, with equality for a trifferent table. The cutoff theorem
checks the resulting numerical barrier through q = 81 against 1.162579.
This only limits the guarantee of this sampling argument. A stronger
selection rule or overlapping constraints could evade it.
-/
namespace TriffAmp
open Finset
abbrev Tri (A : Type) := A × A × A
def distinct {A : Type} (t : Tri A) : Prop :=
  t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2
def read3 {I A : Type} (f : I → A) (t : Tri I) : Tri A :=
  (f t.1, f t.2.1, f t.2.2)
def separates {A J : Type} (c : A → J → Fin 3) (t : Tri A) : Prop :=
  ∃ j, distinct (read3 (fun a => c a j) t)

theorem corners : ¬ separates (fun p : Fin 3 × Fin 3 => fun b : Bool =>
    if b then p.1 else p.2) ((0,0),(0,1),(1,0)) := by
  rintro ⟨b,h⟩
  cases b <;> simp [distinct, read3] at h

variable {I A : Type} [Fintype I] [Fintype A]
open scoped Classical

noncomputable def put (t : Tri I) (f : I → A) (u : Tri A) (i : I) : A :=
  if i = t.1 then u.1 else if i = t.2.1 then u.2.1 else
  if i = t.2.2 then u.2.2 else f i

theorem count (t : Tri I) (ht : distinct t) (B : Finset (Tri A)) :
    #{f : I → A | read3 f t ∈ B} * Fintype.card (Tri A) ≤
    Fintype.card (I → A) * B.card := by
  let S : Finset (I → A) := {f : I → A | read3 f t ∈ B}
  let e : (↥S × Tri A) → ((I → A) × ↥B) :=
    fun p => (put t p.1.val p.2, ⟨read3 p.1.val t, by
      have hp := p.1.property
      unfold S at hp
      exact (mem_filter.mp hp).2⟩)
  have h : Function.Injective e := by
    let d : ((I → A) × ↥B) → ((I → A) × Tri A) :=
      fun p => (put t p.1 p.2.val, read3 p.1 t)
    have inv (p : ↥S × Tri A) : d (e p) = (p.1.val, p.2) := by
      apply Prod.ext
      · funext i
        simp only [d, e, put, read3]
        split_ifs <;> subst_vars <;> rfl
      · obtain ⟨h1,h2,h3⟩ := ht
        simp [d,e,read3,put,h1.symm,h2.symm,h3.symm]
    intro p q hp
    have he := congrArg d hp
    rw [inv,inv] at he
    obtain ⟨ha,hb⟩ := Prod.mk.inj he
    exact Prod.ext (Subtype.ext ha) hb
  simpa only [Fintype.card_prod, Fintype.card_coe] using Fintype.card_le_of_injective e h

theorem chooseBlock [Nonempty A] (S : Finset (Tri I)) (hs : ∀ t ∈ S, distinct t)
    (B : Finset (Tri A)) :
    ∃ f : I → A, #{t ∈ S | read3 f t ∈ B} * Fintype.card (Tri A) ≤ S.card * B.card := by
  by_contra! h
  have lt := Finset.sum_lt_sum_of_nonempty (univ_nonempty (α := I → A))
    (fun f _ => h f)
  have le := Finset.sum_le_sum (s := S) (fun t ht => count t (hs t ht) B)
  simp only [sum_const, card_univ, nsmul_eq_mul, ← sum_mul] at lt le
  simp only [card_filter] at lt le
  rw [sum_comm] at lt
  exact (Nat.not_lt_of_ge (by simpa only [Nat.cast_id, Nat.mul_left_comm S.card] using le)) lt

noncomputable def badPower (B : Finset (Tri A)) (n : ℕ) : Finset (Tri (Fin n → A)) :=
  univ.filter fun t => ∀ j, (t.1 j,t.2.1 j,t.2.2 j) ∈ B

theorem power_le (B : Finset (Tri A)) (n : ℕ) : (badPower B n).card ≤ B.card ^ n := by
  let e : ↥(badPower B n) → (Fin n → ↥B) :=
    fun p j => ⟨(p.val.1 j,p.val.2.1 j,p.val.2.2 j), by
      have hp := p.property
      unfold badPower at hp
      exact (mem_filter.mp hp).2 j⟩
  have he : Function.Injective e := by
    intro p q h
    have eq (j : Fin n) := congrArg Subtype.val (congrFun h j)
    apply Subtype.ext
    exact Prod.ext (funext fun j => congrArg Prod.fst (eq j))
      (Prod.ext (funext fun j => congrArg Prod.fst (congrArg Prod.snd (eq j)))
        (funext fun j => congrArg Prod.snd (congrArg Prod.snd (eq j))))
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective e he

/-- Any local table, including a non-trifferent one. Only the *joint*
failure count on ordered triples matters. -/
theorem amplify [Nonempty A] {J : Type} (c : A → J → Fin 3)
    (B : Finset (Tri A)) (cover : ∀ t, ¬ separates c t → t ∈ B)
    (n m : ℕ) (budget : 2 * (2*m)^2 * B.card^n ≤ (Fintype.card A ^ n)^3) :
    ∃ (S : Finset (Fin (2*m))) (g : Fin (2*m) → Fin n × J → Fin 3),
      m ≤ S.card ∧ ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, distinct (x,y,z) → separates g (x,y,z) := by
  let T := (univ : Finset (Tri (Fin (2*m)))).filter distinct
  obtain ⟨f,h⟩ := chooseBlock T (fun _ ht => (mem_filter.mp ht).2) (badPower B n)
  let D := T.filter fun t => read3 f t ∈ badPower B n
  have ht : T.card ≤ (2*m)^3 := by
    simpa [Tri,Fintype.card_prod,pow_succ, Nat.mul_assoc] using
      (card_le_univ T)
  have hd : D.card ≤ m := by
    have hp : 0 < (Fintype.card A ^ n)^3 := Nat.pow_pos (Nat.pow_pos Fintype.card_pos)
    apply Nat.le_of_mul_le_mul_right _ hp
    calc
      D.card * (Fintype.card A ^ n)^3 ≤ T.card * (badPower B n).card := by
        simpa [D,Tri,Fintype.card_prod,Fintype.card_fun,pow_succ,Nat.mul_assoc] using h
      _ ≤ (2*m)^3 * B.card^n := Nat.mul_le_mul ht (power_le B n)
      _ = m * (2 * (2*m)^2 * B.card^n) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ budget
  let R := D.image Prod.fst
  refine ⟨univ \ R, fun x ij => c (f x ij.1) ij.2, ?_, ?_⟩
  · have hr : R.card ≤ m := card_image_le.trans hd
    rw [card_sdiff_of_subset (subset_univ R),card_univ,Fintype.card_fin]
    omega
  · intro x hx y _ z _ hxyz
    by_contra hn
    apply (mem_sdiff.mp hx).2
    refine mem_image.mpr ⟨(x,y,z),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hxyz⟩,?_⟩,rfl⟩
    apply mem_filter.mpr
    refine ⟨mem_univ _,fun j => cover _ ?_⟩
    rintro ⟨k,hk⟩
    exact hn ⟨(j,k),hk⟩

#print axioms corners
#print axioms amplify

/-- A deliberately incomplete table. The third digit mixes both inputs.
The triple 0,1,4 survives the first two columns. -/
def punctured (a : Fin 9) (j : Fin 3) : Fin 3 :=
  let x : Fin 3 := ⟨a.val % 3, Nat.mod_lt _ (by decide)⟩
  let y : Fin 3 := ⟨a.val / 3, by omega⟩
  if j = 0 then x else if j = 1 then y else x+y

def miss (t : Tri (Fin 9)) : Bool :=
  !([0,1,2] : List (Fin 3)).any fun j =>
    let x := punctured t.1 j
    let y := punctured t.2.1 j
    let z := punctured t.2.2 j
    x != y && x != z && y != z

def table := (univ : Finset (Tri (Fin 9))).filter (fun t => miss t = true)
set_option maxHeartbeats 4000000 in
theorem table_size : table.card = 333 := by decide +kernel

theorem mixed : miss (0,1,4) = false ∧ miss (0,1,3) = true := by decide

theorem covered (t : Tri (Fin 9)) (h : ¬ separates punctured t) : t ∈ table := by
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  simp only [miss, Bool.not_eq_true', List.any_eq_false]
  intro j _
  by_contra hj
  apply h
  exact ⟨j,by simpa [read3,distinct,and_assoc] using hj⟩

/-- For any m ≥ 3 satisfying this inequality, T(3n) ≥ m. -/
theorem family (n m : ℕ) (h : 2 * (2*m)^2 * 333^n ≤ (9 ^ n)^3) :
    ∃ (S : Finset (Fin (2*m))) (g : Fin (2*m) → Fin n × Fin 3 → Fin 3),
      m ≤ S.card ∧ ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, distinct (x,y,z) → separates g (x,y,z) :=
  amplify punctured table covered n m (by simpa only [Fintype.card_fin,table_size] using h)

theorem cutoff :
    ∀ q : Fin 82, 1 ≤ q.val →
      q.val^2 * 1000000^22 ≤ (3*q.val-2) * 1162579^22 := by decide +kernel
#print axioms family
#print axioms cutoff

theorem exponential (k : ℕ) :
    ∃ (S : Finset (Fin (2*33^k))) (g : Fin (2*33^k) → Fin (9*k+3) × Fin 3 → Fin 3),
      33^k ≤ S.card ∧ ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, distinct (x,y,z) → separates g (x,y,z) := by
  apply family
  have h := Nat.pow_le_pow_left (show 33^2 * 333^9 ≤ (9^9)^3 by decide) k
  calc
    _ = (33^2 * 333^9)^k * (8 * 333^3) := by
      rw [mul_pow (33^2) (333^9) k, ← pow_mul, ← pow_mul]
      ring
    _ ≤ ((9^9)^3)^k * (9^3)^3 := Nat.mul_le_mul h (by decide)
    _ = _ := by
      rw [← pow_mul, ← pow_mul]
      ring

theorem gain : 33^2 * 7^27 > 9^27 := by decide
#print axioms exponential
#print axioms gain

/-- Once three labels survive, separation forces distinct output words. -/
theorem faithful {J : Type} (S : Finset I) (g : I → J → Fin 3) (hs : 3 ≤ S.card)
    (sep : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, distinct (x,y,z) → separates g (x,y,z)) :
    Set.InjOn g ↑S := by
  intro x hx y hy he
  by_contra hxy
  have small : (insert x ({y} : Finset I)).card ≤ 2 :=
    (card_insert_le _ _).trans (by simp)
  have hn : ¬ S ⊆ insert x ({y} : Finset I) := fun h => by
    have := (card_le_card h).trans small
    omega
  obtain ⟨z,hz,hz'⟩ := not_subset.mp hn
  simp only [mem_insert,mem_singleton,not_or] at hz'
  obtain ⟨j,hj⟩ := sep x hx y hy z hz ⟨hxy,Ne.symm hz'.1,Ne.symm hz'.2⟩
  exact hj.1 (congrFun he j)
#print axioms faithful
end TriffAmp
