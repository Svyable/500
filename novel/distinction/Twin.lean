import PairTable
set_option autoImplicit false
namespace Difference.Switch
open Point
variable {I : Type} [DecidableEq I] {K : List I}
def TwinsFree (d : Point I → Point I → Nat) :=
  ∀ x y, x ≠ y → ∃ z, z ≠ x ∧ z ≠ y ∧ d x z ≠ d y z

theorem no_twins (all : Covers K) (nd : K.Nodup) (many : ∀ i : I, ∃ j, j ≠ i)
    (size : 2 ≤ K.length) (ex : K.length ≠ 3) : TwinsFree (dist (inventory K) R) := by
  have h : dist (inventory K) R = table K.length := by
    funext x y; exact table_formula all nd x y
  rw [h]
  intro x y ne
  apply Classical.byContradiction
  intro fail
  have test (z : Point I) : z = x ∨ z = y ∨ table K.length x z = table K.length y z := by
    by_cases a : z = x
    · exact .inl a
    by_cases b : z = y
    · exact .inr (.inl b)
    exact .inr (.inr (Classical.byContradiction (fun c => fail ⟨z,a,b,c⟩)))
  have u := test A
  have v := test B
  have w := test Z
  cases x <;> cases y <;> simp [table] at u v w ne <;> try omega
  all_goals try (rw [v] at size; contradiction)
  all_goals
    rename_i i j
    obtain ⟨t,ht⟩ := many i
    have a := test (l i)
    have b := test (r i)
    have c := test (l t)
    have e := test (r t)
    simp [table] at a b c e
    grind

-- m=3 has extra symmetry between the unmarked hub and the marker.
theorem exception (all : Covers K) (nd : K.Nodup) (size : K.length = 3) :
    ¬ TwinsFree (dist (inventory K) R) := by
  intro h
  obtain ⟨z,p,q,e⟩ := h B Z (by intro p; cases p)
  rw [table_formula all nd, table_formula all nd,size] at e
  cases z <;> simp_all [table]

-- An explicit pair of labelled realizations, for m=2 and for every m≥4.
theorem family (m : Nat) (lo : 2 ≤ m) (ex : m ≠ 3) :
    let L := inventory (List.finRange m)
    let d := dist L R
    L.Nodup ∧ Covers L ∧ L.length = 3+2*m ∧ IsMetric d ∧ TwinsFree d ∧
    Connected (Linked (R (I := Fin m))) ∧ Connected (Linked (S (I := Fin m))) ∧
    Realizes L d R ∧ Realizes L d S ∧ S (I := Fin m) ≠ R ∧ S (I := Fin m) ≠ rev R := by
  let i : Fin m := ⟨0,by omega⟩
  have many (j : Fin m) : ∃ t, t ≠ j := by
    by_cases p : j.val = 0
    · exact ⟨⟨1,by omega⟩, by intro e; have a := congrArg Fin.val e; simp [p] at a⟩
    · exact ⟨i, by intro e; have a := congrArg Fin.val e; simp [i] at a; omega⟩
  have all : Covers (List.finRange m) := fun j => List.mem_finRange j
  have nd := List.nodup_finRange m
  have law := order (I := Fin m)
  have h := closure_eq _ law.1 law.2.1
  have anti : ∀ {u v}, Path (R (I := Fin m)) u v → Path R v u → u = v := by
    intro u v; rw [h]; exact law.2.2 u v
  have met := is_metric (inv_cover all) anti
  rw [h] at met
  exact ⟨inv_nodup nd, inv_cover all, by simp [inv_size],met,
    no_twins all nd many (by simpa) (by simpa), (connected i).1, (connected i).2,
    collision _ i⟩
end Difference.Switch
