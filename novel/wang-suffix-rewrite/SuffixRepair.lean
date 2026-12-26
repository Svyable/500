/-
Copyright (c) 2026 Sven Hardy Benson.
Released under Apache 2.0 license.

Uses the original definitions and breakpoint lemma from Robert D. Barish,
Wang-Rectangle-Simply-Connected-Region-Tiling-Complexity, exact commit
51f09fd8df783bfd1afd2a43a8fe0cf8db8535eb (Apache-2.0).
No donor source file is modified or copied.
-/
module

public import Tiling.Wang.Count
import Lean.Elab.Tactic.Omega

/-!
# Exact switch-only repair distance

For binary words of equal length and equal first bit, the number of changes
of their pointwise mismatch word is exactly the least number of switches in
the donor's actual word-rewriting relation. Each operation may choose its
pivot bit freely; no fixed schedule or whole-region tiling claim is made.
The mismatch count here has no extra boundary sentinel.
-/

@[expose] public section

namespace SuffixRepair

open Tiling

/-- Pointwise mismatch, ending when either input ends. -/
def mismatch : List Bool → List Bool → List Bool
  | a :: x, b :: y => (a != b) :: mismatch x y
  | _, _ => []

/-- Internal breakpoint debt using the donor's actual breakpoint definition. -/
def debt (x y : List Bool) : Nat := brk (mismatch x y)

/-- The contribution of the first internal boundary, if both tails exist. -/
def charge (a b : Bool) : List Bool → List Bool → Nat
  | c :: _, d :: _ => if (a != b) = (c != d) then 0 else 1
  | _, _ => 0

theorem charge_le_one (a b : Bool) (x y : List Bool) : charge a b x y ≤ 1 := by
  cases x <;> cases y <;> simp [charge] <;> split <;> omega

theorem debt_cons (a b : Bool) (x y : List Bool) :
    debt (a :: x) (b :: y) = charge a b x y + debt x y := by
  cases x <;> cases y <;> rfl

theorem mismatch_not_left (x y : List Bool) :
    mismatch (x.map not) y = (mismatch x y).map not := by
  induction x generalizing y with
  | nil => cases y <;> rfl
  | cons a x ih =>
    cases y with
    | nil => rfl
    | cons b y =>
      simp only [List.map_cons, mismatch, ih, List.cons.injEq, and_true]
      cases a <;> cases b <;> rfl

/-- Global complementation changes no internal mismatch boundary. -/
theorem debt_not_left (x y : List Bool) : debt (x.map not) y = debt x y := by
  unfold debt
  rw [mismatch_not_left]
  cases h : mismatch x y with
  | nil => rfl
  | cons a r => exact brk_map_not a r

theorem debt_self (x : List Bool) : debt x x = 0 := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    rw [debt_cons, ih]
    cases x <;> simp [charge]

theorem switch_length {b : Bool} {x z : List Bool} (h : Sw b x z) :
    x.length = z.length := by
  obtain ⟨pre, post, rfl, rfl⟩ := h
  simp

theorem switch_head {b : Bool} {x z : List Bool} (h : Sw b x z) :
    x.head? = z.head? := by
  obtain ⟨pre, post, rfl, rfl⟩ := h
  cases pre <;> rfl

/-- A switch can remove at most one internal breakpoint. In particular a
switch at the last letter, whose suffix is empty, cannot remove any debt. -/
theorem switch_debt_le {b : Bool} {x z y : List Bool} (h : Sw b x z)
    (hlen : x.length = y.length) : debt x y ≤ debt z y + 1 := by
  obtain ⟨pre, post, rfl, rfl⟩ := h
  induction pre generalizing y with
  | nil =>
    cases y with
    | nil => simp at hlen
    | cons c ys =>
      simp only [List.nil_append]
      rw [debt_cons, debt_cons, debt_not_left]
      have hc := charge_le_one b c post ys
      omega
  | cons a pre ih =>
    cases y with
    | nil => simp at hlen
    | cons c ys =>
      simp only [List.cons_append] at hlen ⊢
      rw [debt_cons, debt_cons]
      have ht : debt (pre ++ b :: post) ys ≤ debt (pre ++ b :: post.map not) ys + 1 :=
        ih (by simpa using hlen)
      have he : charge a c (pre ++ b :: post) ys =
          charge a c (pre ++ b :: post.map not) ys := by
        cases pre <;> cases ys <;> rfl
      omega

/-- A donor program consisting exclusively of switches. -/
def switchesOnly : List Op → Prop
  | [] => True
  | .sw _ :: ops => switchesOnly ops
  | _ => False

theorem switchesOnly_cons {o : Op} {ops : List Op}
    (h : switchesOnly (o :: ops)) : ∃ b, o = .sw b ∧ switchesOnly ops := by
  cases o <;> simp_all [switchesOnly]

theorem run_length {ops : List Op} {x y : List Bool} (hr : ORun ops x y)
    (hs : switchesOnly ops) : x.length = y.length := by
  induction hr with
  | nil => rfl
  | @cons o os x z y first rest ih =>
    obtain ⟨b, rfl, hso⟩ := switchesOnly_cons hs
    exact (switch_length first).trans (ih hso)

theorem run_head {ops : List Op} {x y : List Bool} (hr : ORun ops x y)
    (hs : switchesOnly ops) : x.head? = y.head? := by
  induction hr with
  | nil => rfl
  | @cons o os x z y first rest ih =>
    obtain ⟨b, rfl, hso⟩ := switchesOnly_cons hs
    exact (switch_head first).trans (ih hso)

/-- Prepending a fixed letter to both words preserves the same actual run. -/
theorem prepend_run (a : Bool) {ops : List Op} {x y : List Bool} (hr : ORun ops x y)
    (hs : switchesOnly ops) : ORun ops (a :: x) (a :: y) := by
  induction hr with
  | nil => exact .nil _
  | @cons o os x z y first rest ih =>
    obtain ⟨b, rfl, hso⟩ := switchesOnly_cons hs
    obtain ⟨pre, post, rfl, rfl⟩ := first
    exact .cons ⟨a :: pre, post, rfl, rfl⟩ (ih hso)

/-- Every switch-only donor run pays at least the initial internal debt. -/
theorem run_debt_le {ops : List Op} {x y : List Bool} (hr : ORun ops x y)
    (hs : switchesOnly ops) : debt x y ≤ ops.length := by
  induction hr with
  | nil => simp [debt_self]
  | @cons o os x z y first rest ih =>
    obtain ⟨b, rfl, hso⟩ := switchesOnly_cons hs
    have hlen := (switch_length first).trans (run_length rest hso)
    have h1 := switch_debt_le first hlen
    have h2 := ih hso
    simp only [List.length_cons]
    omega

/-- The lower bound is attained by a donor ORun. At each first unresolved
boundary, flip the suffix once and recurse on the remaining tail. -/
theorem exists_min_run (x y : List Bool) (hlen : x.length = y.length)
    (hhead : x.head? = y.head?) :
    ∃ ops : List Op, switchesOnly ops ∧ ORun ops x y ∧ ops.length = debt x y := by
  cases x with
  | nil =>
    cases y with
    | nil => exact ⟨[], trivial, .nil _, rfl⟩
    | cons _ _ => simp at hlen
  | cons a x =>
    cases y with
    | nil => simp at hlen
    | cons b y =>
      have hab : a = b := by simpa using hhead
      subst b
      have ht : x.length = y.length := by simpa using hlen
      cases x with
      | nil =>
        cases y with
        | nil => exact ⟨[], trivial, .nil _, rfl⟩
        | cons _ _ => simp at ht
      | cons c x =>
        cases y with
        | nil => simp at ht
        | cons d y =>
          by_cases hcd : c = d
          · subst d
            obtain ⟨ops, hs, hr, he⟩ := exists_min_run (c :: x) (c :: y) ht rfl
            refine ⟨ops, hs, prepend_run a hr hs, ?_⟩
            rw [he, debt_cons a a (c :: x) (c :: y)]
            simp [charge]
          · have hn : (!c) = d := by cases c <;> cases d <;> simp_all
            obtain ⟨ops, hs, hr, he⟩ := exists_min_run ((c :: x).map not) (d :: y)
              (by simpa using ht) (by simp [hn])
            refine ⟨.sw a :: ops, hs, .cons ⟨[], c :: x, rfl, rfl⟩ (prepend_run a hr hs), ?_⟩
            rw [List.length_cons, he, debt_not_left, debt_cons a a (c :: x) (d :: y)]
            simp [charge, hcd, Nat.add_comm]
termination_by x.length
decreasing_by
  all_goals simp_wf
  all_goals simp_all only [List.length_cons, List.length_map]
  all_goals omega

/-- Switch-only reachability has exactly these two elementary obstructions. -/
theorem reachable_iff (x y : List Bool) :
    (∃ ops, switchesOnly ops ∧ ORun ops x y) ↔
      x.length = y.length ∧ x.head? = y.head? := by
  constructor
  · rintro ⟨ops, hs, hr⟩
    exact ⟨run_length hr hs, run_head hr hs⟩
  · rintro ⟨hl, hh⟩
    obtain ⟨ops, hs, hr, _⟩ := exists_min_run x y hl hh
    exact ⟨ops, hs, hr⟩

/-- A concrete exact distance-three client of the actual donor relation. -/
theorem alternating_example :
    (∃ ops : List Op, switchesOnly ops ∧
      ORun ops [false, false, false, false] [false, true, false, true] ∧ ops.length = 3) ∧
    (∀ ops : List Op, switchesOnly ops →
      ORun ops [false, false, false, false] [false, true, false, true] → 3 ≤ ops.length) := by
  have h : debt [false, false, false, false] [false, true, false, true] = 3 := by decide
  constructor
  · obtain ⟨ops, hs, hr, he⟩ := exists_min_run [false, false, false, false]
      [false, true, false, true] rfl rfl
    exact ⟨ops, hs, hr, he.trans h⟩
  · intro ops hs hr
    exact h ▸ run_debt_le hr hs

/-- A fixed wrong pivot label can fail despite exact one-switch reachability. -/
theorem fixed_schedule_control :
    ORun [.sw false] [false, false] [false, true] ∧
      ¬ ORun [.sw true] [false, false] [false, true] := by
  constructor
  · exact .cons ⟨[], [false], rfl, rfl⟩ (.nil _)
  · intro hr
    cases hr with
    | cons first rest =>
      obtain ⟨pre, post, h, _⟩ := first
      have hm : true ∈ ([false, false] : List Bool) := by rw [h]; simp
      simp at hm

end SuffixRepair
