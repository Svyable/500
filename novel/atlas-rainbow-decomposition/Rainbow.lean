/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Std

/-! # Brualdi–Hollingsworth finite rainbow decomposition certificates

The generator is not trusted. Coverage and witness validity are distinct obligations.
This file proves the exact-cover branching bridge, every canonical six-vertex
factorization, and one ten-vertex control per two-seed shape. It does not prove
coverage of all ten-vertex inputs or the all-orders conjecture.

Replay with Lean 4.33.1: `lean -DwarningAsError=true -o Rainbow.olean Rainbow.lean`,
then `LEAN_PATH=. leanchecker -v Rainbow`.
-/

namespace Rainbow

abbrev Edge := Nat × Nat
abbrev Factor := List Edge

def edgeOf (a b : Nat) : Edge := (min a b, max a b)

def edges (n : Nat) : List Edge :=
  (List.range n).flatMap fun a =>
    ((List.range n).filter (a < ·)).map fun b => (a, b)

/-- At each step add an edge with exactly one previously unseen endpoint.
This is a constructive spanning-tree witness, not a cycle or edge-count heuristic. -/
inductive Grows : List Nat → List Edge → List Nat → Prop where
  | nil (seen) : Grows seen [] seen
  | left {a b seen es out} :
      a ∈ seen → b ∉ seen → Grows (b :: seen) es out →
      Grows seen ((a, b) :: es) out
  | right {a b seen es out} :
      b ∈ seen → a ∉ seen → Grows (a :: seen) es out →
      Grows seen ((a, b) :: es) out

def grow (seen : List Nat) : List Edge → Option (List Nat)
  | [] => some seen
  | (a, b) :: es =>
    if a ∈ seen then
      if b ∈ seen then none else grow (b :: seen) es
    else
      if b ∈ seen then grow (a :: seen) es else none

theorem grow_sound {seen : List Nat} {es : List Edge} {out : List Nat}
    (h : grow seen es = some out) : Grows seen es out := by
  induction es generalizing seen with
  | nil =>
    simp [grow] at h
    subst out
    exact .nil _
  | cons e es ih =>
    obtain ⟨a, b⟩ := e
    by_cases ha : a ∈ seen <;> by_cases hb : b ∈ seen
    · simp [grow, ha, hb] at h
    · exact .left ha hb (ih (by simpa [grow, ha, hb] using h))
    · exact .right hb ha (ih (by simpa [grow, ha, hb] using h))
    · simp [grow, ha, hb] at h

def spans (n : Nat) (t : List Edge) : Bool :=
  match grow [0] t with
  | none => false
  | some seen => (List.range n).all (fun v => seen.contains v)

theorem spans_sound {n : Nat} {t : List Edge} (h : spans n t = true) :
    ∃ seen, Grows [0] t seen ∧ ∀ v, v < n → v ∈ seen := by
  unfold spans at h
  split at h
  · simp at h
  · rename_i seen hg
    exact ⟨seen, grow_sound hg, fun v hv =>
      by simpa using (List.all_eq_true.mp h v (List.mem_range.mpr hv))⟩

def verify (n : Nat) (fs : List Factor) (ts : List (List Edge)) : Bool :=
  ts.length == n / 2 &&
  (edges n).all (fun e => ts.flatten.count e == 1) &&
  ts.flatten.all (fun e => (edges n).contains e) &&
  ts.all (fun t => spans n t &&
    fs.all (fun f => (t.filter (fun e => f.contains e)).length == 1))

def RainbowDecomposition (n : Nat) (fs : List Factor) (ts : List (List Edge)) : Prop :=
  ts.length = n / 2 ∧
  (∀ e ∈ edges n, ts.flatten.count e = 1) ∧
  (∀ e ∈ ts.flatten, e ∈ edges n) ∧
  (∀ t ∈ ts,
    (∃ seen, Grows [0] t seen ∧ ∀ v, v < n → v ∈ seen) ∧
    ∀ f ∈ fs, (t.filter (fun e => f.contains e)).length = 1)

theorem verify_sound {n : Nat} {fs : List Factor} {ts : List (List Edge)}
    (h : verify n fs ts = true) : RainbowDecomposition n fs ts := by
  simp only [verify, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.contains_iff_mem] at h
  obtain ⟨⟨⟨hn, hc⟩, hr⟩, ht⟩ := h
  exact ⟨hn, hc, hr, fun t hmem =>
    ⟨spans_sound (ht t hmem).1, (ht t hmem).2⟩⟩

/-- Generic backwards coverage: an exact match in each next-step slice certifies
the parent. A completion cannot silently disappear at a split. -/
def replay {α : Type} (next : List α → List α) (leaf : List α → Bool) :
    Nat → List α → Bool
  | 0, xs => leaf xs
  | d + 1, xs => (next xs).all fun x => replay next leaf d (x :: xs)

inductive Follows {α : Type} (next : List α → List α) :
    Nat → List α → List α → Prop where
  | stop (xs) : Follows next 0 xs xs
  | step {d xs x ys} :
      x ∈ next xs → Follows next d (x :: xs) ys → Follows next (d + 1) xs ys

theorem replay_sound {α : Type} {next : List α → List α} {leaf : List α → Bool}
    {d : Nat} {xs ys : List α} (h : replay next leaf d xs = true)
    (hy : Follows next d xs ys) : leaf ys = true := by
  induction hy with
  | stop => exact h
  | step hx _ ih => exact ih (List.all_eq_true.mp h _ hx)


/-- Next exact-cover move: use the first uncovered edge, branching only on
catalogue factors containing it and not reusing an already covered edge. -/
def exactNext (domain : List Edge) (catalogue : List Factor)
    (xs : List Factor) : List Factor :=
  match domain.find? (fun e => !(xs.flatten.contains e)) with
  | none => []
  | some e => catalogue.filter fun f =>
      f.contains e && f.all (fun a => !(xs.flatten.contains a))

structure ExactCover (domain : List Edge) (catalogue whole : List Factor) : Prop where
  nodup : whole.Nodup
  allowed : ∀ f ∈ whole, f ∈ catalogue ∧ f ≠ [] ∧ ∀ e ∈ f, e ∈ domain
  covers : ∀ e ∈ domain, e ∈ whole.flatten
  disjoint : ∀ f ∈ whole, ∀ g ∈ whole, f ≠ g → ∀ e ∈ f, e ∉ g

/-- The untrusted generator's branching order need not be cited: Lean proves
that every exact completion has a path in the executable reference tree. -/
theorem exactNext_complete {domain : List Edge} {catalogue whole : List Factor}
    (hc : ExactCover domain catalogue whole) (xs todo : List Factor)
    (hp : (xs ++ todo).Perm whole) :
    ∃ ys, Follows (exactNext domain catalogue) todo.length xs ys ∧ ys.Perm whole := by
  generalize hd : todo.length = d
  induction d generalizing xs todo with
  | zero =>
    have hnil := List.eq_nil_of_length_eq_zero hd
    subst todo
    exact ⟨xs, .stop xs, by simpa using hp⟩
  | succ d ih =>
    have hn := hp.nodup_iff.mpr hc.nodup
    have hxwhole {f : Factor} (hf : f ∈ xs) : f ∈ whole :=
      hp.mem_iff.mp (List.mem_append_left _ hf)
    have htwhole {f : Factor} (hf : f ∈ todo) : f ∈ whole :=
      hp.mem_iff.mp (List.mem_append_right _ hf)
    have noUsed {f : Factor} (hf : f ∈ todo) {e : Edge} (he : e ∈ f) :
        e ∉ xs.flatten := by
      intro h
      obtain ⟨g, hg, heg⟩ := List.mem_flatten.mp h
      exact hc.disjoint f (htwhole hf) g (hxwhole hg)
        (Ne.symm ((List.nodup_append.mp hn).2.2 g hg f hf)) e he heg
    obtain ⟨first, hfirst⟩ : ∃ f, f ∈ todo := by
      cases todo with
      | nil => simp at hd
      | cons f fs => exact ⟨f, by simp⟩
    have hmiss : ∃ e ∈ domain, e ∉ xs.flatten := by
      have h := (hc.allowed first (htwhole hfirst)).2
      cases heq : first with
      | nil => exact (h.1 heq).elim
      | cons a as =>
        have ham : a ∈ first := by simp [heq]
        exact ⟨a, h.2 a ham, noUsed hfirst ham⟩
    cases hfind : domain.find? (fun e => !(xs.flatten.contains e)) with
    | none =>
      obtain ⟨e, he, hnot⟩ := hmiss
      exact (List.find?_eq_none.mp hfind e he (by simpa using hnot)).elim
    | some e =>
      obtain ⟨hfresh, as, bs, hs, _⟩ := List.find?_eq_some_iff_append.mp hfind
      have heu : e ∈ domain := by simp [hs]
      obtain ⟨f, hf, hef⟩ := List.mem_flatten.mp (hc.covers e heu)
      have hft : f ∈ todo := by
        rcases List.mem_append.mp (hp.mem_iff.mpr hf) with hfx | hft
        · have hu : xs.flatten.contains e = true :=
            List.contains_iff_mem.mpr (List.mem_flatten.mpr ⟨f, hfx, hef⟩)
          rw [hu] at hfresh
          contradiction
        · exact hft
      have hnext : f ∈ exactNext domain catalogue xs := by
        rw [exactNext, hfind]
        apply List.mem_filter.mpr
        refine ⟨(hc.allowed f hf).1, ?_⟩
        simp only [Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true]
        exact ⟨hef, fun a ha => by simpa using noUsed hft ha⟩
      have hlen : (todo.erase f).length = d := by
        simp [List.length_erase_of_mem hft, hd]
      have hperm : ((f :: xs) ++ todo.erase f).Perm whole :=
        List.perm_middle.symm.trans
          (((List.perm_cons_erase hft).append_left xs).symm.trans hp)
      obtain ⟨ys, hpath, hy⟩ := ih (f :: xs) (todo.erase f) hperm hlen
      exact ⟨ys, .step hnext hpath, hy⟩

theorem verify_perm_factors {n : Nat} {fs gs : List Factor} {ts : List (List Edge)}
    (hp : fs.Perm gs) (h : RainbowDecomposition n fs ts) :
    RainbowDecomposition n gs ts := by
  exact ⟨h.1, h.2.1, h.2.2.1, fun t ht =>
    ⟨(h.2.2.2 t ht).1, fun g hg => (h.2.2.2 t ht).2 g (hp.mem_iff.mpr hg)⟩⟩

/-- A checked branch tree proves the original (order-independent) exact-cover
instance. The caller must still establish that the catalogue contains its factors. -/
theorem cover_of_replay {n d : Nat} {catalogue whole xs todo : List Factor}
    (hc : ExactCover (edges n) catalogue whole)
    (hp : (xs ++ todo).Perm whole) (hd : todo.length = d)
    (witness : List Factor → List (List Edge))
    (h : replay (exactNext (edges n) catalogue) (fun ys => verify n ys (witness ys))
      d xs = true) :
    ∃ ts, RainbowDecomposition n whole ts := by
  obtain ⟨ys, hy, hyperm⟩ := exactNext_complete hc xs todo hp
  rw [hd] at hy
  have hv : verify n ys (witness ys) = true :=
    replay_sound (leaf := fun zs => verify n zs (witness zs)) h hy
  exact ⟨witness ys, verify_perm_factors hyperm (verify_sound hv)⟩

def k6Catalogue : List Factor := 
  [[(0, 1), (2, 3), (4, 5)],
   [(0, 1), (2, 4), (3, 5)],
   [(0, 1), (2, 5), (3, 4)],
   [(0, 2), (1, 3), (4, 5)],
   [(0, 2), (1, 4), (3, 5)],
   [(0, 2), (1, 5), (3, 4)],
   [(0, 3), (1, 2), (4, 5)],
   [(0, 3), (1, 4), (2, 5)],
   [(0, 3), (1, 5), (2, 4)],
   [(0, 4), (1, 2), (3, 5)],
   [(0, 4), (1, 3), (2, 5)],
   [(0, 4), (1, 5), (2, 3)],
   [(0, 5), (1, 2), (3, 4)],
   [(0, 5), (1, 3), (2, 4)],
   [(0, 5), (1, 4), (2, 3)]]

def control0Factors : List Factor := 
  [[(0, 5), (1, 2), (3, 4)],
   [(0, 4), (1, 3), (2, 5)],
   [(0, 3), (1, 5), (2, 4)],
   [(0, 2), (1, 4), (3, 5)],
   [(0, 1), (2, 3), (4, 5)]]
def control0Trees : List (List Edge) := 
  [[(0, 1), (0, 2), (0, 3), (2, 5), (3, 4)],
   [(0, 4), (1, 4), (1, 5), (1, 2), (2, 3)],
   [(0, 5), (4, 5), (3, 5), (2, 4), (1, 3)]]

def control1Factors : List Factor := 
  [[(0, 5), (1, 3), (2, 4)],
   [(0, 4), (1, 2), (3, 5)],
   [(0, 3), (1, 4), (2, 5)],
   [(0, 2), (1, 5), (3, 4)],
   [(0, 1), (2, 3), (4, 5)]]
def control1Trees : List (List Edge) := 
  [[(0, 1), (0, 2), (0, 3), (3, 5), (2, 4)],
   [(0, 4), (1, 4), (1, 5), (1, 3), (2, 3)],
   [(0, 5), (4, 5), (3, 4), (2, 5), (1, 2)]]

def control2Factors : List Factor := 
  [[(0, 5), (1, 2), (3, 4)],
   [(0, 4), (1, 5), (2, 3)],
   [(0, 3), (1, 4), (2, 5)],
   [(0, 2), (1, 3), (4, 5)],
   [(0, 1), (2, 4), (3, 5)]]
def control2Trees : List (List Edge) := 
  [[(0, 1), (0, 2), (0, 3), (1, 5), (3, 4)],
   [(0, 4), (2, 4), (2, 5), (1, 2), (1, 3)],
   [(0, 5), (3, 5), (4, 5), (1, 4), (2, 3)]]

def control3Factors : List Factor := 
  [[(0, 5), (1, 4), (2, 3)],
   [(0, 4), (1, 3), (2, 5)],
   [(0, 3), (1, 2), (4, 5)],
   [(0, 2), (1, 5), (3, 4)],
   [(0, 1), (2, 4), (3, 5)]]
def control3Trees : List (List Edge) := 
  [[(0, 1), (0, 2), (0, 3), (2, 5), (1, 4)],
   [(0, 4), (2, 4), (4, 5), (1, 5), (2, 3)],
   [(0, 5), (3, 5), (3, 4), (1, 3), (1, 2)]]

def control4Factors : List Factor := 
  [[(0, 5), (1, 4), (2, 3)],
   [(0, 4), (1, 2), (3, 5)],
   [(0, 3), (1, 5), (2, 4)],
   [(0, 2), (1, 3), (4, 5)],
   [(0, 1), (2, 5), (3, 4)]]
def control4Trees : List (List Edge) := 
  [[(0, 1), (0, 2), (0, 3), (3, 5), (1, 4)],
   [(0, 4), (2, 4), (2, 5), (2, 3), (1, 3)],
   [(0, 5), (4, 5), (3, 4), (1, 5), (1, 2)]]

def control5Factors : List Factor := 
  [[(0, 5), (1, 3), (2, 4)],
   [(0, 4), (1, 5), (2, 3)],
   [(0, 3), (1, 2), (4, 5)],
   [(0, 2), (1, 4), (3, 5)],
   [(0, 1), (2, 5), (3, 4)]]
def control5Trees : List (List Edge) := 
  [[(0, 1), (0, 2), (0, 3), (1, 5), (2, 4)],
   [(0, 4), (1, 4), (4, 5), (2, 5), (1, 3)],
   [(0, 5), (3, 5), (3, 4), (2, 3), (1, 2)]]

def control6Factors : List Factor := 
  [[(0, 8), (1, 9), (2, 4), (3, 6), (5, 7)],
   [(0, 7), (1, 8), (2, 6), (3, 5), (4, 9)],
   [(0, 6), (1, 7), (2, 5), (3, 9), (4, 8)],
   [(0, 5), (1, 6), (2, 9), (3, 8), (4, 7)],
   [(0, 4), (1, 5), (2, 8), (3, 7), (6, 9)],
   [(0, 3), (1, 4), (2, 7), (5, 9), (6, 8)],
   [(0, 2), (1, 3), (4, 6), (5, 8), (7, 9)],
   [(0, 9), (1, 2), (3, 4), (5, 6), (7, 8)],
   [(0, 1), (2, 3), (4, 5), (6, 7), (8, 9)]]
def control6Trees : List (List Edge) := 
  [[(0, 1), (0, 9), (0, 2), (0, 3), (0, 4), (3, 8), (1, 7), (3, 5), (3, 6)],
   [(0, 6), (4, 6), (1, 4), (1, 2), (2, 3), (1, 5), (2, 9), (1, 8), (5, 7)],
   [(0, 8), (4, 8), (4, 5), (3, 4), (1, 3), (5, 9), (6, 9), (4, 7), (2, 6)],
   [(0, 5), (5, 6), (6, 7), (7, 9), (2, 7), (2, 8), (3, 9), (4, 9), (1, 9)],
   [(0, 7), (7, 8), (8, 9), (5, 8), (6, 8), (3, 7), (1, 6), (2, 5), (2, 4)]]

def control7Factors : List Factor := 
  [[(0, 9), (1, 8), (2, 6), (3, 5), (4, 7)],
   [(0, 8), (1, 9), (2, 4), (3, 6), (5, 7)],
   [(0, 7), (1, 6), (2, 8), (3, 4), (5, 9)],
   [(0, 6), (1, 7), (2, 5), (3, 9), (4, 8)],
   [(0, 5), (1, 4), (2, 9), (3, 7), (6, 8)],
   [(0, 4), (1, 5), (2, 7), (3, 8), (6, 9)],
   [(0, 2), (1, 3), (4, 6), (5, 8), (7, 9)],
   [(0, 3), (1, 2), (4, 9), (5, 6), (7, 8)],
   [(0, 1), (2, 3), (4, 5), (6, 7), (8, 9)]]
def control7Trees : List (List Edge) := 
  [[(0, 1), (0, 3), (0, 2), (0, 4), (0, 5), (3, 9), (2, 8), (3, 6), (4, 7)],
   [(0, 6), (4, 6), (1, 4), (1, 2), (2, 3), (1, 5), (5, 9), (5, 7), (1, 8)],
   [(0, 8), (4, 8), (4, 5), (4, 9), (2, 9), (2, 7), (3, 5), (1, 3), (1, 6)],
   [(0, 7), (6, 7), (5, 6), (7, 9), (6, 8), (3, 8), (1, 7), (2, 6), (2, 4)],
   [(0, 9), (8, 9), (7, 8), (5, 8), (6, 9), (3, 7), (2, 5), (3, 4), (1, 9)]]

def k6Witness (fs : List Factor) : List (List Edge) :=
  if fs == control0Factors then control0Trees else
  if fs == control1Factors then control1Trees else
  if fs == control2Factors then control2Trees else
  if fs == control3Factors then control3Trees else
  if fs == control4Factors then control4Trees else
  if fs == control5Factors then control5Trees else []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem k6_missing_leaf_rejected :
    replay (exactNext (edges 6) k6Catalogue)
      (fun fs => verify 6 fs (if fs == control0Factors then [] else k6Witness fs))
      5 [] = false := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem k6_replay :
    replay (exactNext (edges 6) k6Catalogue)
      (fun fs => verify 6 fs (k6Witness fs)) 5 [] = true := by decide

theorem k6_catalogue_closed {fs : List Factor}
    (h : ExactCover (edges 6) k6Catalogue fs) (hlen : fs.length = 5) :
    ∃ ts, RainbowDecomposition 6 fs ts :=
  cover_of_replay h (xs := []) (by simp) hlen k6Witness k6_replay

/-- Enumerate exactly the size-k slices, preserving canonical edge order. -/
def slices {α : Type} : List α → Nat → List (List α)
  | _, 0 => [[]]
  | [], _ + 1 => []
  | a :: as, k + 1 => slices as (k+1) ++ (slices as k).map (a :: ·)

theorem mem_slices_of_sublist {α : Type} {xs ys : List α} (h : xs.Sublist ys) :
    xs ∈ slices ys xs.length := by
  induction h with
  | slnil => simp [slices]
  | @cons xs ys a h ih =>
    cases xs with
    | nil => simp [slices]
    | cons x xs => exact List.mem_append_left _ ih
  | @cons_cons xs ys a h ih =>
    exact List.mem_append_right _
      (List.mem_map.mpr ⟨xs, ih, rfl⟩)

def perfectSix (f : Factor) : Bool :=
  (List.range 6).all fun v =>
    (f.filter (fun (a,b) => a == v || b == v)).length == 1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem k6_catalogue_check :
    ((slices (edges 6) 3).filter perfectSix).all k6Catalogue.contains = true := by
  decide

/-- Canonical edge-list formulation: sort each matching by the edge order in
`edges 6`. Every matching has three edges and uses each vertex once. -/
structure SixFactorization (fs : List Factor) : Prop where
  length : fs.length = 5
  distinct : fs.Nodup
  factor : ∀ f ∈ fs, f.Sublist (edges 6) ∧ f.length = 3 ∧ perfectSix f = true
  covers : ∀ e ∈ edges 6, e ∈ fs.flatten
  disjoint : ∀ f ∈ fs, ∀ g ∈ fs, f ≠ g → ∀ e ∈ f, e ∉ g

theorem k6 {fs : List Factor} (h : SixFactorization fs) :
    ∃ ts, RainbowDecomposition 6 fs ts := by
  apply k6_catalogue_closed _ h.length
  refine ⟨h.distinct, ?_, h.covers, h.disjoint⟩
  intro f hf
  obtain ⟨hsub, hlen, hperf⟩ := h.factor f hf
  have hs := mem_slices_of_sublist hsub
  rw [hlen] at hs
  have hm := List.all_eq_true.mp k6_catalogue_check f (List.mem_filter.mpr ⟨hs, hperf⟩)
  exact ⟨List.contains_iff_mem.mp hm, by intro he; simp [he] at hlen, hsub.subset⟩

set_option maxRecDepth 8192 in
theorem k10_cycle_control : RainbowDecomposition 10 control6Factors control6Trees :=
  verify_sound (by decide)

set_option maxRecDepth 8192 in
theorem k10_two_cycles_control : RainbowDecomposition 10 control7Factors control7Trees :=
  verify_sound (by decide)

set_option maxRecDepth 8192 in
theorem deleted_edge_rejected :
    verify 10 control6Factors (control6Trees.head!.tail :: control6Trees.tail) = false := by
  decide

/-- Witnesses for the 13 representatives found with one matching fixed.
This checks the supplied decompositions; coverage under relabeling is separate. -/
def k8Packets : List (List Factor × List (List Edge)) :=
  [([[(0, 1), (2, 3), (4, 5), (6, 7)],
    [(0, 2), (1, 3), (4, 6), (5, 7)],
    [(0, 3), (1, 2), (4, 7), (5, 6)],
    [(0, 4), (1, 5), (2, 6), (3, 7)],
    [(0, 5), (1, 4), (2, 7), (3, 6)],
    [(0, 6), (1, 7), (2, 4), (3, 5)],
    [(0, 7), (1, 6), (2, 5), (3, 4)]],
    [[(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (2, 7), (3, 5)],
    [(0, 7), (1, 7), (1, 3), (1, 5), (2, 3), (3, 6), (4, 7)],
    [(0, 6), (2, 6), (5, 6), (4, 5), (1, 4), (3, 4), (5, 7)],
    [(0, 5), (2, 5), (1, 2), (2, 4), (4, 6), (6, 7), (3, 7)]]),
   ([[(0, 1), (2, 3), (4, 5), (6, 7)],
    [(0, 2), (1, 3), (4, 6), (5, 7)],
    [(0, 3), (1, 2), (4, 7), (5, 6)],
    [(0, 4), (1, 5), (2, 6), (3, 7)],
    [(0, 5), (1, 4), (2, 7), (3, 6)],
    [(0, 6), (1, 7), (2, 5), (3, 4)],
    [(0, 7), (1, 6), (2, 4), (3, 5)]],
    [[(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (2, 5), (2, 7)],
    [(0, 7), (4, 7), (3, 4), (1, 3), (1, 5), (2, 3), (3, 6)],
    [(0, 6), (2, 6), (1, 2), (1, 4), (4, 5), (3, 5), (5, 7)],
    [(0, 5), (5, 6), (4, 6), (2, 4), (6, 7), (1, 7), (3, 7)]]),
   ([[(0, 1), (2, 3), (4, 5), (6, 7)],
    [(0, 2), (1, 3), (4, 6), (5, 7)],
    [(0, 3), (1, 2), (4, 7), (5, 6)],
    [(0, 4), (1, 5), (2, 6), (3, 7)],
    [(0, 5), (1, 6), (2, 7), (3, 4)],
    [(0, 6), (1, 7), (2, 4), (3, 5)],
    [(0, 7), (1, 4), (2, 5), (3, 6)]],
    [[(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (1, 7), (2, 5)],
    [(0, 6), (3, 6), (1, 3), (1, 5), (2, 3), (3, 4), (4, 7)],
    [(0, 5), (5, 6), (4, 6), (1, 4), (2, 4), (6, 7), (3, 7)],
    [(0, 7), (2, 7), (1, 2), (2, 6), (5, 7), (3, 5), (4, 5)]]),
   ([[(0, 1), (2, 3), (4, 5), (6, 7)],
    [(0, 2), (1, 3), (4, 6), (5, 7)],
    [(0, 3), (1, 2), (4, 7), (5, 6)],
    [(0, 4), (1, 5), (2, 7), (3, 6)],
    [(0, 5), (1, 6), (2, 4), (3, 7)],
    [(0, 6), (1, 7), (2, 5), (3, 4)],
    [(0, 7), (1, 4), (2, 6), (3, 5)]],
    [[(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (1, 7), (3, 5)],
    [(0, 6), (2, 6), (2, 3), (1, 3), (1, 5), (2, 4), (4, 7)],
    [(0, 5), (5, 6), (4, 6), (1, 4), (3, 4), (6, 7), (2, 7)],
    [(0, 7), (3, 7), (3, 6), (5, 7), (2, 5), (1, 2), (4, 5)]]),
   ([[(0, 1), (2, 3), (4, 5), (6, 7)],
    [(0, 2), (1, 3), (4, 6), (5, 7)],
    [(0, 3), (1, 2), (4, 7), (5, 6)],
    [(0, 4), (1, 6), (2, 5), (3, 7)],
    [(0, 5), (1, 7), (2, 4), (3, 6)],
    [(0, 6), (1, 4), (2, 7), (3, 5)],
    [(0, 7), (1, 5), (2, 6), (3, 4)]],
    [[(0, 1), (0, 2), (0, 3), (0, 4), (1, 7), (2, 6), (3, 5)],
    [(0, 5), (1, 5), (1, 3), (1, 6), (2, 3), (2, 7), (4, 7)],
    [(0, 7), (3, 7), (6, 7), (4, 6), (1, 4), (2, 4), (5, 6)],
    [(0, 6), (3, 6), (3, 4), (4, 5), (2, 5), (1, 2), (5, 7)]]),
   ([[(0, 1), (2, 3), (4, 5), (6, 7)],
    [(0, 2), (1, 3), (4, 6), (5, 7)],
    [(0, 3), (1, 2), (4, 7), (5, 6)],
    [(0, 4), (1, 6), (2, 5), (3, 7)],
    [(0, 5), (1, 7), (2, 4), (3, 6)],
    [(0, 6), (1, 5), (2, 7), (3, 4)],
    [(0, 7), (1, 4), (2, 6), (3, 5)]],
    [[(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 7), (2, 6)],
    [(0, 5), (3, 5), (1, 3), (1, 6), (2, 3), (3, 4), (4, 7)],
    [(0, 6), (5, 6), (4, 5), (1, 4), (2, 4), (5, 7), (3, 7)],
    [(0, 7), (2, 7), (1, 2), (2, 5), (6, 7), (3, 6), (4, 6)]]),
   ([[(0, 1), (2, 3), (4, 5), (6, 7)],
    [(0, 2), (1, 3), (4, 6), (5, 7)],
    [(0, 3), (1, 2), (4, 7), (5, 6)],
    [(0, 4), (1, 6), (2, 7), (3, 5)],
    [(0, 5), (1, 7), (2, 6), (3, 4)],
    [(0, 6), (1, 4), (2, 5), (3, 7)],
    [(0, 7), (1, 5), (2, 4), (3, 6)]],
    [[(0, 1), (0, 2), (0, 3), (0, 4), (1, 7), (2, 5), (3, 6)],
    [(0, 5), (1, 5), (1, 3), (1, 6), (2, 3), (3, 7), (4, 7)],
    [(0, 7), (2, 7), (6, 7), (4, 6), (1, 4), (3, 4), (5, 6)],
    [(0, 6), (2, 6), (1, 2), (2, 4), (4, 5), (3, 5), (5, 7)]]),
   ([[(0, 1), (2, 3), (4, 5), (6, 7)],
    [(0, 2), (1, 3), (4, 6), (5, 7)],
    [(0, 3), (1, 4), (2, 7), (5, 6)],
    [(0, 4), (1, 5), (2, 6), (3, 7)],
    [(0, 5), (1, 7), (2, 4), (3, 6)],
    [(0, 6), (1, 2), (3, 5), (4, 7)],
    [(0, 7), (1, 6), (2, 5), (3, 4)]],
    [[(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (1, 7), (3, 5)],
    [(0, 7), (4, 7), (2, 4), (2, 3), (1, 3), (1, 5), (5, 6)],
    [(0, 5), (2, 5), (1, 2), (2, 7), (3, 7), (4, 5), (4, 6)],
    [(0, 6), (2, 6), (3, 6), (3, 4), (1, 4), (6, 7), (5, 7)]]),
   ([[(0, 1), (2, 3), (4, 5), (6, 7)],
    [(0, 2), (1, 3), (4, 6), (5, 7)],
    [(0, 3), (1, 4), (2, 7), (5, 6)],
    [(0, 4), (1, 6), (2, 5), (3, 7)],
    [(0, 5), (1, 2), (3, 6), (4, 7)],
    [(0, 6), (1, 7), (2, 4), (3, 5)],
    [(0, 7), (1, 5), (2, 6), (3, 4)]],
    [[(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 7), (3, 6)],
    [(0, 7), (4, 7), (2, 4), (2, 3), (1, 3), (1, 6), (5, 6)],
    [(0, 6), (2, 6), (1, 2), (2, 7), (3, 7), (4, 6), (4, 5)],
    [(0, 5), (2, 5), (3, 5), (3, 4), (1, 4), (5, 7), (6, 7)]]),
   ([[(0, 1), (2, 3), (4, 5), (6, 7)],
    [(0, 2), (1, 3), (4, 6), (5, 7)],
    [(0, 3), (1, 4), (2, 7), (5, 6)],
    [(0, 4), (1, 6), (2, 5), (3, 7)],
    [(0, 5), (1, 7), (2, 4), (3, 6)],
    [(0, 6), (1, 2), (3, 5), (4, 7)],
    [(0, 7), (1, 5), (2, 6), (3, 4)]],
    [[(0, 1), (0, 2), (0, 3), (0, 4), (1, 7), (2, 6), (3, 5)],
    [(0, 7), (4, 7), (1, 4), (1, 3), (2, 3), (2, 5), (3, 6)],
    [(0, 6), (1, 6), (5, 6), (4, 5), (2, 4), (3, 4), (5, 7)],
    [(0, 5), (1, 5), (1, 2), (2, 7), (3, 7), (6, 7), (4, 6)]]),
   ([[(0, 1), (2, 3), (4, 5), (6, 7)],
    [(0, 2), (1, 3), (4, 6), (5, 7)],
    [(0, 3), (1, 4), (2, 7), (5, 6)],
    [(0, 4), (1, 6), (2, 5), (3, 7)],
    [(0, 5), (1, 7), (2, 6), (3, 4)],
    [(0, 6), (1, 2), (3, 5), (4, 7)],
    [(0, 7), (1, 5), (2, 4), (3, 6)]],
    [[(0, 1), (0, 2), (0, 3), (0, 4), (1, 7), (3, 5), (3, 6)],
    [(0, 5), (5, 6), (1, 6), (1, 3), (2, 3), (2, 4), (4, 7)],
    [(0, 6), (4, 6), (3, 4), (4, 5), (1, 5), (2, 5), (2, 7)],
    [(0, 7), (3, 7), (5, 7), (6, 7), (2, 6), (1, 2), (1, 4)]]),
   ([[(0, 1), (2, 3), (4, 5), (6, 7)],
    [(0, 2), (1, 4), (3, 6), (5, 7)],
    [(0, 3), (1, 5), (2, 7), (4, 6)],
    [(0, 4), (1, 6), (2, 5), (3, 7)],
    [(0, 5), (1, 7), (2, 6), (3, 4)],
    [(0, 6), (1, 2), (3, 5), (4, 7)],
    [(0, 7), (1, 3), (2, 4), (5, 6)]],
    [[(0, 1), (0, 2), (0, 3), (0, 4), (1, 7), (3, 5), (5, 6)],
    [(0, 5), (1, 5), (1, 4), (1, 6), (2, 4), (2, 3), (4, 7)],
    [(0, 6), (3, 6), (1, 3), (3, 4), (6, 7), (2, 7), (2, 5)],
    [(0, 7), (3, 7), (5, 7), (4, 5), (4, 6), (2, 6), (1, 2)]]),
   ([[(0, 1), (2, 3), (4, 5), (6, 7)],
    [(0, 2), (1, 4), (3, 6), (5, 7)],
    [(0, 3), (1, 6), (2, 5), (4, 7)],
    [(0, 4), (1, 7), (2, 6), (3, 5)],
    [(0, 5), (1, 3), (2, 7), (4, 6)],
    [(0, 6), (1, 5), (2, 4), (3, 7)],
    [(0, 7), (1, 2), (3, 4), (5, 6)]],
    [[(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (2, 7), (5, 6)],
    [(0, 5), (3, 5), (2, 3), (3, 4), (1, 4), (1, 6), (3, 7)],
    [(0, 7), (1, 7), (1, 3), (5, 7), (2, 5), (2, 4), (6, 7)],
    [(0, 6), (2, 6), (1, 2), (3, 6), (4, 6), (4, 5), (4, 7)]])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem k8_packets_check : k8Packets.all (fun p => verify 8 p.1 p.2) = true := by
  decide

theorem k8_packet_sound {p : List Factor × List (List Edge)} (h : p ∈ k8Packets) :
    RainbowDecomposition 8 p.1 p.2 :=
  verify_sound (List.all_eq_true.mp k8_packets_check p h)

set_option maxRecDepth 8192 in
theorem k8_packet_deleted_edge_rejected :
    verify 8 k8Packets.head!.1
      (k8Packets.head!.2.head!.tail :: k8Packets.head!.2.tail) = false := by
  decide

end Rainbow

#print axioms Rainbow.exactNext_complete
#print axioms Rainbow.cover_of_replay
#print axioms Rainbow.k6_catalogue_closed
#print axioms Rainbow.k6_missing_leaf_rejected
#print axioms Rainbow.k10_cycle_control
#print axioms Rainbow.k10_two_cycles_control
#print axioms Rainbow.deleted_edge_rejected

#print axioms Rainbow.k6
