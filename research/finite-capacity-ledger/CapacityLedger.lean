import Mathlib.Data.List.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic

/-! # Exact finite capacity ledgers

A scalar physical-capacity abstraction inspired by the inventory hold/expiry
contract of Svyable/space-economy. Accepted events are already authorized
and lifecycle-valid externally. This file does not implement a market,
authentication, funding, expiry clocks, settlement, or a transaction store.

Two independent prefix ledgers are necessary: available capacity is charged
by reserve minus release, whereas held capacity is charged by release plus
fulfill minus reserve. Fulfillment is consumption, not a refund.
The maximum of each signed prefix ledger is attainable and compositional.
-/

namespace FiniteCapacityLedger

/-- Physical capacity moves. An internally reassigned hold does not move
physical inventory and can be omitted from this stream. -/
inductive Move
  | reserve (quantity : ℕ)
  | release (quantity : ℕ)
  | fulfill (quantity : ℕ)
  deriving DecidableEq, Repr

/-- Natural-number balances prevent negative physical inventory. -/
structure Balances where
  available : ℕ
  held : ℕ
  used : ℕ
  deriving DecidableEq, Repr

/-- Conservation includes spent physical capacity. -/
def Balances.total (s : Balances) : ℕ := s.available + s.held + s.used

/-- The physical transition checks the balance that is debited. -/
def step (s : Balances) : Move → Option Balances
  | .reserve q =>
    if q≤s.available then some ⟨s.available-q,s.held+q,s.used⟩ else none
  | .release q =>
    if q≤s.held then some ⟨s.available+q,s.held-q,s.used⟩ else none
  | .fulfill q =>
    if q≤s.held then some ⟨s.available,s.held-q,s.used+q⟩ else none

/-- Sequential feasibility, with no optimistic truncation of a failed step. -/
def run (s : Balances) : List Move → Option Balances
  | [] => some s
  | e::es => (step s e).bind (fun u => run u es)

/-- The signed amount debited against public availability. -/
def load : Move → ℤ
  | .reserve q => q
  | .release q => -(q:ℤ)
  | .fulfill _ => 0

/-- The signed amount debited against held capacity. -/
def debt : Move → ℤ
  | .reserve q => -(q:ℤ)
  | .release q => q
  | .fulfill q => q

/-- Signed total for a finite trace. -/
def total {α : Type*} (f : α→ℤ) : List α→ℤ
  | [] => 0
  | a::as => f a + total f as

/-- Maximum signed prefix sum, including the empty prefix. -/
def peak {α : Type*} (f : α→ℤ) : List α→ℤ
  | [] => 0
  | a::as => max 0 (f a + peak f as)

theorem peak_nonneg {α : Type*} (f : α→ℤ) (xs : List α) : 0≤peak f xs := by
  cases xs with
  | nil => exact le_rfl
  | cons a xs => exact le_max_left _ _

theorem total_append {α : Type*} (f : α→ℤ) (xs ys : List α) :
    total f (xs++ys)=total f xs + total f ys := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih => simp [total,ih,add_assoc]

/-- The recursively computed peak is exactly the bound on every prefix. -/
theorem peak_le_iff {α : Type*} (f : α→ℤ) (xs : List α) (b : ℤ) :
    peak f xs≤b ↔ ∀ p s : List α, p++s=xs → total f p≤b := by
  induction xs generalizing b with
  | nil =>
    constructor
    · intro h p s hp
      have hp' : p=[] := by
        cases p <;> simp_all
      subst p
      simpa [peak,total] using h
    · intro h
      simpa [peak,total] using h [] [] rfl
  | cons a xs ih =>
    rw [peak,max_le_iff]
    constructor
    · rintro ⟨h0,ht⟩ p s hp
      cases p with
      | nil => simpa [total] using h0
      | cons c p =>
        simp only [List.cons_append,List.cons.injEq] at hp
        obtain ⟨hc,hp⟩ := hp
        subst c
        have h := (ih (b-f a)).mp (by omega) p s hp
        simp only [total]
        omega
    · intro h
      refine ⟨by simpa [total] using h [] (a::xs) rfl,?_⟩
      have htail : peak f xs≤b-f a := (ih _).mpr (by
        intro p s hp
        have hp' : (a::p)++s=a::xs := by simp [hp]
        have ht := h (a::p) s hp'
        simp only [total] at ht
        omega)
      omega

/-- Some actual prefix attains the peak. -/
theorem peak_attained {α : Type*} (f : α→ℤ) (xs : List α) :
    ∃ p s, p++s=xs ∧ total f p=peak f xs := by
  induction xs with
  | nil => exact ⟨[],[],rfl,rfl⟩
  | cons a xs ih =>
    obtain ⟨p,s,hp,he⟩ := ih
    by_cases h : f a + peak f xs≤0
    · exact ⟨[],a::xs,rfl,by simp [total,peak,max_eq_left h]⟩
    · refine ⟨a::p,s,by simp [hp],?_⟩
      simp [total,peak,he,max_eq_right (le_of_not_ge h)]

/-- Exact compositional summary: prefixes stop on the left or enter the right. -/
theorem peak_append {α : Type*} (f : α→ℤ) (xs ys : List α) :
    peak f (xs++ys)=max (peak f xs) (total f xs+peak f ys) := by
  induction xs with
  | nil => simp [peak,total,max_eq_right (peak_nonneg f ys)]
  | cons a xs ih =>
    simp only [List.cons_append,peak,total,ih]
    simp only [max_def]
    split_ifs <;> omega

/-- Every accepted physical event conserves inventory. -/
theorem step_conserves {s u : Balances} {e : Move} (h : step s e=some u) :
    u.total=s.total := by
  cases e with
  | reserve q =>
    by_cases hq : q≤s.available
    · simp [step,hq] at h
      subst u
      simp only [Balances.total]
      omega
    · simp [step,hq] at h
  | release q =>
    by_cases hq : q≤s.held
    · simp [step,hq] at h
      subst u
      simp only [Balances.total]
      omega
    · simp [step,hq] at h
  | fulfill q =>
    by_cases hq : q≤s.held
    · simp [step,hq] at h
      subst u
      simp only [Balances.total]
      omega
    · simp [step,hq] at h

/-- The exact signed changes of the two guarded balances. -/
theorem step_effect {s u : Balances} {e : Move} (h : step s e=some u) :
    (u.available:ℤ)+load e=s.available ∧
      (u.held:ℤ)+debt e=s.held := by
  cases e with
  | reserve q =>
    by_cases hq : q≤s.available
    · simp [step,hq] at h
      subst u
      simp only [load,debt]
      constructor <;> omega
    · simp [step,hq] at h
  | release q =>
    by_cases hq : q≤s.held
    · simp [step,hq] at h
      subst u
      simp only [load,debt]
      constructor <;> omega
    · simp [step,hq] at h
  | fulfill q =>
    by_cases hq : q≤s.held
    · simp [step,hq] at h
      subst u
      simp only [load,debt]
      constructor <;> omega
    · simp [step,hq] at h

theorem run_conserves {s u : Balances} {xs : List Move}
    (h : run s xs=some u) : u.total=s.total := by
  induction xs generalizing s with
  | nil =>
    simp [run] at h
    subst u
    rfl
  | cons e xs ih =>
    cases hstep : step s e with
    | none => simp [run,hstep] at h
    | some v =>
      have hr : run v xs=some u := by simpa [run,hstep] using h
      exact (ih hr).trans (step_conserves hstep)

/-- Actual terminal balances equal the initial balances minus signed totals. -/
theorem run_effect {s u : Balances} {xs : List Move}
    (h : run s xs=some u) :
    (u.available:ℤ)+total load xs=s.available ∧
      (u.held:ℤ)+total debt xs=s.held := by
  induction xs generalizing s with
  | nil =>
    simp [run] at h
    subst u
    simp [total]
  | cons e xs ih =>
    cases hstep : step s e with
    | none => simp [run,hstep] at h
    | some v =>
      have hr : run v xs=some u := by simpa [run,hstep] using h
      have h₁ := step_effect hstep
      have h₂ := ih hr
      simp only [total]
      constructor <;> omega

/-- Exact sequential feasibility: neither balance can be overdrawn at
any prefix. The two peaks are separately necessary and jointly sufficient. -/
theorem feasible_iff (s : Balances) (xs : List Move) :
    (∃ u, run s xs=some u) ↔
      peak load xs≤s.available ∧ peak debt xs≤s.held := by
  induction xs generalizing s with
  | nil =>
    simp [run,peak]
  | cons e xs ih =>
    have hl := peak_nonneg load xs
    have hd := peak_nonneg debt xs
    cases e with
    | reserve q =>
      by_cases hq : q≤s.available
      · simp [run,step,hq,ih,peak,load,debt,max_le_iff]
        omega
      · simp [run,step,hq,peak,load,debt,max_le_iff]
        omega
    | release q =>
      by_cases hq : q≤s.held
      · simp [run,step,hq,ih,peak,load,debt,max_le_iff]
        omega
      · simp [run,step,hq,peak,load,debt,max_le_iff]
        omega
    | fulfill q =>
      by_cases hq : q≤s.held
      · simp [run,step,hq,ih,peak,load,debt,max_le_iff]
        omega
      · simp [run,step,hq,peak,load,debt,max_le_iff]
        omega

/-- The smallest initial public capacity for a hold-valid trace. -/
def requiredCapacity (xs : List Move) : ℕ := (peak load xs).toNat

/-- Starting without outstanding holds, the hold-validity gate cannot be
repaired by adding public capacity. Otherwise the required capacity is exact. -/
theorem initial_capacity_iff (C : ℕ) (xs : List Move) :
    (∃ u, run ⟨C,0,0⟩ xs=some u) ↔
      peak debt xs=0 ∧ requiredCapacity xs≤C := by
  rw [feasible_iff]
  have hd := peak_nonneg debt xs
  have hl := peak_nonneg load xs
  have he : (requiredCapacity xs:ℤ)=peak load xs := Int.toNat_of_nonneg hl
  change peak load xs≤(C:ℤ) ∧ peak debt xs≤0 ↔
    peak debt xs=0 ∧ requiredCapacity xs≤C
  omega

/-- The minimum is attained, not just a necessary bound. -/
theorem minimum_attained (xs : List Move) (h : peak debt xs=0) :
    ∃ u, run ⟨requiredCapacity xs,0,0⟩ xs=some u :=
  (initial_capacity_iff _ _).mpr ⟨h,le_rfl⟩

/-- Every feasible starting capacity is at least the minimum. -/
theorem minimum_le {C : ℕ} {xs : List Move}
    (h : ∃ u, run ⟨C,0,0⟩ xs=some u) : requiredCapacity xs≤C :=
  ((initial_capacity_iff C xs).mp h).2

/-! ## Abstract authenticated-request retry semantics

The key type includes actor identity and request identifier. Authentication
itself is not modeled: these are the trusted keys passed by the caller.
The seen list remembers the first accepted payload. An exact retry is
ignored; reusing the key with a different payload rejects the trace.
This is a canonicalization lemma, not a production transaction system.
-/

/-- Find the first payload for an already-recorded trusted key. -/
def lookup {K : Type*} [DecidableEq K] (k : K) : List (K×Move)→Option Move
  | [] => none
  | (k',e)::xs => if k=k' then some e else lookup k xs

/-- Canonicalize first arrivals in order; reject conflicting retry payloads. -/
def normalize {K : Type*} [DecidableEq K] (seen : List (K×Move)) :
    List (K×Move)→Option (List Move)
  | [] => some []
  | (k,e)::xs =>
    match lookup k seen with
    | some old => if old=e then normalize seen xs else none
    | none => (normalize ((k,e)::seen) xs).map (e::·)

theorem retry_elided {K : Type*} [DecidableEq K] {seen : List (K×Move)}
    {k : K} {e : Move} (h : lookup k seen=some e) (xs : List (K×Move)) :
    normalize seen ((k,e)::xs)=normalize seen xs := by
  simp [normalize,h]

theorem conflict_rejected {K : Type*} [DecidableEq K] {seen : List (K×Move)}
    {k : K} {old e : Move} (h : lookup k seen=some old) (hne : old≠e)
    (xs : List (K×Move)) : normalize seen ((k,e)::xs)=none := by
  simp [normalize,h,hne]

/-- A fresh event followed immediately by the same retry has exactly the
same canonical trace as a single event, irrespective of the suffix. -/
theorem fresh_retry_elided {K : Type*} [DecidableEq K] {seen : List (K×Move)}
    {k : K} {e : Move} (h : lookup k seen=none) (xs : List (K×Move)) :
    normalize seen ((k,e)::(k,e)::xs)=normalize seen ((k,e)::xs) := by
  simp [normalize,h,lookup]

/-- Canonicalize trusted commands, then perform the chronological physical scan. -/
def accept {K : Type*} [DecidableEq K] (C : ℕ) (cmds : List (K×Move)) :
    Option Balances :=
  (normalize [] cmds).bind (run ⟨C,0,0⟩)

/-- Exact combined acceptance: the canonical trace exists and both capacity
gates hold. A conflicting retry cannot be repaired by adding capacity. -/
theorem accept_iff {K : Type*} [DecidableEq K] (C : ℕ) (cmds : List (K×Move)) :
    (∃ u, accept C cmds=some u) ↔
      ∃ xs, normalize [] cmds=some xs ∧ peak debt xs=0 ∧ requiredCapacity xs≤C := by
  cases h : normalize [] cmds with
  | none => simp [accept,h]
  | some xs =>
    simp [accept,h,initial_capacity_iff]

/-- Accepted trusted-command traces conserve actual physical capacity. -/
theorem accept_conserves {K : Type*} [DecidableEq K] {C : ℕ}
    {cmds : List (K×Move)} {u : Balances} (h : accept C cmds=some u) :
    u.total=C := by
  cases he : normalize [] cmds with
  | none => simp [accept,he] at h
  | some xs =>
    have hr : run ⟨C,0,0⟩ xs=some u := by simpa [accept,he] using h
    simpa [Balances.total] using run_conserves hr

/-- Same multiset and same terminal signed totals; different feasible order. -/
theorem prefix_control :
    total load [.reserve 1,.release 1,.reserve 1]=
      total load [.reserve 1,.reserve 1,.release 1] ∧
    total debt [.reserve 1,.release 1,.reserve 1]=
      total debt [.reserve 1,.reserve 1,.release 1] ∧
    peak debt [.reserve 1,.reserve 1,.release 1]=0 ∧
    requiredCapacity [.reserve 1,.release 1,.reserve 1]=1 ∧
    requiredCapacity [.reserve 1,.reserve 1,.release 1]=2 ∧
    run ⟨1,0,0⟩ [.reserve 1,.release 1,.reserve 1]=some ⟨0,1,0⟩ ∧
    run ⟨1,0,0⟩ [.reserve 1,.reserve 1,.release 1]=none := by decide

/-- Returning a hold and fulfilling it have different physical costs. -/
theorem fulfillment_control :
    requiredCapacity [.reserve 1,.release 1,.reserve 1]=1 ∧
    requiredCapacity [.reserve 1,.fulfill 1,.reserve 1]=2 ∧
    run ⟨1,0,0⟩ [.reserve 1,.fulfill 1,.reserve 1]=none ∧
    run ⟨2,0,0⟩ [.reserve 1,.fulfill 1,.reserve 1]=some ⟨0,1,1⟩ := by decide

/-- A release preceding every hold cannot be made feasible with more capacity. -/
theorem release_without_hold_control (C : ℕ) :
    run ⟨C,0,0⟩ [.release 1]=none := by simp [run,step]

/-- Exact retries do not reserve twice; a different actor with the same
request identifier is independent; a conflicting payload is rejected. -/
theorem retry_control :
    accept (K:=ℕ×ℕ) 1 [((0,0),.reserve 1),((0,0),.reserve 1)]=some ⟨0,1,0⟩ ∧
    accept (K:=ℕ×ℕ) 1 [((0,0),.reserve 1),((1,0),.reserve 1)]=none ∧
    accept (K:=ℕ×ℕ) 2 [((0,0),.reserve 1),((1,0),.reserve 1)]=some ⟨0,2,0⟩ ∧
    accept (K:=ℕ×ℕ) 10 [((0,0),.reserve 1),((0,0),.reserve 2)]=none := by decide

end FiniteCapacityLedger

#print axioms FiniteCapacityLedger.peak_nonneg
#print axioms FiniteCapacityLedger.total_append
#print axioms FiniteCapacityLedger.peak_le_iff
#print axioms FiniteCapacityLedger.peak_attained
#print axioms FiniteCapacityLedger.peak_append
#print axioms FiniteCapacityLedger.step_conserves
#print axioms FiniteCapacityLedger.step_effect
#print axioms FiniteCapacityLedger.run_conserves
#print axioms FiniteCapacityLedger.run_effect
#print axioms FiniteCapacityLedger.feasible_iff
#print axioms FiniteCapacityLedger.initial_capacity_iff
#print axioms FiniteCapacityLedger.minimum_attained
#print axioms FiniteCapacityLedger.minimum_le
#print axioms FiniteCapacityLedger.retry_elided
#print axioms FiniteCapacityLedger.conflict_rejected
#print axioms FiniteCapacityLedger.fresh_retry_elided
#print axioms FiniteCapacityLedger.accept_iff
#print axioms FiniteCapacityLedger.accept_conserves
#print axioms FiniteCapacityLedger.prefix_control
#print axioms FiniteCapacityLedger.fulfillment_control
#print axioms FiniteCapacityLedger.release_without_hold_control
#print axioms FiniteCapacityLedger.retry_control
