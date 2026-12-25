/-
Copyright 2026 Sven Hardy Benson
Licensed under Apache-2.0.
-/
module

public import Mathlib
@[expose] public section

namespace Svyable.PolygonFuel

/-- A polygon level iterates the preceding operator a number of times
equal to the input. Level zero is the supplied base operator. -/
def tower (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, n => f n
  | k+1, n => (tower f k)^[n] n

def triangle (n : ℕ) : ℕ := n^n

/-- Level 0 is triangle, level 1 square, level 2 the original circle. -/
def moser (k n : ℕ) : ℕ := tower triangle k n

theorem iterate_extensive (f : ℕ → ℕ) (hf : ∀ x, x ≤ f x) (n x : ℕ) :
    x ≤ (f^[n]) x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (hf _)

theorem tower_extensive (f : ℕ → ℕ) (hf : ∀ x, x ≤ f x) (k n : ℕ) :
    n ≤ tower f k n := by
  induction k generalizing n with
  | zero => exact hf n
  | succ k ih => exact iterate_extensive (tower f k) ih n n

theorem triangle_extensive (n : ℕ) : n ≤ triangle n := by
  by_cases h : n=0
  · subst n
    simp [triangle]
  · have hp : 1 ≤ n := by omega
    simpa [triangle] using (pow_le_pow_right' hp hp : n^1 ≤ n^n)

/-- Execute at most the requested number of updates, stopping immediately
at a specified absorbing value. -/
def capIter {α : Type*} [DecidableEq α] (c : α) (g : α → α) : ℕ → α → α
  | 0, x => x
  | n+1, x => if x=c then c else capIter c g n (g x)

theorem iterate_fixed_constant {α : Type*} (f : α → α) (x : α)
    (hx : f x=x) (n : ℕ) : (f^[n]) x=x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,hx]

theorem capIter_at_cap {α : Type*} [DecidableEq α] (c : α) (g : α → α) (n : ℕ) :
    capIter c g n c=c := by
  cases n <;> simp [capIter]

theorem capIter_eq_iterate {α : Type*} [DecidableEq α] (c : α) (g : α → α)
    (h : g c=c) (n : ℕ) (x : α) : capIter c g n x=(g^[n]) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    by_cases hx : x=c
    · subst x
      rw [capIter_at_cap,iterate_fixed_constant g c h]
    · rw [capIter,ite_eq_right hx,ih,Function.iterate_succ_apply]

/-- If every local step commutes with clipping, an arbitrary number
of steps also commutes with clipping. -/
theorem iterate_clip (c : ℕ) (f g : ℕ → ℕ)
    (h : ∀ a, g (min c a)=min c (f a)) (n a : ℕ) :
    (g^[n]) (min c a)=min c ((f^[n]) a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,h]

/-- Evaluate only within a finite cap. Both the input and the number
of nested updates are clipped; the evaluation stops at saturation. -/
def clippedTower (c : ℕ) (g : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, n => g (min c n)
  | k+1, n => capIter c (clippedTower c g k) (min c n) (min c n)

theorem clippedTower_clip (c : ℕ) (g : ℕ → ℕ) (k n : ℕ) :
    clippedTower c g k (min c n)=clippedTower c g k n := by
  cases k <;> simp [clippedTower]

/-- A cap barrier is weaker than global extensivity: once at or above
the cap, a transition can move but cannot cross below it. -/
theorem iterate_preserves_cap (c : ℕ) (f : ℕ → ℕ)
    (hf : ∀ a, c ≤ a → c ≤ f a) (n x : ℕ) (hx : c ≤ x) :
    c ≤ (f^[n]) x := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact hf _ ih

theorem tower_preserves_cap (c : ℕ) (f : ℕ → ℕ)
    (hf : ∀ a, c ≤ a → c ≤ f a) (k n : ℕ) (hn : c ≤ n) :
    c ≤ tower f k n := by
  induction k generalizing n with
  | zero => exact hf n hn
  | succ k ih => exact iterate_preserves_cap c (tower f k) ih n n hn

/-- Exact saturation, for every depth and every finite cap. It is not an
approximation: the clipped computation agrees with the true tower up to
the cap. The load-bearing condition is just the cap barrier. -/
theorem clippedTower_correct_of_barrier (c : ℕ) (f g : ℕ → ℕ)
    (hf : ∀ a, c ≤ a → c ≤ f a)
    (hg : ∀ a ≤ c, g a=min c (f a)) (k n : ℕ) :
    clippedTower c g k n=min c (tower f k n) := by
  induction k generalizing n with
  | zero =>
    change g (min c n)=min c (f n)
    by_cases h : n ≤ c
    · rw [min_eq_right h]
      exact hg n h
    · have hc : c ≤ n := by omega
      rw [min_eq_left hc,hg c le_rfl,min_eq_left (hf c le_rfl),
        min_eq_left (hf n hc)]
  | succ k ih =>
    change capIter c (clippedTower c g k) (min c n) (min c n)=
      min c ((tower f k)^[n] n)
    have hfix : clippedTower c g k c=c :=
      (ih c).trans (min_eq_left (tower_preserves_cap c f hf k c le_rfl))
    by_cases h : n ≤ c
    · rw [capIter_eq_iterate c _ hfix, min_eq_right h]
      have hcomm (a : ℕ) :
          clippedTower c g k (min c a)=min c (tower f k a) :=
        (clippedTower_clip c g k a).trans (ih a)
      simpa only [min_eq_right h] using
        iterate_clip c (tower f k) (clippedTower c g k) hcomm n n
    · have hc : c ≤ n := by omega
      rw [min_eq_left hc,capIter_at_cap,
        min_eq_left (iterate_preserves_cap c _ (tower_preserves_cap c f hf k) n n hc)]

/-- Extensive maps are a convenient sufficient special case. -/
theorem clippedTower_correct (c : ℕ) (f g : ℕ → ℕ)
    (hf : ∀ a, a ≤ f a) (hg : ∀ a ≤ c, g a=min c (f a)) (k n : ℕ) :
    clippedTower c g k n=min c (tower f k n) :=
  clippedTower_correct_of_barrier c f g (fun a ha => ha.trans (hf a)) hg k n

/-- Sharpness: if a capped implementation faithfully handles inputs
through the cap and regards the cap as absorbing, all-level exactness
holds if and only if the original base map cannot cross below it. -/
theorem exact_cap_barrier_iff (c : ℕ) (f g : ℕ → ℕ)
    (hg : ∀ a ≤ c, g a=min c (f a)) (hfix : g c=c) :
    (∀ k n, clippedTower c g k n=min c (tower f k n)) ↔
      ∀ a, c ≤ a → c ≤ f a := by
  constructor
  · intro h n hn
    have he := h 0 n
    change g (min c n)=min c (f n) at he
    rw [min_eq_left hn,hfix] at he
    exact min_eq_left_iff.mp he.symm
  · intro h k n
    exact clippedTower_correct_of_barrier c f g h hg k n

/-- Multiplication by a positive input is compatible with clipping. -/
theorem capMul_commutes (c n x : ℕ) (hn : 0 < n) :
    min c (min c x*n)=min c (x*n) := by
  by_cases h : x ≤ c
  · rw [min_eq_right h]
  · have hc : c ≤ x := by omega
    have hmul : c ≤ c*n := by
      simpa using Nat.mul_le_mul_left c (show 1 ≤ n by omega)
    rw [min_eq_left hc,min_eq_left hmul,
      min_eq_left (hmul.trans (Nat.mul_le_mul_right n hc))]

def capPow (c n e : ℕ) : ℕ :=
  capIter c (fun x => min c (x*n)) e (min c 1)

theorem capPow_correct (c n e : ℕ) (hn : 0 < n) :
    capPow c n e=min c (n^e) := by
  have hfix : min c (c*n)=c := by
    apply min_eq_left
    simpa using Nat.mul_le_mul_left c (show 1 ≤ n by omega)
  have hcomm (x : ℕ) : min c (min c x*n)=min c (x*n) :=
    capMul_commutes c n x hn
  unfold capPow
  rw [capIter_eq_iterate c _ hfix]
  rw [iterate_clip c (fun x => x*n) _ hcomm]
  have he : ((fun x : ℕ => x*n)^[e]) 1=n^e := by
    induction e with
    | zero => rfl
    | succ e ih =>
      rw [Function.iterate_succ_apply',ih,pow_succ]
  rw [he]

/-- Handle the conventional 0^0=1 separately; positive bases use only
clipped multiplication and stop at the cap. -/
def cappedTriangle (c n : ℕ) : ℕ :=
  if n=0 then min c 1 else capPow c n n

theorem cappedTriangle_correct (c n : ℕ) :
    cappedTriangle c n=min c (triangle n) := by
  by_cases h : n=0
  · subst n
    simp [cappedTriangle,triangle]
  · rw [cappedTriangle,ite_eq_right h,capPow_correct c n n (by omega)]
    rfl

def moserCapped (c k n : ℕ) : ℕ := clippedTower c (cappedTriangle c) k n

theorem moserCapped_correct (c k n : ℕ) :
    moserCapped c k n=min c (moser k n) :=
  clippedTower_correct c triangle (cappedTriangle c) triangle_extensive
    (fun a _ => cappedTriangle_correct c a) k n

/-- The cap is met exactly when the true enormous expression reaches it.
Consequently an independent threshold verifier need never materialize
the actual tower. -/
theorem moserCapped_eq_cap_iff (c k n : ℕ) :
    moserCapped c k n=c ↔ c ≤ moser k n := by
  rw [moserCapped_correct]
  exact min_eq_left_iff

/-- Once a finite proof state has stabilized, any amount of further
iteration can be discarded without changing its value. -/
theorem iterate_min_eq_of_fixed {α : Type*} (F : α → α) (x : α) (c n : ℕ)
    (hfix : F ((F^[c]) x)=(F^[c]) x) :
    (F^[min c n]) x=(F^[n]) x := by
  by_cases h : n ≤ c
  · rw [min_eq_right h]
  · have hc : c ≤ n := by omega
    rw [min_eq_left hc,show n=n-c+c by omega,Function.iterate_add_apply]
    exact (iterate_fixed_constant F ((F^[c]) x) hfix (n-c)).symm

/-- Transfer the clipped number directly to a stabilized computation.
The enormous fuel value appears in the statement, not in the trusted
computational work. -/
theorem moserCapped_fuel {α : Type*} (F : α → α) (x : α)
    (c k n : ℕ) (hfix : F ((F^[c]) x)=(F^[c]) x) :
    (F^[moserCapped c k n]) x=(F^[moser k n]) x := by
  rw [moserCapped_correct]
  exact iterate_min_eq_of_fixed F x c (moser k n) hfix

theorem triangle_two : moser 0 2=4 := by decide
theorem square_two : moser 1 2=256 := by decide

/-- Exact upper and lower threshold controls on the square. -/
theorem square_threshold_controls :
    moserCapped 255 1 2=255 ∧ moserCapped 256 1 2=256 ∧
      moserCapped 257 1 2=256 := by decide

/-- A large lower bound for the circle; no huge integer evaluation. -/
theorem circle_million : 1000000 ≤ moser 2 2 :=
  (moserCapped_eq_cap_iff 1000000 2 2).mp (by decide)

/-- For the supplied extensive numerical base, one remains one at all
polygon levels. The exponent tower joke has a general invariant. -/
theorem moser_one (k : ℕ) : moser k 1=1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    change ((tower triangle k)^[1]) 1=1
    simpa [moser] using ih

/-- Extensivity is not cosmetic. Dropping it allows an above-cap input
to fall back below the cap, so the clipped computation is wrong. -/
theorem nonextensive_control :
    let f := fun n : ℕ => if n=3 then 1 else n
    clippedTower 2 (fun n => min 2 (f n)) 0 3 ≠ min 2 (tower f 0 3) := by decide

/-- A five-stage finite adoption process is unchanged even when supplied
with the full circle fuel. The verified cap handles the whole run. -/
theorem five_stage_circle_fuel :
    ((fun x : ℕ => min 5 (x+1))^[moser 2 2]) 0=5 := by
  have he := moserCapped_fuel (fun x : ℕ => min 5 (x+1)) 0 5 2 2 (by decide)
  rw [←he]
  decide

/-- A strictly progressing, bounded integer rank certifies a stabilization
horizon. Only the actual orbit needs to obey the rank bound. No global
monotonicity or finiteness of the state space is needed. -/
theorem rank_budget_stabilizes {α : Type*} (F : α → α) (rank : α → ℕ)
    (x : α) (B : ℕ) (hbound : ∀ i, rank ((F^[i]) x) ≤ B)
    (hinc : ∀ y, F y ≠ y → rank y < rank (F y)) :
    F ((F^[B-rank x]) x)=(F^[B-rank x]) x := by
  let c := B-rank x
  change F ((F^[c]) x)=(F^[c]) x
  by_contra hn
  have hnot (i : ℕ) (hi : i ≤ c) : F ((F^[i]) x) ≠ (F^[i]) x := by
    intro hfix
    have he : (F^[c]) x=(F^[i]) x := by
      calc
        (F^[c]) x = (F^[c-i+i]) x := by
          exact congrArg (fun j : ℕ => (F^[j]) x) (by omega)
        _ = (F^[c-i]) ((F^[i]) x) := by rw [Function.iterate_add_apply]
        _ = (F^[i]) x := iterate_fixed_constant F _ hfix _
    exact hn (by rw [he]; exact hfix)
  have hprogress (i : ℕ) (hi : i ≤ c+1) : rank x+i ≤ rank ((F^[i]) x) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hstep := hinc _ (hnot i (by omega))
      rw [Function.iterate_succ_apply']
      have hh := ih (by omega)
      omega
  have hh := hprogress (c+1) le_rfl
  have hb := hbound (c+1)
  have hx : rank x ≤ B := by simpa using hbound 0
  dsimp [c] at *
  omega

/-- Every step may add facts, but never delete them. Counting only the
unseen facts gives the horizon, not the number of possible subsets. -/
theorem finset_budget_stabilizes {α : Type*} [Fintype α] (F : Finset α → Finset α)
    (S : Finset α) (hinfl : ∀ A, A ⊆ F A) :
    F ((F^[Fintype.card α-S.card]) S)=(F^[Fintype.card α-S.card]) S := by
  apply rank_budget_stabilizes F Finset.card S (Fintype.card α)
  · intro i
    exact Finset.card_le_univ _
  · intro A h
    exact Finset.card_lt_card (lt_of_le_of_ne (hinfl A) (Ne.symm h))

/-- Kernel-verified polygon fuel on an arbitrary finite fact ledger:
the huge schedule is replaced by at most the remaining fact count. -/
theorem finset_polygon_fuel {α : Type*} [Fintype α] (F : Finset α → Finset α)
    (S : Finset α) (hinfl : ∀ A, A ⊆ F A) (k n : ℕ) :
    (F^[moserCapped (Fintype.card α-S.card) k n]) S=(F^[moser k n]) S :=
  moserCapped_fuel F S _ k n (finset_budget_stabilizes F S hinfl)

/-- Sharp rank budget: a chain of distinct successive values reaches
its absorbing cap after exactly the remaining rank count. -/
theorem rank_budget_sharp (B x i : ℕ) (hx : x ≤ B) :
    ((fun y : ℕ => min B (y+1))^[i]) x=min B (x+i) := by
  induction i with
  | zero => simp [min_eq_right hx]
  | succ i ih =>
    rw [Function.iterate_succ_apply',ih]
    by_cases h : x+i ≤ B
    · rw [min_eq_right h, Nat.add_assoc]
    · rw [min_eq_left (by omega : B ≤ x+i),min_eq_left (by omega : B ≤ B+1),
          min_eq_left (by omega : B ≤ x+(i+1))]

/-- A bounded rank alone does not certify termination. A two-cycle can
have the exact same numerical budget but never stabilize. -/
theorem rank_progress_required :
    (∀ b : Bool, (fun _ : Bool => 0) b ≤ 0) ∧
      (∀ i : ℕ, Bool.not ((Bool.not^[i]) false) ≠ (Bool.not^[i]) false) := by
  constructor
  · intro b
    exact le_rfl
  · intro i
    cases ((Bool.not^[i]) false) <;> decide

/-- Executable multi-source reachability step. The actual state is a
finite set of reached vertices, not a tree of all possible walks. -/
def reachStep {α : Type*} [Fintype α] [DecidableEq α]
    (R : α → α → Prop) [DecidableRel R] (A : Finset α) : Finset α :=
  A ∪ Finset.univ.filter (fun y => ∃ x ∈ A, R x y)

theorem mem_reachStep {α : Type*} [Fintype α] [DecidableEq α]
    (R : α → α → Prop) [DecidableRel R] (A : Finset α) (y : α) :
    y ∈ reachStep R A ↔ y ∈ A ∨ ∃ x ∈ A, R x y := by
  simp [reachStep]

theorem reachStep_inflationary {α : Type*} [Fintype α] [DecidableEq α]
    (R : α → α → Prop) [DecidableRel R] (A : Finset α) :
    A ⊆ reachStep R A := fun _ h => (mem_reachStep R A _).mpr (Or.inl h)

theorem reach_iterate_sound {α : Type*} [Fintype α] [DecidableEq α]
    (R : α → α → Prop) [DecidableRel R] (S : Finset α) (i : ℕ) (y : α)
    (hy : y ∈ (reachStep R)^[i] S) :
    ∃ x ∈ S, Relation.ReflTransGen R x y := by
  induction i generalizing y with
  | zero => exact ⟨y,hy,Relation.ReflTransGen.refl⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply'] at hy
    rcases (mem_reachStep R _ y).mp hy with h|⟨z,hz,hzy⟩
    · exact ih y h
    · obtain ⟨x,hx,h⟩ := ih z hz
      exact ⟨x,hx,h.tail hzy⟩

theorem reach_iterate_contains_seed {α : Type*} [Fintype α] [DecidableEq α]
    (R : α → α → Prop) [DecidableRel R] (S : Finset α) (i : ℕ) :
    S ⊆ (reachStep R)^[i] S := by
  induction i with
  | zero => exact Finset.Subset.rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (reachStep_inflationary R _)

/-- A finite relation is decided exactly after the remaining vertex
budget: cycles and arbitrary walks require no separate enumeration. -/
theorem reach_budget_iff {α : Type*} [Fintype α] [DecidableEq α]
    (R : α → α → Prop) [DecidableRel R] (S : Finset α) (y : α) :
    y ∈ (reachStep R)^[Fintype.card α-S.card] S ↔
      ∃ x ∈ S, Relation.ReflTransGen R x y := by
  constructor
  · exact reach_iterate_sound R S _ y
  · rintro ⟨x,hx,h⟩
    let A := (reachStep R)^[Fintype.card α-S.card] S
    change y ∈ A
    have hfix : reachStep R A=A :=
      finset_budget_stabilizes (reachStep R) S (reachStep_inflationary R)
    have hxA : x ∈ A := reach_iterate_contains_seed R S _ hx
    induction h with
    | refl => exact hxA
    | tail hrel hstep ih =>
      rw [←hfix]
      exact (mem_reachStep R A _).mpr (Or.inr ⟨_,ih,hstep⟩)

/-- When polygon fuel reaches the certified residual budget, the
clipped executable result decides reachability, even on cyclic graphs. -/
theorem reach_polygon_iff {α : Type*} [Fintype α] [DecidableEq α]
    (R : α → α → Prop) [DecidableRel R] (S : Finset α) (y : α) (k n : ℕ)
    (h : moserCapped (Fintype.card α-S.card) k n=Fintype.card α-S.card) :
    y ∈ (reachStep R)^[moserCapped (Fintype.card α-S.card) k n] S ↔
      ∃ x ∈ S, Relation.ReflTransGen R x y := by
  rw [h]
  exact reach_budget_iff R S y

/-- A graph with a cycle, a reachable exit, and a disconnected vertex.
Both directions of the executable decision are tested. -/
theorem cyclic_reach_control :
    let R := fun a b : Fin 5 =>
      (a=0 ∧ b=1) ∨ (a=1 ∧ b=2) ∨ (a=2 ∧ b=1) ∨ (a=2 ∧ b=3)
    let S : Finset (Fin 5) := {0}
    let A := (reachStep R)^[moserCapped 4 2 2] S
    A={0,1,2,3} := by decide

/-- A witnessed repeat is sufficient for exact reduction of any later
fuel index, even when the state space is infinite or never stabilizes. -/
theorem iterate_repeat_multiples {α : Type*} (F : α → α) (x : α)
    (μ p : ℕ) (h : (F^[μ+p]) x=(F^[μ]) x) (k : ℕ) :
    (F^[μ+k*p]) x=(F^[μ]) x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,show μ+(k*p+p)=p+(μ+k*p) by omega,
      Function.iterate_add_apply,ih,←Function.iterate_add_apply,Nat.add_comm p μ,h]

theorem iterate_phase {α : Type*} (F : α → α) (x : α)
    (μ p N : ℕ) (h : (F^[μ+p]) x=(F^[μ]) x) (hN : μ≤N) :
    (F^[N]) x=(F^[μ+(N-μ)%p]) x := by
  let d := N-μ
  have hdiv : d/p*p+d%p=d := by simpa [Nat.mul_comm] using Nat.div_add_mod d p
  have he : N=d%p+(μ+(d/p)*p) := by dsimp [d] at *; omega
  calc
    (F^[N]) x = (F^[d%p+(μ+(d/p)*p)]) x := by rw [←he]
    _ = (F^[d%p]) ((F^[μ+(d/p)*p]) x) := by rw [Function.iterate_add_apply]
    _ = (F^[d%p]) ((F^[μ]) x) := by rw [iterate_repeat_multiples F x μ p h (d/p)]
    _ = (F^[μ+d%p]) x := by rw [←Function.iterate_add_apply,Nat.add_comm (d%p) μ]

theorem periodic_index_lt (μ p N : ℕ) (hp : 0<p) :
    μ+(N-μ)%p < μ+p := Nat.add_lt_add_left (Nat.mod_lt _ hp) μ

/-- No amount of threshold-only clipping can preserve the phase of
this two-cycle; a period receipt gives the exact two-state answer. -/
theorem bool_periodic_fuel (N : ℕ) :
    (Bool.not^[N]) false=(Bool.not^[N%2]) false := by
  simpa using iterate_phase Bool.not false 0 2 N (by decide) (Nat.zero_le _)

/-- A deterministic deletion step. The local order merely selects which
deletable fact to remove; no minimum-cardinality claim is hidden in it. -/
def pruneCandidates {α : Type*} [DecidableEq α]
    (D : Finset α → Prop) [DecidablePred D] (S : Finset α) : Finset α :=
  S.filter (fun a => D (S.erase a))

def pruneStep {α : Type*} [LinearOrder α]
    (D : Finset α → Prop) [DecidablePred D] (S : Finset α) : Finset α :=
  if h : (pruneCandidates D S).Nonempty then S.erase ((pruneCandidates D S).min' h)
  else S

theorem pruneStep_subset {α : Type*} [LinearOrder α]
    (D : Finset α → Prop) [DecidablePred D] (S : Finset α) :
    pruneStep D S ⊆ S := by
  unfold pruneStep
  split
  · exact Finset.erase_subset _ _
  · exact Finset.Subset.rfl

theorem pruneStep_preserves {α : Type*} [LinearOrder α]
    (D : Finset α → Prop) [DecidablePred D] (S : Finset α) (hS : D S) :
    D (pruneStep D S) := by
  unfold pruneStep
  split
  · rename_i h
    exact (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
  · exact hS

theorem pruneStep_card_lt {α : Type*} [LinearOrder α]
    (D : Finset α → Prop) [DecidablePred D] (S : Finset α)
    (h : pruneStep D S ≠ S) : (pruneStep D S).card < S.card := by
  exact Finset.card_lt_card (lt_of_le_of_ne (pruneStep_subset D S) h)

theorem pruneStep_fixed_no_delete {α : Type*} [LinearOrder α]
    (D : Finset α → Prop) [DecidablePred D] (S : Finset α)
    (hfix : pruneStep D S=S) :
    ∀ a∈S, ¬D (S.erase a) := by
  intro a ha hD
  have hne : (pruneCandidates D S).Nonempty := ⟨a,Finset.mem_filter.mpr ⟨ha,hD⟩⟩
  have hm : (pruneCandidates D S).min' hne ∈ S :=
    (Finset.mem_filter.mp (Finset.min'_mem _ hne)).1
  rw [pruneStep,dite_eq_left hne] at hfix
  have hbad := Finset.card_erase_of_mem hm
  rw [hfix] at hbad
  have hpos := Finset.card_pos.mpr ⟨a,ha⟩
  omega

theorem prune_iterate_preserves {α : Type*} [LinearOrder α]
    (D : Finset α → Prop) [DecidablePred D] (S : Finset α) (hS : D S) (i : ℕ) :
    D ((pruneStep D)^[i] S) := by
  induction i with
  | zero => exact hS
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact pruneStep_preserves D _ ih

theorem prune_budget_fixed {α : Type*} [Fintype α] [LinearOrder α]
    (D : Finset α → Prop) [DecidablePred D] (S : Finset α) :
    pruneStep D ((pruneStep D)^[S.card] S)=(pruneStep D)^[S.card] S := by
  let B := Fintype.card α
  have h := rank_budget_stabilizes (pruneStep D) (fun A : Finset α => B-A.card)
    S B (fun _ => Nat.sub_le _ _) (by
      intro A hne
      have hlt := pruneStep_card_lt D A hne
      have hb : A.card ≤ B := Finset.card_le_univ _
      omega)
  have hb : S.card ≤ B := Finset.card_le_univ _
  have he : B-(B-S.card)=S.card := by omega
  change pruneStep D ((pruneStep D)^[B-(B-S.card)] S)=_ at h
  rw [he] at h
  exact h

/-- The last root: a fixed deletion result is inclusion-minimal relative
to the original monotone predicate, and the endpoint still holds.
Inclusion-minimality is not minimum cardinality or logical necessity. -/
theorem prune_minimal_support {α : Type*} [Fintype α] [LinearOrder α]
    (D : Finset α → Prop) [DecidablePred D] (hmono : Monotone D)
    (S : Finset α) (hS : D S) :
    let A := (pruneStep D)^[S.card] S
    D A ∧ (∀ T : Finset α, T < A → ¬D T) := by
  let A := (pruneStep D)^[S.card] S
  change D A ∧ _
  refine ⟨prune_iterate_preserves D S hS _,?_⟩
  have hfix : pruneStep D A=A := prune_budget_fixed D S
  intro T hlt hT
  have hex : ∃ a∈A, a∉T := by
    by_contra hn
    have hsub : A ⊆ T := by
      intro a ha
      by_contra hna
      exact hn ⟨a,ha,hna⟩
    exact (not_le_of_gt hlt) hsub
  obtain ⟨a,ha,hna⟩ := hex
  have hsub : T ⊆ A.erase a := by
    intro z hz
    exact Finset.mem_erase.mpr ⟨fun he => hna (he ▸ hz),hlt.le hz⟩
  exact pruneStep_fixed_no_delete D A hfix a ha (hmono hsub hT)

/-- Minimal is not minimum: the fixed deletion order removes 0 first,
leaving two roots even though the singleton {0} was sufficient. -/
theorem prune_minimal_not_minimum_control :
    let D := fun A : Finset (Fin 3) => 0∈A ∨ (1∈A ∧ 2∈A)
    ((pruneStep D)^[3] Finset.univ)={1,2} ∧ D {0} := by decide

/-- Binary modular exponentiation with an explicit fuel bound; even
the finite verifier never materializes the full power. -/
def binaryModPow (a m : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 1%m
  | f+1,n =>
    let z := binaryModPow a m f (n/2)
    if n%2=0 then (z*z)%m else (z*z*a)%m

theorem binaryModPow_correct (a m f n : ℕ) (hn : n<2^f) :
    binaryModPow a m f n=a^n%m := by
  induction f generalizing n with
  | zero =>
    have hn0 : n=0 := by simpa using hn
    subst n
    rfl
  | succ f ih =>
    have hhalf : n/2<2^f := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0<2)).2
      simpa [pow_succ] using hn
    rw [binaryModPow,ih _ hhalf]
    have hp := Nat.mod_modEq (a^(n/2)) m
    by_cases h : n%2=0
    · rw [ite_eq_left h]
      have he : n=n/2+n/2 := by omega
      have he' : a^n=a^(n/2)*a^(n/2) := by rw [←pow_add,←he]
      rw [he']
      exact hp.mul hp
    · rw [ite_eq_right h]
      have he : n=n/2+n/2+1 := by omega
      have he' : a^n=a^(n/2)*a^(n/2)*a := by rw [←pow_add,←pow_succ,←he]
      rw [he']
      exact (hp.mul hp).mul (Nat.ModEq.refl a)

/-- One checked equality of powers propagates along every later period,
including nonunits. -/
theorem pow_repeat_mod (a m μ p : ℕ)
    (h : a^(μ+p) ≡ a^μ [MOD m]) (k : ℕ) :
    a^(μ+k*p) ≡ a^μ [MOD m] := by
  induction k with
  | zero =>
    have h0 : a^μ ≡ a^μ [MOD m] := Nat.ModEq.refl _
    simpa only [Nat.zero_mul,Nat.add_zero] using h0
  | succ k ih =>
    rw [Nat.succ_mul,←Nat.add_assoc,pow_add]
    exact (ih.mul (Nat.ModEq.refl (a^p))).trans (by rw [←pow_add]; exact h)

def decimalOrbit (i : ℕ) : ℕ :=
  ([256,656,5056,3456,5856,2256,2656,7056,5456,7856,4256,4656,9056,
     7456,9856,6256,6656,1056,9456,1856,8256,8656,3056,1456,3856] : List ℕ).getD
    (i%25) 0

theorem decimalOrbit_congr {i j : ℕ} (h : i ≡ j [MOD 25]) :
    decimalOrbit i=decimalOrbit j := by
  unfold decimalOrbit
  rw [show i%25=j%25 from h]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem decimalOrbit_checks :
    ∀ i : Fin 25, decimalOrbit i.val<10000 ∧ decimalOrbit i.val%25=6 ∧
      binaryModPow (decimalOrbit i.val) 10000 16 (decimalOrbit i.val)=decimalOrbit (i.val+1) ∧
      binaryModPow (decimalOrbit i.val) 10000 16 (decimalOrbit i.val+10000)=decimalOrbit (i.val+1) := by
  decide +kernel

theorem decimalOrbit_data (i : ℕ) :
    decimalOrbit i<10000 ∧ decimalOrbit i%25=6 ∧
      decimalOrbit i^(decimalOrbit i)%10000=decimalOrbit (i+1) ∧
      decimalOrbit i^(decimalOrbit i+10000)%10000=decimalOrbit (i+1) := by
  let j : Fin 25 := ⟨i%25,Nat.mod_lt _ (by decide)⟩
  have hj : decimalOrbit j.val=decimalOrbit i :=
    decimalOrbit_congr (Nat.mod_modEq i 25)
  have hj1 : decimalOrbit (j.val+1)=decimalOrbit (i+1) :=
    decimalOrbit_congr ((Nat.mod_modEq i 25).add (Nat.ModEq.refl 1))
  obtain ⟨h1,h2,h3,h4⟩ := decimalOrbit_checks j
  rw [hj] at h1 h2
  rw [hj,hj1] at h3 h4
  rw [binaryModPow_correct _ _ _ _ (by omega)] at h3
  rw [binaryModPow_correct _ _ _ _ (by omega)] at h4
  exact ⟨h1,h2,h3,h4⟩

/-- Every representative of the residue class advances the orbit, not
merely the small integer stored in the table. -/
theorem triangle_decimal_orbit (n i : ℕ) (h : n%10000=decimalOrbit i) :
    triangle n%10000=decimalOrbit (i+1) := by
  obtain ⟨hlt,_,he,hep⟩ := decimalOrbit_data i
  let r := decimalOrbit i
  have hbase : n ≡ r [MOD 10000] := by
    change n%10000=r%10000
    rw [Nat.mod_eq_of_lt hlt]
    exact h
  have hrep : r^(r+10000) ≡ r^r [MOD 10000] := hep.trans he.symm
  have hd := Nat.div_add_mod n 10000
  have hn : n=r+(n/10000)*10000 := by
    dsimp [r]
    rw [h] at hd
    omega
  have hpow : r^n ≡ r^r [MOD 10000] := by
    rw [hn]
    exact pow_repeat_mod r 10000 r 10000 hrep (n/10000)
  have hh := (hbase.pow n).trans hpow
  change n^n%10000=r^r%10000 at hh
  exact hh.trans he

/-- Every polygon level advances the same 25-state orbit by 6^k steps,
because all its representatives have phase six modulo 25. -/
theorem tower_decimal_orbit (k n i : ℕ) (h : n%10000=decimalOrbit i) :
    tower triangle k n%10000=decimalOrbit (i+6^k) := by
  induction k generalizing n i with
  | zero => exact triangle_decimal_orbit n i h
  | succ k ih =>
    have hiter (j : ℕ) :
        ((tower triangle k)^[j]) n%10000=decimalOrbit (i+j*6^k) := by
      induction j with
      | zero => simpa using h
      | succ j hj =>
        rw [Function.iterate_succ_apply',ih _ _ hj]
        congr 1
        ring
    change ((tower triangle k)^[n]) n%10000=_
    rw [hiter n]
    have h25 := Nat.mod_mod_of_dvd n (by decide : 25∣10000)
    rw [h] at h25
    have hx : n%25=6 := h25.symm.trans (decimalOrbit_data i).2.1
    have hn6 : n ≡ 6 [MOD 25] := by simpa [Nat.ModEq] using hx
    apply decimalOrbit_congr
    simpa [pow_succ,Nat.mul_comm] using
      ((hn6.mul (Nat.ModEq.refl (6^k))).add_left i)

/-- Track just the orbit index and step increment. Both coordinates are
bounded by 25; the full polygon number is never evaluated. -/
def phaseAdvance (s : ℕ×ℕ) : ℕ×ℕ :=
  ((s.1+s.2)%25,(s.2*6)%25)

theorem phaseAdvance_repeat : (phaseAdvance^[25]) (0,6)=(0,6) := by decide

theorem phaseAdvance_increment (k : ℕ) :
    ((phaseAdvance^[k]) (0,6)).2=6^(k+1)%25 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change (((phaseAdvance^[k]) (0,6)).2*6)%25=_
    rw [ih,pow_succ]
    exact (Nat.mod_modEq _ _).mul (Nat.ModEq.refl 6)

theorem moser_decimal_phase (k : ℕ) :
    moser (k+1) 2%10000=decimalOrbit ((phaseAdvance^[k]) (0,6)).1 := by
  induction k with
  | zero => rw [show 0+1=1 by rfl,square_two]; decide
  | succ k ih =>
    have he : moser (k+1+1) 2=tower triangle (k+1) (moser (k+1) 2) := rfl
    rw [he,tower_decimal_orbit (k+1) _ _ ih,Function.iterate_succ_apply']
    change decimalOrbit (((phaseAdvance^[k]) (0,6)).1+6^(k+1))=
      decimalOrbit ((((phaseAdvance^[k]) (0,6)).1+((phaseAdvance^[k]) (0,6)).2)%25)
    rw [phaseAdvance_increment]
    apply decimalOrbit_congr
    exact ((Nat.mod_modEq (6^(k+1)) 25).symm.add_left _).trans (Nat.mod_modEq _ _).symm

private theorem moser_decimal_at_index (a k v : ℕ) (ha : a=k+1)
    (hv : decimalOrbit ((phaseAdvance^[k]) (0,6)).1=v) :
    moser a 2%10000=v := by
  subst a
  exact Eq.trans (moser_decimal_phase k) hv

theorem circle_last_four : moser 2 2%10000=2656 :=
  moser_decimal_at_index 2 1 2656 (by decide) (by decide)

private theorem phase25_of_digits (m : ℕ) (h : m%10000=2656) : m%25=6 := by
  have hh := Nat.mod_mod_of_dvd m (by decide : 25∣10000)
  rw [h] at hh
  exact hh.symm

private theorem moser_number_of_phase (m : ℕ) (hm : 4 ≤ m)
    (hm25 : m%25=6) : moser (m-3) 2%10000=1056 := by
  have hphase : (m-4)%25=2 := by omega
  have hp := iterate_phase phaseAdvance (0,6) 0 25 (m-4)
    (by simpa using phaseAdvance_repeat) (Nat.zero_le _)
  simp only [Nat.zero_add,Nat.sub_zero] at hp
  rw [hphase] at hp
  apply moser_decimal_at_index (m-3) (m-4) 1056 (by omega)
  calc
    decimalOrbit ((phaseAdvance^[m-4]) (0,6)).1 =
      decimalOrbit ((phaseAdvance^[2]) (0,6)).1 :=
      congrArg (fun z : ℕ×ℕ => decimalOrbit z.1) hp
    _ = 1056 := by decide

/-- Moser's number is 2 in a megagon, i.e. in a polygon whose side
count is circle(2). The index is side count minus three. -/
theorem moser_number_last_four : moser (moser 2 2-3) 2%10000=1056 :=
  moser_number_of_phase (moser 2 2)
    ((show 4≤1000000 by decide).trans circle_million)
    (phase25_of_digits (moser 2 2) circle_last_four)

end Svyable.PolygonFuel

#print axioms Svyable.PolygonFuel.iterate_extensive
#print axioms Svyable.PolygonFuel.tower_extensive
#print axioms Svyable.PolygonFuel.triangle_extensive
#print axioms Svyable.PolygonFuel.iterate_fixed_constant
#print axioms Svyable.PolygonFuel.capIter_at_cap
#print axioms Svyable.PolygonFuel.capIter_eq_iterate
#print axioms Svyable.PolygonFuel.iterate_clip
#print axioms Svyable.PolygonFuel.clippedTower_clip
#print axioms Svyable.PolygonFuel.iterate_preserves_cap
#print axioms Svyable.PolygonFuel.tower_preserves_cap
#print axioms Svyable.PolygonFuel.clippedTower_correct_of_barrier
#print axioms Svyable.PolygonFuel.clippedTower_correct
#print axioms Svyable.PolygonFuel.exact_cap_barrier_iff
#print axioms Svyable.PolygonFuel.capMul_commutes
#print axioms Svyable.PolygonFuel.capPow_correct
#print axioms Svyable.PolygonFuel.cappedTriangle_correct
#print axioms Svyable.PolygonFuel.moserCapped_correct
#print axioms Svyable.PolygonFuel.moserCapped_eq_cap_iff
#print axioms Svyable.PolygonFuel.iterate_min_eq_of_fixed
#print axioms Svyable.PolygonFuel.moserCapped_fuel
#print axioms Svyable.PolygonFuel.triangle_two
#print axioms Svyable.PolygonFuel.square_two
#print axioms Svyable.PolygonFuel.square_threshold_controls
#print axioms Svyable.PolygonFuel.circle_million
#print axioms Svyable.PolygonFuel.moser_one
#print axioms Svyable.PolygonFuel.nonextensive_control
#print axioms Svyable.PolygonFuel.five_stage_circle_fuel

#print axioms Svyable.PolygonFuel.rank_budget_stabilizes
#print axioms Svyable.PolygonFuel.finset_budget_stabilizes
#print axioms Svyable.PolygonFuel.finset_polygon_fuel
#print axioms Svyable.PolygonFuel.rank_budget_sharp
#print axioms Svyable.PolygonFuel.rank_progress_required

#print axioms Svyable.PolygonFuel.mem_reachStep
#print axioms Svyable.PolygonFuel.reachStep_inflationary
#print axioms Svyable.PolygonFuel.reach_iterate_sound
#print axioms Svyable.PolygonFuel.reach_iterate_contains_seed
#print axioms Svyable.PolygonFuel.reach_budget_iff
#print axioms Svyable.PolygonFuel.reach_polygon_iff
#print axioms Svyable.PolygonFuel.cyclic_reach_control

#print axioms Svyable.PolygonFuel.iterate_repeat_multiples
#print axioms Svyable.PolygonFuel.iterate_phase
#print axioms Svyable.PolygonFuel.periodic_index_lt
#print axioms Svyable.PolygonFuel.bool_periodic_fuel
#print axioms Svyable.PolygonFuel.pruneStep_subset
#print axioms Svyable.PolygonFuel.pruneStep_preserves
#print axioms Svyable.PolygonFuel.pruneStep_card_lt
#print axioms Svyable.PolygonFuel.pruneStep_fixed_no_delete
#print axioms Svyable.PolygonFuel.prune_iterate_preserves
#print axioms Svyable.PolygonFuel.prune_budget_fixed
#print axioms Svyable.PolygonFuel.prune_minimal_support
#print axioms Svyable.PolygonFuel.prune_minimal_not_minimum_control

#print axioms Svyable.PolygonFuel.binaryModPow_correct
#print axioms Svyable.PolygonFuel.pow_repeat_mod
#print axioms Svyable.PolygonFuel.decimalOrbit_congr
#print axioms Svyable.PolygonFuel.decimalOrbit_checks
#print axioms Svyable.PolygonFuel.decimalOrbit_data
#print axioms Svyable.PolygonFuel.triangle_decimal_orbit
#print axioms Svyable.PolygonFuel.tower_decimal_orbit
#print axioms Svyable.PolygonFuel.phaseAdvance_repeat
#print axioms Svyable.PolygonFuel.phaseAdvance_increment
#print axioms Svyable.PolygonFuel.moser_decimal_phase
#print axioms Svyable.PolygonFuel.circle_last_four
#print axioms Svyable.PolygonFuel.moser_number_last_four
