module
public import TightUpper
public import Mathlib.Data.Fin.Rev
@[expose] public section
open Finset
namespace Piles

variable {k : ℕ}

/-- Translation acts on integer words, not necessarily on nonnegative words.
Feasibility has to be checked at each translate. -/
def shiftWord (x : Idx k → ℤ) (d : ℤ) : Idx k → ℤ := fun i => x i+d

@[simp] theorem shift_zero (x : Idx k → ℤ) : shiftWord x 0 = x := by
  funext i
  simp [shiftWord]

theorem shift_up (x : Idx k → ℤ) (d : ℤ) : up (shiftWord x d) = up x := by
  funext i j
  simp [up,shiftWord]

theorem shift_down (x : Idx k → ℤ) (d : ℤ) : down (shiftWord x d) = down x := by
  funext i j
  simp [down,shiftWord]

theorem shift_sum (x : Idx k → ℤ) (d : ℤ) (s : Finset (Idx k)) :
    (∑ i ∈ s, shiftWord x d i) = (∑ i ∈ s, x i)+(s.card:ℤ)*d := by
  unfold shiftWord
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]

theorem shift_mass (x : Idx k → ℤ) (d : ℤ) :
    (∑ i, shiftWord x d i) = (∑ i, x i)+(k:ℤ)*k*d := by
  rw [shift_sum]
  simp [Idx,Nat.cast_mul]

/-- Exact cap transport, including the length-defect toll. It is not
unconditional invariance. -/
theorem shift_cap_iff (x : Idx k → ℤ) (S d : ℤ) :
    Cap (shiftWord x d) (S+(k:ℤ)*d) ↔
      ∀ s, Chain (up x) s ∨ Chain (down x) s →
        ((s.card:ℤ)-k)*d ≤ S-∑ i ∈ s, x i := by
  constructor
  · intro h s hs
    have hh := h s (by rwa [shift_up,shift_down])
    rw [shift_sum] at hh
    linarith only [hh]
  · intro h s hs
    rw [shift_up,shift_down] at hs
    have hh := h s hs
    rw [shift_sum]
    linarith only [hh]

theorem shift_long_iff (x : Idx k → ℤ) (d : ℤ) :
    LongWord (shiftWord x d) ↔ LongWord x := by
  simp only [LongWord,shift_up,shift_down]

theorem shift_fixed_iff (hk : 0 < k) (x : Idx k → ℤ) (d : ℤ) :
    shiftWord x d = x ↔ d = 0 := by
  constructor
  · intro h
    let i : Idx k := ⟨0,by positivity⟩
    have eq := congrFun h i
    change x i+d = x i at eq
    omega
  · rintro rfl
    funext i
    simp [shiftWord]

/-- Position reflection swaps the two weak monotone orders, not the
integer pile values. -/
def reverseWord (x : Idx k → ℤ) : Idx k → ℤ := fun i => x i.rev

theorem reverse_twice (x : Idx k → ℤ) : reverseWord (reverseWord x) = x := by
  funext i
  simp [reverseWord]

theorem reverse_chain_up (x : Idx k → ℤ) (s : Finset (Idx k))
    (h : Chain (up (reverseWord x)) s) :
    Chain (down x) (s.map Fin.revPerm.toEmbedding) := by
  intro a ha b hb ne
  obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hb
  have nij : i ≠ j := fun eq => ne (congrArg Fin.revPerm eq)
  rcases h i hi j hj nij with h|h
  · exact Or.inr ⟨Fin.rev_lt_rev.mpr h.1,h.2⟩
  · exact Or.inl ⟨Fin.rev_lt_rev.mpr h.1,h.2⟩

theorem reverse_chain_down (x : Idx k → ℤ) (s : Finset (Idx k))
    (h : Chain (down (reverseWord x)) s) :
    Chain (up x) (s.map Fin.revPerm.toEmbedding) := by
  intro a ha b hb ne
  obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hb
  have nij : i ≠ j := fun eq => ne (congrArg Fin.revPerm eq)
  rcases h i hi j hj nij with h|h
  · exact Or.inr ⟨Fin.rev_lt_rev.mpr h.1,h.2⟩
  · exact Or.inl ⟨Fin.rev_lt_rev.mpr h.1,h.2⟩

theorem reverse_cap (x : Idx k → ℤ) (S : ℤ) (h : Cap x S) :
    Cap (reverseWord x) S := by
  intro s hs
  have hc := h (s.map Fin.revPerm.toEmbedding)
    (hs.elim (fun h => Or.inr (reverse_chain_up x s h))
      (fun h => Or.inl (reverse_chain_down x s h)))
  rw [sum_map] at hc
  exact hc

theorem reverse_cap_iff (x : Idx k → ℤ) (S : ℤ) :
    Cap (reverseWord x) S ↔ Cap x S := by
  constructor
  · intro h
    have hh := reverse_cap (reverseWord x) S h
    rwa [reverse_twice] at hh
  · exact reverse_cap x S

theorem reverse_mass (x : Idx k → ℤ) :
    (∑ i, reverseWord x i) = ∑ i, x i := by
  exact Equiv.sum_comp Fin.revPerm x

def glideWord (x : Idx k → ℤ) (d : ℤ) : Idx k → ℤ := shiftWord (reverseWord x) d

theorem glide_comp (x : Idx k → ℤ) (d e : ℤ) :
    glideWord (glideWord x d) e = shiftWord x (d+e) := by
  funext i
  simp [glideWord,shiftWord,reverseWord,add_assoc]

theorem glide_inverse (x : Idx k → ℤ) (d : ℤ) :
    glideWord (glideWord x d) (-d) = x := by
  rw [glide_comp]
  simp

theorem glide_fixed_iff (hk : 0 < k) (x : Idx k → ℤ) (d : ℤ) :
    glideWord x d = x ↔ d=0 ∧ reverseWord x=x := by
  constructor
  · intro h
    have hh : glideWord (glideWord x d) d = x :=
      (congrArg (fun y => glideWord y d) h).trans h
    rw [glide_comp,shift_fixed_iff hk] at hh
    have h0 : d=0 := by omega
    subst d
    exact ⟨rfl,by simpa [glideWord] using h⟩
  · rintro ⟨rfl,h⟩
    simp [glideWord,h]

theorem glide_cap_iff (x : Idx k → ℤ) (S d : ℤ) :
    Cap (glideWord x d) (S+(k:ℤ)*d) ↔
      ∀ s, Chain (up x) s ∨ Chain (down x) s →
        ((s.card:ℤ)-k)*d ≤ S-∑ i ∈ s, x i := by
  change Cap (reverseWord (shiftWord x d)) (S+(k:ℤ)*d) ↔ _
  rw [reverse_cap_iff,shift_cap_iff]

theorem glide_mass (x : Idx k → ℤ) (d : ℤ) :
    (∑ i, glideWord x d i) = (∑ i, x i)+(k:ℤ)*k*d := by
  rw [glideWord,shift_mass,reverse_mass]

def ShiftFeasible (x : Idx k → ℤ) (S d : ℤ) : Prop :=
  (∀ i, 0 ≤ shiftWord x d i) ∧ Cap (shiftWord x d) (S+(k:ℤ)*d)

/-- The admissible translates of a normalized word form an interval:
short and long chain inequalities provide opposite endpoints. -/
theorem shift_interval (x : Idx k → ℤ) (S d a b : ℤ)
    (ha : a≤d) (hb : d≤b)
    (h₁ : ShiftFeasible x S a) (h₂ : ShiftFeasible x S b) :
    ShiftFeasible x S d := by
  refine ⟨?_,(shift_cap_iff x S d).mpr ?_⟩
  · intro i
    have h := h₁.1 i
    unfold shiftWord at h ⊢
    omega
  · intro s hs
    by_cases pos : 0≤(s.card:ℤ)-k
    · exact (mul_le_mul_of_nonneg_left hb pos).trans ((shift_cap_iff x S b).mp h₂.2 s hs)
    · exact (mul_le_mul_of_nonpos_left ha (by omega)).trans ((shift_cap_iff x S a).mp h₁.2 s hs)

/-- The upper endpoint test is exact, not merely necessary:
at a feasible translate, the next translate fails iff some long chain
has less slack than its length defect. -/
theorem terminal_step_iff (x : Idx k → ℤ) (S d : ℤ)
    (good : ShiftFeasible x S d) :
    ¬ShiftFeasible x S (d+1) ↔
      ∃ s : Finset (Idx k), (Chain (up x) s ∨ Chain (down x) s) ∧ k<s.card ∧
        S+(k:ℤ)*d-(∑ i ∈ s, shiftWord x d i) < (s.card:ℤ)-k := by
  constructor
  · intro badnext
    have nc : ¬ Cap (shiftWord x (d+1)) (S+(k:ℤ)*(d+1)) := by
      intro h
      apply badnext
      refine ⟨?_,h⟩
      intro i
      have h := good.1 i
      unfold shiftWord at h ⊢
      omega
    rw [shift_cap_iff] at nc
    push Not at nc
    obtain ⟨s,hs,bad⟩ := nc
    have ok := (shift_cap_iff x S d).mp good.2 s hs
    have long : k<s.card := by
      by_contra! h
      have hh := mul_le_mul_of_nonpos_left (show d≤d+1 by omega)
        (show (s.card:ℤ)-k≤0 by omega)
      linarith only [hh,ok,bad]
    refine ⟨s,hs,long,?_⟩
    rw [shift_sum]
    linarith only [bad]
  · rintro ⟨s,hs,_,sl⟩ next
    have ok := (shift_cap_iff x S (d+1)).mp next.2 s hs
    rw [shift_sum] at sl
    linarith only [ok,sl]

/-- Convexity plus the one-step veto proves a genuine last translate,
not a gap followed by another feasible component. -/
theorem terminal_no_future (x : Idx k → ℤ) (S d : ℤ)
    (good : ShiftFeasible x S d) (bad : ¬ShiftFeasible x S (d+1)) :
    ∀ e : ℤ, d<e → ¬ShiftFeasible x S e := by
  intro e he next
  exact bad (shift_interval x S (d+1) d e (by omega) (by omega) good next)

/-- Every feasible orbit starting at zero with a long chain has a finite
upper endpoint. At that endpoint a long chain has slack less than its
length defect. -/
theorem terminal_shift (x : Idx k → ℤ) (S : ℤ)
    (h₀ : ShiftFeasible x S 0) (hLong : LongWord x) :
    ∃ d : ℤ, 0≤d ∧ ShiftFeasible x S d ∧
      ∃ s : Finset (Idx k), (Chain (up x) s ∨ Chain (down x) s) ∧ k<s.card ∧
        S+(k:ℤ)*d-(∑ i ∈ s, shiftWord x d i) < (s.card:ℤ)-k := by
  classical
  let P : ℕ → Prop := fun n => ¬ ShiftFeasible x S (n:ℤ)
  have ex : ∃ n, P n := by
    obtain ⟨s,hs,hl⟩ := hLong
    let a := S-∑ i ∈ s, x i
    have an : 0≤a := by
      have h := (shift_cap_iff x S 0).mp h₀.2 s hs
      simpa [a] using h
    let m := a.toNat+1
    have mm : a < (m:ℤ) := by
      dsimp [m]
      rw [Int.toNat_of_nonneg an]
      omega
    refine ⟨m,?_⟩
    intro h
    have hh := (shift_cap_iff x S (m:ℤ)).mp h.2 s hs
    change ((s.card:ℤ)-k)*(m:ℤ)≤a at hh
    have p := mul_le_mul_of_nonneg_right (show (1:ℤ)≤(s.card:ℤ)-k by omega) (Int.natCast_nonneg m)
    linarith only [hh,mm,p]
  let t := Nat.find ex
  have ht : P t := Nat.find_spec ex
  have tp : 0<t := by
    by_contra! bad
    have eq : t=0 := by omega
    rw [eq] at ht
    exact ht h₀
  let d : ℕ := t-1
  have good : ShiftFeasible x S (d:ℤ) := by
    by_contra bad
    have h := Nat.find_min' ex (show P d from bad)
    change t≤d at h
    unfold d at h
    omega
  have eq : (d:ℤ)+1 = (t:ℤ) := by unfold d; omega
  have badnext : ¬ ShiftFeasible x S ((d:ℤ)+1) := by
    rw [eq]
    exact ht
  exact ⟨(d:ℤ),Int.natCast_nonneg d,good,(terminal_step_iff x S (d:ℤ) good).mp badnext⟩

/-- The actual residue-uniform threshold can be tested on orbit-terminal
bad words only. This is a reduction of the quantifier over all totals,
not a claim that the positive shift preserves every bad word. -/
def TerminalBad (k r : ℕ) (B : ℤ) : Prop :=
  ∃ x : Idx k → ℤ, (∀ i,0≤x i) ∧
    (∑ i,x i)=(k:ℤ)*k*B+r ∧
    Cap x (k*B+tri k+rootCeil r-1) ∧
    ∃ s : Finset (Idx k), (Chain (up x) s ∨ Chain (down x) s) ∧ k<s.card ∧
      (k:ℤ)*B+tri k+rootCeil r-1-(∑ i ∈ s,x i)<(s.card:ℤ)-k

theorem uniform_terminal_iff (k : ℕ) (hk : 0<k) (b : ℤ) (hb : (k:ℤ)≤b) :
    Uniform k b ↔ ∀ (B : ℤ), b≤B → ∀ r : ℕ, r<k*k → ¬TerminalBad k r B := by
  constructor
  · intro h B hB r hr bad
    obtain ⟨x,hx,hm,cap,_,_,_,_⟩ := bad
    have hl := (h B hB r hr).2 (show (k:ℤ)*B+tri k+rootCeil r-1 ∈
      budgets k ((k:ℤ)*k*B+r) from ⟨x,hx,hm,cap⟩)
    change (k:ℤ)*B+tri k+rootCeil r≤k*B+tri k+rootCeil r-1 at hl
    omega
  · intro h
    rw [uniform_iff k hk b hb]
    intro B hB r hr _ x hx hm long cap
    let S : ℤ := k*B+tri k+rootCeil r-1
    have z : ShiftFeasible x S 0 := by
      constructor
      · intro i
        simpa [shiftWord] using hx i
      · simpa [S] using cap
    obtain ⟨d,dp,good,s,hs,hl,sl⟩ := terminal_shift x S z long
    have eq : S+(k:ℤ)*d=(k:ℤ)*(B+d)+tri k+rootCeil r-1 := by unfold S; ring
    apply h (B+d) (by omega) r hr
    refine ⟨shiftWord x d,good.1,?_,?_,s,?_,hl,?_⟩
    · rw [shift_mass,hm]
      ring
    · rw [←eq]
      exact good.2
    · rwa [shift_up,shift_down]
    · rw [←eq]
      exact sl

#print axioms shift_cap_iff
#print axioms glide_cap_iff
#print axioms glide_inverse
#print axioms glide_fixed_iff
#print axioms shift_interval
#print axioms terminal_step_iff
#print axioms terminal_no_future
#print axioms terminal_shift
#print axioms uniform_terminal_iff
end Piles
