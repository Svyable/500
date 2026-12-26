import SixCycle

/-! # Actual greedy prefix residue cover

The source-facing acceptance gate is exactly the positive-offset
equivalence in Svyable/erdos-460, ProblemSpec.offset_selected_iff,
at d504ae424ee6147b759d68edda0cf1db3811a6a4: for the actual translated
greedy set A take S d := n-d ∈ A. We verify a finite prefix certificate
rather than duplicate that repository's executable GreedyScan.

For the raw six-cycle from SixCycle, two of its high labels have all
pre-shell occurrences covered by already certified earlier positive
offsets. This does not exclude every actual greedy-owner six-cycle.
-/

namespace HighBlockerCycle
namespace Owner

/-- Source-facing actual acceptance gate; the initial-zero convention
is explicit and only proper positive offsets are queried. -/
def GreedyGate (b : Bool) (n : ℕ) (S : ℕ → Prop) : Prop :=
  ∀ d : ℕ, 0 < d → d < n →
    (S d ↔ (b = true → Nat.Coprime (n-d) n) ∧
      ∀ e : ℕ, 0 < e → e < d → S e → Nat.Coprime (n-d) (n-e))

/-- A finite local certificate of exactly which prefix offsets were accepted.
A certificate must validate both chosen and rejected offsets. -/
abbrev PrefixOK (b : Bool) (n H : ℕ) (P : Finset ℕ) : Prop :=
  ∀ d ∈ Finset.Icc 1 H, (d ∈ P ↔
    (b = true → Nat.Coprime (n-d) n) ∧
      ∀ e ∈ P, 0 < e → e < d → Nat.Coprime (n-d) (n-e))

/-- Any valid greedy set agrees with a checked bounded prefix, point by point.
Only earlier offsets are used; no assumption on the rest of the greedy set. -/
theorem prefix_certificate_sound {b : Bool} {n H : ℕ} {S : ℕ → Prop} {P : Finset ℕ}
    (hg : GreedyGate b n S) (hH : H < n) (hc : PrefixOK b n H P) :
    ∀ d, 0 < d → d ≤ H → (S d ↔ d ∈ P) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd hdH
    rw [hg d hd (by omega), hc d (Finset.mem_Icc.mpr ⟨by omega,hdH⟩)]
    constructor
    · rintro ⟨hz,hprev⟩
      refine ⟨hz,?_⟩
      intro e he he0 hed
      exact hprev e he0 hed ((ih e hed he0 (by omega)).mpr he)
    · rintro ⟨hz,hprev⟩
      refine ⟨hz,?_⟩
      intro e he0 hed he
      exact hprev e ((ih e hed he0 (by omega)).mp he) he0 hed

/-- A positive prefix owner carrying the indicated prime label. -/
def PrefixOwned (S : ℕ → Prop) (n X p : ℕ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ d < X ∧ S d ∧ p ∣ n-d

/-- All candidate offsets for a given label are in one exact residue class.
A finite certificate covering every candidate by the anchor or a known
earlier positive offset excludes that label from the actual prefix owners. -/
theorem residue_cover_owner_absent {b : Bool} {n X H p : ℕ}
    {S : ℕ → Prop} {P : Finset ℕ}
    (hg : GreedyGate b n S) (hH : H < n) (hX : X ≤ n)
    (hc : PrefixOK b n H P)
    (hcover : ∀ j : ℕ, 0 < n%p+j*p → n%p+j*p < X →
      (b = true ∧ ¬ Nat.Coprime (n-(n%p+j*p)) n) ∨
      ∃ e ∈ P, 0 < e ∧ e ≤ H ∧ e < n%p+j*p ∧
        ¬ Nat.Coprime (n-(n%p+j*p)) (n-e)) :
    ¬ PrefixOwned S n X p := by
  rintro ⟨d,hd,hdX,hs,hdiv⟩
  have hmod : d%p=n%p :=
    (Nat.modEq_iff_dvd' (show d ≤ n by omega)).mpr hdiv
  have he : d = n%p+(d/p)*p := by
    have hm := Nat.mod_add_div d p
    rw [hmod] at hm
    simpa only [Nat.mul_comm] using hm.symm
  have h := hcover (d/p)
  rw [← he] at h
  have haccept := (hg d hd (by omega)).mp hs
  rcases h hd hdX with ⟨hb,hbad⟩ | ⟨e,heP,he0,heH,hed,hbad⟩
  · exact hbad (haccept.1 hb)
  · exact hbad (haccept.2 e he0 hed ((prefix_certificate_sound hg hH hc e he0 heH).mpr heP))

/-- Explicit actual prefix certificate through offset 86, by convention.
These are positive offsets only. -/
def concretePrefix (b : Bool) : Finset ℕ :=
  if b then
    {1,2,4,8,10,14,16,20,28,34,40,44,56,58,64,68,70,76,86}
  else
    {1,2,4,6,8,10,14,16,20,26,34,40,44,56,58,64,68,70,76,86}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- The complete finite prefix is checked for every earlier offset, not
just the three offsets subsequently consumed as blockers. -/
theorem concrete_prefix_checked (b : Bool) :
    PrefixOK b 442570167 86 (concretePrefix b) := by
  cases b <;> decide

/-- Every actual greedy set in either convention has exactly this prefix. -/
theorem concrete_prefix_sound {b : Bool} {S : ℕ → Prop}
    (hg : GreedyGate b 442570167 S) :
    ∀ d, 0 < d → d ≤ 86 → (S d ↔ d ∈ concretePrefix b) :=
  prefix_certificate_sound hg (by decide) (concrete_prefix_checked b)

/-- The same three positive offsets are selected under both conventions. -/
theorem concrete_shared_blockers {b : Bool} {S : ℕ → Prop}
    (hg : GreedyGate b 442570167 S) : S 1 ∧ S 4 ∧ S 86 := by
  exact ⟨(concrete_prefix_sound hg 1 (by decide) (by decide)).mpr (by cases b <;> decide),
    (concrete_prefix_sound hg 4 (by decide) (by decide)).mpr (by cases b <;> decide),
    (concrete_prefix_sound hg 86 (by decide) (by decide)).mpr (by cases b <;> decide)⟩

/-- Exact arithmetic for the two prime fibers. The anchor alone blocks
the 7057 occurrences, but positive blockers handle both conventions. -/
theorem concrete_gcd_controls :
    Nat.gcd (442570167-4526) 442570167 = 31 ∧
    Nat.gcd (442570167-11583) 442570167 = 117 ∧
    Nat.gcd (442570167-4526) (442570167-4) = 119 ∧
    Nat.gcd (442570167-11583) (442570167-1) = 2 ∧
    Nat.gcd (442570167-1537) (442570167-1) = 2 ∧
    Nat.gcd (442570167-7238) (442570167-86) = 149 := by decide

/-- Label 7057 has precisely two possible pre-shell hits and each is
blocked by one of the actual earlier positive offsets. -/
theorem no_owner_7057 {b : Bool} {S : ℕ → Prop}
    (hg : GreedyGate b 442570167 S) : ¬ PrefixOwned S 442570167 12939 7057 := by
  apply residue_cover_owner_absent hg (H := 86) (P := concretePrefix b)
    (by decide) (by decide) (concrete_prefix_checked b)
  intro j hj hX
  have hr : (442570167:ℕ)%7057=4526 := by decide
  rw [hr] at hj hX ⊢
  have hj' : j=0 ∨ j=1 := by omega
  rcases hj' with rfl | rfl
  · right
    exact ⟨4,by cases b <;> decide,by decide,by decide,by decide,by decide⟩
  · right
    exact ⟨1,by cases b <;> decide,by decide,by decide,by decide,by decide⟩

/-- Label 5701 also has only two pre-shell candidates, and its second
candidate requires the later certified offset 86. -/
theorem no_owner_5701 {b : Bool} {S : ℕ → Prop}
    (hg : GreedyGate b 442570167 S) : ¬ PrefixOwned S 442570167 12939 5701 := by
  apply residue_cover_owner_absent hg (H := 86) (P := concretePrefix b)
    (by decide) (by decide) (concrete_prefix_checked b)
  intro j hj hX
  have hr : (442570167:ℕ)%5701=1537 := by decide
  rw [hr] at hj hX ⊢
  have hj' : j=0 ∨ j=1 := by omega
  rcases hj' with rfl | rfl
  · right
    exact ⟨1,by cases b <;> decide,by decide,by decide,by decide,by decide⟩
  · right
    exact ⟨86,by cases b <;> decide,by decide,by decide,by decide,by decide⟩

/-- The two missing labels are genuinely in the certified raw six-cycle.
No actual greedy set under either convention can own all six labels
before this shell. -/
theorem six_cycle_missing_owners {b : Bool} {S : ℕ → Prop}
    (hg : GreedyGate b 442570167 S) :
    ¬ PrefixOwned S 442570167 12939 (Six.labels 10 570 588 3) ∧
    ¬ PrefixOwned S 442570167 12939 (Six.labels 10 570 588 4) ∧
    ¬ (∀ i : Fin 6, PrefixOwned S 442570167 12939 (Six.labels 10 570 588 i)) := by
  have h3 : Six.labels 10 570 588 3 = 7057 := by norm_num [Six.labels]
  have h4 : Six.labels 10 570 588 4 = 5701 := by norm_num [Six.labels]
  have hm3 := no_owner_7057 hg
  have hm4 := no_owner_5701 hg
  rw [← h3] at hm3
  rw [← h4] at hm4
  exact ⟨hm3,hm4,fun h => hm3 (h 3)⟩

/-- Dropping the later blocker leaves an uncovered 5701 occurrence:
the anchor, offset one, and offset four do not reject offset 7238. -/
theorem later_blocker_essential :
    (5701 : ℕ) ∣ 442570167-7238 ∧
    Nat.Coprime (442570167-7238) 442570167 ∧
    Nat.Coprime (442570167-7238) (442570167-1) ∧
    Nat.Coprime (442570167-7238) (442570167-4) ∧
    ¬ Nat.Coprime (442570167-7238) (442570167-86) := by decide

end Owner
end HighBlockerCycle

#print axioms HighBlockerCycle.Owner.prefix_certificate_sound
#print axioms HighBlockerCycle.Owner.residue_cover_owner_absent
#print axioms HighBlockerCycle.Owner.concrete_prefix_checked
#print axioms HighBlockerCycle.Owner.concrete_prefix_sound
#print axioms HighBlockerCycle.Owner.concrete_shared_blockers
#print axioms HighBlockerCycle.Owner.concrete_gcd_controls
#print axioms HighBlockerCycle.Owner.no_owner_7057
#print axioms HighBlockerCycle.Owner.no_owner_5701
#print axioms HighBlockerCycle.Owner.six_cycle_missing_owners
#print axioms HighBlockerCycle.Owner.later_blocker_essential
